"""tictactoe.py に変異を入れ、Hypothesis の stateful testing で不変条件ごとに確かめる。

../quint-tictactoe/run.py と同じ変異 15 通り × 不変条件 6。乱択なので種を SEEDS 通り変え、
max_examples=MAX_EXAMPLES（各例は最大 50 手）で、見つかったか・何個目の例で最初に見つかったか・縮めた反例の手数を数える。
使い方: .venv/bin/python run.py
"""
import multiprocessing as mp
import re
import statistics
import sys
import time
import types
from pathlib import Path

from hypothesis import HealthCheck, seed, settings
from hypothesis.stateful import run_state_machine_as_test

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import test_machine  # noqa: E402

SRC = (HERE / "tictactoe.py").read_text()
INVARIANTS = ["countsOk", "wonImpliesWins", "playingImpliesNoWin", "drawImpliesFull", "fullImpliesOver", "noMissedWin"]
LINES = ["(0, 1, 2)", "(3, 4, 5)", "(6, 7, 8)", "(0, 3, 6)", "(1, 4, 7)", "(2, 5, 8)", "(0, 4, 8)", "(2, 4, 6)"]
SEEDS = 20
MAX_EXAMPLES = 1000


def drop_line(line):
    assert SRC.count(line + ",") == 1, line
    return SRC.replace(line + ",", "", 1)


def replace(old, new):
    assert SRC.count(old) == 1, old
    return SRC.replace(old, new, 1)


MUTANTS = [("変異なし", SRC)]
MUTANTS += [(f"勝ち筋 {l} を消す", drop_line(l)) for l in LINES]
MUTANTS += [
    ("引き分けにしない", replace("elif full(self.board):", "elif False:")),
    ("手番を交代しない", replace("self.turn = other(self.turn)", "pass")),
    ("埋まったマスにも打てる", replace("        if self.board[i] is not None:\n            return False\n", "")),
    ("終わった後も打てる", replace('        if self.status != "Playing":\n            return False\n', "")),
    ("勝者を逆に記録する", replace("self.winner = self.turn", "self.winner = other(self.turn)")),
    ("勝ちを判定しない", replace("if wins(self.board, self.turn):", "if False:")),
    ("範囲外のマス 9 にも打てる", replace("        if not (0 <= i < 9):\n            return False\n", "")),
]


def load(src):
    m = types.ModuleType("tictactoe_mut")
    exec(compile(src, "tictactoe_mut.py", "exec"), m.__dict__)
    return m


def one(task):
    mi, inv, s = task
    impl = load(MUTANTS[mi][1])
    stats = {"examples": 0, "first_failure": None}
    M = seed(s)(test_machine.make_machine(impl, inv, stats))
    st = settings(max_examples=MAX_EXAMPLES, database=None, deadline=None, print_blob=False,
                  suppress_health_check=list(HealthCheck))
    t0 = time.time()
    try:
        run_state_machine_as_test(M, settings=st)
        return (mi, inv, s, "pass", None, None, time.time() - t0)
    except AssertionError as e:
        notes = "\n".join(getattr(e, "__notes__", []))
        return (mi, inv, s, "fail", stats["first_failure"], len(re.findall(r"state\.play\(", notes)), time.time() - t0)
    except Exception as e:
        notes = "\n".join(getattr(e, "__notes__", []))
        return (mi, inv, s, f"error:{type(e).__name__}", stats["first_failure"],
                len(re.findall(r"state\.play\(", notes)), time.time() - t0)


def cell(rs):
    fails = [r for r in rs if r[3] != "pass"]
    if not fails:
        return f"通る（0/{len(rs)}）"
    kind = "落ちる" if all(r[3] == "fail" for r in fails) else "エラー " + fails[0][3].split(":")[1]
    firsts = [r[4] for r in fails if r[4] is not None]
    shr = [r[5] for r in fails if r[5] is not None]
    med = statistics.median(firsts) if firsts else "?"
    return f"{kind} {len(fails)}/{len(rs)}（中央 {med} 例目、縮めて {min(shr) if shr else '?'}〜{max(shr) if shr else '?'} 手）"


def main():
    tasks = [(mi, inv, s) for mi in range(len(MUTANTS)) for inv in INVARIANTS for s in range(SEEDS)]
    t0 = time.time()
    with mp.Pool(8) as pool:
        res = pool.map(one, tasks, chunksize=4)
    total = time.time() - t0
    rows = ["| 変異 | " + " | ".join(INVARIANTS) + " |", "|" + "---|" * (len(INVARIANTS) + 1)]
    for mi, (lab, _) in enumerate(MUTANTS):
        rows.append(f"| {lab} | " + " | ".join(cell([r for r in res if r[0] == mi and r[1] == inv]) for inv in INVARIANTS) + " |")
    base = [r[6] for r in res if r[0] == 0]
    rows += ["", f"種 {SEEDS} 通り × max_examples={MAX_EXAMPLES}（各例は最大 50 手、0..9 のマスに打とうとする）。"
             f"「中央 n 例目」は最初に落ちた例の番号の中央値、「縮めて a〜b 手」は縮めた後の反例の play の数の範囲",
             f"変異なしの 1 回（1000 例を全部通す）の所要: 中央 {statistics.median(base):.1f} 秒",
             f"全体: {len(tasks)} 回、8 並列で {total:.0f} 秒"]
    text = "\n".join(rows)
    print(text)
    (HERE / "results.md").write_text("# Hypothesis 6.170.28 の stateful testing での変異の結果（run.py の出力）\n\n" + text + "\n")


if __name__ == "__main__":
    main()
