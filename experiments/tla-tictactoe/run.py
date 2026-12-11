"""TicTacToe.tla に変異を入れ、不変条件ごとに TLC（tla2tools v1.7.4）で検査する。

../quint-tictactoe/run.py と同じ変異 15 通り × 不変条件 6。Quint 0.34.0 は TLC を必ず -deadlock 付きで
起動するので、不変条件の列はそれに合わせて -deadlock を付け、別に TLC の既定（行き止まりを報告する）の列を足す。
使い方: python3 run.py   （同じディレクトリに tla2tools.jar が要る）
"""
import concurrent.futures as cf
import re
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
JAR = HERE / "tla2tools.jar"
SRC = (HERE / "TicTacToe.tla").read_text()

INVARIANTS = ["CountsOk", "WonImpliesWins", "PlayingImpliesNoWin", "DrawImpliesFull", "FullImpliesOver", "NoMissedWin"]
LINES = ["<<0, 1, 2>>", "<<3, 4, 5>>", "<<6, 7, 8>>", "<<0, 3, 6>>", "<<1, 4, 7>>", "<<2, 5, 8>>", "<<0, 4, 8>>", "<<2, 4, 6>>"]
BLOCK = re.search(r"LINES == \{(.*?)\}\n", SRC, re.S)
assert BLOCK


def drop_line(line: str) -> str:
    body = BLOCK.group(1)
    new = re.sub(r",\s*" + re.escape(line), "", body, count=1) if not body.lstrip().startswith(line) \
        else re.sub(re.escape(line) + r",\s*", "", body, count=1)
    assert new != body
    return SRC.replace(body, new, 1)


def replace(old: str, new: str) -> str:
    assert SRC.count(old) == 1, old
    return SRC.replace(old, new, 1)


def label(l: str) -> str:
    return "(" + l.strip("<>") + ")"


MUTANTS = [("変異なし", SRC)]
MUTANTS += [(f"勝ち筋 {label(l)} を消す", drop_line(l)) for l in LINES]
MUTANTS += [
    ("引き分けにしない", replace("ELSE IF Full(b2) THEN", "ELSE IF FALSE THEN")),
    ("手番を交代しない", replace("/\\ turn' = Other(turn)", "/\\ turn' = turn")),
    ("埋まったマスにも打てる", replace("  /\\ board[i] = \"E\"\n", "")),
    ("終わった後も打てる", replace("  /\\ status = \"Playing\"\n  /\\ board[i]", "  /\\ board[i]")),
    ("勝者を逆に記録する", replace("winner' = turn\n", "winner' = Other(turn)\n")),
    ("勝ちを判定しない", replace("IF Wins(b2, turn) THEN", "IF FALSE THEN")),
    ("範囲外のマス 9 にも打てる", replace("Next == (\\E i \\in Cells : Play(i))", "Next == (\\E i \\in 0..9 : Play(i))")),
]


def tlc(src: str, invariant: str | None, deadlock_check: bool) -> tuple:
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "TicTacToe.tla").write_text(src)
        cfg = "INIT Init\nNEXT Next\n" + (f"INVARIANT {invariant}\n" if invariant else "")
        (Path(d) / "TicTacToe.cfg").write_text(cfg)
        # TLC は標準モジュール（Integers.tla など）を java.io.tmpdir に書き出して読む。並列で共有の /tmp を使うと
        # 別の TLC が書いている途中のファイルを読み、構文解析が NullPointerException で落ちることがあったので、回ごとに分ける
        cmd = ["java", "-XX:+UseParallelGC", f"-Djava.io.tmpdir={d}", "-cp", str(JAR), "tlc2.TLC", "-workers", "1",
               "-metadir", str(Path(d) / "states"), "-config", "TicTacToe.cfg"]
        if not deadlock_check:
            cmd.append("-deadlock")
        t0 = time.time()
        p = subprocess.run(cmd + ["TicTacToe.tla"], capture_output=True, text=True, cwd=d, timeout=600)
        dt = time.time() - t0
    out = p.stdout + p.stderr
    m = re.search(r"(\d+) distinct states found", out)
    n = m.group(1) if m else "?"
    if "No error has been found" in out:
        return ("通る", dt, n)
    if re.search(r"Invariant \w+ is violated", out):
        steps = len(re.findall(r"^State \d+:", out, re.M))
        return (f"落ちる（{steps} 状態）", dt, n)
    if "Deadlock reached" in out:
        steps = len(re.findall(r"^State \d+:", out, re.M))
        return (f"行き止まり（{steps} 状態）", dt, n)
    if "not in the domain of the function" in out:
        return ("エラー: 9 は盤の定義域に無い", dt, n)
    err = [l for l in out.splitlines() if "rror" in l]
    return (f"エラー: {(err[0] if err else out.strip().splitlines()[-1])[:50]}", dt, n)


def main() -> None:
    t0 = time.time()
    jobs = {}
    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        for mi, (_, src) in enumerate(MUTANTS):
            for ii, inv in enumerate(INVARIANTS):
                jobs[(mi, ii)] = ex.submit(tlc, src, inv, False)
            jobs[(mi, "dl")] = ex.submit(tlc, src, None, True)
        res = {k: v.result() for k, v in jobs.items()}
    total = time.time() - t0
    head = "| 変異 | " + " | ".join(INVARIANTS) + " | 不変条件なし・TLC の既定（行き止まりを報告） |"
    rows = [head, "|" + "---|" * (len(INVARIANTS) + 2)]
    for mi, (lab, _) in enumerate(MUTANTS):
        cells = [res[(mi, ii)][0] for ii in range(len(INVARIANTS))] + [res[(mi, "dl")][0]]
        rows.append(f"| {lab} | " + " | ".join(cells) + " |")
    base = res[(0, "dl")]
    rows += ["", f"変異なし: {base[2]} 状態、TLC の既定で {base[1]:.1f} 秒（JVM の起動を含む）",
             f"全体: {len(MUTANTS)} 通り × {len(INVARIANTS) + 1} 回、6 並列で {total:.0f} 秒",
             "不変条件の列は Quint に合わせて -deadlock 付き。落ちたときの「n 状態」は反例の列の長さ（初期状態を含む）"]
    text = "\n".join(rows)
    print(text)
    (HERE / "results.md").write_text("# TLA+（TLC 2.19、tla2tools v1.7.4）での変異の結果（run.py の出力）\n\n" + text + "\n")


if __name__ == "__main__":
    main()
