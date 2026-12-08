"""tictactoe.qnt に変異を入れ、不変条件ごとに TLC（quint verify --backend=tlc）で検査する。

../tictactoe-spec-mutation/run.py（Lean の仕様の変異）と同じ変異を、Quint のモデルで試す。
使い方: python3 run.py   （JAVA_HOME に Java 21 以上が要る。既定は Homebrew の openjdk@21）
"""
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = (HERE / "tictactoe.qnt").read_text()
QUINT = HERE / "node_modules" / ".bin" / "quint"
JAVA_HOME = os.environ.get("JAVA_HOME", "/opt/homebrew/opt/openjdk@21")
ENV = {**os.environ, "JAVA_HOME": JAVA_HOME, "PATH": f"{JAVA_HOME}/bin:{os.environ['PATH']}"}

INVARIANTS = ["countsOk", "wonImpliesWins", "playingImpliesNoWin", "drawImpliesFull", "fullImpliesOver", "noMissedWin"]

LINES = ["(0, 1, 2)", "(3, 4, 5)", "(6, 7, 8)", "(0, 3, 6)", "(1, 4, 7)", "(2, 5, 8)", "(0, 4, 8)", "(2, 4, 6)"]

LINES_BLOCK = re.search(r"pure val LINES: Set\[\(int, int, int\)\] = Set\((.*?)\n  \)", SRC, re.S)
assert LINES_BLOCK


def drop_line(line: str) -> str:
    body = LINES_BLOCK.group(1)
    assert line in body
    new_body = body.replace(line + ", ", "", 1) if line + ", " in body else body.replace(", " + line, "", 1)
    return SRC.replace(body, new_body, 1)


def replace(old: str, new: str) -> str:
    assert SRC.count(old) == 1, old
    return SRC.replace(old, new, 1)


MUTANTS = [("変異なし", SRC)]
MUTANTS += [(f"勝ち筋 {l} を消す", drop_line(l)) for l in LINES]
MUTANTS += [
    ("引き分けにしない", replace("else if (CELLS.forall(k => b2.get(k) != Empty)) Draw", "else if (false) Draw")),
    ("手番を交代しない", replace("turn' = other(turn),", "turn' = turn,")),
    ("埋まったマスにも打てる", replace("      board.get(i) == Empty,\n", "")),
    ("終わった後も打てる", replace("      status == Playing,\n", "")),
    ("勝者を逆に記録する", replace("if (wins(b2, turn)) Won(turn)", "if (wins(b2, turn)) Won(other(turn))")),
    ("勝ちを判定しない", replace("if (wins(b2, turn)) Won(turn)", "if (false) Won(turn)")),
    ("範囲外のマス 9 にも打てる", replace("nondet i = CELLS.oneOf()", "nondet i = 0.to(9).oneOf()")),
]


def check(path: Path, inv: str) -> str:
    p = subprocess.run([str(QUINT), "verify", str(path), "--backend=tlc", f"--invariant={inv}"],
                       capture_output=True, text=True, env=ENV, timeout=300)
    out = p.stdout + p.stderr
    if "[ok] No violation found" in out:
        return "通る"
    if "[violation]" in out or "is violated" in out:
        return "落ちる"
    if "deadlock" in out.lower():
        return "デッドロック"
    tail = out.strip().splitlines()[-1] if out.strip() else ""
    return f"エラー: {tail[:60]}"


def simulate(path: Path, inv: str, samples: int) -> str:
    """quint run（無作為の実行）で同じ不変条件を探す。種を固定して再現できるようにする。"""
    p = subprocess.run([str(QUINT), "run", str(path), f"--invariant={inv}", f"--max-samples={samples}",
                        "--max-steps=10", "--seed=0x1"], capture_output=True, text=True, env=ENV, timeout=300)
    out = p.stdout + p.stderr
    if "[ok]" in out:
        return "見つからない"
    if "[violation]" in out:
        m = re.search(r"\[violation\].*?\((\d+)ms", out)
        return "見つかった" + (f"（{m.group(1)}ms）" if m else "")
    return "エラー"


def main() -> None:
    print("| 変異 | " + " | ".join(INVARIANTS) + " |")
    print("|---|" + "---|" * len(INVARIANTS))
    t0 = time.time()
    with tempfile.TemporaryDirectory() as d:
        for name, src in MUTANTS:
            path = Path(d) / "tictactoe.qnt"
            path.write_text(src)
            row = [check(path, inv) for inv in INVARIANTS]
            print(f"| {name} | " + " | ".join(row) + " |", flush=True)
        print("\n無作為の実行（quint run、noMissedWin、種 0x1）で勝ち筋を消した変異が見つかるか\n")
        print("| 変異 | 10 回 | 100 回 | 1000 回 |")
        print("|---|---|---|---|")
        for name, src in MUTANTS[1:9]:
            path = Path(d) / "tictactoe.qnt"
            path.write_text(src)
            row = [simulate(path, "noMissedWin", n) for n in (10, 100, 1000)]
            print(f"| {name} | " + " | ".join(row) + " |", flush=True)
    print(f"\n{len(MUTANTS)} 通り × {len(INVARIANTS)} 不変条件、{time.time() - t0:.0f} 秒", file=sys.stderr)


if __name__ == "__main__":
    main()
