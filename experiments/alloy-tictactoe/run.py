"""board.als / tictactoe.als に変異を入れ、Alloy 6.2.0 で検査する。

../quint-tictactoe/run.py（Quint の TLC で 16 通り × 6 不変条件）と同じ変異を、Alloy のモデルで試す。
列は、時相の不変条件 6 つ（10 steps まで）、時間の無い linesAgree（盤 1 枚）、前提が空でないことの確かめ 2 つ。
使い方: python3 run.py   （同じディレクトリに alloy.jar が要る。Java 17 以上）
"""
import concurrent.futures as cf
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
JAR = HERE / "alloy.jar"
FILES = ["board.als", "tictactoe.als", "lines.als"]
SRC = {f: (HERE / f).read_text() for f in FILES}

# (ファイル, コマンド名, 種類)
COMMANDS = [
    ("tictactoe.als", "countsOk", "check"),
    ("tictactoe.als", "wonImpliesWins", "check"),
    ("tictactoe.als", "playingImpliesNoWin", "check"),
    ("tictactoe.als", "drawImpliesFull", "check"),
    ("tictactoe.als", "fullImpliesOver", "check"),
    ("tictactoe.als", "noMissedWin", "check"),
    ("lines.als", "linesAgree", "check"),
    ("tictactoe.als", "someDraw", "run"),
    ("tictactoe.als", "someWin", "run"),
]

LINES = ["C0 -> C1 -> C2", "C3 -> C4 -> C5", "C6 -> C7 -> C8",
         "C0 -> C3 -> C6", "C1 -> C4 -> C7", "C2 -> C5 -> C8",
         "C0 -> C4 -> C8", "C2 -> C4 -> C6"]
LABEL = {l: "(" + ", ".join(c[1] for c in l.split(" -> ")) + ")" for l in LINES}


def drop_line(line: str) -> dict:
    b = SRC["board.als"]
    if line + " +" in b:
        b2 = b.replace(line + " +", "", 1)
    else:
        b2 = b.replace(" + " + line, "", 1)
    assert b2 != b, line
    return {**SRC, "board.als": b2}


def replace(old: str, new: str, f: str = "tictactoe.als") -> dict:
    assert SRC[f].count(old) == 1, old
    return {**SRC, f: SRC[f].replace(old, new, 1)}


MUTANTS = [("変異なし", SRC)]
MUTANTS += [(f"勝ち筋 {LABEL[l]} を消す", drop_line(l)) for l in LINES]
MUTANTS += [
    ("引き分けにしない", replace("else (full[b2] implies", "else ((some none) implies")),
    ("手番を交代しない", replace("G.turn' = G.turn.other", "G.turn' = G.turn")),
    ("埋まったマスにも打てる", replace("  no i.(G.board)\n", "")),
    ("終わった後も打てる", replace("pred play[i: Cell] {\n  G.status = Playing\n", "pred play[i: Cell] {\n")),
    ("勝者を逆に記録する", replace("G.winner' = G.turn)", "G.winner' = G.turn.other)")),
    ("勝ちを判定しない", replace("wins[b2, G.turn] implies", "(some none) implies")),
]
# Quint の「範囲外のマス 9 にも打てる」は、Cell が 9 個の原子しか持たないので Alloy では書けない


def run_one(files: dict, cmd: tuple) -> tuple:
    f, name, kind = cmd
    with tempfile.TemporaryDirectory() as d:
        for k, v in files.items():
            (Path(d) / k).write_text(v)
        t0 = time.time()
        p = subprocess.run(["java", "-jar", str(JAR), "exec", "-f", "-c", name, "-t", "none",
                            "-o", str(Path(d) / "out"), f], capture_output=True, text=True, cwd=d, timeout=1800)
        dt = time.time() - t0
    out = p.stdout + p.stderr
    m = re.search(rf"{re.escape(kind)}\s+{re.escape(name)}\s+\S+\s+(?:\S+\s+)?(UNSAT|SAT)", out)
    if not m:
        tail = [l for l in out.strip().splitlines() if "NativeCode" not in l]
        return (f"エラー: {(tail[-1] if tail else '')[:60]}", dt)
    sat = m.group(1) == "SAT"
    if kind == "check":
        return ("落ちる" if sat else "通る", dt)
    return ("ある" if sat else "無い", dt)


def main() -> None:
    jobs = {}
    t0 = time.time()
    with cf.ThreadPoolExecutor(max_workers=4) as ex:
        for mi, (_, files) in enumerate(MUTANTS):
            for ci, cmd in enumerate(COMMANDS):
                jobs[(mi, ci)] = ex.submit(run_one, files, cmd)
        res = {k: v.result() for k, v in jobs.items()}
    total = time.time() - t0
    head = "| 変異 | " + " | ".join(c[1] for c in COMMANDS) + " |"
    lines = [head, "|" + "---|" * (len(COMMANDS) + 1)]
    for mi, (label, _) in enumerate(MUTANTS):
        lines.append(f"| {label} | " + " | ".join(res[(mi, ci)][0] for ci in range(len(COMMANDS))) + " |")
    times = [res[(0, ci)][1] for ci in range(len(COMMANDS))]
    lines.append("")
    lines.append("変異なしの各コマンドの所要（秒、JVM の起動を含む）: " +
                 ", ".join(f"{c[1]} {t:.1f}" for c, t in zip(COMMANDS, times)))
    lines.append(f"全体: {len(MUTANTS)} 通り × {len(COMMANDS)} コマンド、4 並列で {total:.0f} 秒")
    text = "\n".join(lines)
    print(text)
    (HERE / "results.md").write_text("# Alloy 6.2.0 での変異の結果（run.py の出力）\n\n" + text + "\n")


if __name__ == "__main__":
    main()
