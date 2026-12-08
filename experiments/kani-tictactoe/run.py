"""src/lib.rs に変異を入れ、Kani 0.68.0 の 6 つのハーネスで確かめる。

../hypothesis-tictactoe/run.py と同じ変異 15 通り（実装の書き方も Python 版と同じ）。ハーネスは、初期状態から
0..=9 のマスに打とうとすることを 9 回、全部の並びについて、毎手のあとに性質を確かめる（有界モデル検査）。
使い方: python3 run.py   （.tools/bin/cargo-kani と .kani/ が要る。KANI_HOME をここに向ける）
"""
import concurrent.futures as cf
import os
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = (HERE / "src" / "lib.rs").read_text()
ENV = {**os.environ, "KANI_HOME": str(HERE / ".kani"),
       "PATH": f"{HERE / '.tools' / 'bin'}:{Path.home() / '.cargo' / 'bin'}:{os.environ['PATH']}"}
HARNESSES = ["h_counts_ok", "h_won_implies_wins", "h_playing_implies_no_win", "h_draw_implies_full",
             "h_full_implies_over", "h_no_missed_win"]
LINES = ["(0, 1, 2)", "(3, 4, 5)", "(6, 7, 8)", "(0, 3, 6)", "(1, 4, 7)", "(2, 5, 8)", "(0, 4, 8)", "(2, 4, 6)"]
BLOCK = re.search(r"pub const LINES: &\[\(usize, usize, usize\)\] = &\[(.*?)\n\];", SRC, re.S)
assert BLOCK


def drop_line(line):
    body = BLOCK.group(1)
    new = body.replace(line + ", ", "", 1) if line + ", " in body else body.replace(line + ",", "", 1)
    assert new != body, line
    return SRC.replace(body, new, 1)


def replace(old, new):
    assert SRC.count(old) == 1, old
    return SRC.replace(old, new, 1)


MUTANTS = [("変異なし", SRC)]
MUTANTS += [(f"勝ち筋 {l} を消す", drop_line(l)) for l in LINES]
MUTANTS += [
    ("引き分けにしない", replace("} else if full(&self.board) {", "} else if false {")),
    ("手番を交代しない", replace("self.turn = other(self.turn);", "")),
    ("埋まったマスにも打てる", replace("        if self.board[i].is_some() {\n            return false;\n        }\n", "")),
    ("終わった後も打てる", replace("        if self.status != Status::Playing {\n            return false;\n        }\n", "")),
    ("勝者を逆に記録する", replace("self.status = Status::Won(self.turn);", "self.status = Status::Won(other(self.turn));")),
    ("勝ちを判定しない", replace("if wins(&self.board, self.turn) {", "if false {")),
    ("範囲外のマス 9 にも打てる", replace("        if i >= 9 {\n            return false;\n        }\n", "")),
]


def kani(src):
    with tempfile.TemporaryDirectory() as d:
        shutil.copy(HERE / "Cargo.toml", d)
        (Path(d) / "src").mkdir()
        (Path(d) / "src" / "lib.rs").write_text(src)
        t0 = time.time()
        p = subprocess.run(["cargo", "kani", "--output-format", "terse", "-j", "4"], capture_output=True, text=True,
                           cwd=d, env=ENV, timeout=7200)
        dt = time.time() - t0
    out = p.stdout + p.stderr
    res, times, current = {}, {}, {}
    # terse の出力: "Thread k: Checking harness proofs::h_x..." のあと、同じスレッドの "Thread k: \nVERIFICATION RESULT: ..."
    for m in re.finditer(r"Thread (\d+): (?:Checking harness proofs::(\w+)\.\.\.|\nVERIFICATION RESULT:(.*?)VERIFICATION:- (SUCCESSFUL|FAILED)\nVerification Time: ([\d.]+)s)", out, re.S):
        th = m.group(1)
        if m.group(2):
            current[th] = m.group(2)
            continue
        name = current[th]
        body, verdict = m.group(3), m.group(4)
        times[name] = m.group(5)
        if verdict == "SUCCESSFUL":
            res[name] = "通る"
        elif "index out of bounds" in body:
            res[name] = "落ちる（範囲外の添字）"
        elif "unwinding assertion" in body:
            res[name] = "区切り不足"
        else:
            res[name] = "落ちる"
    for h in HARNESSES:
        res.setdefault(h, "結果なし")
    return res, dt, times


def main():
    t0 = time.time()
    with cf.ThreadPoolExecutor(max_workers=2) as ex:
        results = list(ex.map(lambda m: kani(m[1]), MUTANTS))
    total = time.time() - t0
    rows = ["| 変異 | " + " | ".join(h[2:] for h in HARNESSES) + " |", "|" + "---|" * (len(HARNESSES) + 1)]
    for (lab, _), (res, dt, _) in zip(MUTANTS, results):
        rows.append(f"| {lab} | " + " | ".join(res[h] for h in HARNESSES) + " |")
    base_times = results[0][2]
    rows += ["", "各ハーネス: 初期状態から 0..=9 のマスに打とうとすることを 9 回、全部の並び（kani::any）。unwind 11",
             "変異なしの各ハーネスの検証時間（秒）: " + ", ".join(f"{h[2:]} {float(base_times.get(h, 'nan')):.0f}" for h in HARNESSES),
             f"全体: {len(MUTANTS)} 通り、変異 2 並列 × ハーネス 4 並列で {total:.0f} 秒"]
    text = "\n".join(rows)
    print(text)
    (HERE / "results.md").write_text("# Kani 0.68.0 での変異の結果（run.py の出力）\n\n" + text + "\n")


if __name__ == "__main__":
    main()
