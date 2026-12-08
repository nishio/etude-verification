"""PSrc/Game.p に変異を入れ、P 3.1.0 の checker（既定の乱択の探索）で性質ごとのテストを回す。

../hypothesis-tictactoe/run.py と同じ変異 15 通り。テスト役は 0..9 のマスに打とうとすることを 20 回（choose(10)）。
種 SEEDS 通り × 最大 SCHEDULES 通りの並びで、見つかったか・何通り目で見つかったか・反例で受け付けた手の数を数える。
使い方: python3 run.py   （.dotnet/ と .tools/p が要る）
"""
import concurrent.futures as cf
import os
import re
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = (HERE / "PSrc" / "Game.p").read_text()
ENV = {**os.environ, "DOTNET_ROOT": str(HERE / ".dotnet"), "DOTNET_CLI_TELEMETRY_OPTOUT": "1",
       "PATH": f"{HERE / '.dotnet'}:{os.environ['PATH']}"}
P = str(HERE / ".tools" / "p")
TESTS = ["CountsOk", "WonImpliesWins", "PlayingImpliesNoWin", "DrawImpliesFull", "FullImpliesOver", "NoMissedWin"]
MSG = {"CountsOk": "countsOk", "WonImpliesWins": "wonImpliesWins", "PlayingImpliesNoWin": "playingImpliesNoWin",
       "DrawImpliesFull": "drawImpliesFull", "FullImpliesOver": "fullImpliesOver", "NoMissedWin": "noMissedWin"}
LINES = ["(0, 1, 2)", "(3, 4, 5)", "(6, 7, 8)", "(0, 3, 6)", "(1, 4, 7)", "(2, 5, 8)", "(0, 4, 8)", "(2, 4, 6)"]
SEEDS = 10
SCHEDULES = 1000


def replace(old, new):
    assert SRC.count(old) == 1, old
    return SRC.replace(old, new, 1)


MUTANTS = [("変異なし", SRC)]
MUTANTS += [(f"勝ち筋 {l} を消す", replace(f"  ls += (sizeof(ls), {l});\n", "")) for l in LINES]
MUTANTS += [
    ("引き分けにしない", replace("} else if (Full(board)) {", "} else if (false) {")),
    ("手番を交代しない", replace("      turn = Other(turn);\n", "")),
    ("埋まったマスにも打てる", replace("      if (board[i] != Empty) { return; }\n", "")),
    ("終わった後も打てる", replace("      if (status != Playing) { return; }\n", "")),
    ("勝者を逆に記録する", replace("status = WonOf(turn);", "status = WonOf(Other(turn));")),
    ("勝ちを判定しない", replace("if (Wins(board, turn)) {", "if (false) {")),
    ("範囲外のマス 9 にも打てる", replace("      if (i < 0 || i >= 9) { return; }\n", "")),
]


def compile_mutant(src, d):
    for name in ["TicTacToe.pproj", "PSpec", "PTst"]:
        p = HERE / name
        (shutil.copytree if p.is_dir() else shutil.copy)(p, Path(d) / name)
    (Path(d) / "PSrc").mkdir()
    (Path(d) / "PSrc" / "Game.p").write_text(src)
    r = subprocess.run([P, "compile"], cwd=d, env=ENV, capture_output=True, text=True, timeout=600)
    assert "Compilation succeeded" in r.stdout, r.stdout[-2000:]
    return str(Path(d) / "PGenerated" / "PChecker" / "net8.0" / "TicTacToe.dll")


def check(dll, test, seed, outdir):
    t0 = time.time()
    r = subprocess.run([P, "check", dll, "-tc", "tc" + test, "-s", str(SCHEDULES), "--seed", str(seed), "-o", outdir],
                       env=ENV, capture_output=True, text=True, timeout=900)
    dt = time.time() - t0
    out = r.stdout
    n = int(m.group(1)) if (m := re.search(r"Explored (\d+) schedules?\b", out)) else None
    if "Found 0 bugs" in out:
        return ("pass", n, None, dt)
    if "Found 1 bug" not in out:
        return ("error:実行できない", n, None, dt)
    trace = next(Path(outdir).rglob("*_0_0.txt")).read_text()
    moves = trace.count("announced event 'eState'") - 1
    err = [l for l in trace.splitlines() if l.startswith("<ErrorLog>")]
    kind = "fail" if err and MSG[test] in err[0] else "error:" + (err[0][10:60] if err else "?")
    return (kind, n, moves, dt)


def run_mutant(mi):
    lab, src = MUTANTS[mi]
    with tempfile.TemporaryDirectory() as d:
        dll = compile_mutant(src, d)
        res = {}
        for t in TESTS:
            res[t] = [check(dll, t, s, str(Path(d) / f"out-{t}-{s}")) for s in range(1, SEEDS + 1)]
    return mi, res


def cell(rs):
    fails = [r for r in rs if r[0] != "pass"]
    if not fails:
        return f"通る（0/{len(rs)}）"
    kinds = {r[0] for r in fails}
    kind = "落ちる" if kinds == {"fail"} else "エラー " + sorted(kinds)[0].split(":", 1)[1].strip()
    firsts = [r[1] for r in fails if r[1] is not None]
    mv = [r[2] for r in fails if r[2] is not None]
    med = f"{statistics.median(firsts):g}" if firsts else "?"
    mvs = f"{min(mv)}〜{max(mv)}" if mv else "?"
    return f"{kind} {len(fails)}/{len(rs)}（中央 {med} 通り目、反例で受け付けた手 {mvs}）"


def main():
    t0 = time.time()
    with cf.ThreadPoolExecutor(max_workers=8) as ex:
        results = dict(ex.map(run_mutant, range(len(MUTANTS))))
    total = time.time() - t0
    import json
    (HERE / "results-raw.json").write_text(json.dumps({MUTANTS[k][0]: v for k, v in results.items()}, ensure_ascii=False))
    rows = ["| 変異 | " + " | ".join(TESTS) + " |", "|" + "---|" * (len(TESTS) + 1)]
    for mi, (lab, _) in enumerate(MUTANTS):
        rows.append(f"| {lab} | " + " | ".join(cell(results[mi][t]) for t in TESTS) + " |")
    base = [r[3] for t in TESTS for r in results[0][t]]
    rows += ["", f"種 {SEEDS} 通り × 最大 {SCHEDULES} 通りの並び（既定の乱択の探索。テスト役は 0..9 に 20 回打とうとする）。"
             "「中央 n 通り目」は最初に見つかった並びの番号の中央値。P は反例を縮めない",
             f"変異なしの 1 回（1,000 通りを全部通す）の所要: 中央 {statistics.median(base):.1f} 秒（.NET の起動を含む）",
             f"全体: {len(MUTANTS)} 通り × {len(TESTS)} テスト × {SEEDS} 種、変異 8 並列で {total:.0f} 秒"]
    text = "\n".join(rows)
    print(text)
    (HERE / "results.md").write_text("# P 3.1.0 の checker での変異の結果（run.py の出力）\n\n" + text + "\n")


if __name__ == "__main__":
    main()
