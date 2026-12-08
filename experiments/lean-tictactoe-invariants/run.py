"""TicTacToe.lean に変異を入れ、Lean 4.36.0 でどの定理が通らなくなるかを見る。

../dafny-tictactoe/run.py と同じ変異 15 通りと、強めを外す 2 通り、Dafny で誤報が出た「弱い強め」の 2 通り。
各定理は 3 つの native_decide（初期状態・1 手・J なら P）を持つ。通らなかったものを「初期」「1 手」「含意」で書く。
使い方: python3 run.py   （~/.elan/bin の lean を使う）
"""
import concurrent.futures as cf
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = (HERE / "TicTacToe.lean").read_text()
ENV = {**os.environ, "PATH": f"{Path.home() / '.elan' / 'bin'}:{os.environ['PATH']}"}
PROPS = ["countsOk", "wonImpliesWins", "playingImpliesNoWin", "drawImpliesFull", "fullImpliesOver", "noMissedWin"]
LINES = ["(0, 1, 2)", "(3, 4, 5)", "(6, 7, 8)", "(0, 3, 6)", "(1, 4, 7)", "(2, 5, 8)", "(0, 4, 8)", "(2, 4, 6)"]
BLOCK = re.search(r"def LINES : List \(Nat × Nat × Nat\) := \[(.*?)\n\]", SRC, re.S)
assert BLOCK


def drop_line(line):
    body = BLOCK.group(1)
    new = body.replace(line + ", ", "", 1) if line + ", " in body else body.replace(", " + line, "", 1)
    assert new != body
    return SRC.replace(body, new, 1)


def replace(old, new, src=SRC):
    assert src.count(old) == 1, old
    return src.replace(old, new, 1)


WEAK = ("  (s.turn == .X && nx == no) || (s.turn == .O && nx == no + 1)",
        "  (s.status != .playing || ((s.turn == .X && nx == no) || (s.turn == .O && nx == no + 1))) &&\n"
        "  (nx == no || nx == no + 1)")
AFTER_END = ("decide (i < 9) && s.status == .playing && cellAt s.board i == .empty",
             "decide (i < 9) && cellAt s.board i == .empty")

MUTANTS = [("変異なし", SRC)]
MUTANTS += [(f"勝ち筋 {l} を消す", drop_line(l)) for l in LINES]
MUTANTS += [
    ("引き分けにしない", replace("else if full b2 then .draw", "else if false then .draw")),
    ("手番を交代しない", replace("⟨b2, other s.turn,", "⟨b2, s.turn,")),
    ("埋まったマスにも打てる", replace("decide (i < 9) && s.status == .playing && cellAt s.board i == .empty",
                                  "decide (i < 9) && s.status == .playing")),
    ("終わった後も打てる", replace(*AFTER_END)),
    ("勝者を逆に記録する", replace("then .won s.turn", "then .won (other s.turn)")),
    ("勝ちを判定しない", replace("if wins b2 s.turn then", "if false then")),
    ("範囲外のマス 9 にも打てる", replace("decide (i < 9)", "decide (i < 10)")),
    ("（強めを外す）手数を手番との関係まで強めない", replace("prop_of_checks countsRel countsOk", "prop_of_checks countsOk countsOk")),
    ("（強めを外す）引き分けの性質に対局中の性質を添えない",
     replace("prop_of_checks drawJ drawImpliesFull", "prop_of_checks drawImpliesFull drawImpliesFull")),
    ("（弱い強め）手番と数の関係を対局中だけにする", replace(*WEAK)),
    ("（弱い強め）同上 ＋ 終わった後も打てる", replace(*AFTER_END, src=replace(*WEAK))),
]


def check(src):
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "TicTacToe.lean"
        f.write_text(src)
        t0 = time.time()
        p = subprocess.run(["lean", str(f)], capture_output=True, text=True, env=ENV, timeout=1800)
        dt = time.time() - t0
    out = p.stdout + p.stderr
    lines = src.splitlines()
    failed = {}
    for m in re.finditer(r"TicTacToe\.lean:(\d+):(\d+): error", out):
        ln, col = int(m.group(1)), int(m.group(2))
        # エラーの行から上へ、定理の名前を探す
        name = None
        for k in range(ln - 1, -1, -1):
            mm = re.match(r"theorem (\w+)_reachable", lines[k])
            if mm:
                name = mm.group(1)
                break
            if lines[k].startswith(("theorem", "def")) and k < ln - 3:
                break
        if name is None:
            failed.setdefault("その他", []).append(f"{ln}:{col}")
            continue
        text = lines[ln - 1]
        idx = [mm.start() for mm in re.finditer(r"by native_decide", text)]
        near = [k for k, st in enumerate(idx) if st <= col <= st + len("by native_decide")]
        which = ["初期", "1 手", "含意"][near[0]] if near else f"?{col}"
        failed.setdefault(name, []).append(which)
    return failed, dt, out


def main():
    t0 = time.time()
    with cf.ThreadPoolExecutor(max_workers=4) as ex:
        res = list(ex.map(lambda m: check(m[1]), MUTANTS))
    total = time.time() - t0
    rows = ["| 変異 | " + " | ".join(PROPS) + " |", "|" + "---|" * (len(PROPS) + 1)]
    notes = []
    for (lab, _), (failed, dt, out) in zip(MUTANTS, res):
        cells = []
        for p in PROPS:
            cells.append("通らない（" + "、".join(failed[p]) + "）" if p in failed else "通る")
        rows.append(f"| {lab} | " + " | ".join(cells) + " |")
        if "その他" in failed:
            notes.append(f"- {lab}: 定理の外のエラー {failed['その他']}: " + out.strip().splitlines()[0][:120])
    rows += ["", "「1 手」は「J が成り立つ状態から 1 手打っても J」の計算が偽になったこと（着ける状態で本当に破れるとは限らない）",
             f"変異なしの所要: {res[0][1]:.1f} 秒（native_decide のコンパイルを含む）。全体: {len(MUTANTS)} 通り、4 並列で {total:.0f} 秒"]
    if notes:
        rows += ["", "定理の外のエラー:"] + notes
    text = "\n".join(rows)
    print(text)
    (HERE / "results.md").write_text("# Lean 4.36.0（native_decide）での変異の結果（run.py の出力）\n\n" + text + "\n")


if __name__ == "__main__":
    main()
