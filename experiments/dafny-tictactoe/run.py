"""TicTacToe.dfy に変異を入れ、Dafny 4.11.0（Z3 4.12.2）でどの補題が通らなくなるかを見る。

../quint-tictactoe/run.py と同じ変異 15 通り。加えて、帰納法のために性質を強めた所を外す 2 通り。
補題は性質ごとに Init と Step と補助の補題があり、どれか 1 つでも通らなければ、その性質の列を「通らない」とする。
使い方: python3 run.py   （.dotnet/、.tools/dafny、.venv/bin/z3 が要る。README は wiki の tictactoe の頁）
"""
import concurrent.futures as cf
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = (HERE / "TicTacToe.dfy").read_text()
ENV = {**os.environ, "DOTNET_ROOT": str(HERE / ".dotnet"), "DOTNET_CLI_TELEMETRY_OPTOUT": "1"}
DAFNY = [str(HERE / ".tools" / "dafny"), "verify", "--solver-path", str(HERE / ".venv" / "bin" / "z3")]

PROPS = ["CountsOk", "WonImpliesWins", "PlayingImpliesNoWin", "DrawImpliesFull", "FullImpliesOver", "NoMissedWin"]
HELPERS = {
    "CountUpdate": ["CountsOk"], "CountAllEmpty": ["CountsOk"],
    "OtherMarkKeepsNoWin": ["PlayingImpliesNoWin", "DrawImpliesFull"],
    "OtherMarkKeepsNoSpecWin": ["NoMissedWin"], "SpecWinsImpliesWins": ["NoMissedWin"],
}
LINES = ["(0, 1, 2)", "(3, 4, 5)", "(6, 7, 8)", "(0, 3, 6)", "(1, 4, 7)", "(2, 5, 8)", "(0, 4, 8)", "(2, 4, 6)"]
BLOCK = re.search(r"const LINES: seq<\(int, int, int\)> := \[(.*?)\n\]", SRC, re.S)
assert BLOCK


def drop_line(line):
    body = BLOCK.group(1)
    new = body.replace(line + ", ", "", 1) if line + ", " in body else body.replace(", " + line, "", 1)
    assert new != body
    return SRC.replace(body, new, 1)


def replace(old, new, src=SRC):
    assert src.count(old) == 1, old
    return src.replace(old, new, 1)


MUTANTS = [("変異なし", SRC)]
MUTANTS += [(f"勝ち筋 {l} を消す", drop_line(l)) for l in LINES]
MUTANTS += [
    ("引き分けにしない", replace("else if Full(b2) then Draw", "else if false then Draw")),
    ("手番を交代しない", replace("State(b2, Other(s.turn),", "State(b2, s.turn,")),
    ("埋まったマスにも打てる", replace("s.status == Playing && s.board[i] == Empty", "s.status == Playing")),
    ("終わった後も打てる", replace("s.status == Playing && s.board[i] == Empty", "s.board[i] == Empty")),
    ("勝者を逆に記録する", replace("then Won(s.turn)", "then Won(Other(s.turn))")),
    ("勝ちを判定しない", replace("if Wins(b2, s.turn) then", "if false then")),
    ("範囲外のマス 9 にも打てる", replace("0 <= i < 9 && s.status", "0 <= i < 10 && s.status")),
    # 帰納法のための強めを外す（変異ではなく、強めが要ったかの確かめ）
    ("（強めを外す）手数を手番との関係まで強めない", replace(
        "  requires WF(s) && CountsRel(s) && CanPlay(s, i)\n  ensures CountsRel(Play(s, i)) && CountsOk(Play(s, i))",
        "  requires WF(s) && CountsOk(s) && CanPlay(s, i)\n  ensures CountsOk(Play(s, i))")),
    ("（強めを外す）引き分けの性質に対局中の性質を添えない", replace(
        "  requires WF(s) && DrawImpliesFull(s) && PlayingImpliesNoWin(s) && CanPlay(s, i)\n  ensures DrawImpliesFull(Play(s, i)) && PlayingImpliesNoWin(Play(s, i))",
        "  requires WF(s) && DrawImpliesFull(s) && CanPlay(s, i)\n  ensures DrawImpliesFull(Play(s, i))")),
]

HEADER = re.compile(r"^(lemma|function|predicate|const|datatype)\s+(\w+)", re.M)


def owner(src, line):
    name = None
    for m in HEADER.finditer(src):
        if src.count("\n", 0, m.start()) + 1 <= line:
            name = m.group(2)
    return name


def verify(src):
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "TicTacToe.dfy"
        f.write_text(src)
        t0 = time.time()
        p = subprocess.run(DAFNY + [str(f)], capture_output=True, text=True, env=ENV, timeout=900)
        dt = time.time() - t0
    out = p.stdout + p.stderr
    failed = {}
    for m in re.finditer(r"TicTacToe\.dfy\((\d+),\d+\): Error: (.*)", out):
        failed.setdefault(owner(src, int(m.group(1))), []).append(m.group(2).strip())
    summary = re.search(r"finished with (\d+) verified, (\d+) error", out)
    return failed, dt, summary.group(0) if summary else out.strip().splitlines()[-1][:80]


def cell(prop, failed):
    hits = []
    for name, msgs in failed.items():
        if name and (name.startswith(prop + "_") or prop in HELPERS.get(name, [])):
            hits.append(name.replace(prop + "_", ""))
    if hits:
        return "通らない（" + "、".join(sorted(hits)) + "）"
    others = [n for n in failed if n and not any(n.startswith(p + "_") for p in PROPS) and n not in HELPERS]
    if others:
        return "定義のエラー"
    return "通る"


def main():
    t0 = time.time()
    with cf.ThreadPoolExecutor(max_workers=4) as ex:
        res = list(ex.map(lambda m: verify(m[1]), MUTANTS))
    total = time.time() - t0
    rows = ["| 変異 | " + " | ".join(PROPS) + " | Dafny の要約 |", "|" + "---|" * (len(PROPS) + 2)]
    notes = []
    for (lab, src), (failed, dt, summ) in zip(MUTANTS, res):
        rows.append(f"| {lab} | " + " | ".join(cell(p, failed) for p in PROPS) + f" | {summ} |")
        for name, msgs in failed.items():
            if name and not any(name.startswith(p + "_") for p in PROPS) and name not in HELPERS:
                notes.append(f"- {lab}: {name} で「{msgs[0]}」")
    rows += ["", "「通らない（Step）」は「成り立つ状態から 1 手打っても成り立つ」の補題が通らないこと。帰納法の 1 手が通らないのは、"
             "着ける状態で本当に破れるとは限らない（性質が弱いだけのこともある）",
             f"変異なしの所要: {res[0][1]:.1f} 秒（.NET の起動を含む）。全体: {len(MUTANTS)} 通り、4 並列で {total:.0f} 秒"]
    if notes:
        rows += ["", "定義のエラーの中身:"] + notes
    text = "\n".join(rows)
    print(text)
    (HERE / "results.md").write_text("# Dafny 4.11.0（Z3 4.12.2）での変異の結果（run.py の出力）\n\n" + text + "\n")


if __name__ == "__main__":
    main()
