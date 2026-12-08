"""kazunori279/lean4-tictactoe-test の Spec.lean を変異させ、定理と #guard が落ちるかを見る。

使い方: python3 run.py <clone した lean4-tictactoe-test のパス>
AdaptedProofs.lean は、同 repo の Proofs.lean の定理の文と #guard を Lean 4.36.0 で通るように書き直したもの。
"""
import os, subprocess, sys, tempfile
from pathlib import Path

here = Path(__file__).parent
spec = (Path(sys.argv[1]) / "lean_spec/TicTacToe/Spec.lean").read_text()
proofs = (here / "AdaptedProofs.lean").read_text()
lines = ["(0, 1, 2)", "(3, 4, 5)", "(6, 7, 8)", "(0, 3, 6)", "(1, 4, 7)", "(2, 5, 8)", "(0, 4, 8)", "(2, 4, 6)"]
muts = [("変異なし", None, None)]
muts += [(f"勝ち筋 {l} を効かなくする", l, "(0, 0, 9)") for l in lines]
muts += [
    ("引き分けにならない", "else if isFull board' then", "else if false then"),
    ("手番が代わらない", "turn := s.turn.other", "turn := s.turn"),
    ("埋まったマスを拒まない", "else if cellAt s.board pos != none then", "else if false then"),
    ("範囲が 10 以上", "else if pos ≥ 9 then", "else if pos ≥ 10 then"),
    ("終わったゲームを拒まない", "if s.status != .ongoing then", "if false then"),
    ("勝者が逆", "status := .won s.turn }", "status := .won s.turn.other }"),
    ("勝っても気づかない", "if hasWon board' s.turn then", "if false then"),
]
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
for name, a, b in muts:
    s = spec
    if a:
        assert s.count(a) == 1, a
        s = s.replace(a, b)
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "T.lean"
        f.write_text(s + "\n" + proofs)
        r = subprocess.run(["lean", "+leanprover/lean4:v4.36.0", str(f)], capture_output=True, env=env)
    print("落ちた  " if r.returncode else "通った  ", name)
