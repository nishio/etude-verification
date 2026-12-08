#!/bin/sh
# 理論ごとの小さな例を Z3 に解かせる。Z3 は dafny-tictactoe の .venv にあるものを使う（z3-solver 4.12.2）
D=$(cd "$(dirname "$0")" && pwd)
Z=${Z3:-$D/../dafny-tictactoe/.venv/bin/z3}
cd "$D"
for f in int bv euf arr dt lia lia2 lra2 euf-model; do echo "== $f"; "$Z" "$f.smt2"; done
"$Z" --version
