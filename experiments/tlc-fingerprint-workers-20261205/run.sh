#!/bin/bash
# ふーこさんの TLC への問い（指紋のぶつかり、-workers の既定が 1）に答えるために、三目並べで試したこと（2026-12-05）。
# 1. 全部を調べる検査の最後の行に出る、指紋がぶつかった確率の見積もり
# 2. 破れる不変条件「誰も勝たない」で、worker 1 と 8 の反例の長さと、見つけるまでの状態の数
# 3. 全部を調べる検査の、worker 1 と 8 の深さ・状態の数・時間
# 使い方: bash run.sh   （../tla-tictactoe/tla2tools.jar と Java が要る）
set -u
D=$(cd "$(dirname "$0")/../tla-tictactoe" && pwd)
J="$D/tla2tools.jar"
W=$(mktemp -d); cd "$W"
cp "$D/TicTacToe.tla" "$D/TicTacToe.cfg" .
java -cp "$J" tlc2.TLC -workers 1 -metadir st0 -config TicTacToe.cfg TicTacToe.tla 2>&1 | grep -A3 'Estimates of the probability'
sed 's/^=====/NobodyWins == status # "Won"\n=====/' TicTacToe.tla | sed 's/MODULE TicTacToe/MODULE T2/' > T2.tla
printf 'INIT Init\nNEXT Next\nINVARIANT NobodyWins\n' > T2.cfg
for w in 1 1 1 8 8 8 8 8; do
  r=$(java -cp "$J" tlc2.TLC -workers $w -metadir st$RANDOM -config T2.cfg T2.tla 2>&1)
  echo "violated workers=$w trace_states=$(echo "$r" | grep -c '^State [0-9]*:') $(echo "$r" | grep -o '[0-9]* distinct states found')"
done
for w in 1 8 1 8; do
  s=$(date +%s.%N)
  r=$(java -cp "$J" tlc2.TLC -workers $w -metadir st$RANDOM -config TicTacToe.cfg TicTacToe.tla 2>&1)
  e=$(date +%s.%N)
  echo "full workers=$w $(echo "$r" | grep -o 'search is [0-9]*') $(echo "$r" | grep -o '[0-9]* distinct states found') $(echo "$e - $s" | bc)s"
done
