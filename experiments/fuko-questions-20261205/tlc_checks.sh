#!/bin/bash
# ふーこさんの質問（三目並べをQuintで確かめた）に答えるために、TLA+ 版の三目並べで試したこと。
# 1. SPEC_LINES の斜めを書き間違える／書き落とすと、noMissedWin はどうなるか
# 2. 勝ち筋を 1 本消した変異で、性質を書かずに状態の数だけを数えるとどうなるか
# 使い方: bash tlc_checks.sh   （../tla-tictactoe/tla2tools.jar と Java が要る）
set -u
D=$(cd "$(dirname "$0")/../tla-tictactoe" && pwd)
W=$(mktemp -d)
cd "$W"

run() { # $1 名前, $2 SPEC_LINES への sed, $3 モデルの LINES への sed, $4 不変条件（空なら数えるだけ）
  mkdir -p "$1"
  sed -e "$2" -e "$3" "$D/TicTacToe.tla" > "$1/TicTacToe.tla"
  { printf "INIT Init\nNEXT Next\n"; [ -n "$4" ] && printf "INVARIANT %s\n" "$4"; } > "$1/TicTacToe.cfg"
  (cd "$1" && echo "$1: $(java -cp "$D/tla2tools.jar" tlc2.TLC -deadlock -workers 1 -metadir st -config TicTacToe.cfg TicTacToe.tla 2>&1 \
     | grep -E 'is violated|No error has been found|distinct states found|depth of the complete' | tr '\n' ' ')")
}

SPEC_OK='\\cup {<<0, 4, 8>>, <<2, 4, 6>>}'
run miscopy_unmut  "s/$SPEC_OK/\\\\cup {<<0, 4, 8>>, <<2, 4, 7>>}/" 's/^x$//' NoMissedWin
run omit_unmut     "s/$SPEC_OK/\\\\cup {<<0, 4, 8>>}/"              's/^x$//' NoMissedWin
run omit_mut246    "s/$SPEC_OK/\\\\cup {<<0, 4, 8>>}/"              's/<<0, 4, 8>>, <<2, 4, 6>> }/<<0, 4, 8>> }/' NoMissedWin
run count_unmut    's/^x$//' 's/^x$//' ''
for l in "0, 1, 2" "3, 4, 5" "6, 7, 8" "0, 3, 6" "1, 4, 7" "2, 5, 8" "0, 4, 8" "2, 4, 6"; do
  n=$(echo "$l" | tr -d ', ')
  mkdir -p "drop$n"
  python3 -I - "$l" "$D/TicTacToe.tla" "drop$n/TicTacToe.tla" <<'EOF'
import sys, re
l, src, dst = sys.argv[1:]
s = open(src).read()
head, rest = s.split("LINES ==", 1)
body, tail = rest.split("}", 1)
items = [x for x in re.findall(r"<<[^>]*>>", body) if x != f"<<{l}>>"]
open(dst, "w").write(head + "LINES == { " + ", ".join(items) + " }" + tail)
EOF
  printf "INIT Init\nNEXT Next\n" > "drop$n/TicTacToe.cfg"
  (cd "drop$n" && echo "drop ($l): $(java -cp "$D/tla2tools.jar" tlc2.TLC -deadlock -workers 1 -metadir st -config TicTacToe.cfg TicTacToe.tla 2>&1 | grep -o '[0-9]* distinct states found')")
done
