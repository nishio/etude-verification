"""oneword/*.out から、どの主張がどのタクティクで閉じたかの表を作る。
閉じた = エラーが無く、sorry の警告も無い。exact? は提案（Try this）を出したうえで、提案を使って閉じる。"""
import re
from gen import LEMMAS, TACS
print("| 主張 | " + " | ".join(f"`{t}`" for t in TACS) + " |")
print("|" + "---|" * (len(TACS) + 1))
n1, sug = 0, []
for name, _ in LEMMAS:
    row = []
    for t in TACS:
        tn = t.replace("?", "Q")
        out = open(f"oneword/{name}__{tn}.lean.out").read()
        ok = "error" not in out and "sorry" not in out
        row.append("○" if ok else "×")
        if t == "exact?" and ok:
            m = re.search(r"Try this:\s*\n?\s*(.*)", out)
            sug.append((name, m.group(1).strip() if m else "?"))
    n1 += "○" in row
    print(f"| {name} | " + " | ".join(row) + " |")
print(f"\nどれか 1 語で閉じた主張: {n1} / {len(LEMMAS)}\n\nexact? の提案:")
for n, s in sug: print(f"- {n}: `{s}`")
