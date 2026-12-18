"""1 語で閉じた組と、手で書いた項（S など）について、カーネルが受け取る項の大きさを数えるファイルを作る。"""
import os
from gen import LEMMAS, PRE, TACS
HAND = {  # 手で項を書いた版（比べの物差し）
 "s": "fun _ _ _ f g a => f a (g a)",
 "mp": "fun _ _ a f => f a",
}
os.makedirs("size", exist_ok=True)
for name, st in LEMMAS:
    for t in TACS[:5] + ["HAND"]:
        if t == "HAND":
            if name not in HAND: continue
            body, tn = HAND[name], "hand"
        else:
            tn = t
            out = open(f"oneword/{name}__{t}.lean.out").read()
            if "error" in out or "sorry" in out: continue
            body = f"by\n  intros\n  {t}"
        open(f"size/{name}__{tn}.lean", "w").write(
            open("Size.lean").read() + "\n" + PRE + f"\ntheorem {name}__{tn} : {st} :=\n  {body}\n\n#size {name}__{tn}\n")
