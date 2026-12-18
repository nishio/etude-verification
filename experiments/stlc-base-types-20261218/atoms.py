"""S の間違った証明（`f x x`・`g x`）を区別するのに、依存型が要るか（2026-12-18）。
mini-lean §1 の stlc.py（単純型付きラムダ計算の型検査器）に、中身を何も知らない基本の型 Atom を足して検査する。stlc.py には手を入れない。
実行: python3 atoms.py <stlc.py のあるディレクトリ>
  stlc.py は https://github.com/nishio/mini-lean にある。省略すると ../mini-lean を見る
"""
import sys
from dataclasses import dataclass
from pathlib import Path
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else str(Path(__file__).resolve().parent.parent / "mini-lean"))
from stlc import infer, Mutant, Var, Lam, App, Arr, TypeCheckError
m = list(Mutant)[0]

@dataclass(frozen=True)
class Atom:      # 中身を何も知らない基本の型
    name: str

def show(t):
    return t.name if isinstance(t, Atom) else f"({show(t.a)} → {show(t.b)})"

def run(label, A, B, C):
    print(f"== {label}")
    F = Arr(A, Arr(B, C)); G = Arr(A, B)
    terms = {
        "f x (g x)": Lam(F, Lam(G, Lam(A, App(App(Var(2), Var(0)), App(Var(1), Var(0)))))),
        "f x x":     Lam(F, Lam(G, Lam(A, App(App(Var(2), Var(0)), Var(0))))),
        "g x":       Lam(F, Lam(G, Lam(A, App(Var(1), Var(0))))),
    }
    want = Arr(F, Arr(G, Arr(A, C)))
    for k, t in terms.items():
        try:
            ty = infer(m, [], t)
            print(f"  {k}: {show(ty)}", "← 主張どおり" if ty == want else "← 主張と違う")
        except TypeCheckError as e:
            print(f"  {k}: 拒否（{e}）")

A, B, C = Atom("A"), Atom("B"), Atom("C")
run("A・B・C を別々の基本の型にする", A, B, C)
run("A・B・C を全部同じ基本の型にする（nat と同じ状況）", A, A, A)
