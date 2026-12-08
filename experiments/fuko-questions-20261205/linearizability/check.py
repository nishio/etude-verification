"""1 つのレジスタ（初期値 0）の履歴が線形化可能かを、全部の並べ方を試して調べる。
操作は (名前, 種類, 値, 呼んだ時刻, 返った時刻)。返った後に呼ばれた操作は、必ず後に並べる（実時間の順）。"""
from itertools import permutations

def linearizable(hist):
    for order in permutations(hist):
        # 実時間の順を守るか: a が返った後に b が呼ばれたなら、a は b より前
        pos = {op[0]: i for i, op in enumerate(order)}
        if any(a[4] < b[3] and pos[a[0]] > pos[b[0]] for a in hist for b in hist):
            continue
        v, ok = 0, True
        for name, kind, val, *_ in order:   # 逐次の仕様: 読みは直前の書きの値
            if kind == "w": v = val
            elif val != v: ok = False; break
        if ok: return [o[0] for o in order]
    return None

H1 = [("A:write1", "w", 1, 0, 2), ("B:read", "r", 1, 1, 3)]   # 重なっている。読みが 1 を見た
H2 = [("A:write1", "w", 1, 0, 2), ("B:read", "r", 0, 1, 3)]   # 重なっている。読みが 0 を見た
H3 = [("A:write1", "w", 1, 0, 2), ("B:read", "r", 0, 3, 4)]   # 書きが返った後の読みが 0 を見た
for n, h in [("H1", H1), ("H2", H2), ("H3", H3)]:
    print(n, linearizable(h) or "線形化できない")
