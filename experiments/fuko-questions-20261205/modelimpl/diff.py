"""「終わった後も打てる」変異を、モデルの書き方と実装の書き方の両方に入れ、同じ手順を流して状態を突き合わせる"""
import random
L = [(0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(2,4,6)]
wins = lambda b, p: any(all(b[k] == p for k in l) for l in L)
def model_play(s, i):        # 毎手、状態を全部書き直す（Quint・TLA+ 流）
    b, turn, status = s
    if b[i] is not None: return s          # 変異: 終わった後かどうかを見ない
    b = b[:]; b[i] = turn
    status = "Won" if wins(b, turn) else "Draw" if all(b) else "Playing"
    return (b, "O" if turn == "X" else "X", status)
def impl_play(s, i):         # 変わるときだけ書き換える（Python 実装流）
    b, turn, status = s
    if b[i] is not None: return s          # 同じ変異
    b = b[:]; b[i] = turn
    if wins(b, turn): status = "Won"
    elif all(b): status = "Draw"
    return (b, "O" if turn == "X" else "X", status)
init = ([None] * 9, "X", "Playing")
rng = random.Random(0)
for n in range(1000):
    m = i = init; seq = []
    for _ in range(9):
        k = rng.randrange(9); seq.append(k)
        m, i = model_play(m, k), impl_play(i, k)
        if m[2] != i[2]:
            print(f"{n+1} 本目で食い違い: 手順 {seq} → モデル {m[2]}、実装 {i[2]}"); break
    else: continue
    break
