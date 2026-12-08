"""Lomuto と Hoare の分割を、入れ替えの回数と比べの回数で比べる"""
import random, sys
sys.setrecursionlimit(100000)
stat = {"swap": 0, "cmp": 0}
def lomuto(a, lo, hi):            # 最後の要素を pivot に、左から 1 本の添字で走る
    p = a[hi]; i = lo
    for j in range(lo, hi):
        stat["cmp"] += 1
        if a[j] < p: a[i], a[j] = a[j], a[i]; stat["swap"] += 1; i += 1
    a[i], a[hi] = a[hi], a[i]; stat["swap"] += 1
    return i                      # pivot は最終の位置 i に来る
def q_lomuto(a, lo, hi):
    if lo < hi: m = lomuto(a, lo, hi); q_lomuto(a, lo, m - 1); q_lomuto(a, m + 1, hi)
def hoare(a, lo, hi):             # 真ん中を pivot に、両端から 2 本の添字で内へ走る
    p = a[(lo + hi) // 2]; i, j = lo - 1, hi + 1
    while True:
        i += 1
        while (stat.__setitem__("cmp", stat["cmp"] + 1) or a[i] < p): i += 1
        j -= 1
        while (stat.__setitem__("cmp", stat["cmp"] + 1) or a[j] > p): j -= 1
        if i >= j: return j       # pivot は最終の位置とは限らない。境目を返す
        a[i], a[j] = a[j], a[i]; stat["swap"] += 1
def q_hoare(a, lo, hi):
    if lo < hi: m = hoare(a, lo, hi); q_hoare(a, lo, m); q_hoare(a, m + 1, hi)
rng = random.Random(1)
for name, data in [("乱数 2000 個", [rng.randrange(10**6) for _ in range(2000)]),
                   ("全部同じ値 2000 個", [7] * 2000)]:
    for f in (q_lomuto, q_hoare):
        a = data[:]; stat.update(swap=0, cmp=0); f(a, 0, len(a) - 1)
        assert a == sorted(data)
        print(f"{name} {f.__name__}: 入れ替え {stat['swap']:,} 回、比べ {stat['cmp']:,} 回")
