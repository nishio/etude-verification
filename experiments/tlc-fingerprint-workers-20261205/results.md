# TLC の指紋と -workers（2026-12-05）

tla2tools v1.7.4、8 コアの機械。`bash run.sh` の出力を 2 回取った。

## 1 回目（Cosense の TLC のページに書いた数）

- 指紋がぶつかった確率の見積もり: `calculated (optimistic): val = 3.5E-12`（17126 生成、5478 異なる）
- 「誰も勝たない」: worker 1 は 3 回とも 1123 状態で反例 6 状態。worker 8 は 924・819・513・515・614 状態で、反例はどれも 6 状態
- 全部を調べる検査: worker 1・8 とも深さ 10、5478 状態、約 1.5 秒

## 2 回目（run.sh を作ってから）

```
  Estimates of the probability that TLC did not check all reachable states
  because two distinct states had the same fingerprint:
  calculated (optimistic):  val = 3.5E-12
17126 states generated, 5478 distinct states found, 0 states left on queue.
violated workers=1 trace_states=6 1123 distinct states found
violated workers=1 trace_states=6 1123 distinct states found
violated workers=1 trace_states=6 1123 distinct states found
violated workers=8 trace_states=6 682 distinct states found
violated workers=8 trace_states=6 631 distinct states found
violated workers=8 trace_states=6 772 distinct states found
violated workers=8 trace_states=6 909 distinct states found
violated workers=8 trace_states=6 658 distinct states found
full workers=1 search is 10 5478 distinct states found 1.518292617s
full workers=8 search is 10 5478 distinct states found 1.538817619s
full workers=1 search is 10 5478 distinct states found 1.521369104s
full workers=8 search is 10 5478 distinct states found 1.639006485s
```

見積もりの式は v1.7.4 の AbstractChecker.java の calculateOptimisticProbability: 異なる状態の数 ×（生成 − 異なる）÷ 2^64。5478 × 11648 ÷ 2^64 ≈ 3.46e-12。
