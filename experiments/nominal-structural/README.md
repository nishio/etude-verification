# 名前的型と構造的型（『コーディングを支える技術』の加筆案の例を 3 つの道具で）

西尾の加筆案「名前的型システムと構造的型システムの違い」（https://scrapbox.io/nishio/「名前的型システムと構造的型システムの違い」加筆案 、2019-04）は、同じ形の `T1` と `T2` を Dart（名前的）と TypeScript（構造的）で比べた。同じ例を Lean・Quint・TypeScript で型検査した（2026-12-08）。

解説: https://scrapbox.io/etude-verification/%E5%90%8D%E5%89%8D%E7%9A%84%E3%81%AA%E5%9E%8B%E3%81%A8%E6%A7%8B%E9%80%A0%E7%9A%84%E3%81%AA%E5%9E%8B%E3%82%92Lean%E3%83%BBQuint%E3%83%BBTypeScript%E3%81%A7%E6%AF%94%E3%81%B9%E3%81%9F

## 動かし方

```
lean Nominal.lean          # Lean 4.36.0
lean Exhaustive.lean
npm install
./node_modules/.bin/tsc --noEmit --strict structural.ts width.ts   # TypeScript 5.9.3
./node_modules/.bin/quint typecheck Structural.qnt                  # Quint 0.34.0
./node_modules/.bin/quint typecheck Width.qnt
./node_modules/.bin/quint typecheck Row.qnt
```

## 結果

| 試したこと | Lean（structure） | Quint（レコード） | TypeScript |
|---|---|---|---|
| 同じ形・別の名前の T2 の値を T1 に入れる | 落ちる | 通る | 通る |
| 中身を写して入れる（`⟨b.x⟩`） | 通る | — | — |
| `extends` で T1 を広げた T3 の値を T1 に入れる | 落ちる（`c.toT1` と書けば通る） | — | — |
| 名前だけの別名（`abbrev T4 := T1`）の値を T1 に入れる | 通る | 通る（`type` は別名） | 通る |
| 項目の多い `{x, y}` の値を `{x}` の型に入れる（幅の部分型） | — | 落ちる | 通る |
| 項目の多い値を、`.x` を読む関数に渡す（注釈なし、または開いた行 `{ x: int \| r }`） | — | 通る（Row.qnt） | — |
| 項目の少ない `{x}` の値を `{x, y}` の型に入れる | — | 落ちる | 落ちる |
| 名前の違う class 2 つ（形は同じ）の間で入れる | — | — | 通る |
| `Except` の `match` で `.error` の場合を書き忘れる | 落ちる（Missing cases） | — | — |
| Hoare の null の例（父のいない人）を `Option` で書き、`none` の場合を書き忘れる | 落ちる（Missing cases: none） | — | — |

- Lean の `structure` は名前的。加筆案の Dart では `extends` と宣言すれば代入が通ったが、Lean では `extends` しても自動ではつながらず、親への射影 `toT1` を自分で書く
- Quint のレコードの型は形で決まる（構造的）が、形がぴったり同じでないと通らない。型推論が行（row）の単一化なので、項目の多い方を少ない方に入れる部分型が無い（エラーは `Couldn't unify empty and row`）。ただし関数の引数は開いた行で受け取れる。注釈なしの `def getX(p) = p.x` も、`p: { x: int | r }` と書いたものも、`{ x: 1, y: 2 }` を受け取る（Row.qnt）。項目の多い値を使い回すことは、部分型ではなく行の多相（row polymorphism）でできる
- TypeScript は形で決まり、項目が多い方は少ない方に入る（幅の部分型）。公式の Handbook も「structural subtyping」と呼び、型システムは健全（sound）ではないと書いている（https://www.typescriptlang.org/docs/handbook/type-compatibility.html 、2026-12-08 に確かめた）

エラーの全文は各ファイルを型検査すれば出る。
