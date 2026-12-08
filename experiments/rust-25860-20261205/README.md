# rust-lang/rust#25860 は新しいトレイトソルバでも通るか（2026-12-05）

西尾の依頼「10年越しの修正で挙動がどう変わるのかの解説を書いて」（Cosense の「Rustの借用検査」）に答えるために動かしたもの。解説は Cosense の「Rustの借用検査」（https://scrapbox.io/etude-verification/Rust%E3%81%AE%E5%80%9F%E7%94%A8%E6%A4%9C%E6%9F%BB ）の「健全さ」にある。

| ファイル | 中身 | stable 1.99.1 | nightly-2026-08-21・古いソルバ | 同・`-Znext-solver=globally` | 1.102.0-nightly（既定） | 同・`-Zassumptions-on-binders` |
|---|---|---|---|---|---|---|
| plain.rs | issue 本文の 2015 年の例（高階でない関数ポインタ） | エラー | エラー | エラー | エラー | **通る** |
| higher_ranked.rs | 引数に `&()` を足して `for<'r> fn` のままにした版（rust の `tests/ui/implied-bounds/implied-bounds-on-nested-references-plus-variance-2.rs` と同じ形） | 通る | 通る | 通る | 通る | 通る |
| return_covariance.rs | lcnr の 2022 年のブログの、戻り値の共変だけで作る版 | 通る | 通る | 通る | 通る | 通る |
| recursive_rpit.rs | 告知ブログの、新しいソルバで通るようになる例（新しいソルバが動いているかの目印） | エラー（E0369） | — | — | 通る | — |

- 1.102.0-nightly は `rustc 1.102.0-nightly (61893d563 2026-12-04)`。61893d56 は PR #164209（`-Znext-solver=globally` の安定化）の merge の commit（GitHub の API で確かめた）。recursive_rpit.rs がフラグなしで通るので、新しいソルバが既定で動いている
- `-Zassumptions-on-binders` を付けると、#129021 で塞いだはずの plain.rs まで通り、走らせると解放した `String` の中身を読む。binder の前提を使うだけで、具体化のときに証明しない今の実装の計画どおり

- higher_ranked.rs は走らせると、drop した `Vec` の跡に確保した別の `Vec` の中身（deadbeef）が `&'static` の参照から読める（use-after-free）
- 調査係の AI が 3 つの構成で試し、まとめ役が stable と `-Znext-solver=globally` の higher_ranked.rs、stable の plain.rs を走らせ直して同じ結果を見た
- nightly-2026-08-21 は既定が新しいソルバに替わる前の版なので、新しいソルバは `-Znext-solver=globally` で指定した。1.102.0-nightly の列は、西尾「1.102 の nightly でも試して」を受けてまとめ役が走らせた

```
rustc --edition 2021 higher_ranked.rs && ./higher_ranked
rustc +nightly-2026-08-21 -Znext-solver=globally --edition 2021 higher_ranked.rs && ./higher_ranked
rustc +nightly --edition 2021 higher_ranked.rs && ./higher_ranked          # 1.102.0-nightly (61893d563 2026-12-04)
rustc +nightly -Zassumptions-on-binders --edition 2021 plain.rs && ./plain
```
