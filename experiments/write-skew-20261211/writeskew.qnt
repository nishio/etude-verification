// write skew（Berenson ら「A Critique of ANSI SQL Isolation Levels」1995 の H5）を
// トランザクションの始まりと確定の 2 つの出来事で書いたもの。
//
// 2 つの値 x と y があり、決まりは「x + y > 0」。
// トランザクションは始まった時点の写し（スナップショット）で x と y を読み、
// 「自分の受け持ちの値から amount を引いても x + y > 0」なら引いて書き、そうでなければ何も書かずに確定する。
// H5 は x = y = 50、T1 が y から 90、T2 が x から 90 を引く。
//
// 確定のときの検査（POLICY）を 3 通りにした。
//   "SI"         : 書く値を、写しの後に他の確定が書いていなければ確定（first-committer-wins）。Snapshot Isolation
//   "SER"        : 読んだ値（x と y の両方）を、写しの後に他の確定が書いていなければ確定。楽観的な検査で直列化可能
//   "SI_PROMOTE" : SI のまま、受け持ちでない方の値も同じ値で書く（読みを書き込みに格上げ。SELECT ... FOR UPDATE に当たる）
module writeskew {
  const POLICY: str
  const TXS: Set[str]   // H5 は Set("T1", "T2")。T3 を足すと、T1 と同じ値を書くトランザクションが入る

  type Key = X | Y
  type Status = Idle | Active | Committed | Aborted
  type Tx = { st: Status, snapVer: int, snap: Key -> int }

  pure val KEYS: Set[Key] = Set(X, Y)
  pure val INIT: Key -> int = Map(X -> 50, Y -> 50)

  // トランザクションごとの受け持ちの値と引く量（H5 は T1 と T2）。
  pure def target(t: str): Key = if (t == "T2") X else Y
  pure val AMOUNT: int = 90

  var store: Key -> int     // 確定した値
  var lastWrite: Key -> int // その値を最後に書いた確定の番号（0 は初期値）
  var clock: int            // これまでに書き込みのあった確定の数
  var txs: str -> Tx
  var withdrawn: int        // 書いて確定したトランザクションが引いた量の合計（確かめるためだけの記録）

  pure def sum(m: Key -> int): int = m.get(X) + m.get(Y)

  // 確定のときに書く値の集まり。
  pure def writeSet(t: str): Set[Key] =
    if (POLICY == "SI_PROMOTE") KEYS else Set(target(t))

  // 確定のときにぶつかりを調べる値の集まり。
  pure def checkSet(t: str): Set[Key] =
    if (POLICY == "SER") KEYS else writeSet(t)

  action init = all {
    store' = INIT,
    lastWrite' = KEYS.mapBy(_ => 0),
    clock' = 0,
    txs' = TXS.mapBy(_ => { st: Idle, snapVer: 0, snap: INIT }),
    withdrawn' = 0,
  }

  action begin(t: str): bool = all {
    txs.get(t).st == Idle,
    txs' = txs.set(t, { st: Active, snapVer: clock, snap: store }),
    store' = store,
    lastWrite' = lastWrite,
    clock' = clock,
    withdrawn' = withdrawn,
  }

  action commit(t: str): bool = {
    val tx = txs.get(t)
    val ok = checkSet(t).forall(k => lastWrite.get(k) <= tx.snapVer)
    val k = target(t)
    // 写しで決まりを確かめる（アプリの「読んでから確かめて書く」）
    val wants = sum(tx.snap) - AMOUNT > 0
    all {
      tx.st == Active,
      if (not(ok)) all {
        // ぶつかったので打ち切る
        txs' = txs.set(t, { ...tx, st: Aborted }),
        store' = store,
        lastWrite' = lastWrite,
        clock' = clock,
        withdrawn' = withdrawn,
      } else if (not(wants)) all {
        // 引くと決まりが破れるので、何も書かずに確定する
        txs' = txs.set(t, { ...tx, st: Committed }),
        store' = store,
        lastWrite' = lastWrite,
        clock' = clock,
        withdrawn' = withdrawn,
      } else all {
        // 受け持ちの値を引き、格上げした値は写しの値のまま書く
        txs' = txs.set(t, { ...tx, st: Committed }),
        store' = KEYS.mapBy(j =>
          if (j == k) tx.snap.get(j) - AMOUNT
          else if (writeSet(t).contains(j)) tx.snap.get(j)
          else store.get(j)),
        lastWrite' = KEYS.mapBy(j => if (writeSet(t).contains(j)) clock + 1 else lastWrite.get(j)),
        clock' = clock + 1,
        withdrawn' = withdrawn + AMOUNT,
      },
    }
  }

  action done = all {
    TXS.forall(t => txs.get(t).st == Committed or txs.get(t).st == Aborted),
    store' = store, lastWrite' = lastWrite, clock' = clock, txs' = txs, withdrawn' = withdrawn,
  }

  action step = any {
    nondet t = TXS.oneOf()
    any { begin(t), commit(t) },
    done,
  }

  // 守りたい決まり
  val sumPositive: bool = sum(store) > 0

  // 引いた量は全部確定した値に残る（更新の消失 P4 が起きない）
  val noLostUpdate: bool = sum(store) == sum(INIT) - withdrawn

  // 「通った」が空でないことの確かめ: 引いて書いた確定が起きる（この不変条件は落ちるはず）
  val noWrite: bool = clock == 0
  // 2 つとも書いて確定する（SI では落ち、SER と SI_PROMOTE では通るはず）
  val notBothWrote: bool = clock < 2
}

module si { import writeskew(POLICY = "SI", TXS = Set("T1", "T2")).* }
module ser { import writeskew(POLICY = "SER", TXS = Set("T1", "T2")).* }
module promote { import writeskew(POLICY = "SI_PROMOTE", TXS = Set("T1", "T2")).* }

// T3 は T1 と同じ y から 90 を引く。同じ値を 2 つが書くので、更新の消失が起きうる世界になる
module si3 { import writeskew(POLICY = "SI", TXS = Set("T1", "T2", "T3")).* }
module ser3 { import writeskew(POLICY = "SER", TXS = Set("T1", "T2", "T3")).* }
module promote3 { import writeskew(POLICY = "SI_PROMOTE", TXS = Set("T1", "T2", "T3")).* }
