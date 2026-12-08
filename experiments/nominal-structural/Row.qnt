// 項目の多いレコードを、部分型ではなく行の多相で受け取れるか
// （Width.qnt の閉じた型 { x: int } には入らなかった）
module Row {
  // 注釈なしで .x を読む関数は、開いた行 { x: a | r } を受け取ると推論される
  pure def getX(p) = p.x
  pure val a = getX({ x: 1 })
  pure val b = getX({ x: 1, y: 2 })

  // 開いた行を型注釈に書く
  pure def getX2(p: { x: int | r }): int = p.x
  pure val c = getX2({ x: 1, y: 2 })
  pure val d = getX2({ x: 5, z: "s" })
}
