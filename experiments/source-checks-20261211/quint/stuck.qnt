module stuck {
  var x: int
  action init = x' = 0
  // 前提が厳しすぎて一歩も動けない
  action inc = all { x > 100, x' = x + 1 }
  action step = inc
  val inv = x <= 5
}
