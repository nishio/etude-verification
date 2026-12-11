module partial {
  var x: int
  action init = x' = 0
  action inc = all { x < 3, x' = x + 1 }
  // 前提が厳しすぎて決して有効にならない action
  action reset = all { x > 100, x' = 0 }
  action step = any { inc, reset, all { x >= 3, x' = x } }
  val inv = x <= 5
}
