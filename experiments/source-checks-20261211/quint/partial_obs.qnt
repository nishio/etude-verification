module partial_obs {
  var x: int
  action init = x' = 0
  action inc = all { x < 3, x' = x + 1 }
  action reset = all { x > 100, x' = 0 }
  action step = any { inc, reset, all { x >= 3, x' = x } }
  val inv = x <= 5
  val resetReached = x > 100
}
