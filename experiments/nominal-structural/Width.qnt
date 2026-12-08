module Width {
  type T1 = { x: int }
  type T3 = { x: int, y: int }
  pure val t3: T3 = { x: 1, y: 2 }
  pure val a: T1 = t3
}
