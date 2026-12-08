// 加筆案の例を Quint で書く。type は別名、レコードの型は形で決まるか
module Structural {
  type T1 = { x: int }
  type T2 = { x: int }

  pure val b: T2 = { x: 1 }
  pure val a: T1 = b

  // 形が違えば落ちるか
  type T3 = { x: int, y: int }
  pure val t3: T3 = b
}
