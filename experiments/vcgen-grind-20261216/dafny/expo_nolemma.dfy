// 繰り返し自乗法。補題なし。Lean 版と同じ不変条件と停止の尺度。
// 変数の型を nat と書かないと int と推論され、Pow(x, e) が「nat の条件を満たさない」と別のエラーになる
function Pow(b: nat, e: nat): nat {
  if e == 0 then 1 else b * Pow(b, e - 1)
}

method BinaryExpo(root: nat, n: nat) returns (r: nat)
  ensures r == Pow(root, n)
{
  var x: nat := root;
  var y: nat := 1;
  var e: nat := n;
  while 0 < e
    invariant y * Pow(x, e) == Pow(root, n)
    decreases e
  {
    if e % 2 == 1 {
      y := x * y; e := e - 1;
    } else {
      x := x * x; e := e / 2;
    }
  }
  return y;
}
