// 繰り返し自乗法。偶数の枝のための補題を 1 つ足す。補題の中身は空（Dafny の自動の帰納法に任せる）
function Pow(b: nat, e: nat): nat {
  if e == 0 then 1 else b * Pow(b, e - 1)
}

lemma PowSquare(x: nat, k: nat)
  ensures Pow(x * x, k) == Pow(x, 2 * k)
{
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
      PowSquare(x, e / 2);
      x := x * x; e := e / 2;
    }
  }
  return y;
}
