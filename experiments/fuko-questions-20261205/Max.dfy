method Max(a: int, b: int) returns (m: int)
  ensures m >= a && m >= b
  ensures m == a || m == b
{
  if a >= b { m := a; } else { m := b; }
}
method MaxOnlyFirst(a: int, b: int) returns (m: int)
  ensures m >= a && m >= b
{
  if a >= b { m := a + 1; } else { m := b + 1; }
}
method MaxBadBoth(a: int, b: int) returns (m: int)
  ensures m >= a && m >= b
  ensures m == a || m == b
{
  if a >= b { m := a + 1; } else { m := b + 1; }
}
method MaxOnlySecond(a: int, b: int) returns (m: int)
  ensures m == a || m == b
{
  m := a;
}
