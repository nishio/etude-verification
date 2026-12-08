// 型の上の足し算: 長さ N のタプルを作り、つないだ長さを読む
type Tuple<N extends number, T extends unknown[] = []> =
  T['length'] extends N ? T : Tuple<N, [...T, unknown]>;
type Add<A extends number, B extends number> = [...Tuple<A>, ...Tuple<B>]['length'];

const ok: Add<400, 399> = 799;      // 型の上で 400 + 399 を計算して 799 と比べる
// const ng: Add<400, 399> = 800;   // こう書くとエラー（型が 799 なので）
const big: Add<999, 1> = 1000;      // 999 回の再帰
const tooBig: Add<1000, 1> = 1001;  // 1000 回を超える再帰
export {};
