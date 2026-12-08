// 項目の多い値を、少ない型の変数に入れられるか（幅の部分型）
type T1 = { x: number };
type T3 = { x: number; y: number };
const t3: T3 = { x: 1, y: 2 };
const a: T1 = t3;
export { a };
