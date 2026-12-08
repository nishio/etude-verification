// 加筆案の TypeScript の例そのまま（同じ形の T1 と T2）
type T1 = { x: number };
type T2 = { x: number };

let a: T1;
let b: T2 = { x: 1 };
a = b; // 加筆案: OK

// 名前の違う class でも、形が同じなら代入できるか
class C1 { x: number = 0; }
class C2 { x: number = 0; }
let c1: C1 = new C2(); // 形が同じ

// 形が違えば落ちる
type T3 = { x: number; y: number };
let t3: T3 = b;

export { a, c1, t3 };
