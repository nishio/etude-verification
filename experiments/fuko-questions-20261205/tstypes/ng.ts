type Tuple<N extends number, T extends unknown[] = []> =
  T['length'] extends N ? T : Tuple<N, [...T, unknown]>;
type Add<A extends number, B extends number> = [...Tuple<A>, ...Tuple<B>]['length'];
const ng: Add<400, 399> = 800;
export {};
