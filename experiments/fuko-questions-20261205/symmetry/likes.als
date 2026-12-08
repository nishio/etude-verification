// 3 人がそれぞれ、誰か 1 人を好きか、誰も好きでないか
sig Person { likes: lone Person }
run show {} for exactly 3 Person
