sig A {}
run maxInt { some i: Int | i = 15 } for 5 Int
run minInt { some i: Int | i = -16 } for 5 Int
run tooBig { some i: Int | i > 15 } for 5 Int
check noWrap { all i: Int | i.plus[1] > i } for 5 Int
run nineAtoms { #A = 9 } for 9 A, 5 Int
run nineAtoms4 { #A = 9 } for 9 A, 4 Int
