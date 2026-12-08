fun quickSort ([] : int list) = []
  | quickSort (pivot :: rest) =
      let val (left, right) = List.partition (fn x => x < pivot) rest
      in quickSort left @ (pivot :: quickSort right) end

fun ordered (x :: y :: rest) = x <= y andalso ordered (y :: rest)
  | ordered _ = true

fun count (k : int) xs = List.length (List.filter (fn x => x = k) xs)
fun sameCounts xs ys =
    List.all (fn k => count k xs = count k ys) (xs @ ys)

val input = [3, 1, 3]
val wrong = [1, 1, 3]
val true = quickSort input = [1, 3, 3]
val true = ordered (quickSort input) andalso sameCounts input (quickSort input)
val true = sameCounts input input andalso not (ordered input)
val true = ordered wrong andalso not (sameCounts input wrong)
