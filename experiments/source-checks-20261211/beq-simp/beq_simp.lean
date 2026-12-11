-- BEq と DecidableEq を両方 derive すると、simp が `!=` を閉じられない
inductive S where | a | b deriving BEq, DecidableEq
example (s : S) (h : s = S.a) : (s != S.a) = false := by simp [h]   -- unsolved goals
example : (S.a != S.a) = false := by decide                          -- 通る
example : (S.a != S.a) = false := by rfl                             -- 通る
#synth LawfulBEq S                                                    -- 見つからない
-- DecidableEq だけなら通る
inductive S2 where | a | b deriving DecidableEq
example (s : S2) (h : s = S2.a) : (s != S2.a) = false := by simp [h]
#synth LawfulBEq S2
-- BEq を残すなら、ReflBEq と LawfulBEq も derive すると通る（LawfulBEq だけだと ReflBEq が要ると言われる）
inductive S3 where | a | b deriving BEq, ReflBEq, LawfulBEq
example (s : S3) (h : s = S3.a) : (s != S3.a) = false := by simp [h]
