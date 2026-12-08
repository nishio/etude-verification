-- 数字の 9 を、折り返しなしで Fin 9 に入れる書き方（Fin.mk）なら拒まれる
#eval (⟨9, by decide⟩ : Fin 9)
