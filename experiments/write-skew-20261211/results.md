# write skew の変異（run.py の出力）

Quint 0.35.0（quint verify --backend=tlc で全部の状態）と Lean 4.36.0（定理が sorry なしで通るか）。sumPositive は x + y > 0、noLostUpdate は引いた量が全部残ること

| 変異 | Quint si sumPositive | Quint si noLostUpdate | Quint ser sumPositive | Quint ser noLostUpdate | Quint promote sumPositive | Quint promote noLostUpdate | Quint si3 sumPositive | Quint si3 noLostUpdate | Quint ser3 sumPositive | Quint ser3 noLostUpdate | Quint promote3 sumPositive | Quint promote3 noLostUpdate | Lean no_lost_update | Lean ser_safe | Lean promote_safe | Lean si_write_skew | Lean ser_can_write | Lean ser_serializable | Lean promote_serializable | Lean si_not_serializable | Lean ser_dsg_acyclic | Lean promote_dsg_acyclic | Lean si_dsg_cycle |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 変異なし | 反例（9 秒） | 通る（8 秒） | 通る（8 秒） | 通る（9 秒） | 通る（8 秒） | 通る（8 秒） | 反例（8 秒） | 通る（9 秒） | 通る（9 秒） | 通る（8 秒） | 通る（9 秒） | 通る（9 秒） | 通る | 通る | 通る | 通る | 通る | 通る | 通る | 通る | 通る | 通る | 通る |
| ser も書く値だけを調べる（SI と同じ検査） | 反例（9 秒） | 通る（8 秒） | 反例（8 秒） | 通る（8 秒） | 通る（8 秒） | 通る（8 秒） | 反例（8 秒） | 通る（8 秒） | 反例（9 秒） | 通る（9 秒） | 通る（10 秒） | 通る（8 秒） | 通る | 通らない | 通る | 通る | 通る | 通らない | 通る | 通る | 通らない | 通る | 通る |
| 写しで決まりを確かめずに引く | 反例（9 秒） | 通る（9 秒） | 反例（9 秒） | 通る（8 秒） | 反例（9 秒） | 通る（8 秒） | 反例（8 秒） | 通る（8 秒） | 反例（8 秒） | 通る（8 秒） | 反例（9 秒） | 通る（9 秒） | 通る | 通らない | 通らない | 通らない | 通る | 通らない | 通らない | 通らない | 通る | 通る | 通らない |
| 格上げした値の番号を進めず、受け持ちだけを調べる | 反例（9 秒） | 通る（8 秒） | 通る（8 秒） | 通る（8 秒） | 通る（9 秒） | 反例（8 秒） | 反例（9 秒） | 通る（8 秒） | 通る（8 秒） | 通る（8 秒） | 通る（9 秒） | 反例（9 秒） | 通らない | 通らない | 通らない | 通る | 通る | 通らない | 通らない | 通る | 通らない | 通らない | 通る |
| si で何も調べない | 反例（9 秒） | 通る（8 秒） | 通る（9 秒） | 通る（8 秒） | 通る（9 秒） | 通る（9 秒） | 反例（9 秒） | 反例（9 秒） | 通る（9 秒） | 通る（9 秒） | 通る（8 秒） | 通る（8 秒） | 通らない | 通らない | 通らない | 通らない | 通る | 通らない | 通らない | 通らない | 通らない | 通らない | 通らない |

Lean のエラーの最初の行

- 変異なし: （なし）
- ser も書く値だけを調べる（SI と同じ検査）: Type mismatch
- 写しで決まりを確かめずに引く: omega could not prove the goal:
- 格上げした値の番号を進めず、受け持ちだけを調べる: unsolved goals
- si で何も調べない: unsolved goals
