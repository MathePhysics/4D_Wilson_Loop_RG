/-
The tactics used throughout the project, imported by every module which does not get them through its other
imports: the tactics of `Mathlib.Tactic.Common` and `linarith`, `positivity`, `gcongr`, `field_simp`, `ring`,
`norm_num`, `abel`, `noncomm_ring`, `fun_prop`, `bound`. Their common closure is about 1,400 Mathlib modules, against
about 8,700 for `import Mathlib`.
-/
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Bound
