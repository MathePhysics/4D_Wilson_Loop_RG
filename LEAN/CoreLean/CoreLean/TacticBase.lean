/-
The tactics used throughout the project, imported by every module which does not get them through its other
imports: the tactics of `Mathlib.Tactic.Common` and `linarith`, `positivity`, `gcongr`, `field_simp`, `ring`,
`norm_num`, `abel`, `noncomm_ring`, `fun_prop`, `bound`. Their common closure is about 1,400 Mathlib modules, against
about 8,700 for `import Mathlib`.
-/
module

public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Bound

@[expose] public section
