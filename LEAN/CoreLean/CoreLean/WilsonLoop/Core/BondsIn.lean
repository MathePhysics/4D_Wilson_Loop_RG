module

public import CoreLean.SequenceOperators
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm

/-!
# The bonds of a set of sites: the three descriptions

The positive bonds `(μ, x)`, from `x` to `x + e_μ`, with both ends in a set of sites appear in
three forms in the library:

* `CoreLean.Form1.bondsIn P`, the set of the bonds whose two ends satisfy a predicate `P`; it
  carries the restriction `CoreLean.Form1.restrictOn` and the norm `CoreLean.Form1.supNormOn`;
* `CoreLean.WilsonLoop.bondsIn D`, the finite set of the bonds of a finite set `D` of sites
  (Core, `def:support`), used by `CoreLean.WilsonLoop.EqOnBondsIn`;
* upstream's `CoreLean.SequenceOperators.bondsOf Ω μ`, the sites `x` at which the bond `(μ, x)`
  has both ends in `Ω`, the support of the compression `CoreLean.SequenceOperators.piF1`.

This file identifies them.

## Main statements

* `CoreLean.WilsonLoop.coe_bondsIn`: `Form1.bondsIn (· ∈ D) = WilsonLoop.bondsIn D`.
* `CoreLean.Form1.mem_bondsIn_iff_mem_bondsOf`: `(μ, x) ∈ Form1.bondsIn (· ∈ Ω)` if and only
  if `x ∈ bondsOf Ω μ`.
-/

@[expose] public section

namespace CoreLean

variable {n : ℕ}

/-- A bond `(μ, x)` has both ends in `Ω` in the sense of `CoreLean.Form1.bondsIn` exactly when
`x` lies in upstream's `CoreLean.SequenceOperators.bondsOf Ω μ`. -/
theorem Form1.mem_bondsIn_iff_mem_bondsOf [NeZero n] {Ω : Set (Site n)} {μ : Fin 4}
    {x : Site n} : (μ, x) ∈ Form1.bondsIn (· ∈ Ω) ↔ x ∈ SequenceOperators.bondsOf Ω μ :=
  Iff.rfl

/-- The bonds with both ends in `Ω`, in the sense of `CoreLean.Form1.bondsIn`, are the pairs
`(μ, x)` with `x ∈ SequenceOperators.bondsOf Ω μ`. -/
theorem Form1.bondsIn_eq_setOf_bondsOf [NeZero n] (Ω : Set (Site n)) :
    Form1.bondsIn (· ∈ Ω) = {b : Fin 4 × Site n | b.2 ∈ SequenceOperators.bondsOf Ω b.1} :=
  rfl

/-- The finite set `WilsonLoop.bondsIn D` of the bonds of `D` is `Form1.bondsIn (· ∈ D)`. -/
@[simp, norm_cast]
theorem WilsonLoop.coe_bondsIn [NeZero n] (D : Finset (Site n)) :
    (WilsonLoop.bondsIn D : Set (Fin 4 × Site n)) = Form1.bondsIn (· ∈ D) := by
  ext b
  simp [WilsonLoop.mem_bondsIn]

end CoreLean
