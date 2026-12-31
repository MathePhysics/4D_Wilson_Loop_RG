module

public import CoreLean.P3S1

/-!
# The numbers of two sets of constants by name — Core `def:derived-minimiser`

Upstream's `DerivedConstants.SameNumbers` says in one conjunction that two sets of constants of Core
`def:derived-minimiser`, for possibly different `L`, have the same sixteen numbers.  This file names
the parts of it which the uniform statements of the torus read.

## Main statements

* `DerivedConstants.SameNumbers.aV0_eq`, `DerivedConstants.SameNumbers.ϱ_eq`,
  `DerivedConstants.SameNumbers.βb_eq`: the radius of the data, the number of the layers and the
  Hölder exponent of the two sets agree.

## References

* Core `def:derived-minimiser`.
-/

public section

namespace CoreLean.RetainedSmallField.DerivedConstants.SameNumbers

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {L L₀ : ℕ}
  {P : DerivedConstants hG L} {P₀ : DerivedConstants hG L₀}

/-- Two sets of constants with the same numbers have the same radius `a_{V,0}` of the data. -/
theorem aV0_eq (h : P.SameNumbers P₀) : P.aV0 = P₀.aV0 :=
  h.2.2.2.1

/-- Two sets of constants with the same numbers have the same number `ϱ` of the layers. -/
theorem ϱ_eq (h : P.SameNumbers P₀) : P.ϱ = P₀.ϱ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Two sets of constants with the same numbers have the same Hölder exponent `β_b`. -/
theorem βb_eq (h : P.SameNumbers P₀) : P.βb = P₀.βb :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end CoreLean.RetainedSmallField.DerivedConstants.SameNumbers
