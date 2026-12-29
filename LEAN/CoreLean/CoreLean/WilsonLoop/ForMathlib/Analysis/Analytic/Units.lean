module

public import Mathlib.Analysis.Analytic.Constructions

/-!
# The inverses of an analytic family of units are analytic

In a complete normed algebra `A` (more generally, one with summable geometric series), the inverse
`Ring.inverse` is analytic at every unit (`analyticAt_inverse`).  So along a family `g : E → Aˣ`
of units whose values are analytic at `x`, the values of the inverses `(g p)⁻¹` are analytic at
`x` as well (`AnalyticAt.val_units_inv`), and so are the values `Ring.inverse (g p)` of a family
which is a unit at `x` (`AnalyticAt.ringInverse`).  This is the form in which families of invertible
matrices, such as gauge transformations, occur.

A Mathlib candidate, for `Mathlib/Analysis/Analytic/Constructions.lean`.

## Main statements

* `AnalyticAt.ringInverse`: `p ↦ Ring.inverse (g p)` is analytic where `g` is and `g x` is a unit.
* `AnalyticAt.val_units_inv`: `p ↦ ((g p)⁻¹ : A)` is analytic where `p ↦ (g p : A)` is.
-/

@[expose] public section

variable {𝕜 E A : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedRing A] [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A]

/-- **The inverse of an analytic family is analytic where the family is a unit**: `Ring.inverse`
is analytic at the units (`analyticAt_inverse`). -/
theorem AnalyticAt.ringInverse {g : E → A} {x : E} (hg : AnalyticAt 𝕜 g x) (hx : IsUnit (g x)) :
    AnalyticAt 𝕜 (fun p ↦ Ring.inverse (g p)) x := by
  obtain ⟨u, hu⟩ := hx
  exact (analyticAt_inverse (𝕜 := 𝕜) u).comp_of_eq hg hu.symm

/-- **The inverses of an analytic family of units are analytic**: `p ↦ (g p)⁻¹` is analytic where
`p ↦ g p` is, `Ring.inverse` being analytic at the units (`analyticAt_inverse`). -/
theorem AnalyticAt.val_units_inv {g : E → Aˣ} {x : E} (hg : AnalyticAt 𝕜 (fun p ↦ (g p : A)) x) :
    AnalyticAt 𝕜 (fun p ↦ (((g p)⁻¹ : Aˣ) : A)) x := by
  simp_rw [← Ring.inverse_unit]
  exact hg.ringInverse (g x).isUnit
