module

public import CoreLean.WilsonLoop.Core.RLabel
public import CoreLean.WilsonLoop.Core.StepRegions

/-!
# The domains of a label as unions of the cubes of their scale

A step places its new domain `Ω_{n+1}` as a union of cubes of `𝗋_{n+1}`, the cubes of side
`M R_{n+1} a_{n+1}` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-regions`(iv)).
`def:label` asks only for unions of the smaller cubes of `π_j`, and so does `Label.isUnion_Ω`.  This
file names the property of the labels of the construction, `Label.RegionsOfCubes`, and proves that
the steps and the operations keep it.  For the sets `Λ_j` the same property is the first clause of
`Label.ConfinedRelics`.

## Main definitions

* `CoreLean.WilsonLoop.Label.RegionsOfCubes`: every `Ω_j`, `1 ≤ j ≤ n`, is a union of cubes of
  `𝗋_j`.

## Main statements

* `CoreLean.WilsonLoop.Label.regionsOfCubes_zero`, `CoreLean.WilsonLoop.Label.regionsOfCubes_top`,
  `CoreLean.WilsonLoop.Label.RegionsOfCubes.step`,
  `CoreLean.WilsonLoop.Label.RegionsOfCubes.rLabel`: the label of the order `0` and the label
  without large fields have the property, and the steps and the operations keep it.

## References

* Core, `def:label`, `def:step-regions`(iv), `def:r-operation`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

variable (ℓ) in
/-- **The domains of a label are unions of the cubes of their scale** (Core,
`def:step-regions`(iv)): for `1 ≤ j ≤ n` the domain `Ω_j` is a union of cubes of `𝗋_j`. -/
def RegionsOfCubes : Prop :=
  ∀ j (hj : j ≤ n), 1 ≤ j → (C.r j (hj.trans ℓ.ord_le)).IsUnion (ℓ.Ω j)

theorem regionsOfCubes_zero : (zero C).RegionsOfCubes := fun j hj hj1 ↦ by omega

/-- The label without large fields has the property (as `confinedRelics_top`). -/
theorem regionsOfCubes_top (hn : n ≤ C.k) : (top C n hn).RegionsOfCubes := fun j hj _ ↦ by
  simpa [top, hj] using isUnion_univ

/-- **A step keeps the domains unions of cubes of their scale**: the new domain is given by a set of
cubes of `𝗋_{n+1}`. -/
theorem RegionsOfCubes.step (h : ℓ.RegionsOfCubes) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) : (ℓ.step σ hLR).RegionsOfCubes := fun j hj hj1 ↦ by
  rcases eq_or_ne j (n + 1) with rfl | hne
  · rw [step_Ω_succ]
    exact isUnion_unionSites _
  · rw [step_Ω_of_ne _ _ hne]
    exact h j (by omega) hj1

/-- **An operation keeps the domains unions of cubes of their scale**, if the sets `Λ_j` are such
unions too (`ConfinedRelics`): the treated components are unions of cubes of `𝗋_n`. -/
theorem RegionsOfCubes.rLabel (h : ℓ.RegionsOfCubes) (hℓ : ℓ.ConfinedRelics) (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) : (ℓ.rLabel ρ hLR).RegionsOfCubes := fun j hj hj1 ↦ by
  rw [rLabel_Ω_of_le _ _ hj]
  exact (h j hj hj1).union ((ρ.isUnion_r_region (hℓ.1 n le_rfl (hj1.trans hj))).of_dvd
    (C.r_side_dvd_r_of_le hj ℓ.ord_le))

end Label

end WilsonLoop

end CoreLean
