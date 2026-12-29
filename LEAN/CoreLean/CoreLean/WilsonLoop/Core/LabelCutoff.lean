module

public import CoreLean.WilsonLoop.Core.EffectiveAction

/-!
# The cut-off function of a label — Core `def:density`(i)

A term of a density of the order `n` carries cut-off functions `φ_j`, `1 ≤ j ≤ n`, of its label
(Core `def:density`(i); [WL] after `eq:position-coupling`): `φ_j` has its values in `[0, 1]`,
vanishes outside `Λ_j` and equals one on `Λ_j^{∼-1}` (`Label.IsCutoff`).  The Core does not fix
them: the proof of `thm:step-density` ("The weight of the action") takes for the new term of a step
"a function `φ_{n+1}` on the sites with values in `[0, 1]` which vanishes outside `Λ_{n+1}` and
equals one on `Λ^{∼-1}_{n+1}`, as `def:density`(i) requires", and the factor `F_{n+1}` of
`thm:step-density` ([WL] `eq:history-factor`) reads this function of the new term.

This file fixes one such function for every label and scale, the indicator function of `Λ_j`
(`Label.cutoff`), so that the steps of the construction can give their new terms a cut-off
function of the new scale (`CoreTerm.newStepTerm`), and the operation on the effective action
which replaces one cut-off function (`TermAction.updateCutoff`).

## Main definitions

* `CoreLean.WilsonLoop.Label.cutoff ℓ j`: the indicator function of `Λ_j`.
* `CoreLean.WilsonLoop.TermAction.updateCutoff T j φ`: the effective action `T` with the cut-off
  function of the scale `j` replaced by `φ`.

## Main statements

* `Label.isCutoff_cutoff`: the indicator function of `Λ_j` is a cut-off function of the scale `j`.
* `Label.cutoff_eq_one_of_mem`, `Label.cutoff_eq_zero_of_notMem`: its values.

## Implementation notes

* **The choice.**  Every function with the properties of `def:density`(i) serves the Core and
  [WL]; the indicator function of `Λ_j` is the simplest, and it depends on the label only through
  `Λ_j`, so that the coupling function on a set is formed from the label on that set (as the proof
  of [WL] `lem:infinite-volume` uses).  Nothing in the Core asks for more regularity of `φ_j`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {m : ℕ} (ℓ : Label C m)

/-- **The cut-off function of a label at the scale `j`** (Core, `def:density`(i); the function
`φ_{n+1}` which the proof of `thm:step-density` chooses for the new term): the indicator function
of `Λ_j`.  It is a cut-off function of the scale `j` (`isCutoff_cutoff`). -/
def cutoff (j : ℕ) : Site C.size → ℝ :=
  Set.indicator (ℓ.Λ j : Set (Site C.size)) 1

variable {ℓ}

theorem cutoff_eq_one_of_mem {j : ℕ} {x : Site C.size} (hx : x ∈ ℓ.Λ j) : ℓ.cutoff j x = 1 :=
  Set.indicator_of_mem (s := (ℓ.Λ j : Set (Site C.size))) hx 1

theorem cutoff_eq_zero_of_notMem {j : ℕ} {x : Site C.size} (hx : x ∉ ℓ.Λ j) :
    ℓ.cutoff j x = 0 :=
  Set.indicator_of_notMem (s := (ℓ.Λ j : Set (Site C.size))) hx 1

theorem cutoff_nonneg (j : ℕ) (x : Site C.size) : 0 ≤ ℓ.cutoff j x :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem cutoff_le_one (j : ℕ) (x : Site C.size) : ℓ.cutoff j x ≤ 1 :=
  Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x

variable (ℓ) in
/-- **The cut-off function of a label is a cut-off function of the scale `j`** (Core,
`def:density`(i)): the indicator function of `Λ_j` has its values in `[0, 1]`, vanishes outside
`Λ_j` and equals one on `Λ_j^{∼-1} ⊆ Λ_j`. -/
theorem isCutoff_cutoff (j : ℕ) (hj : j ≤ C.k) : ℓ.IsCutoff j hj (ℓ.cutoff j) where
  nonneg := cutoff_nonneg j
  le_one := cutoff_le_one j
  eq_zero _ hx := cutoff_eq_zero_of_notMem hx
  eq_one _ hx := cutoff_eq_one_of_mem ((C.r j hj).shrinkSites_subset _ _ hx)

end Label

namespace TermAction

variable {C : CubeSystem} {P : Type*} (T : TermAction N C P) (j : ℕ) (φ : Site C.size → ℝ)

/-- **The effective action with the cut-off function of the scale `j` replaced by `φ`**, the
other data kept: the action of the new term of a step, whose cut-off function of the new scale is
chosen by the step (Core, `thm:step-density`, the proof, "The weight of the action"). -/
def updateCutoff : TermAction N C P :=
  { T with cutoff := Function.update T.cutoff j φ }

@[simp]
theorem cutoff_updateCutoff_self : (T.updateCutoff j φ).cutoff j = φ :=
  Function.update_self _ _ _

theorem cutoff_updateCutoff_of_ne {i : ℕ} (h : i ≠ j) :
    (T.updateCutoff j φ).cutoff i = T.cutoff i :=
  Function.update_of_ne h _ _

theorem cutoff_updateCutoff : (T.updateCutoff j φ).cutoff = Function.update T.cutoff j φ :=
  rfl

@[simp]
theorem R_updateCutoff : (T.updateCutoff j φ).R = T.R :=
  rfl

@[simp]
theorem collected_updateCutoff : (T.updateCutoff j φ).collected = T.collected :=
  rfl

@[simp]
theorem B_updateCutoff : (T.updateCutoff j φ).B = T.B :=
  rfl

@[simp]
theorem const_updateCutoff : (T.updateCutoff j φ).const = T.const :=
  rfl

@[simp]
theorem relic_updateCutoff : (T.updateCutoff j φ).relic = T.relic :=
  rfl

/-- Replacing a cut-off function by itself leaves the action as it is. -/
@[simp]
theorem updateCutoff_cutoff : T.updateCutoff j (T.cutoff j) = T := by
  simp [updateCutoff]

end TermAction

end WilsonLoop

end CoreLean
