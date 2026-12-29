module

public import CoreLean.WilsonLoop.Core.ChainRate
public import CoreLean.WilsonLoop.Core.LevelFunctionDilation
public import CoreLean.WilsonLoop.Core.StepMoment

/-!
# The functional and the moments of a step on the tori of a later step

[WL] defines the coefficient `β_{j+1}` as the limit of the moments of the first family of the step
`j + 1` along the chain `𝔗_∞`, read in the units of that step (`eq:beta-definition`), and uses it
at every later step `n + 1`, on every torus of the chain, read in the units `a_{n+1} = 1` (the
proof of `lem:infinite-volume`: "The core's units at the top order `n` are those of the step `n`").
In Lean these are two chains of `Scales`: the torus `𝕋_m` of the step `n + 1` is the torus
`𝕋_{m+n-j}` of the step `j + 1` (`Scales.isDilation_torusChain`).  This file proves that the step
functional of the step `j + 1` on `𝕋_m`, its fluctuation part, the old action and the moments are
those of `𝕋_{m+n-j}` in the chain of the step `j + 1`, for given couplings, coefficients and
cut-offs.  At zero coupling this is `Core/LevelFunctionDilation.lean`.

## Main statements

* `ZeroCouplingSetting.torusOldAction_chainScales_cast`: the old action of the step `j + 1`.
* `ZeroCouplingSetting.levelFluctFunctional_eq_comp`, `levelStepFunctional_eq_comp`: **the change of
  units** for the functionals; the second is the first and `levelFunction_eq_comp`, by the split of
  [WL] `eq:beta-split`.
* `ZeroCouplingSetting.levelStepMoment_eq_stepMoment`, `levelFluctMoment_eq_fluctMoment`: the change
  of units for the moments.
* `ZeroCouplingSetting.tendsto_levelStepMoment`, `tendsto_levelFluctMoment`: **the coefficient
  `β_{j+1}` of the chain of the step `j + 1` is the limit of the moments of the level `j + 1` on the
  tori of the chain of every later step**; `abs_levelStepMoment_sub_le`,
  `abs_levelFluctMoment_sub_le`: with the rate, on every torus of that chain.

## Implementation notes

Every torus of the chain admits the step (`admitsStep_chainScales`), so the statements hold for
every `m`, with no hypothesis `AdmitsStep`.

## References

* [WL] `eq:beta-definition`, `eq:polarisation-coefficient`, `eq:beta-split`,
  `lem:infinite-volume`(i)–(iii) and its proof.
* Core `thm:small-field-step`, `def:old-terms`, `def:reference-coefficient`,
  `cor:infinite-volume-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)

/-! ### The functionals -/

/-- **The old action of the step `j + 1` on the torus `𝕋_m` of the step `n + 1` is that of the
step `j + 1` on `𝕋_{m+n-j}`** (Core `def:old-terms`; [WL], the proof of `lem:infinite-volume`(ii):
the steps `j < n` are made with the same couplings and coefficients), at transported fields. -/
theorem torusOldAction_chainScales_cast {n j : ℕ} (hj : j ≤ n) (m : ℕ)
    (U : GField G (P.chainScales j (m + (n - j))).size) :
    torusOldAction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
        Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v g β χ j
        (U.cast (Scales.isDilation_torusChain hj).symm.size_eq) =
      P.stepOldAction g β χ j (m + (n - j)) U :=
  (Scales.isDilation_torusChain hj).symm.torusOldAction_cast _ _ _ _ _ g β χ (Nat.le_succ j)
    (hj.trans n.le_succ) (P.torusMinimiserHyp n m j) U

/-- **The fluctuation part of the step functional of the level `j + 1` on `𝕋_m` of the step `n + 1`
is that of the step `j + 1` on `𝕋_{m+n-j}`** ([WL], the proof of `lem:infinite-volume`: the change
of units), with the same couplings, coefficients and cut-offs, `B` being read on the lattice
`T^{(j+1)}` of the second reading (`Scales.IsDilation.torusFluctFunctional_cast`). -/
theorem levelFluctFunctional_eq_comp (n m : ℕ) (j : Fin (n + 1)) :
    P.levelFluctFunctional g β χ n m j = fun B ↦ P.fluctFunctional g β χ j (m + (n - j)) (B ∘
      Site.bondCastEquiv ((Scales.isDilation_torusChain j.is_le).symm.cellNum_eq (j + 1))) := by
  funext B
  rw [levelFluctFunctional, ← GField.cast_expChart_comp_bondCastEquiv
    ((Scales.isDilation_torusChain j.is_le).symm.cellNum_eq (j + 1)) B]
  exact (Scales.isDilation_torusChain j.is_le).symm.torusFluctFunctional_cast _ _ _ _ _ le_rfl _
    (g j) (χ j) (P.torusOldAction_chainScales_cast g β χ j.is_le m) (P.torusMinimiserHyp n m _) _

/-- **The step functional of the level `j + 1` on `𝕋_m` of the step `n + 1` is that of the step
`j + 1` on `𝕋_{m+n-j}`** ([WL], the proof of `lem:infinite-volume`: the change of units): its part
of order zero is (`levelFunction_eq_comp`), and its fluctuation part is
(`levelFluctFunctional_eq_comp`), by the split of [WL] `eq:beta-split`. -/
theorem levelStepFunctional_eq_comp (n m : ℕ) (j : Fin (n + 1)) :
    P.levelStepFunctional g β χ n m j = fun B ↦ P.stepFunctional g β χ j (m + (n - j)) (B ∘
      Site.bondCastEquiv ((Scales.isDilation_torusChain j.is_le).symm.cellNum_eq (j + 1))) := by
  rw [levelStepFunctional_eq_add, stepFunctional_eq_add, levelFluctFunctional_eq_comp,
    P.levelFunction_eq_comp m j]
  rfl

/-! ### The moments -/

/-- **The moment of the step `j + 1` on `𝕋_m` of the step `n + 1` is its moment on `𝕋_{m+n-j}` of
its own chain** ([WL], the proof of `lem:infinite-volume`: the change of units;
`levelStepFunctional_eq_comp`, `polarisationBeta_comp_bondCastEquiv`). -/
theorem levelStepMoment_eq_stepMoment (ϑ g β : ℕ → ℝ) (n m : ℕ) (j : Fin (n + 1)) :
    P.levelStepMoment ϑ g β n m j = P.stepMoment ϑ g β j (m + (n - j)) := by
  rw [levelStepMoment, levelStepFunctional_eq_comp]
  exact polarisationBeta_comp_bondCastEquiv _ _

/-- The change of units for the moment of the fluctuation part (`levelStepMoment_eq_stepMoment`). -/
theorem levelFluctMoment_eq_fluctMoment (ϑ g β : ℕ → ℝ) (n m : ℕ) (j : Fin (n + 1)) :
    P.levelFluctMoment ϑ g β n m j = P.fluctMoment ϑ g β j (m + (n - j)) := by
  rw [levelFluctMoment, levelFluctFunctional_eq_comp]
  exact polarisationBeta_comp_bondCastEquiv _ _

variable {ϑ g β : ℕ → ℝ} {b C : ℝ} {n : ℕ}

/-- **`β_{j+1}` is the limit of the moments on the tori of every later step** ([WL]
`eq:beta-definition`, the proof of `lem:infinite-volume`(i), (ii)): if the moments of the first
family of the step `j + 1` converge along its own chain, they converge to the same number along the
chain of the step `n + 1`, in which the coefficient is used. -/
theorem tendsto_levelStepMoment (j : Fin (n + 1))
    (h : Tendsto (P.stepMoment ϑ g β j) atTop (𝓝 b)) :
    Tendsto (fun m ↦ P.levelStepMoment ϑ g β n m j) atTop (𝓝 b) := by
  simpa only [levelStepMoment_eq_stepMoment] using (tendsto_add_atTop_iff_nat (n - j)).2 h

/-- The limit of the moments of the fluctuation part on the tori of every later step
(`tendsto_levelStepMoment`). -/
theorem tendsto_levelFluctMoment (j : Fin (n + 1))
    (h : Tendsto (P.fluctMoment ϑ g β j) atTop (𝓝 b)) :
    Tendsto (fun m ↦ P.levelFluctMoment ϑ g β n m j) atTop (𝓝 b) := by
  simpa only [levelFluctMoment_eq_fluctMoment] using (tendsto_add_atTop_iff_nat (n - j)).2 h

/-- **The rate of `β_{j+1}` on the tori of every later step** ([WL], the proof of
`lem:infinite-volume`(i); Core `eq:infinite-volume-coefficient`): if the moments of the step `j + 1`
are within `C e^{-cellNum (j + 1) / (16 M)}` of `b` on the tori of its own chain, they are on every
torus of the chain of the step `n + 1` (`abs_sub_le_chainRate_of_eq_add_sub`). -/
theorem abs_levelStepMoment_sub_le (j : Fin (n + 1))
    (h : ∀ m, |P.stepMoment ϑ g β j m - b| ≤ C * P.chainRate j m (j + 1)) (m : ℕ) :
    |P.levelStepMoment ϑ g β n m j - b| ≤ C * P.chainRate n m (j + 1) :=
  P.abs_sub_le_chainRate_of_eq_add_sub j.is_le (P.levelStepMoment_eq_stepMoment ϑ g β n · j) h m

/-- The rate for the fluctuation part on the tori of every later step
(`abs_levelStepMoment_sub_le`). -/
theorem abs_levelFluctMoment_sub_le (j : Fin (n + 1))
    (h : ∀ m, |P.fluctMoment ϑ g β j m - b| ≤ C * P.chainRate j m (j + 1)) (m : ℕ) :
    |P.levelFluctMoment ϑ g β n m j - b| ≤ C * P.chainRate n m (j + 1) :=
  P.abs_sub_le_chainRate_of_eq_add_sub j.is_le (P.levelFluctMoment_eq_fluctMoment ϑ g β n · j) h m

end ZeroCouplingSetting

end CoreLean.WilsonLoop
