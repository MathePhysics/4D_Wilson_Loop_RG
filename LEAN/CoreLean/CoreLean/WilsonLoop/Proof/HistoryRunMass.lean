module

public import CoreLean.WilsonLoop.Proof.CoreRun
public import CoreLean.WilsonLoop.Proof.RunTotalMass

/-!
# The denominator of a history run — [WL] `eq:two-integrals`

## Main statements

* `HistoryRun.IsWL.totalMass_eq_partitionFunction_of_isFlow` identifies the mass at order
  `n` with the partition function of the fine lattice.
* `HistoryRun.IsWL.hasSum_weight_of_isFlow` normalises the weights of the labelled terms.
* `HistoryRun.IsWL.numerator_div_totalMass_of_isFlow` gives the normalised expectation
  once the numerator has been identified with the bare integral.
* `HistoryRun.IsWL.numerator_div_tsum_mass_of_isFlow` gives the same quotient with the sum
  of the labelled masses at any earlier order.

## Implementation notes

The hypotheses of Core `lem:r-integrals` concern the fresh densities of this run. They
are separate from `HistoryRun.IsWL`. Together with the flow equations they restrict to
any prefix, including order zero, where both families of hypotheses are empty.
The numerator here is the bare integral. Transporting the observable through the steps
is the separate assertion of [WL] `eq:numerator-integral`.

## References

[WL] `thm:densities`(i), `def:construction`, `eq:two-integrals`, `eq:numerator-integral`,
`thm:stopping-identity`. Core `lem:r-integrals`, `thm:inductive`(i).
-/

@[expose] public section

open scoped ENNReal

namespace CoreLean.WilsonLoop

namespace StepFrame.Run

/-- The hypotheses of Core `lem:r-integrals` through order `n` hold through every earlier
order. Each prefix uses the very same fresh densities and old components. -/
theorem HasRIntegralsSteps.mono {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]
    {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams}
    {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {k : ℕ} {hk : k ≤ C.k}
    {R : Φ.Run op hL s₀ K k hk} {n : ℕ} {hn : n ≤ k} (hr : R.HasRIntegralsSteps n hn)
    {m : ℕ} (hm : m ≤ n) : R.HasRIntegralsSteps m (hm.trans hn) :=
  fun j hj ↦ hr j (hj.trans_le hm)

end StepFrame.Run

namespace ParameterConstants.TubeSetting.HistoryRun

variable {N L : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]

section

variable {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- The flow equations of [WL] `def:construction` restrict to any prefix. -/
theorem IsFlow.mono {R : S.HistoryRun G} {x : ℕ → ℝ} {n : ℕ} (hf : R.IsFlow x n)
    {m : ℕ} (hm : m ≤ n) : R.IsFlow x m :=
  fun j hj ↦ hf j (hj.trans_le hm)

/-- Grouping the terms by label preserves finiteness of the total mass at every order,
even away from the flow ([WL] `thm:densities`(i), `thm:stopping-identity`). -/
theorem totalMass_labelledTerms_ne_top (R : S.HistoryRun G) {n : ℕ} (hn : n ≤ S.k) :
    (R.density n hn).density.labelledTerms.totalMass ≠ ∞ := by
  rw [DensityExpansion.totalMass_labelledTerms]
  exact R.totalMass_ne_top n hn

end

namespace IsWL

variable [ConnectedSpace G.carrier] {PC : ParameterConstants L} {S : PC.TubeSetting}
  {R : S.HistoryRun G} {x : ℕ → ℝ} {K : DensityConstructionConstants} {O : ROperationConstants}
  (h : R.IsWL x K O) {n : ℕ} (hn : n ≤ S.k)
  (hr : R.run.HasRIntegralsSteps n hn) (hx : ∀ j ≤ n, 0 ≤ x j) (hf : R.IsFlow x n)

include h hr hx hf

/-- The denominator of [WL] `eq:two-integrals` at every order of a flow. By
`thm:densities`(i) the mass is the initial mass, and the bare coupling satisfies
`g₀⁻² = x₀` by `def:construction`. -/
theorem totalMass_eq_partitionFunction_of_isFlow :
    (R.density n hn).density.totalMass =
      ENNReal.ofReal (partitionFunction G (S.cubeSystem.cellNum 0) (x 0)) := by
  rw [h.totalMass_eq_initial_of_isFlow hn hr hx hf, Density.totalMass_initial,
    S.inv_sq_parameterSystem_coupling x (hx 0 (Nat.zero_le n))]

/-- Strict positivity of the denominator in [WL] `thm:stopping-identity`. -/
theorem totalMass_pos_of_isFlow : 0 < (R.density n hn).density.totalMass := by
  rw [h.totalMass_eq_partitionFunction_of_isFlow hn hr hx hf, ENNReal.ofReal_pos]
  exact partitionFunction_pos G _

/-- The real mass used in the quotient of [WL] `eq:two-integrals` is the partition
function of the fine lattice. -/
theorem totalMass_toReal_eq_partitionFunction_of_isFlow :
    (R.density n hn).density.totalMass.toReal =
      partitionFunction G (S.cubeSystem.cellNum 0) (x 0) := by
  rw [h.totalMass_eq_partitionFunction_of_isFlow hn hr hx hf,
    ENNReal.toReal_ofReal (partitionFunction_pos G _).le]

/-- The weights of the labelled terms sum to one ([WL] `thm:stopping-identity`).
Their nonnegativity is `TermExpansion.weight_nonneg`. -/
theorem hasSum_weight_of_isFlow : HasSum (R.density n hn).density.labelledTerms.weight 1 := by
  refine TermExpansion.hasSum_weight _ ?_ (R.totalMass_labelledTerms_ne_top hn)
  rw [DensityExpansion.totalMass_labelledTerms]
  exact (h.totalMass_pos_of_isFlow hn hr hx hf).ne'

/-- Divide the bare numerator by the mass of the run and then by the common loop
normalisation ([WL] `eq:two-integrals`, `thm:stopping-identity`). This equality of
quotients holds for every observable and every `κ`, including zero. -/
theorem numerator_div_totalMass_of_isFlow (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
    (κ : ℂ) :
    numerator G (S.cubeSystem.cellNum 0) (x 0) W /
      ((R.density n hn).density.totalMass.toReal : ℂ) / κ =
      expect G (S.cubeSystem.cellNum 0) (x 0) W / κ := by
  rw [h.totalMass_toReal_eq_partitionFunction_of_isFlow hn hr hx hf, expect_eq_numerator_div]

/-- The quotient of [WL] `thm:stopping-identity` with denominator `∑_ℓ Z_ℓ`. The
hypotheses through order `n` suffice for every stopping order `m ≤ n`. -/
theorem numerator_div_tsum_mass_of_isFlow {m : ℕ} (hm : m ≤ n)
    (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (κ : ℂ) :
    numerator G (S.cubeSystem.cellNum 0) (x 0) W /
      ((∑' ℓ, ((R.density m (hm.trans hn)).density.labelledTerms.mass ℓ).toReal : ℝ) : ℂ) / κ =
      expect G (S.cubeSystem.cellNum 0) (x 0) W / κ := by
  rw [((R.density m (hm.trans hn)).density.labelledTerms.hasSum_mass_toReal
    (R.totalMass_labelledTerms_ne_top (hm.trans hn))).tsum_eq,
    DensityExpansion.totalMass_labelledTerms]
  exact h.numerator_div_totalMass_of_isFlow (hm.trans hn) (hr.mono hm)
    (fun j hj ↦ hx j (hj.trans hm)) (hf.mono hm) W κ

end IsWL

end ParameterConstants.TubeSetting.HistoryRun

end CoreLean.WilsonLoop
