module

public import CoreLean.WilsonLoop.Proof.SingleLoopObservable
public import CoreLean.WilsonLoop.Proof.ChainRunSetting
import CoreLean.WilsonLoop.Proof.Normalisation

/-!
# Consecutive conditional words of a single loop

For step `j + 1`, both words use the same loop on the lattice of order `j`. This shifts
the step index in the paragraph before [WL] `eq:recover-step` by one. The exponent `A`
in `wordRatio_eq_exp_of_loopWord` represents the **sum** `A(C) + B(C)` in that paragraph.

## Main statements

* `RGConstruction.ensembleStepFactor_ne_zero` shows that the product over loops and steps
  in `eq:dressed-loop` is nonzero. In the quotient of flat values at orders `j + 1` and `j`,
  the common product through step `j` therefore cancels.
* `ParameterConstants.ChainRunSetting.wordRatio_eq_exp_of_loopWord` computes the ratio
  of two consecutive words with a common nonzero factor for any loop at order `j`.
* `ParameterConstants.ChainRunSetting.wordRatio_eq_exp_of_flat_values` gives the factorisation
  used for recovery from squares, circuits and dilations. It assumes the two flat values
  of the same loop on the same run, with the same choice of step factors.

## Implementation notes

Taking the quotient at order `j` keeps the entire difference of scalar exponents, including
any contribution of the operation at an `𝐑`-step. Bounds and limits for this difference are
separate inputs to recovery.

For a loop refined from level `q`, equality of observables identifies both conditional words
with those of the original singleton ensemble. The common factor is the product of the first
`j` step factors. The next factor contributes the line and corner sums on the refined loop.

## References

* [WL] `eq:dressed-loop`, `eq:step-factor`, `eq:step-identity`, `eq:flat-value` and the
  paragraph before `eq:recover-step`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open CoreLean Finset

/-- Transporting a loop along an equality of lattice sizes preserves the line and corner
sums of [WL] `eq:step-factor`. -/
@[simp]
theorem LoopFunctional.flatExponent_cast (a : Fin 4 × Bool → ℂ)
    (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ) {n m : ℕ} (C : Loop n) (e : n = m) :
    flatExponent a ζ (C.cast e) = flatExponent a ζ C := by
  subst m
  rfl

/-- The running product in [WL] `eq:dressed-loop` is nonzero at every order, including
order zero, by nonvanishing of the individual step factors (`def:step-factor`). -/
theorem RGConstruction.ensembleStepFactor_ne_zero {N L : ℕ} {G : GaugeGroup N}
    (rg : RGConstruction G L) (K q : ℕ) (g : ℝ) {n : ℕ} (E : Ensemble n G) (m : ℕ) :
    rg.ensembleStepFactor K q g E m ≠ 0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨p, _, hp⟩ := List.mem_map.1 h
  exact (prod_ne_zero_iff.2 fun j _ ↦ rg.stepFactor_ne_zero K q g j p.1 p.2) hp

/-- The quotient before [WL] `eq:recover-step` for any loop on the lattice of order `j`.
The two word identities are assumed here (expected from `eq:flat-value` for a dressed loop).
Cancelling the common nonzero factor `b` leaves the step exponent `A` and the increment
`z' - z` of the scalar exponent. -/
theorem ParameterConstants.ChainRunSetting.wordRatio_eq_exp_of_loopWord
    {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
    {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
    (Z : PC.ChainRunSetting G P eMc O Hc) (π : Irrep G)
    {j : ℕ} (hk : Z.k = j + 1)
    (C : Loop (Z.setting.cubeSystem.cellNum j)) {b A z z' : ℂ} (hb : b ≠ 0)
    (h : Z.run.loopWord Z.setting Z.setting_eq π
      (((Nat.le_succ j).trans hk.ge).trans (Nat.le_add_left _ _)) C j
      ((Nat.le_succ j).trans hk.ge) = b * Complex.exp z)
    (h' : Z.run.loopWord Z.setting Z.setting_eq π
      (((Nat.le_succ j).trans hk.ge).trans (Nat.le_add_left _ _)) C (j + 1) hk.ge =
      b * Complex.exp A * Complex.exp z') :
    Z.run.wordRatio π j (Z.setting.cubeSystem.cellNum j) C =
      Complex.exp (A + (z' - z)) := by
  have hS : ParameterConstants.IsStepSetting Z.tube Z.K j (Z.setting.cubeSystem.cellNum j)
      Z.setting := ⟨Z.setting_eq.1, Z.setting_eq.2, hk, rfl⟩
  rw [Z.run.wordRatio_cellNum π hS, h', h]
  rw [mul_assoc, mul_div_mul_left _ _ hb, Complex.exp_add, Complex.exp_sub, mul_div_assoc]

/-- The single-loop quotient before [WL] `eq:recover-step`. The conditional flat values at
orders `j` and `j + 1` are assumed here (expected from `eq:flat-value`), with the running
normalisation of `eq:dressed-loop` and scalar exponents `z`. The quotient retains the step
factor and the full scalar increment of `eq:step-identity`. -/
theorem ParameterConstants.ChainRunSetting.wordRatio_eq_exp_of_flat_values
    {N L : ℕ} [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
    {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
    (Z : PC.ChainRunSetting G P eMc O Hc) (rg : RGConstruction G L)
    {q j : ℕ} (hk : Z.k = j + 1) (hj : j ≤ Z.setting.K - q)
    (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
    (C : Loop (Z.setting.cubeSystem.cellNum (Z.setting.K - q))) (π : Irrep G)
    (e : L ^ (Z.setting.K - q - j) * Z.setting.cubeSystem.cellNum (Z.setting.K - q) =
      Z.setting.cubeSystem.cellNum j)
    (z : ℕ → ℂ)
    (h : ∀ n, j ≤ n → ∀ hn : n ≤ Z.k,
      Z.setting.conditionalWord Z.runData Z.run.β Z.run.x
        (Z.setting.ensembleObservable hq (Ensemble.singleLoop C π))
        (Z.setting.measurable_ensembleObservable hq (Ensemble.singleLoop C π)) n hn =
          rg.ensembleStepFactor Z.setting.K q Z.gbar (Ensemble.singleLoop C π) n *
            Complex.exp (z n)) :
    Z.run.wordRatio π j (Z.setting.cubeSystem.cellNum j)
      ((C.refine (L ^ (Z.setting.K - q - j))
        (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)).cast e) =
      Complex.exp (LoopFunctional.flatExponent
        (rg.stepMass Z.setting.K Z.gbar (j + 1) π.character)
        (rg.stepCorner Z.setting.K Z.gbar (j + 1) π.character)
        ((C.refine (L ^ (Z.setting.K - q - j))
          (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)).cast e) + (z (j + 1) - z j)) := by
  have hb := rg.ensembleStepFactor_ne_zero Z.setting.K q Z.gbar (Ensemble.singleLoop C π) j
  refine Z.wordRatio_eq_exp_of_loopWord π hk _ hb ?_ ?_ <;>
    simp only [ParameterConstants.ChainRun.loopWord, Z.setting.loopObservable_refine π hq hj C e]
  · exact h j le_rfl ((Nat.le_succ j).trans hk.ge)
  · refine (h (j + 1) (Nat.le_succ j) hk.ge).trans ?_
    rw [rg.ensembleStepFactor_succ, Ensemble.loops_singleLoop, List.map_singleton,
      List.prod_singleton, rg.stepFactor_eq_exp_flatExponent hj, LoopFunctional.flatExponent_cast]

end CoreLean.WilsonLoop
