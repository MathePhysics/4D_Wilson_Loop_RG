module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiWithDensity
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity

/-!
# The fields with small values, and the mass of the Haar measure in the chart

For a finite set of bonds and fields `B` with values in the Lie algebra `𝔤` of `G`, this file has
the set `{B | ∀ b, c ‖B(b)‖ < δ}` of the fields with small values, its volume, and the product of
the Haar measures in the exponential coordinates.

## Main statements

* `measurableSet_forall_norm_val_lt`: the fields with `c ‖B(b)‖ < δ` at every bond form a measurable
  set.
* `volume_forall_mul_norm_val_lt`: the volume of the fields with `g ‖B(b)‖ < δ` at every bond is
  `g^{-𝖽 #bonds}`, `𝖽 = dim 𝔤`, times a power of the volume of the ball `‖Y‖ < δ`.
* `withDensity_prod_haarDensity`: `∏_b σ(B(b)) dB(b)` is the product of the measures `chartHaar`.
* `chartHaar_univ_le_one`: the mass of `chartHaar`, the Haar measure of `G` read in the exponential
  chart on the ball `‖X‖ < log 2`, is at most one.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:haar-density`; `def:component-measure` for
  the use of the statements.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-- The fields with `c ‖B(b)‖ < δ` at every bond form a measurable set. -/
theorem measurableSet_forall_norm_val_lt (hG : G.LieInput) (ι : Type*) [Countable ι] (c δ : ℝ) :
    MeasurableSet {B : ι → LieSpace hG | ∀ b, c * ‖LieSpace.val (B b)‖ < δ} := by
  rw [Set.ofPred_forall]
  exact .iInter fun b ↦ measurableSet_lt (measurable_const.mul
    (LieSpace.continuous_val.measurable.comp (measurable_pi_apply b)).norm) measurable_const

/-- The volume of the fields with `g ‖B(b)‖ < δ` at every bond. -/
theorem volume_forall_mul_norm_val_lt {hG : G.LieInput} {ι : Type*} [Fintype ι] {g : ℝ} (hg : 0 < g)
    (δ : ℝ) : volume {B : ι → LieSpace hG | ∀ b, g * ‖LieSpace.val (B b)‖ < δ} =
      ENNReal.ofReal (g ^ (Module.finrank ℝ (LieSpace hG) * Fintype.card ι))⁻¹ *
        volume {Y : LieSpace hG | ‖LieSpace.val Y‖ < δ} ^ Fintype.card ι := by
  have h : {B : ι → LieSpace hG | ∀ b, g * ‖LieSpace.val (B b)‖ < δ} =
      Set.univ.pi fun _ ↦ g⁻¹ • {Y : LieSpace hG | ‖LieSpace.val Y‖ < δ} := by
    ext B
    rw [Set.mem_univ_pi]
    refine forall_congr' fun b ↦ ?_
    rw [Set.mem_inv_smul_set_iff₀ hg.ne', Set.mem_ofPred_eq, map_smul, norm_smul,
      Real.norm_of_nonneg hg.le]
  rw [h, volume_pi_pi, prod_const, card_univ, Measure.addHaar_smul, mul_pow,
    abs_of_pos (by positivity),
    ← ENNReal.ofReal_pow (by positivity), inv_pow, inv_pow, pow_mul]

variable [CompactSpace G.carrier]

/-- The density `∏_b σ(B'(b))` of the Haar measure in the exponential coordinates: the product
measure `∏_b σ(B'(b)) dB'(b)` is the product of the measures `chartHaar`. -/
theorem withDensity_prod_haarDensity (hG : G.LieInput) (ι : Type*) [Fintype ι] :
    ((volume : Measure (ι → LieSpace hG)).withDensity
      fun B ↦ ∏ b, ENNReal.ofReal (haarDensity hG (B b))) = Measure.pi fun _ ↦ chartHaar hG := by
  have h : (volume : Measure (LieSpace hG)).withDensity
      (fun x ↦ ENNReal.ofReal (haarDensity hG x)) = chartHaar hG := by
    rw [chartHaar_eq_withDensity, ← withDensity_indicator (measurableSet_chartBall hG)]
    congr 1
    funext x
    by_cases hx : x ∈ chartBall hG
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, haarDensity_eq_zero_of_notMem hG hx, ENNReal.ofReal_zero]
  rw [← h, Measure.pi_withDensity fun _ ↦ (measurable_haarDensity hG).ennreal_ofReal]
  rfl

theorem chartHaar_univ_le_one (hG : G.LieInput) : chartHaar hG Set.univ ≤ 1 := by
  rw [chartHaar_apply hG MeasurableSet.univ]
  exact prob_le_one

instance (hG : G.LieInput) : IsFiniteMeasure (chartHaar hG) :=
  ⟨(chartHaar_univ_le_one hG).trans_lt ENNReal.one_lt_top⟩

end WilsonLoop

end CoreLean
