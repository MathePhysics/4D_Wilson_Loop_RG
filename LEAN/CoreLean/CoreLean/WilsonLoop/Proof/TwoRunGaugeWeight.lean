module

public import CoreLean.WilsonLoop.Core.GaugeFixingWeight
import CoreLean.WilsonLoop.Core.DeviationBlockBounds
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSub
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.LogIntegralExp

/-!
# Change of the coupling in the normalised weight of the gauge fixing

Two runs have different couplings `g_A`, `g_B` at the same scale.  The normalised weight of the
gauge fixing (Core, `def:gauge-fixing`)
`z(g, ε)^{-(L⁴-1)#𝖯} χ_Ax(𝖯, V) exp(-𝐆(𝖯, V)/g²)` has the same support for both, namely the set
where the transports of the blocks are within `ε` of `id`, and `0 ≤ 1 - re tr v ≤ ε²/2` there.  So
the change of the coupling changes the weight by a relative error, which is small with
`m ε² |g_B^{-2} - g_A^{-2}|`, `m = (L⁴-1)#𝖯`.  This is the bound `|g_B - g_A| ≤ C D_j g_A` of the
normalised gauge densities in the proof of `eq:excess-tests` of the Supplement
(`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `sec:two-run-density-operation`).  The change
of `log z_j` alone is the last scalar cost before `eq:gauge-exp-change`.

## Main statements

* `gaugeNormalisation_of_nonpos` gives zero for nonpositive thresholds.
* `CoreLean.WilsonLoop.abs_log_gaugeNormalisation_sub_le`:
  `|log z(g', ε) - log z(g, ε)| ≤ ε²/2 |g'^{-2} - g^{-2}|`.
* `CoreLean.WilsonLoop.TransportRule.abs_gaugeFixingWeight_sub_le`: the two weights differ by at
  most `e^D - 1` times the weight at `g`, for `D = m ε² |g'^{-2} - g^{-2}|`.
* `CoreLean.WilsonLoop.TransportRule.abs_gaugeFixingWeight_sub_le_two_mul`: at most `2 D` times the
  weight at `g`, for `D ≤ 1`.

## Implementation notes

* The configuration, the transports, the points and the threshold `ε` are the same on both sides.
  The change of the references of the two runs is a separate estimate.
* The Supplement differentiates the normalising integral on its fixed support.  Here the integrands
  are compared pointwise, which gives the constant `1/2` and needs no condition on the couplings.
* The bounds are relative to the weight itself, so they also hold where the cutoff vanishes, and
  they can be integrated against any nonnegative function.
-/

public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The normalisation -/

/-- **`1 - re tr v ≤ ε²/2` for `‖v - id‖ < ε`**, by `1 - re tr v = |v - id|²/2` (Core,
`eq:plaquette-norm`) and `|X| ≤ ‖X‖`. -/
theorem one_sub_re_ntr_le_of_mem_gaugeBall {G : GaugeGroup N} {ε : ℝ} {v : G.carrier}
    (hv : v ∈ gaugeBall G ε) : 1 - (ntr ((v : GLN) : Mat)).re ≤ ε ^ 2 / 2 := by
  have h : hs (((v : GLN) : Mat) - 1) ≤ ε :=
    (hs_le_opNorm (NeZero.pos N) _).trans (mem_gaugeBall.1 hv).le
  rw [plaquette_norm (NeZero.pos N) _ (G.unitary _ v.2)]
  linarith only [pow_le_pow_left₀ (hs_nonneg _) h 2]

omit [NeZero N] in
/-- For `ε ≤ 0` the neighbourhood `{‖v - id‖ < ε}` in Core `def:gauge-fixing` is empty,
so `z(g, ε) = 0`. -/
theorem gaugeNormalisation_of_nonpos (G : GaugeGroup N) [CompactSpace G.carrier]
    (g : ℝ) {ε : ℝ} (hε : ε ≤ 0) :
    gaugeNormalisation G g ε = 0 := by
  have hball : gaugeBall G ε = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦
    (norm_nonneg _).not_gt ((mem_gaugeBall.1 hv).trans_le hε)
  rw [gaugeNormalisation_eq_integral, hball]
  simp

/-- **The change of `log z(g, ε)` with the coupling** (Supplement, before `eq:gauge-exp-change`:
"the change of `log z_j` costs `C ε_j² |δ_j|`"):
`|log z(g', ε) - log z(g, ε)| ≤ ε²/2 |g'^{-2} - g^{-2}|` for all real thresholds. -/
theorem abs_log_gaugeNormalisation_sub_le (G : GaugeGroup N) [CompactSpace G.carrier]
    (g g' ε : ℝ) :
    |Real.log (gaugeNormalisation G g' ε) - Real.log (gaugeNormalisation G g ε)| ≤
      ε ^ 2 / 2 * |1 / g' ^ 2 - 1 / g ^ 2| := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [gaugeNormalisation_of_nonpos G _ hε, gaugeNormalisation_of_nonpos G _ hε,
      sub_self, abs_zero]
    positivity
  have hball := measurableSet_gaugeBall G ε
  have : NeZero ((haar G).restrict (gaugeBall G ε)) :=
    ⟨fun h ↦ ((isOpen_gaugeBall G ε).measure_pos (haar G) ⟨1, one_mem_gaugeBall G hε⟩).ne'
      (Measure.restrict_eq_zero.1 h)⟩
  have hint (g : ℝ) := (integrable_indicator_iff hball).1
    (integrable_gaugeNormalisation_integrand G g ε)
  simp only [gaugeNormalisation_eq_integral, integral_indicator hball]
  refine abs_log_integral_exp_sub_le (hint g') (hint g) ?_
  filter_upwards [ae_restrict_mem hball] with v hv
  have h₀ : 0 ≤ 1 - (ntr ((v : GLN) : Mat)).re := sub_nonneg.2 (re_ntr_le_one v)
  rw [← sub_mul, abs_mul, abs_of_nonneg h₀, mul_comm, neg_sub_neg, abs_sub_comm]
  gcongr
  exact one_sub_re_ntr_le_of_mem_gaugeBall hv

/-! ### The weight -/

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales} (t : TransportRule G S)

/-- **`𝐆(𝖯, V) ≤ (L⁴-1)#𝖯 ε²/2` where the cutoff `χ_Ax(𝖯, V)` does not vanish** (Core,
`eq:gauge-fixing-function`). -/
theorem gaugeFixingFunction_le_of_axialCutoff_ne_zero {j : ℕ} {hj : j + 1 ≤ S.k} {ε : ℝ}
    {P : Finset (S.cells (j + 1) hj).Idx} {V : GField G (S.cellNum j)}
    (h : t.axialCutoff j hj ε P V ≠ 0) :
    t.gaugeFixingFunction j hj P V ≤ (((S.L ^ 4 - 1) * #P : ℕ) : ℝ) * (ε ^ 2 / 2) := by
  rw [← S.card_offCentrePoints, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun z hz ↦ one_sub_re_ntr_le_of_mem_gaugeBall
    (mem_gaugeBall.2 (t.axialCutoff_ne_zero_iff.1 h z hz))

variable [CompactSpace G.carrier]

omit [NeZero N] in
/-- The weight of the gauge fixing with its normalisation in the exponent (Core,
`def:gauge-fixing`): `χ_Ax(𝖯, V) exp(-((L⁴-1)#𝖯 log z(g, ε) + 𝐆(𝖯, V)/g²))`, for `ε > 0`. -/
theorem gaugeFixingWeight_eq_axialCutoff_mul_exp (j : ℕ) (hj : j + 1 ≤ S.k)
    (P : Finset (S.cells (j + 1) hj).Idx) (V : GField G (S.cellNum j)) (g : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    t.gaugeFixingWeight j hj g ε P V = t.axialCutoff j hj ε P V *
      Real.exp (-((((S.L ^ 4 - 1) * #P : ℕ) : ℝ) * Real.log (gaugeNormalisation G g ε) +
        1 / g ^ 2 * t.gaugeFixingFunction j hj P V)) := by
  rw [gaugeFixingWeight, neg_add, Real.exp_add, ← Real.log_pow, Real.exp_neg,
    Real.exp_log (pow_pos (gaugeNormalisation_pos G g hε) _), neg_mul, mul_left_comm]

/-- **The change of the normalised weight of the gauge fixing with the coupling**, relative to the
weight (Supplement, the proof of `eq:excess-tests`: "`|g_B - g_A| ≤ C D_j g_A` by differentiation
of the normalisation"): for `D = (L⁴-1)#𝖯 ε² |g'^{-2} - g^{-2}|`, the weights at `g'` and `g`
differ by at most `e^D - 1` times the weight at `g`.  The normalisation and the action contribute
`D/2` each. -/
theorem abs_gaugeFixingWeight_sub_le (j : ℕ) (hj : j + 1 ≤ S.k)
    (P : Finset (S.cells (j + 1) hj).Idx) (V : GField G (S.cellNum j)) (g g' ε D : ℝ)
    (hε : 0 < ε)
    (hD : D = (((S.L ^ 4 - 1) * #P : ℕ) : ℝ) * ε ^ 2 * |1 / g' ^ 2 - 1 / g ^ 2|) :
    |t.gaugeFixingWeight j hj g' ε P V - t.gaugeFixingWeight j hj g ε P V| ≤
      (Real.exp D - 1) * t.gaugeFixingWeight j hj g ε P V := by
  simp only [t.gaugeFixingWeight_eq_axialCutoff_mul_exp j hj P V _ hε]
  rcases eq_or_ne (t.axialCutoff j hj ε P V) 0 with h | h
  · simp [h]
  rw [← mul_sub, abs_mul, abs_of_nonneg (t.axialCutoff_nonneg j hj ε P V), mul_left_comm]
  refine mul_le_mul_of_nonneg_left (Real.abs_exp_sub_exp_le_of_abs_sub_le ?_)
    (t.axialCutoff_nonneg j hj ε P V)
  have hF := t.gaugeFixingFunction_le_of_axialCutoff_ne_zero h
  have hF₀ := t.gaugeFixingFunction_nonneg j hj P V
  set m : ℝ := (((S.L ^ 4 - 1) * #P : ℕ) : ℝ)
  set F := t.gaugeFixingFunction j hj P V
  have hz : |m * (Real.log (gaugeNormalisation G g' ε) - Real.log (gaugeNormalisation G g ε))| ≤
      m * (ε ^ 2 / 2 * |1 / g' ^ 2 - 1 / g ^ 2|) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ m)]
    gcongr
    exact abs_log_gaugeNormalisation_sub_le G g g' ε
  have hG : |(1 / g' ^ 2 - 1 / g ^ 2) * F| ≤ |1 / g' ^ 2 - 1 / g ^ 2| * (m * (ε ^ 2 / 2)) := by
    rw [abs_mul, abs_of_nonneg hF₀]
    gcongr
  rw [neg_sub_neg, abs_sub_comm, add_sub_add_comm, ← mul_sub, ← sub_mul]
  refine (abs_add_le _ _).trans ((add_le_add hz hG).trans_eq ?_)
  rw [hD]
  ring

/-- **The change of the normalised weight of the gauge fixing at a small cost** (Supplement, the
proof of `eq:excess-tests`: `|g_B - g_A| ≤ C D_j g_A`): if
`D = (L⁴-1)#𝖯 ε² |g'^{-2} - g^{-2}| ≤ 1`, the weights at `g'` and `g` differ by at most `2 D`
times the weight at `g`. -/
theorem abs_gaugeFixingWeight_sub_le_two_mul (j : ℕ) (hj : j + 1 ≤ S.k)
    (P : Finset (S.cells (j + 1) hj).Idx) (V : GField G (S.cellNum j)) (g g' ε D : ℝ)
    (hε : 0 < ε)
    (hD : D = (((S.L ^ 4 - 1) * #P : ℕ) : ℝ) * ε ^ 2 * |1 / g' ^ 2 - 1 / g ^ 2|)
    (hD₁ : D ≤ 1) :
    |t.gaugeFixingWeight j hj g' ε P V - t.gaugeFixingWeight j hj g ε P V| ≤
      2 * D * t.gaugeFixingWeight j hj g ε P V := by
  have hD₀ : 0 ≤ D := hD ▸ by positivity
  refine (t.abs_gaugeFixingWeight_sub_le j hj P V g g' ε D hε hD).trans
    (mul_le_mul_of_nonneg_right ?_ (t.gaugeFixingWeight_nonneg ..))
  have h := Real.abs_exp_sub_one_le ((abs_of_nonneg hD₀).trans_le hD₁)
  rw [abs_of_nonneg hD₀] at h
  exact (le_abs_self _).trans h

end TransportRule

end CoreLean.WilsonLoop
