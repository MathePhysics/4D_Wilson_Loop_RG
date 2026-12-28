module

public import CoreLean.LASpaceLayer
public import CoreLean.LANormDefs
public import CoreLean.LAPairDef

@[expose] public section

/-! # The transported function of a chart is at most three times the function

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": the transports `T` of the critical
pair satisfy `‖Ad_{T(x)}^{±1}Z‖ ⩽ 3‖Z‖` (`lem:layer-pair`(i), `layerPair_i`), so `‖gA^T‖ ⩽ 3‖gA‖`, and the smallness
conditions on `gA^T` of the fourth term follow from the same conditions on `3‖gA‖`.
* `norm_transA_le`: `‖gA^T‖ ⩽ 3‖gA‖` for transports with `‖Ad_{T(x)}Z‖ ⩽ 3‖Z‖`.
* `chart_Ad_bound`: the bound for the chart of a datum of `SpaceChoice` (the restrictions of its representative satisfy
  the hypotheses of `lem:layer-pair`, `rep_layer_hyps_S`).
* `small_mono_one`, `small_mono_two`, `small_mono_three`: the three expressions of the smallness conditions are monotone
  in the size of the function.
* `norm_transA_le`, `chart_Ad_bound`, `small_mono_one`, `small_mono_two`, `small_mono_three`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **`‖gA^T‖ ⩽ 3‖gA‖`** for transports with `‖Ad_{T(x)}Z‖ ⩽ 3‖Z‖`. -/
theorem norm_transA_le (S : SeqDom) (n : ℕ) {Tr : Site (SequenceAverages.N0 S) → Matˣ}
    (hT : ∀ x (Z : Mat), ‖Ad (Tr x) Z‖ ≤ 3 * ‖Z‖) (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    gFormNorm S n g (transA S n Tr A) ≤ 3 * gFormNorm S n g A := by
  unfold gFormNorm
  have h3 : (0 : ℝ) ≤ 3 * ‖(g : ℂ) • A‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h3).2 fun μ => (pi_norm_le_iff_of_nonneg h3).2 fun y => ?_
  have e : ((g : ℂ) • transA S n Tr A) μ y = Ad ((Tr ∘ SFCov.ups (hS S) S.mT S.k n) y) (((g : ℂ) • A) μ y) := by
    show (g : ℂ) • Ad _ (A μ y) = Ad _ ((g : ℂ) • A μ y)
    rw [Ad_smul]
  rw [e]
  refine (hT _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (norm_le_pi_norm (((g : ℂ) • A) μ) y).trans (norm_le_pi_norm ((g : ℂ) • A) μ)

/-- **The transports of the chart of a datum of `SpaceChoice` satisfy `‖Ad_{T(x)}^{±1}Z‖ ⩽ 3‖Z‖`.** -/
theorem chart_Ad_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ ct : ℝ, 0 < ct ∧ ∀ (S : SeqDom) (n : ℕ) (Q : RetainedSmallField.PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → (hn : n < S.k) → S.Ω (n + 2) = ∅ → (h27 : 27 ≤ S.R) →
      (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) Y →
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ ct →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z), Y ⊆ Z →
    ∀ c : SpaceChoice hG S n Q hn hmc h27 Y q α₀ α₁, ∀ x (W : Mat),
      ‖Ad (c.chart.transport x) W‖ ≤ 3 * ‖W‖ ∧ ‖Ad (c.chart.transport x)⁻¹ W‖ ≤ 3 * ‖W‖ := by
  obtain ⟨cdl₀, Cdl₀, hcdl₀, hCdl₀, hLP⟩ := RetainedSmallField.layerPair_i G hG hGc hconn R₀ P₀ hP₀
  set cdl : ℝ := min cdl₀ (1 / (8 * Cdl₀)) with hcdl
  have hcdl0 : 0 < cdl := lt_min hcdl₀ (by positivity)
  have hprod : Cdl₀ * cdl ≤ 1 / 8 := by
    have h1 : cdl ≤ 1 / (8 * Cdl₀) := min_le_right _ _
    have h2 : Cdl₀ * cdl ≤ Cdl₀ * (1 / (8 * Cdl₀)) := mul_le_mul_of_nonneg_left h1 hCdl₀.le
    have h3 : Cdl₀ * (1 / (8 * Cdl₀)) = 1 / 8 := by field_simp
    linarith only [h2, h3]
  refine ⟨cdl, hcdl0, ?_⟩
  intro S n Q hSL hSame hϱ hn hΩ2 h27 hmc hM Y hY α₀ α₁ hα₀ hα₁ hsmall Z q hYZ c x W
  obtain ⟨hUG, hA'l, hPl, hA0, hrep⟩ := RetainedSmallField.rep_layer_hyps_S S Q n hn hmc h27 hYZ hα₀.le c.rep
  obtain ⟨-, hall⟩ := hLP cdl Cdl₀ hcdl0 (min_le_left _ _) le_rfl hprod S n Q hSL hSame hϱ hn hΩ2 h27 hmc hM Y hY Y
    (RetainedSmallField.layerSupport_self _ Y) α₀ α₁ hα₀ hα₁ hsmall _ _ _ hUG hA'l (funext fun b => (hrep b).symm) hPl hA0
  obtain ⟨-, -, -, -, -, hAd, -⟩ := hall c.chart
  exact hAd x W

/-- **The first smallness expression is monotone.** -/
theorem small_mono_one {a e x y : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hxy : x ≤ y) : e * (a * x) ≤ e * (a * y) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy ha) he

/-- **The second smallness expression is monotone.** -/
theorem small_mono_two {a c e x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e) (hx : 0 ≤ x) (hxy : x ≤ y) :
    e * (c * (a * x) ^ (2 : ℕ)) ≤ e * (c * (a * y) ^ (2 : ℕ)) := by
  have h1 : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have h0 : 0 ≤ a * x := mul_nonneg ha hx
  have h2 : (a * x) ^ (2 : ℕ) ≤ (a * y) ^ (2 : ℕ) := pow_le_pow_left₀ h0 h1 2
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hc) he

/-- **The third smallness expression is monotone.** -/
theorem small_mono_three {P a b c e x y : ℝ} (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    e * (P * (a * x + b * (c * (a * x) ^ (2 : ℕ)))) ≤ e * (P * (a * y + b * (c * (a * y) ^ (2 : ℕ)))) := by
  have h1 : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have h0 : 0 ≤ a * x := mul_nonneg ha hx
  have h2 : (a * x) ^ (2 : ℕ) ≤ (a * y) ^ (2 : ℕ) := pow_le_pow_left₀ h0 h1 2
  have h3 : b * (c * (a * x) ^ (2 : ℕ)) ≤ b * (c * (a * y) ^ (2 : ℕ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hc) hb
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h1 h3) hP) he

end RetainedUnit
end CoreLean
