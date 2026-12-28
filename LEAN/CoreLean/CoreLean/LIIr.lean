module

public import CoreLean.P3B27c
public import CoreLean.LIIm
public import CoreLean.LIIp
public import CoreLean.LIIq

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIr: `W(𝐔^k) = k̄W(𝐔)k⁻¹` at a complex configuration

For `𝐔 = e^{ia₀A'}U` on a support with the collar, `U` small and `G`-valued, `A'` small in `𝔤^c`, and `k` with values
in `G`: `W_{𝐔^k}(y, x) = k̄(x)W_𝐔(y, x)k(x)⁻¹`. Both sides are holomorphic in `A''` on the box `a(x)‖A''(b)‖ < 2Lα₁`
(`supported_W_analyticAt`, the left side through `𝐔^k = e^{ia₀Ad_kA''}U^k`, `supportGauge_supportMove`); at its real
points `e^{ia₀A''}U` has the transport data (`supportMove_axialData`) and the identity is `W_supportGauge`; so it holds
on the box (`extend_real_identity_weighted`), which contains `A'` (`vbs_le_of_layers`).
* `W_supportGauge_complex`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)

open Classical in
/-- **`W(𝐔^k) = k̄W(𝐔)k⁻¹` at a complex configuration.** -/
theorem W_supportGauge_complex (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hComplex : G.carrier ≤ G.complexified) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → 2 ≤ T.mT → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : SupportedConfig T W N), (∀ b, U b ∈ G.carrier) →
      ∀ (k : Fine[T] → GLN), (∀ x, k x ∈ G.carrier) →
      ∀ (A' : supportBondSet T W → Mat), (∀ b, A' b ∈ G.lieC) →
      ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c → (T.L : ℝ) ^ 2 * α₁ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq (supportedConfigValue T W U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      ∀ x, blockChainTransport T (supportedConfigValue T W (supportGauge (supportMove U A') k)) x =
        blockConst T k x * blockChainTransport T (supportedConfigValue T W (supportMove U A')) x * (k x)⁻¹ := by
  obtain ⟨cWa, hcWa, hWa⟩ := supported_W_analyticAt G hG hGc h hh
  obtain ⟨cAx, hcAx, hAx⟩ := supportMove_axialData G hGc h hh
  refine ⟨min cWa cAx / 2, by positivity, ?_⟩
  intro T hTh hmT W hW hRM U hUG k hk A' hA'l α₀ α₁ hα₀ hα₁ hα₀c hα₁c hPl hA x
  have hmin1 : min cWa cAx ≤ cWa := min_le_left _ _
  have hmin2 : min cWa cAx ≤ cAx := min_le_right _ _
  have hRM1 : 1 ≤ T.R * T.L ^ T.mM := by have := T.Lpos; omega
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hLL : (T.L : ℝ) ≤ (T.L : ℝ) ^ 2 := by nlinarith
  set r : ℝ := 2 * T.L * α₁ with hrdef
  have hr : 0 < r := by positivity
  have hrW : (T.L : ℝ) * r ≤ cWa := by
    have : (T.L : ℝ) * r = 2 * ((T.L : ℝ) ^ 2 * α₁) := by rw [hrdef]; ring
    rw [this]; linarith
  have hrA : r ≤ cAx := by
    have : r ≤ 2 * ((T.L : ℝ) ^ 2 * α₁) := by
      rw [hrdef]; nlinarith
    linarith
  have hα₀W : (T.L : ℝ) ^ 2 * α₀ ≤ cWa := by linarith [half_le_self (le_min hcWa.le hcAx.le)]
  have hα₀A : (T.L : ℝ) ^ 2 * α₀ ≤ cAx := by linarith [half_le_self (le_min hcWa.le hcAx.le)]
  let w : supportBondSet T W → ℝ := fun b => vectorBlockSpacing T b.val.2
  have hw : ∀ b, 0 ≤ w b := fun b => (vectorBlockSpacing_pos T _).le
  -- the box and the layers
  have hbox_layers : ∀ X : supportBondSet T W → Mat, (∀ b, w b * ‖X b‖ < r) →
      ∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) → sp T.L T.k i * ‖X b‖ ≤ r :=
    fun X hX i b hb => (mul_le_mul_of_nonneg_right (sp_le_vbs_of_mem T hb) (norm_nonneg _)).trans (hX b).le
  have hA'box : ∀ b, w b * ‖A' b‖ < r := fun b => by
    have := vbs_le_of_layers T hRM1 hA b
    have : (T.L : ℝ) * α₁ < r := by rw [hrdef]; nlinarith
    linarith
  -- the transformed field
  set Uk := supportGauge U k with hUkdef
  have hUkG : ∀ b, Uk b ∈ G.carrier := fun b => by
    rw [hUkdef, supportGauge_apply]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hk _) (hUG b)) (G.carrier.inv_mem (hk _))
  have hPlk : ∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
      hs ((plaq (supportedConfigValue T W Uk) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2 :=
    fun i μ ν x hμν hP => by
      rw [hUkdef, supportGauge_plaq_hs T inter_subset_right U k hP (hk x)]
      exact hPl i μ ν x hμν hP
  have hSCP : SupportedChartPlaquettes T W U α₀ := fun j _ μ ν x hμν hP =>
    hPl j μ ν x hμν (by rw [inter_comm]; exact hP)
  -- the two sides
  let F : (supportBondSet T W → Mat) → Mat := fun X =>
    ((blockChainTransport T (supportedConfigValue T W (supportMove Uk (adK T k X))) x : GLN) : Mat)
  let H : (supportBondSet T W → Mat) → Mat := fun X =>
    ((blockConst T k x : GLN) : Mat) * ((blockChainTransport T (supportedConfigValue T W (supportMove U X)) x : GLN) : Mat) *
      (((k x)⁻¹ : GLN) : Mat)
  have hF : ∀ X : supportBondSet T W → Mat, (∀ b, w b * ‖X b‖ < r) → (∀ b, X b ∈ G.lieC) → AnalyticAt ℂ F X := by
    intro X hX hXl
    have hXk : ∀ b, adK T k X b ∈ G.lieC := fun b => GaugeGroup.Ad_mem_lieC hG (hComplex (hk _)) (hXl b)
    have hXkb : ∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
        sp T.L T.k i * ‖adK T k X b‖ ≤ r := fun i b hb => by
      rw [adK, GaugeGroup.opNorm_Ad (hk _)]; exact hbox_layers X hX i b hb
    have h1 := hWa T hTh hmT W hW hRM Uk hUkG (adK T k X) hXk α₀ r hα₀ hr hα₀W hrW hPlk hXkb x
    exact h1.comp_of_eq (adK_analyticAt T k X) rfl
  have hH : ∀ X : supportBondSet T W → Mat, (∀ b, w b * ‖X b‖ < r) → (∀ b, X b ∈ G.lieC) → AnalyticAt ℂ H X := by
    intro X hX hXl
    have h1 := hWa T hTh hmT W hW hRM U hUG X hXl α₀ r hα₀ hr hα₀W hrW hPl (hbox_layers X hX) x
    exact (analyticAt_const.mul h1).mul analyticAt_const
  have hReal : ∀ X : supportBondSet T W → Mat, (∀ b, w b * ‖X b‖ < r) → (∀ b, X b ∈ G.lie) → F X = H X := by
    intro X hX hXl
    have hext : ∀ μ y, vectorBlockSpacing T y * ‖extForm T W X μ y‖ ≤ cAx := by
      intro μ y
      unfold extForm
      split_ifs with hb
      · exact (hX ⟨(μ, y), hb⟩).le.trans hrA
      · rw [norm_zero, mul_zero]; exact hcAx.le
    have hXax := hAx T hTh hRM W hW U hUG X hXl α₀ hα₀ hα₀A hSCP hext
    have h1 := W_supportGauge T hRM W hW (supportMove U X) hXax k (fun y _ => hk y) x
    rw [supportGauge_supportMove] at h1
    simp only [F, H]
    rw [h1, Units.val_mul, Units.val_mul]
  have hFH := extend_real_identity_weighted hG hGc w hw hr F H hF hH hReal A' hA'box hA'l
  apply Units.ext
  rw [supportGauge_supportMove]
  refine hFH.trans ?_
  simp only [H, Units.val_mul]

end RetainedSmallField
end CoreLean

end
