module

public import CoreLean.RetainedSupportPhysicalTheorems
public import CoreLean.RetainedPlaquetteFieldsLandau

@[expose] public section

/-! The continued Landau and critical theorems in the original field units. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  BlockFormDirichlet PairConcrete SFBounds SupportCont
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

private theorem continued_norm_rescale {C α ε B : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε) (hB : 0 ≤ B) :
    B * (C * α + ε) ≤ (C * B) * (α + ε) := by
  calc
    _ ≤ B * (C * (α + ε)) := mul_le_mul_of_nonneg_left
      (by rw [mul_add]; exact add_le_add le_rfl (le_mul_of_one_le_left hε hC)) hB
    _ = _ := by ring

private theorem continued_landau_norm_rescale (hG : G.LieInput) (Ω : Set (Torus[S])) (U₀ U : Cfg[S])
    {C α δ B : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (h : RetainedPlaquetteLandauSupportedAt hG Ω U₀ U (C * α + δ) B) :
    RetainedPlaquetteLandauSupportedAt hG Ω U₀ U (α + δ) (C * B) := by
  obtain ⟨u,A,hu,hFix,hAdm,hA,hOff,hMove,hGauge,hBound,hRows⟩ := h
  refine ⟨u,A,hu,hFix,hAdm,hA,hOff,hMove,hGauge,?_,hRows⟩
  intro j hj i x hx hW a
  obtain ⟨p,q,s,t⟩ := hBound j hj i x hx hW
  have hR := continued_norm_rescale (α := α) hC hδ hB
  exact ⟨p.trans hR,fun ν => (q ν).trans hR,s.trans hR,t.trans hR⟩

private theorem continued_critical_norm_rescale (hG : G.LieInput) (Ω : Set (Torus[S])) (U : Cfg[S])
    {C α a₄ B_H C₆ a₅ a₅' B₅ : ℝ} (hC : 1 ≤ C) (hα : 0 ≤ α) (hB : 0 ≤ B₅) (ha : a₅' ≤ a₅)
    (h : RetainedPlaquetteCriticalSupportedAt hG Ω U (C * α) a₄ B_H C₆ a₅ B₅) :
    RetainedPlaquetteCriticalSupportedAt hG Ω U α a₄ B_H C₆ a₅' (C * B₅) := by
  obtain ⟨hSmall,hLift,D,F₀,F₁,hFixed,hA,hBwd,hZero⟩ := h
  refine ⟨(le_mul_of_one_le_left hα hC).trans hSmall,hLift,D,F₀,F₁,hFixed,?_,?_,hZero⟩
  · intro v hv hν
    obtain ⟨hEq,hP,hReal,hGauge,hRows,hCrit,hBound⟩ := hA v hv (hν.trans ha)
    have hν₀ := retainedLinearisingLayerNorm_nonneg Ω (fun _ => 1) (fun _ => zero_le_one) v
    exact ⟨hEq,hP,hReal,hGauge,hRows,hCrit,hBound.trans (continued_norm_rescale hC hν₀ hB)⟩
  · intro A hP hReal hGauge hN hCrit
    exact hBwd A hP hReal hGauge (hN.trans ha) hCrit

/-- The Landau and critical conclusions at the original regularity
coefficient of the continued field. The same grid is used throughout. -/
def RetainedSupportGaugeCriticalAtRawScale (hG : G.LieInput)
    (L m₁ R₁ R₂ : ℕ) (ρ : ℝ) : Prop :=
  ∃ c₅ B₂ a₄ B_H C₆ a₅ B₅ : ℝ,
    0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      max ρ (6 * (L : ℝ) * R₁ * (L : ℝ)^m₁) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      10 * S.L ^ m₁ < S.L ^ S.mT →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    R₁ ≤ T.R ∧
    ∀ (W : Set (Torus[S])) (Z : Set (Fine[S])), RetainedSupportWideCollar T m₁ R₂ W →
      RetainedSupportGrid T W → RetainedBaseNeighbourhood S m₁ R₁ W Z →
    ∀ (U₀ : Cfg[S]) (α : ℝ), 0 < α →
      (∀ i x, BondOf Z i x → U₀ i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U₀ α →
    let U₀' := retainedBaseGaugeExtension (S := S) Z U₀
    (∀ (U : Cfg[S]) (δ : ℝ), 0 ≤ δ →
      (∀ i x, BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
      (∀ i x, BondOf Z i x → ¬ BondOf (T.ef ⁻¹' W) i x → U i x = U₀ i x) →
      let U' := retainedBaseGaugeExtension (S := S) Z U
      InAxialGauge T .mean U₀' U' →
      (∀ c : retainedLayerBonds T W, ‖((layerData T U' c.val * (layerData T U₀' c.val)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) →
      ((L : ℝ)^m₁ + 1) * α + δ ≤ c₅ → RetainedPlaquetteLandauSupportedAt (S := T) hG W U₀' U' (α + δ) B₂) ∧
    (((L : ℝ)^m₁ + 1) * α ≤ a₅ → RetainedPlaquetteCriticalSupportedAt (S := T) hG W U₀' α a₄ B_H C₆ a₅ B₅)

theorem retained_support_gauge_critical_at_raw_scale (hG : G.LieInput)
    (L m₁ R₁ R₂ : ℕ) (hL : 0 < L) (ρ cBox BBox : ℝ) (hcBox : 0 < cBox)
    (h : RetainedSupportContinuedGaugeCriticalTheorem hG L m₁ R₁ R₂ ρ cBox BBox) :
    RetainedSupportGaugeCriticalAtRawScale hG L m₁ R₁ R₂ ρ := by
  obtain ⟨c₅,B₂,a₄,B_H,C₆,a₅,B₅,hc₅,hB₂,ha₄,hBH,hC₆,ha₅,hB₅,hAt⟩ := h
  let C := retainedPlaquetteCoefficient L R₁ BBox
  let b := (20 * (L : ℝ) + 3 * R₁) * (L : ℝ)^m₁ * (L : ℝ)^3
  let c₅' := min (c₅ / C) (cBox / b)
  let a₅' := min (a₅ / C) (cBox / b)
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hb : 0 < b := by dsimp only [b]; positivity
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hCp' := hCp.le
  refine ⟨c₅',C*B₂,a₄,B_H,C₆,a₅',C*B₅,
    lt_min (div_pos hc₅ hCp) (div_pos hcBox hb),mul_nonneg hCp' hB₂,ha₄,hBH,hC₆,lt_min (div_pos ha₅ hCp) (div_pos hcBox hb),mul_nonneg hCp' hB₅,?_⟩
  intro S hSL hm hSep hTor T
  obtain ⟨hR,hAt⟩ := hAt S hSL hm hSep hTor
  refine ⟨hR,?_⟩
  intro W Z hW hGrid hZ U₀ α hα hU₀ hBase U₀'
  have hαC : α ≤ C * α := le_mul_of_one_le_left hα.le hC
  have hαBound : α ≤ ((L : ℝ)^m₁ + 1) * α := by
    apply le_mul_of_one_le_left hα.le
    exact le_add_of_nonneg_left (pow_nonneg hLp.le _)
  constructor
  · intro U δ hδ hU hBaseU hOff U' hAx hRows hSmall
    have hBox : b * α ≤ cBox := by
      rw [mul_comm]
      exact (le_div_iff₀ hb).1 ((hαBound.trans (le_add_of_nonneg_right hδ)).trans (hSmall.trans (min_le_right _ _)))
    have hCut : ((L : ℝ)^m₁ + 1) * (C * α) + δ ≤ c₅ := by
      have hc := (le_div_iff₀ hCp).1 (hSmall.trans (min_le_left _ _))
      calc
        _ ≤ ((L : ℝ)^m₁ + 1) * (C * α) + C * δ :=
          add_le_add le_rfl (le_mul_of_one_le_left hδ hC)
        _ = (((L : ℝ)^m₁ + 1) * α + δ) * C := by ring
        _ ≤ _ := hc
    have hLand := (hAt W Z hW hGrid hZ U₀ α hα hBox hU₀ hBase).2.1
    exact continued_landau_norm_rescale (S := T) hG W U₀' U' hC hδ hB₂
      (hLand U δ hδ hU (plaquette_base_bounds_mono hG Z U hαC hBaseU) hOff hAx hRows hCut)
  · intro hSmall
    have hBox : b * α ≤ cBox := by
      rw [mul_comm]
      exact (le_div_iff₀ hb).1 (hαBound.trans (hSmall.trans (min_le_right _ _)))
    have hCut : ((L : ℝ)^m₁ + 1) * (C * α) ≤ a₅ := by
      rw [mul_left_comm _ C,mul_comm C]
      exact (le_div_iff₀ hCp).1 (hSmall.trans (min_le_left _ _))
    have hSmall' : a₅' ≤ a₅ := (min_le_left _ _).trans (div_le_self ha₅.le hC)
    have hCrit : RetainedPlaquetteCriticalSupportedAt (S := T) hG W U₀' (C*α) a₄ B_H C₆ a₅ B₅ :=
      (hAt W Z hW hGrid hZ U₀ α hα hBox hU₀ hBase).2.2 hCut
    exact continued_critical_norm_rescale (S := T) hG W U₀' hC hα.le hB₅ hSmall' hCrit

end

end CoreLean.RetainedVariational
