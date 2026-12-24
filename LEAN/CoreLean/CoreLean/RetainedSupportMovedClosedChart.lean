module

public import CoreLean.RetainedSupportMovedMinimiserUniform

@[expose] public section

/-! Keep a closed data ball strictly inside the checked inner chart. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal BlockFormDirichlet SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "Lie[" T "," hG "]" => lieForms (n := SequenceAverages.N0 T) hG
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The inner chart and the moved-data regularity on the closed
prescribed ball at the same data scales as the continued theorem. -/
def RetainedSupportMovedClosedChartAtScales (hG : G.LieInput) (L m₁ R₁ R₂ : ℕ)
    (aV0 aV1 C_d C_d' βb δMax : ℝ) (Q : RetainedSupportInnerChartProperty hG) : Prop :=
    ∃ aClosed r Cmm B₆ B₆' δ ϱ : ℝ,
      0 < aClosed ∧ aClosed ≤ aV1 ∧ 0 < r ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧ B₆ ≤ Cmm ∧ 0 < δ ∧ δ ≤ δMax ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L * R₂ * S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R →
      ϱ ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 10*S.L^S.mM < S.L^S.mT →
    ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let Ω := retainedSupportInner S m₁ R₁ W
    let Wf := S.ef ⁻¹' W
    ∀ ε : ℝ, 0 ≤ ε → C_d' * ε ≤ aClosed →
    ∀ (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N),
      (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε →
      SupportedMinimalField T hG Wf aV0 V₀ U₀ →
      let U := supportedConfigValue T Wf U₀
      C_d * ε < r ∧
      ∃ (hΩ : T.IsWide Ω) (D : Forms[T] → retainedLayerBonds T Ω → Mat) (F₀ : Lie[T,hG] → Forms[T]),
        RetainedSupportMovedMinimiserAt (S := T) hG Wf Ω hΩ U V₀ D F₀ r aV0 Cmm ∧
        RetainedSupportedInnerBackgroundAt (S := T) hG Ω U V₀ D F₀ r δ βb B₆ B₆' ∧ Q T Ω U V₀ D F₀ r ∧
        (∀ B : LBond T → Mat, ‖B‖ ≤ C_d * ε → (∀ c, B c ∈ G.lie) →
          (∀ c, retainedBackgroundMovedData V₀ B c ∈ G.carrier) ∧
          SupportedRegularData T Wf (retainedBackgroundMovedData V₀ B) (C_d' * ε))

/-- Every datum in the smaller closed ball lies in the actual open
moved-minimiser chart. Real data retain the bound at their own scale. -/
theorem retained_support_moved_closed_chart (hG : G.LieInput) {L m₁ R₁ R₂ : ℕ}
    {aV0 aV1 B₃ C_d C_d' βb δMax : ℝ} (hR₂ : 2 * L ≤ R₂) (hC_d : 0 < C_d) (hC_d' : 0 < C_d')
    (Q : RetainedSupportInnerChartProperty hG)
    (hDataMove : RetainedSupportMovedDataRegularAtScales G L C_d C_d')
    (h : RetainedSupportMovedMinimiserUniformTheoremWith hG L m₁ R₁ R₂ aV0 aV1 B₃ C_d C_d' βb δMax Q) :
    RetainedSupportMovedClosedChartAtScales hG L m₁ R₁ R₂ aV0 aV1 C_d C_d' βb δMax Q := by
  obtain ⟨rData,hrData,hMoveData⟩ := hDataMove
  obtain ⟨a,Cmm,B₆,B₆',δ,ϱ,ha,haV,hB₆,hB₆',hCmm,hδ,hδMax,hAt⟩ := h
  let ε₀ := a / C_d'
  let r := C_d * ε₀
  have hε₀ : 0 < ε₀ := div_pos ha hC_d'
  have hCalc : C_d' * ε₀ = a := by
    dsimp only [ε₀]
    field_simp
  let aClosed := min (a / 2) (C_d' * rData)
  refine ⟨aClosed,r,Cmm,B₆,B₆',δ,ϱ,lt_min (half_pos ha) (mul_pos hC_d' hrData),
    (min_le_left _ _).trans ((half_le_self ha.le).trans haV),
    mul_pos hC_d hε₀,hB₆,hB₆',hCmm,hδ,hδMax,?_⟩
  intro S hSL hm hMesh hR hSep hTor W hW T Ω Wf ε hε hCut V₀ U₀ hV₀ hData hMin U
  have hSmall : ε < ε₀ := (lt_div_iff₀ hC_d').2 (by
    rw [mul_comm]
    exact (hCut.trans (min_le_left _ _)).trans_lt (half_lt_self ha))
  have hData₀ : SupportedRegularData T Wf V₀ ε₀ :=
    fun j i k x hp hCorners => (hData j i k x hp hCorners).trans hSmall.le
  obtain ⟨hΩ,D,F₀,hMove,hInner,_,hExtra⟩ :=
    hAt S hSL hm hMesh hR hSep hTor W hW ε₀ hε₀.le hCalc.le V₀ U₀ hV₀ hData₀ hMin
  have hW' : T.IsWide W := by
    have hSub : Ω ⊆ W := retained_support_inner_subset S m₁ R₁ W
    rcases hΩ with h | h
    · exact Or.inl (Set.eq_univ_of_forall fun x => hSub (show x ∈ retainedSupportInner S m₁ R₁ W by
        rw [h]; exact Set.mem_univ x))
    · exact Or.inr fun x hx => hSub (h x hx)
  have hTR : R₂ ≤ T.R := retained_background_reblocked_separation S hm hMesh
  have hR₂T : 2 * T.L ≤ R₂ := by change 2 * S.L ≤ R₂; rwa [hSL]
  have hRM : 2 * T.L ≤ T.R * T.L ^ T.mM :=
    (hR₂T.trans hTR).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hεData : ε ≤ rData := le_of_mul_le_mul_left (hCut.trans (min_le_right _ _)) hC_d'
  exact ⟨mul_lt_mul_of_pos_left hSmall hC_d,hΩ,D,F₀,hMove,hInner,hExtra,
    hMoveData T hSL hRM W hW' V₀ ε hε hεData hData hV₀⟩

end

end CoreLean.RetainedVariational
