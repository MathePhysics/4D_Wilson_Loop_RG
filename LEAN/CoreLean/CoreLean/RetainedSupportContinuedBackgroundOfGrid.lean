module

public import CoreLean.RetainedSupportContinuedBackgroundTheorem
public import CoreLean.RetainedSupportMovedMinimiserTheorem
public import CoreLean.RetainedSupportDataLocality

@[expose] public section

/-! The full-domain chart from the selected physical supported background. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  LatticePaths BlockFormDirichlet LayerBump SupportCont LatticeKappa BlockHolonomies SFBounds PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The identity extension preserves all plaquettes and full stars
whose links are read from its supplied neighbourhood. -/
theorem retained_base_gauge_extension_bounds (S : SeqDom) (hG : G.LieInput)
    (Z : Set (Fine[S])) (U : Cfg[S]) {a : ℝ}
    (h : RetainedBaseFieldBounds hG Z U a) :
    RetainedBaseFieldBounds hG Z (retainedBaseGaugeExtension Z U) a := by
  let V := retainedBaseGaugeExtension Z U
  have hLink (i : Fin 4) (x : Fine[S]) (hx : BondOf Z i x) : V i x = U i x := ite_eq_left hx
  intro j hj
  refine ⟨?_, ?_⟩
  · intro i k x hx
    have hp : PlaqIn Z i k x := ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
    have he := support_plaq_local S V U i k x fun b hb =>
      hLink b.1 b.2 ((supportPlaquetteLinks_inside S Z i k x).mpr hp hb)
    change hs ((plaq V i k x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
    rw [he]
    exact (h j hj).1 i k x hx
  · intro i x hx hy hStar
    have he := support_current_local S hG V U i x fun b hb =>
      hLink b.1 b.2 ((supportCurrentLinks_inside S Z i x).mpr hStar hb)
    change ‖current (a0 S : ℂ) hG V i x‖ ≤ _
    rw [he]
    exact (h j hj).2 i x hx hy hStar

omit [NeZero N] in
private theorem retained_base_gauge_extension_idem (S : SeqDom) (Z : Set (Fine[S])) (U : Cfg[S]) :
    retainedBaseGaugeExtension (S := S) Z (retainedBaseGaugeExtension (S := S) Z U) =
      retainedBaseGaugeExtension (S := S) Z U := by
  classical
  funext i x
  by_cases hx : x ∈ Z ∧ x + unit _ i ∈ Z
  · exact ite_eq_left hx
  · simp only [retainedBaseGaugeExtension, ite_eq_right hx]

/-- The common-grid background chart applies with the physical support
as Dirichlet domain and the supplied continuation as stencil region. -/
theorem retained_support_continued_charts_of_moved_background_grid (hG : G.LieInput)
    (L m₁ R₁ : ℕ) {βb : ℝ} (h : RetainedSupportedMovedBackgroundOnGridWithReconstruction hG L m₁ R₁ βb) :
    ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧
      ∀ (R₂ : ℕ), R₁ ≤ R₂ → 5 * L ≤ R₂ →
      ∀ (aV0 aV1 B₃ : ℝ), aV0 ≤ a → aV1 ≤ ε₀ →
        RetainedSupportContinuedBackgroundCharts hG L m₁ R₁ R₂ aV0 aV1 B₃ βb := by
  obtain ⟨a,ε₀,r,t,δ,B₆,B₆',ϱ,δMax,ha,hε₀,hr,ht,hδ,_,hB₆,hB₆',hAt⟩ := h
  refine ⟨a, ε₀, ha, hε₀, ?_⟩
  intro R₂ hR₁₂ hR₂ aV0 aV1 B₃ haV0 haV1
  refine ⟨r, t, δ, B₆, B₆', ϱ, hr, ht, hδ, hB₆, hB₆', ?_⟩
  intro S hSL hm hM hR hϱ hWalk T W Z hW hGrid hRegion U₀ hU₀ hBase F D₀ U V₀ ε hε hεa hV hVReg hUReg hUMin hUC
  have hR₂T : R₂ ≤ T.R := retained_background_reblocked_separation S hm hM
  have hR₂T' : 5 * T.L ≤ R₂ := by change 5 * S.L ≤ R₂; rwa [hSL]
  have hRM₂ : 2 * T.L ≤ T.R * T.L ^ T.mM :=
    ((show 2 * T.L ≤ 5 * T.L by omega).trans (hR₂T'.trans hR₂T)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hϱT : ϱ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have he := retained_plaquette_reblock_product S hm (retained_base_cells hm)
    change T.R * T.L ^ T.mM = S.R * S.L ^ S.mM at he
    rwa [he]
  have hTor : 16 ≤ ellT T.L T.mT := by
    have hP : 0 < S.L ^ S.mM := pow_pos S.Lpos _
    have h8 : 8 ≤ S.L ^ S.mT := by omega
    have h8' : (8 : ℝ) ≤ (S.L : ℝ)^S.mT := by exact_mod_cast h8
    change 16 ≤ 2 * (S.L : ℝ)^S.mT
    linarith only [h8']
  have hWalkT : 10 * T.L ^ m₁ < T.L ^ T.mT :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hWalk
  have hR₂₅ : 5 ≤ R₂ := (Nat.mul_le_mul_left 5 T.Lpos).trans hR₂T'
  have hWwide : T.IsWide W := by
    right
    rintro x ⟨y, hy, hxy⟩
    by_contra hx
    have hR : (5 : ℝ) ≤ R₂ := by exact_mod_cast (hR₂₅)
    have hM : 1 ≤ (T.L : ℝ)^m₁ := one_le_pow₀ (by exact_mod_cast T.Lpos)
    have hC := hR.trans (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) R₂) hM)
    exact (hW x hx y hy).not_ge (hxy.trans (mul_le_mul_of_nonneg_right hC (Lattices.sp_pos T.Lpos _).le))
  have hWcollar : SupportCollar T D₀ := retained_support_test_collar T m₁ R₂ hW (by omega)
  have hZ : D₀ ⊆ Z := retained_plaquette_neighbourhood_contains_support T m₁ R₁ W Z hRegion
  have hF : IsGField G F := retained_plaquette_extension_gauge T Z U₀ hU₀
  have hBaseF : RetainedBaseFieldBounds hG Z F a :=
    plaquette_base_bounds_mono hG Z F haV0 (retained_base_gauge_extension_bounds T hG Z U₀ hBase)
  have hV₀ (c : LBond T) (hc : c ∈ retainedLayerBonds T (T.ef '' D₀)) : V₀ c = layerData T F c :=
    ((supportSetting_restricted_data T D₀ hWcollar hRM₂ F c hc).symm.trans (hUMin.1 c hc)).symm
  have hData : RegularDataOn T W (layerData T F) ε := by
    have hReg := retained_support_layerData_regular_on_of_supported T W hWwide hRM₂ V₀ U hUMin.1 hVReg
    intro j i k x hp hCorners
    have hEq := retained_support_data_plaquette_eq T W hWwide hRM₂
      (layerData T F) (layerData T (supportedConfigValue T D₀ U)) (by
        intro c hc
        have h₀ := ef_initialFine T c
        have h₁ : T.ef (ynext T c.scale (initialFine T c) c.val.2.2) =
            T.bend c.scale c.val.2.1 c.val.2.2 := by rw [ef_ynext, ef_initialFine]; rfl
        have hRow : c ∈ retainedLayerBonds T (T.ef '' D₀) :=
          ⟨⟨_, (by change T.ef _ ∈ W; rw [h₀]; exact hc.1), h₀⟩,
            ⟨_, (by change T.ef _ ∈ W; rw [h₁]; exact hc.2), h₁⟩⟩
        exact (supportSetting_restricted_data T D₀ hWcollar hRM₂ F c hRow).symm)
      j i k x hp hCorners
    rw [hEq]
    exact hReg j i k x hp hCorners
  have hCanon : retainedBaseGaugeExtension (S := T) Z F = F :=
    retained_base_gauge_extension_idem T Z U₀
  have hPacket := hAt T hSL rfl (hR₁₂.trans hR₂T) hϱT hTor hWalkT W W Z
    hWwide hWwide Set.Subset.rfl hWcollar hWcollar hGrid hZ hRegion F V₀ ε hε (hεa.trans haV1) hF hBaseF
  have hRows : ∀ c ∈ retainedLayerBonds T (T.ef '' D₀),
      V₀ c = layerData T (retainedBaseGaugeExtension (S := T) Z F) c := by
    simpa only [hCanon] using hV₀
  have hReg : RegularDataOn T W (layerData T (retainedBaseGaugeExtension (S := T) Z F)) ε := by
    simpa only [hCanon] using hData
  have hCrit : SupportedCriticalField T hG D₀
      (restrictSupport T D₀ (retainedBaseGaugeExtension (S := T) Z F)) := by
    simpa only [hCanon] using hUC
  obtain ⟨D,F₀,hAtΩ,F₁,Ccf,_,hEq,_⟩ := hPacket hRows hReg hCrit
  refine ⟨D,F₀,F₁,?_,?_⟩
  · simpa only [hCanon] using hAtΩ
  · let IdentityAt (V : Cfg[T]) : Prop :=
      let J := current (aC T) hG V
      ∀ B : LBond T → Matrix (Fin N) (Fin N) ℂ,
        (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
        retainedSupportedComparisonSolution (S := T) hG W V V₀ D F₀ B =
          retainedDivergenceFixedSolution (S := T) hG W V J D F₁
            (dirichletH1 (S := T) hG W V J ∘ₗ retainedLayerExtendL (S := T) W)
            (retainedLayerRestrictL (S := T) W (retainedBackgroundConstraint V₀ B))
    have hIdentity : IdentityAt (retainedBaseGaugeExtension (S := T) Z F) := hEq
    exact (congrArg IdentityAt hCanon).mp hIdentity

end

end CoreLean.RetainedVariational