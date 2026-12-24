module

public import CoreLean.RetainedCriticalCurrentSupportedRows

@[expose] public section

/-! Exterior links of a field enter neither the retained average nor the
current paired with a supported test. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths
  BlockFormDirichlet LayerBump SFBounds BlockHolonomies ConcretePairing PairConcrete
open scoped Classical

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- Extend a configuration on the support by the identity on every exterior link. -/
def currentSupportExtension (W : Set Fine) (U : Cfg) : Cfg :=
  fun i x => if x ∈ bondsOf W i then U i x else 1

theorem currentSupportExtension_isGField (W : Set Fine) (U : Cfg)
    (hU : ∀ i x, x ∈ bondsOf W i → U i x ∈ G.carrier) :
    LatticeKappa.IsGField G (currentSupportExtension S W U) := by
  intro i x
  by_cases hx : x ∈ bondsOf W i
  · simpa [currentSupportExtension, hx] using hU i x hx
  · simpa [currentSupportExtension, hx] using G.carrier.one_mem

private theorem currentSupportExtension_val {W : Set Fine} (U : Cfg)
    (d : Bond (SequenceAverages.N0 S)) (h₀ : d.site ∈ W) (h₁ : d.plus ∈ W) :
    (currentSupportExtension S W U).val d = U.val d := by
  rcases d with ⟨x, i, p⟩
  cases p
  · have hx : x - unit _ i ∈ bondsOf W i := by
      refine ⟨h₁, ?_⟩
      simpa only [sub_add_cancel] using h₀
    simp [Config.val, currentSupportExtension, hx]
  · have hx : x ∈ bondsOf W i := ⟨h₀, h₁⟩
    simp [Config.val, currentSupportExtension, hx]

private theorem currentSupportExtension_plaq {W : Set Fine} (U : Cfg)
    {i j : Fin 4} {x : Fine} (h : PlaqIn W i j x) :
    plaq (currentSupportExtension S W U) i j x = plaq U i j x := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  have h₄ : x + unit _ j + unit _ i ∈ W := by simpa only [add_right_comm] using h₃
  rw [plaq_eq, plaq_eq]
  simp only [currentSupportExtension, if_pos (show x ∈ bondsOf W i from ⟨h₀, h₁⟩),
    if_pos (show x + unit _ i ∈ bondsOf W j from ⟨h₁, h₃⟩),
    if_pos (show x + unit _ j ∈ bondsOf W i from ⟨h₂, h₄⟩),
    if_pos (show x ∈ bondsOf W j from ⟨h₀, h₂⟩)]

theorem currentSupportExtension_plaquettes {W Z : Set Fine} (hZ : Z ⊆ W)
    {U : Cfg} {α : ℝ} (hP : PlaqBoundHS U Z α) :
    PlaqBoundHS (currentSupportExtension S W U) Z α := by
  intro i j x hx
  rw [currentSupportExtension_plaq S U ⟨hZ hx.1, hZ hx.2.1, hZ hx.2.2.1, hZ hx.2.2.2⟩]
  exact hP i j x hx

theorem currentSupportExtension_Qseq
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {W : Set Fine} {U : Cfg} (hW : CriticalCurrentSupport S W U)
    (A : Form) (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
    Qseq S (fun _ => True) logUnit (currentSupportExtension S W U) A c =
      Qseq S (fun _ => True) logUnit U A c := by
  rw [qseq_rowIndex, qseq_rowIndex]
  apply Qat_congr_config_active S hn A (rowIndex_mem S c)
  intro e he
  have h := (Finset.mem_filter.mp he).2
  exact if_pos ⟨currentRow_support_mem S hW c hc h.1, currentRow_support_mem S hW c hc h.2⟩

theorem currentSupportExtension_support {W : Set Fine} {U : Cfg}
    (hW : CriticalCurrentSupport S W U) :
    CriticalCurrentSupport S W (currentSupportExtension S W U) := by
  intro c hc
  refine ⟨(hW c hc).1, (hW c hc).2.1, ?_⟩
  intro Z i x hx
  have he : singleBump S (currentSupportExtension S W U) c Z i x = singleBump S U c Z i x := by
    by_cases hφ : coefficient S c i x = 0
    · simp [singleBump, hφ]
    by_cases hj : c.scale = 0
    · have hinit : x = initialFine S c := by
        by_contra ht
        change x ≠ crd S 0 c.val.2.1 at ht
        exact hφ (by simp [coefficient, hj, ht])
      have hn : transportPath S c x = [] := by
        apply List.length_eq_zero_iff.mp
        rw [hinit, transportPath_length, initialFine, Transports.d1_self]
      simp [singleBump, hn]
    have hh : (currentSupportExtension S W U).hol (transportPath S c x) =
        U.hol (transportPath S c x) := by
      unfold Config.hol
      congr 1
      apply List.map_congr_left
      intro d hd
      have hbox := currentRow_transport_mem S c (coefficient_mem_currentRow S c hj hφ) hd
      exact currentSupportExtension_val S U d (currentRow_support_mem S hW c hc hbox.1)
        (currentRow_support_mem S hW c hc hbox.2)
    simp [singleBump, hh]
  exact he.trans ((hW c hc).2.2 Z i x hx)

theorem currentSupportExtension_current (hG : G.LieInput) {W : Set Fine} {U : Cfg}
    (i : Fin 4) (x : Fine) :
    supportCurrent S hG W (currentSupportExtension S W U) i x = supportCurrent S hG W U i x := by
  classical
  let V := currentSupportExtension S W U
  have hcurv : supportCurvature S hG W V = supportCurvature S hG W U := by
    funext i j x
    by_cases h : PlaqIn W i j x
    · simp only [supportCurvature, if_pos h, curv, V, currentSupportExtension_plaq S U h]
    · simp [supportCurvature, h]
  change Ds2 (aC S) V (supportCurvature S hG W V) i x =
    Ds2 (aC S) U (supportCurvature S hG W U) i x
  rw [hcurv]
  unfold Ds2
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i
  · simp [hji]
  simp only [if_pos hji, if_neg hji, Dbw]
  by_cases h : PlaqIn W j i (x - unit _ j)
  · have hx : x ∈ W := by simpa only [sub_add_cancel] using h.2.1
    rw [currentSupportExtension_val S U ⟨x, j, false⟩ hx h.1]
  · simp [supportCurvature, h, Ad]

end

end CoreLean.RetainedVariational
