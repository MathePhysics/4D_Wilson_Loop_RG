module

public import CoreLean.RetainedSupportDataDescent
public import CoreLean.RetainedSupportExteriorMove
public import CoreLean.RetainedMinimalOrbitAscent

@[expose] public section

/-! The physical reference and neighbouring data for a supported successor step. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  PairConcrete LatticePaths BlockFormDirichlet LayerBump LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

private theorem supported_ascent_scale_transfer (S : SeqDom) (j l : ℕ) (hl : l ≤ j + 1)
    {α : ℝ} (hα : 0 ≤ α) :
    let i := min l j
    (S.truncate (j + 1)).toDomSeq.Ω l ⊆ (S.truncate j).toDomSeq.Ω i ∧
    α * (a0 S / sp S.L S.k i)^2 ≤ ((S.L : ℝ)^3 * α) * (a0 S / sp S.L S.k l)^2 ∧
    α / sp S.L S.k i ^ 3 ≤ ((S.L : ℝ)^3 * α) / sp S.L S.k l ^ 3 := by
  intro i
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  have hα' : α ≤ (S.L : ℝ)^3 * α := le_mul_of_one_le_left hα (one_le_pow₀ hL)
  by_cases hOld : l ≤ j
  · have hi : i = l := min_eq_left hOld
    rw [hi]
    have hΩ : (S.truncate (j + 1)).Ω l = (S.truncate j).Ω l :=
      (S.truncate_Ω_of_le (hOld.trans (Nat.le_succ j))).trans (S.truncate_Ω_of_le hOld).symm
    refine ⟨?_, mul_le_mul_of_nonneg_right hα' (sq_nonneg _),
      div_le_div_of_nonneg_right hα' (pow_nonneg (Lattices.sp_pos S.Lpos l).le _)⟩
    intro x hx
    apply (S.truncate j).mem_toDomSeq_Ω.mpr
    rw [← hΩ]
    exact (S.truncate (j + 1)).mem_toDomSeq_Ω.mp hx
  have hl' : l = j + 1 := by omega
  subst l
  have hi : i = j := min_eq_right (Nat.le_succ j)
  rw [hi]
  have hΩ : (S.truncate (j + 1)).Ω (j + 1) ⊆ (S.truncate j).Ω j := by
    rw [S.truncate_Ω_of_le (le_refl (j + 1)), S.truncate_Ω_of_le (le_refl j)]
    exact S.Ω_succ j
  have ha : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hP : (a0 S / sp S.L S.k j)^2 = (S.L : ℝ)^2 * (a0 S / sp S.L S.k (j + 1))^2 := by
    rw [SeqDom.sp_succ]
    field_simp [hLp.ne', ha.ne']
  have hJ : α / sp S.L S.k j ^ 3 = (S.L : ℝ)^3 * α / sp S.L S.k (j + 1) ^ 3 := by
    rw [SeqDom.sp_succ]
    field_simp [hLp.ne', ha.ne']
  have hL₂ : (S.L : ℝ)^2 ≤ (S.L : ℝ)^3 := pow_le_pow_right₀ hL (by norm_num)
  refine ⟨?_, ?_, hJ.le⟩
  · intro x hx
    exact (S.truncate j).mem_toDomSeq_Ω.mpr (hΩ ((S.truncate (j + 1)).mem_toDomSeq_Ω.mp hx))
  · rw [hP, ← mul_assoc, mul_comm α]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL₂ hα) (sq_nonneg _)

/-- The supported field at the previous prefix is a regular base for
the successor, with the same factor `L³` as on the torus. -/
theorem retained_support_regularField_next (hG : G.LieInput) (S : SeqDom) (j : ℕ) (hj : j < S.k)
    (W : Set (Fine[S])) (U : SupportedConfig (S.truncate j) W N) {α : ℝ} (hα : 0 ≤ α)
    (hReg : SupportedRegularField (S.truncate j) hG W U α) :
    SupportedRegularField (S.truncate (j + 1)) hG W U ((S.L : ℝ)^3 * α) := by
  refine ⟨hReg.1, ?_⟩
  intro l hl
  by_cases hLast : l ≤ j + 1
  · obtain ⟨hSub, hP, hJ⟩ := supported_ascent_scale_transfer S j l hLast hα
    let i := min l j
    have hi : i ≤ S.k := (min_le_left _ _).trans hl
    have hW (x : Fine[S]) (hx : x ∈ W ∩ (S.truncate (j + 1)).toDomSeq.Ω l) :
        x ∈ W ∩ (S.truncate j).toDomSeq.Ω i := ⟨hx.1, hSub hx.2⟩
    refine ⟨?_, ?_⟩
    · intro μ ν x hx
      exact ((hReg.2 i hi).1 μ ν x ⟨hW _ hx.1, hW _ hx.2.1, hW _ hx.2.2.1, hW _ hx.2.2.2⟩).trans hP
    · intro μ x hx hx' hStar
      exact ((hReg.2 i hi).2 μ x (hW _ hx) (hW _ hx') hStar).trans hJ
  have hEmpty (x : Fine[S]) (hx : x ∈ (S.truncate (j + 1)).toDomSeq.Ω l) : False := by
    have h := (S.truncate (j + 1)).mem_toDomSeq_Ω.mp hx
    rw [S.truncate_Ω_of_lt (Nat.lt_of_not_ge hLast)] at h
    exact h
  exact ⟨fun _ _ x hx => (hEmpty x hx.1.2).elim, fun _ x hx _ _ => (hEmpty x hx.2).elim⟩

/-- A supported regularity bound is a bound for any representative on
the same physical links, because every current read is a full supported star. -/
theorem retained_support_bounds_of_restriction (hG : G.LieInput) (S : SeqDom) (W : Set (Fine[S]))
    (U : Cfg[S]) {α : ℝ} (hReg : SupportedRegularField S hG W (restrictSupport S W U) α) :
    RetainedBaseFieldBounds hG W U α := by
  let V := supportedConfigValue S W (restrictSupport S W U)
  intro j hj
  refine ⟨?_, ?_⟩
  · intro i k x hx
    have hxW : PlaqIn W i k x := ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
    have h := support_plaq_local S V U i k x (fun b hb =>
      support_config_value_on S W U b.1 b.2 ((supportPlaquetteLinks_inside S W i k x).mpr hxW hb))
    rw [← h]
    exact (hReg.2 j hj).1 i k x hx
  · intro i x hx hx' hs
    have h := support_current_local S hG V U i x (fun b hb =>
      support_config_value_on S W U b.1 b.2 ((supportCurrentLinks_inside S W i x).mpr hs hb))
    change ‖current (aC S) hG U i x‖ ≤ _
    rw [← h]
    exact (hReg.2 j hj).2 i x hx hx' hs

/-- The reference of a supported successor step has the checked next-prefix
regularity and the exact nearby-data ratios from the prescribed descent. -/
theorem retained_support_ascent_input (hG : G.LieInput) (S : SeqDom) {j : ℕ} (hj : j < S.k)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (W : Set (Fine[S])) (hW : SupportCollar (S.truncate j) W)
    (U : SupportedConfig (S.truncate j) W N) (V : LBond (S.truncate (j + 1)) → Matˣ)
    (V' : LBond (S.truncate j) → Matˣ) (hV' : ∀ c, V' c ∈ G.carrier) {α C₁ ε : ℝ}
    (hα : 0 ≤ α) (hErr : 0 ≤ C₁ * ε)
    (hU : U ∈ SupportedDataFibre (S.truncate j) W V') (hReg : SupportedRegularField (S.truncate j) hG W U α)
    (hStep : MinimalOrbitDataDescent G S j V V' C₁ ε) :
    let F := retainedSupportFibreExtension (S := S.truncate j) W hW V' U
    IsGField G F ∧ RetainedBaseFieldBounds (S := S.truncate (j + 1)) hG W F ((S.L : ℝ)^3 * α) ∧
    ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      (∀ c : LBond (S.truncate (j + 1)), c.scale ≤ j →
        layerData (S.truncate (j + 1)) F c = gaugeLayerData (S.truncate (j + 1)) V u c) ∧
      ∀ c : LBond (S.truncate (j + 1)),
        ‖((layerData (S.truncate (j + 1)) F c * (gaugeLayerData (S.truncate (j + 1)) V u c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ C₁ * ε := by
  intro F
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (by omega : 2 * S.L ≤ 4 * S.L).trans hRM
  have hData : layerData (S.truncate j) F = V' :=
    retained_support_fibre_extension_layerData (S := S.truncate j) W hW hRM₂ V' U hU
  obtain ⟨u, hu, hOld, hNear⟩ := minimalOrbit_nearby_data S hj hRM F V V' hErr hData hStep
  have hF : IsGField G F := retained_support_fibre_extension_group (S := S.truncate j) G W hW V' U hV' hReg.1
  have hRnext := retained_support_regularField_next hG S j hj W U hα hReg
  have hRestrict : restrictSupport (S.truncate (j + 1)) W F = U :=
    retained_support_fibre_extension_restrict (S := S.truncate j) W hW V' U
  have hRegular : RetainedBaseFieldBounds (S := S.truncate (j + 1)) hG W F ((S.L : ℝ)^3 * α) :=
    retained_support_bounds_of_restriction hG (S.truncate (j + 1)) W F (hRestrict.symm ▸ hRnext)
  exact ⟨hF, hRegular, u, hu, hOld, hNear⟩

end

end CoreLean.RetainedVariational
