module

public import CoreLean.RetainedSupportTheorem

@[expose] public section

/-! Tightening the common supported cutoffs for a continued background chart. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The smaller physical cutoffs keep the same supported minimiser and
its two covering estimates. -/
theorem RetainedSupportedMinimalOrbitWithCoverAt.shrink_cutoffs {hG : G.LieInput}
    {S : SeqDom} {W : Set (Torus[S])} {L m₁ R₂ : ℕ} {aV0 aV1 aSmall aSmallV1 B₃ ε : ℝ}
    {V : LBond S → Matˣ} {C : ℝ → ℝ}
    (h : RetainedSupportedMinimalOrbitWithCoverAt hG S W L m₁ R₂ aV0 aV1 B₃ ε V C)
    (hComplex : G.carrier ≤ G.complexified)
    (hSmall : aSmall ≤ aV0) (hSmallV1 : aSmallV1 ≤ aV1) (hε : B₃ * ε ≤ aSmall) :
    RetainedSupportedMinimalOrbitWithCoverAt hG S W L m₁ R₂ aSmall aSmallV1 B₃ ε V C := by
  obtain ⟨U, hReg, hMin, hOrbit, hCritical, hCover⟩ := h
  obtain ⟨hMin', hOrbit', hCritical'⟩ :=
    retained_supported_minimal_orbit_shrink_representative U hReg hMin hOrbit hCritical hComplex hSmall hε
  refine ⟨U, hReg, hMin', hOrbit', hCritical', ?_⟩
  unfold RetainedSupportedMinimalOrbitCoverAt
  dsimp only
  intro j hj B hCube hSide hSmallSide hTouch hRegion
  have hR : 0 ≤ (R₂ : ℝ) * (L ^ m₁ : ℕ) * sp S.L S.k j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Lattices.sp_pos S.Lpos j).le
  have hBudget : 2 * aSmallV1 * (R₂ : ℝ) * (L ^ m₁ : ℕ) * sp S.L S.k j ≤
      2 * aV1 * (R₂ : ℝ) * (L ^ m₁ : ℕ) * sp S.L S.k j := by
    have h := mul_le_mul_of_nonneg_right hSmallV1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR)
    convert h using 1 <;> ring
  have hAt := hCover j hj B hCube hSide (hSmallSide.trans hBudget) hTouch hRegion
  exact ⟨hAt.1, fun hFive hEnlarged hW => hAt.2 hFive (hEnlarged.trans hBudget) hW⟩

/-- Select both tightened cutoffs before the sequence while retaining the
physical orbit and the collar of the original chosen grid. -/
theorem RetainedSupportedOrbitSelection.with_background_caps {hG : G.LieInput} {L m₁ R₁ : ℕ}
    (h : RetainedSupportedOrbitSelection hG L m₁ R₁) (hComplex : G.carrier ≤ G.complexified)
    (cBase ε₀ : ℝ) (hcBase : 0 < cBase) (hε₀ : 0 < ε₀) :
    ∃ (R₂ : ℕ) (aV0 aV1 B₃ : ℝ),
      R₁ ≤ R₂ ∧ L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ aV0 ≤ cBase ∧ aV1 ≤ ε₀ ∧ 2 * B₃ * aV1 ≤ aV0 ∧
      RetainedSupportOrbitAtCutoffs hG L m₁ R₂ aV0 aV1 B₃ := by
  obtain ⟨R₂, aV0, aV1, B₃, hR₁₂, hGeom, haV0, haV1, hB₃, _, hOrbit⟩ := h
  let aSmall := min aV0 cBase
  have haSmall : 0 < aSmall := lt_min haV0 hcBase
  let aSmallV1 := min aV1 (min ε₀ (aSmall / (2 * B₃)))
  have hB₃p : 0 < B₃ := zero_lt_one.trans_le hB₃
  have hDen : 0 < 2 * B₃ := mul_pos (by norm_num) hB₃p
  have haSmallV1 : 0 < aSmallV1 := lt_min haV1 (lt_min hε₀ (div_pos haSmall hDen))
  have hAllow : 2 * B₃ * aSmallV1 ≤ aSmall := by
    have h := (le_div_iff₀ hDen).1 ((min_le_right aV1 _).trans (min_le_right ε₀ (aSmall / (2 * B₃))))
    calc
      2 * B₃ * aSmallV1 = aSmallV1 * (2 * B₃) := by ring
      _ ≤ aSmall := h
  refine ⟨R₂, aSmall, aSmallV1, B₃, hR₁₂, hGeom, haSmall, haSmallV1, hB₃, min_le_right _ _,
    (min_le_right aV1 _).trans (min_le_left _ _), hAllow, ?_⟩
  intro S hSL hSm hR hWalk W hW V hV ε hε hεsmall hData
  have hSmallV : aSmallV1 ≤ aV1 := min_le_left _ _
  have hεB : B₃ * ε ≤ aSmall := by
    have h := (mul_le_mul_of_nonneg_left hεsmall hB₃p.le).trans
      (show B₃ * aSmallV1 ≤ 2 * B₃ * aSmallV1 from by
        nlinarith only [mul_nonneg hB₃p.le haSmallV1.le])
    exact h.trans hAllow
  exact (hOrbit S hSL hSm hR hWalk W hW V hV ε hε (hεsmall.trans hSmallV) hData).shrink_cutoffs
    hComplex (min_le_left _ _) hSmallV hεB

/-- The full continued-support assembly on the selected smaller cutoff.
The requested packet is the physical continued chart at those cutoffs. -/
theorem retained_support_at_selected_background_caps (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ))
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hm₁ : 2 ≤ m₁)
    (ρ cBox BBox : ℝ) (hFields : RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ρ cBox BBox)
    (hSelection : RetainedSupportedOrbitSelection hG L m₁ R₁)
    {βb : ℝ} (cBase ε₀ : ℝ) (hcBase : 0 < cBase) (hε₀ : 0 < ε₀) :
    ∃ (R₂ : ℕ) (aV0 aV1 B₃ : ℝ),
      R₁ ≤ R₂ ∧ L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ aV0 ≤ cBase ∧ aV1 ≤ ε₀ ∧ 2 * B₃ * aV1 ≤ aV0 ∧
      RetainedSupportCoreTheoremAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ ∧
      (RetainedSupportContinuedBackgroundCharts hG L m₁ R₁ R₂ aV0 aV1 B₃ βb →
        RetainedSupportTheoremWithContinuation hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ βb) := by
  obtain ⟨R₂, aV0, aV1, B₃, hR₁₂, hGeom, haV0, haV1, hB₃, hBase, hData, hAllow, hOrbit⟩ :=
    hSelection.with_background_caps (AverageHolo.carrier_le_complexified G hGc hconn) cBase ε₀ hcBase hε₀
  have hR₂ : 5 * L ≤ R₂ := by
    have h := Nat.mul_le_mul_left L (show 5 ≤ 20 + 5 * R₁ by omega)
    rw [Nat.mul_comm L 5] at h
    exact h.trans ((Nat.le_add_right _ _).trans hGeom)
  have h := retained_support_on_grid_with_continued_charts hG hGc hconn L m₁ R₁ R₂ hL hm₁ hR₂
    ρ cBox BBox aV0 aV1 B₃ haV0 haV1 hB₃ hOrbit hFields (βb := βb)
  exact ⟨R₂, aV0, aV1, B₃, hR₁₂, hGeom, haV0, haV1, hB₃, hBase, hData, hAllow, h⟩

end

end CoreLean.RetainedVariational