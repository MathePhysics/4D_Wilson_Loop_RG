module

public import CoreLean.RetainedSupportedRegularityStatement
public import CoreLean.RetainedMinimalOrbitHolder
public import CoreLean.RetainedMinimiserRegular

@[expose] public section

/-! Covering-cube and class regularity bounds on the physical support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RetainedGauge

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

private theorem support_cover_mono (S : SeqDom) (B : CoverGridBox) {w r r' : ℕ} (h : r ≤ r') :
    minimalOrbitCoverBox (a0 S) B w r ⊆ minimalOrbitCoverBox (a0 S) B w r' := by
  intro y hy i
  have hh : (r : ℝ) ≤ r' := by exact_mod_cast h
  exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) (a0_pos S).le).trans (hy i).1,
    (hy i).2.trans (mul_le_mul_of_nonneg_left (add_le_add_right hh _) (a0_pos S).le)⟩

/-- The covering gauges and Hölder bounds on the cubes with their full collars in the support. -/
theorem retained_supported_minimal_orbit_cover_clauses {G : GaugeGroup N} (hG : G.LieInput)
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁)
    (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ cBox BBox : ℝ, 0 < cBox ∧ 0 ≤ BBox ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
    ∀ (R₂ : ℕ), R₁ ≤ R₂ →
    ∀ (W : Set (Torus[S])) (U : SupportedConfig S (S.ef ⁻¹' W) N) (ε b B₃ aV1 : ℝ),
    0 ≤ ε → 0 ≤ b → 2 * BBox * (L : ℝ)^3 * b ≤ B₃ →
    (2 * R₂ * (L ^ m₁ : ℕ) : ℝ) * aV1 * ((L : ℝ)^3 * b) ≤ cBox →
    SupportedRegularField S hG (S.ef ⁻¹' W) U (b * ε) →
    RetainedSupportedMinimalOrbitCoverAt (G := G) S W U L m₁ R₂ aV1 B₃ ε InteriorSchauder.CI := by
  obtain ⟨cBox, BBox, hcBox, hBBox, hCover⟩ :=
    retained_minimal_orbit_cover_clauses_on hG L m₁ R₁ hL hOdd hSize hBox
  refine ⟨cBox, BBox, hcBox, hBBox, ?_⟩
  intro S hSL hSm R₂ hR W U ε b B₃ aV1 hε hb hB hBudget hReg
  let F := supportedConfigValue S (S.ef ⁻¹' W) U
  have hGroup i x (hx : x ∈ S.ef ⁻¹' W) (hy : x + unit _ i ∈ S.ef ⁻¹' W) :
      F i x ∈ G.carrier := by
    have hBond : (i, x) ∈ supportBondSet S (S.ef ⁻¹' W) := ⟨hx, hy⟩
    simp only [F, supportedConfigValue, dite_eq_left hBond]
    exact hReg.1 _
  unfold RetainedSupportedMinimalOrbitCoverAt
  dsimp only
  intro j hj B hCube hSide hSmall _ hRegion
  let width := (L ^ m₁) * L ^ j
  let margin := 2 * R₂ * width
  let region := S.Ω (j - 1) \ S.Ω (j + 1)
  have hAt := hCover S hSL hSm R₂ hR W F ε b B₃ aV1 hε hb hB hBudget hGroup hReg.2 j hj B hCube hSide hSmall
  refine ⟨fun hW => (hAt fun x hx => ⟨hRegion x hx, hW x hx⟩).1, ?_⟩
  intro hFive hSmall' hW
  have hOld (x : Fin 4 → ℝ) (hx : x ∈ minimalOrbitCoverBox (a0 S) B width margin) :
      minimalOrbitCoverProjection S x ∈ region ∩ W :=
    hW x (support_cover_mono S B (Nat.le_add_right margin width) hx)
  exact (hAt hOld).2 hFive hSmall' hW

omit [NeZero N] in
/-- The covering statement supplies the data required by the supported class corollary. -/
theorem RetainedSupportedMinimalOrbitCoverAt.minimiserCoverData {G : GaugeGroup N} (S : SeqDom)
    (W : Set (Torus[S])) (U : SupportedConfig S (S.ef ⁻¹' W) N)
    (m₁ R₂ : ℕ) (aV1 B₃ ε : ℝ) (C : ℝ → ℝ)
    (hCover : RetainedSupportedMinimalOrbitCoverAt (G := G) S W U S.L m₁ R₂ aV1 B₃ ε C) :
    RetainedSupportedMinimiserCoverData G S W U m₁ R₂ aV1 B₃ ε := by
  unfold RetainedSupportedMinimiserCoverData
  intro j hj B hCube M₁ width a side margin hSide hSmall hTouch hRegion
  exact (hCover j hj B hCube hSide hSmall hTouch (fun x hx => (hRegion x hx).1)).1
    (fun x hx => (hRegion x hx).2)

/-- The class-regularity corollary on the cubes with their full twenty-six-block collar in the support. -/
theorem retained_supported_minimiser_regular (G : GaugeGroup N) (S : SeqDom)
    (W : Set (Torus[S])) (U : SupportedConfig S (S.ef ⁻¹' W) N)
    (m₁ R₂ : ℕ) (aV1 B₃ ε : ℝ) :
    RetainedSupportedMinimiserRegularCorollary G S W U m₁ R₂ aV1 B₃ ε :=
  retained_minimiser_regular_on G S (supportedConfigValue S (S.ef ⁻¹' W) U) W m₁ R₂ aV1 B₃ ε

end

end CoreLean.RetainedVariational