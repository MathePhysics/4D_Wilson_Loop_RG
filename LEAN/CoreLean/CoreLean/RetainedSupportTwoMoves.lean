module

public import CoreLean.RetainedSupportComparison
public import CoreLean.RetainedTwoMovesGauge
public import CoreLean.RetainedSupportMovedMinimiser

@[expose] public section

/-! Two moves on a support, including the exterior data. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete WalkLocal SmallFieldBlocks
  RetainedGauge BlockFormDirichlet LayerBump LatticeKappa RetainedAdmissiblePair
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Rows[" S "]" => LBond S → Mat
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- Two joined supported moves obey the quantitative difference bound and
the local relative-gauge estimate on each determining block. -/
theorem retained_support_two_moves (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ rGauge Ctm : ℝ, 0 < rGauge ∧ 0 < Ctm ∧
    ∀ S : SeqDom, hS S = h → ∀ (hG : G.LieInput) (U : Cfg[S]) (α : ℝ), 0 ≤ α →
      (S.L : ℝ)^2 * α ≤ 2 * rGauge → IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
    ∀ (W : Set (Fine[S])) (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω) (V₀ : LBond S → Matˣ)
      (D : Forms[S] → retainedLayerBonds S Ω → Mat) (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]),
    ∀ (r rMove aV0 δ βb B₆ B₆' Cmm : ℝ),
      r < rMove → 0 < δ → 0 ≤ B₆ → 0 ≤ Cmm → 2 * S.L ≤ S.R * S.L ^ S.mM →
      (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      Cmm * r ≤ min (1 / 256) (rGauge / 2) →
      RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ rMove δ βb B₆ B₆' →
      RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ rMove aV0 Cmm →
    ∀ (B₁ B₂ : Rows[S]), (∀ c, B₁ c ∈ G.lieC) → (∀ c, B₂ c ∈ G.lieC) → ‖B₁‖ ≤ r → ‖B₂‖ ≤ r →
    ∀ (s : Finset (LBond S)), (∀ c ∉ s, (B₂ - B₁) c = 0) → ∀ p : BPt S,
      let φ := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
      let K₁ := φ B₁
      let K₂ := φ B₂
      let Z₁ := AverageHolo.moveC U (aC S • K₁)
      let Z₂ := AverageHolo.moveC U (aC S • K₂)
      let w₁ := principalAdmissibleTransformation S .mean U Z₁
      let w₂ := principalAdmissibleTransformation S .mean U Z₂
      let A := gaugeForm S w₁ (retainedTwoMovesRelativeForm S K₁ K₂)
      let w := retainedTwoMovesGauge (S := S) w₁ w₂
      let a := sp S.L S.k p.val.1
      let C := B₆ + 48 * Real.exp (4 * δ)
      ∃ y : Bp S, S.ef y.val = p.val.2 ∧
        let η := 2 * C * retainedComparisonMoment S δ s (B₂ - B₁) y
        η ≤ 16 * C * (S.toContSeq).c1 (1 / 2) δ *
          Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) * ‖B₂ - B₁‖ ∧
        Z₂.gauge w₂ = (AverageHolo.moveC (Z₁.gauge w₁) (aC S • A)).gauge w ∧
        ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
          (a * ‖fun i => (K₂ - K₁) i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U (K₂ - K₁) i x‖ ≤ η) ∧
          a * ‖fun i => A i x‖ + ‖(w x : Mat) - 1‖ ≤ Ctm * η ∧
          a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U (K₂ - K₁)) i x‖ + a^3 * ‖fun i => Lap (aC S) U ((K₂ - K₁) i) x‖ ≤ η := by
  obtain ⟨rGauge, Ctm, hrGauge, hCtm, hGeometry⟩ := retained_two_moves_block_gauge G hGc h hh
  refine ⟨rGauge, Ctm, hrGauge, hCtm, ?_⟩
  intro S hS hG U α hα hα' hU hPla W Ω hΩ V₀ D F₀ r rMove aV0 δ βb B₆ B₆' Cmm hr hδ hB₆ hCmm hRM hSum hRadius
    hBackground hMoved B₁ B₂ hB₁ hB₂ hNorm₁ hNorm₂ s hs p φ K₁ K₂ Z₁ Z₂ w₁ w₂ A w a C
  have hNorm (B : Rows[S]) (hB : ∀ c, B c ∈ G.lieC) (hBr : ‖B‖ ≤ r) :
      landauFieldNorm U (fun _ => 1) (φ B) ≤ min (1 / 256) (rGauge / 2) := by
    obtain ⟨_, _, _, _, _, hThree, _, _, _, _⟩ := hMoved.2.2 B (hBr.trans_lt hr) hB
    have hd := landauValueNorm_nonneg (fun _ : Bp S => (1 : ℝ)) (fun _ => zero_le_one) (-3)
      (Ds2 (aC S) U (D1 (aC S) U (φ B)))
    have hl := landauValueNorm_nonneg (fun _ : Bp S => (1 : ℝ)) (fun _ => zero_le_one) (-3)
      (fun i => Lap (aC S) U (φ B i))
    have hField : landauFieldNorm U (fun _ => 1) (φ B) ≤ Cmm * ‖B‖ := by
      change landauFieldNorm U (fun _ => 1) (φ B) + _ + _ ≤ Cmm * ‖B‖ at hThree
      linarith only [hThree, hd, hl]
    exact hField.trans ((mul_le_mul_of_nonneg_left hBr hCmm).trans hRadius)
  have hK₁ := hNorm B₁ hB₁ hNorm₁
  have hK₂ := hNorm B₂ hB₂ hNorm₂
  obtain ⟨y, hy, hScale, hCentre⟩ := determiningBlock_fine_centre S p
  refine ⟨y, hy, ?_⟩
  intro η
  have hSegment (x : Fine[S]) (hx : bc S.toDomSeq x = y.val) :=
    retained_support_moved_segment hG W Ω hΩ U hU V₀ D F₀ hδ hB₆ hRM hSum hBackground
      B₁ B₂ hB₁ hB₂ (hNorm₁.trans hr.le) (hNorm₂.trans hr.le) s hs y x hx
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp y.property
  have hM : 0 ≤ retainedComparisonMoment S δ s (B₂ - B₁) y := by unfold retainedComparisonMoment; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  have hFirst (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
      a * ‖fun i => (K₂ - K₁) i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U (K₂ - K₁) i x‖ ≤ η := by
    have h := (hSegment x (hCentre x hx)).1
    rw [hScale] at h
    exact h.trans (by dsimp only [η]; linarith only [mul_nonneg hC hM])
  have hSecond (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
      a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U (K₂ - K₁)) i x‖ + a^3 * ‖fun i => Lap (aC S) U ((K₂ - K₁) i) x‖ ≤ η := by
    have h := (hSegment x (hCentre x hx)).2.1
    rw [hScale] at h
    exact h.trans (by dsimp only [η]; linarith only [mul_nonneg hC hM])
  have hValue (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) : a * ‖fun i => (K₂ - K₁) i x‖ ≤ η := by
    have h₀ : 0 ≤ a^2 * ‖fun i => retainedBackgroundGradient U (K₂ - K₁) i x‖ := by positivity
    linarith only [hFirst x hx, h₀]
  have hFine (K : Forms[S]) (hK : landauFieldNorm U (fun _ => 1) K ≤ min (1 / 256) (rGauge / 2))
      (i : Fin 4) (x : Fine[S]) : ‖aC S • K i x‖ ≤ 1 / 256 := by
    have hSpacing : a0 S ≤ vectorBlockSpacing S x := by
      simpa only [sp, a0, vectorBlockSpacing, mul_comm, pow_zero, one_mul, mul_one] using
        S.sp_mono (i := 0) (Nat.zero_le (S.toDomSeq.sc x))
    rw [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
    exact (mul_le_mul_of_nonneg_right hSpacing (norm_nonneg _)).trans
      ((CoreLean.RetainedVariational.complexCurrent_value_le_of_fieldNorm S U K hK i x).trans (min_le_left _ _))
  have hScaled (i : Fin 4) (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
      a * ‖K₁ i x‖ ≤ rGauge / 2 ∧ a * ‖K₂ i x‖ ≤ rGauge / 2 := by
    rw [show a = vectorBlockSpacing S x from (determiningBlock_local_spacing S p x hx).symm]
    exact ⟨(CoreLean.RetainedVariational.complexCurrent_value_le_of_fieldNorm S U K₁ hK₁ i x).trans (min_le_right _ _),
      (CoreLean.RetainedVariational.complexCurrent_value_le_of_fieldNorm S U K₂ hK₂ i x).trans (min_le_right _ _)⟩
  have hGeo := hGeometry S hS U α hα hα' hU hPla p K₁ K₂ η hη
    (hFine K₁ hK₁) (hFine K₂ hK₂) (fun i x hx _ => hScaled i x hx) hValue
  exact ⟨(hSegment z hz).2.2, hGeo.1, fun x hx => ⟨hFirst x hx, hGeo.2 x hx, hSecond x hx⟩⟩

end

end CoreLean.RetainedVariational
