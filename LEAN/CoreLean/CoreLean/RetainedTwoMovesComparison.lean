module

public import CoreLean.RetainedComparison
public import CoreLean.RetainedTwoMovesGauge
public import Mathlib.Tactic.Monotonicity.Lemmas

@[expose] public section

/-! The quantitative comparison of two moves of the physical supported background. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete RetainedGauge RetainedAdmissiblePair
  RelativeAverage LatticeKappa WalkLocal SmallFieldBlocks BlockFormDirichlet LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Rows[" S "]" => LBond S → Mat
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local instance comparisonTwoMovesDecEq (S : SeqDom) : DecidableEq (LBond S) := Classical.decEq _

private theorem twoMoves_background_amplitude (hG : G.LieInput) (U : Cfg[S])
    (φ : Rows[S] → Forms[S]) (φZero : φ 0 = 0) {r δ βb B₆ B₆' : ℝ}
    (hδ : 0 < δ) (hB₆ : 0 ≤ B₆) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hSum : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hAnalytic : ∀ B : Rows[S], (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r → AnalyticAt ℂ φ B)
    (hSingle : ∀ B : Rows[S], (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r → ∀ c : LBond S, ∀ b ∈ G.lieC,
      let H := Pi.single (M := fun _ : LBond S => Mat) c b
      RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖H‖ (fderiv ℂ φ B H))
    (B : Rows[S]) (hB : ∀ c, B c ∈ G.lieC) (hNorm : ‖B‖ ≤ r) (i : Fin 4) (x : Fine[S]) :
    vectorBlockSpacing S x * ‖φ B i x‖ ≤ 16 * B₆ * (S.toContSeq).c1 (1 / 2) δ * r := by
  let y : Bp S := ⟨bc S.toDomSeq x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  let s : Finset (LBond S) := Finset.univ
  have hZero : ‖(0 : Rows[S])‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg _).trans hNorm
  have h := retained_comparison_segment hG U φ hδ hB₆ hRM hSum hAnalytic hSingle
    0 B (fun _ => (G.lieCSubmodule hG).zero_mem) hB hZero hNorm s
    (fun c hc => (hc (Finset.mem_univ c)).elim) y x rfl
  simp only [φZero, sub_zero] at h
  have hDist : 0 ≤ retainedDirectionDistance S s y.val := by
    unfold retainedDirectionDistance
    apply Real.sInf_nonneg
    rintro _ ⟨c, _, rfl⟩
    exact S.dF_nonneg _ _
  have hExp : Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hDist)
  have hC : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
  have hSpace : vectorBlockSpacing S x = sp S.L S.k (S.toDomSeq.sc y.val) := by
    simp only [y, sc_bc, vectorBlockSpacing, sp, a0]
    ring
  have hMoment : 0 ≤ retainedComparisonMoment S δ s B y := by unfold retainedComparisonMoment; positivity
  have hFirst := h.1
  have ha : 0 ≤ sp S.L S.k (S.toDomSeq.sc y.val) := (Lattices.sp_pos S.Lpos _).le
  have hGrad : 0 ≤ sp S.L S.k (S.toDomSeq.sc y.val)^2 *
        ‖fun i => retainedBackgroundGradient U (φ B) i x‖ := by positivity
  calc
    _ ≤ sp S.L S.k (S.toDomSeq.sc y.val) * ‖fun i => φ B i x‖ := by
      rw [hSpace]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => φ B i x) i) ha
    _ ≤ 2 * B₆ * retainedComparisonMoment S δ s B y := by
      linarith only [hFirst, hGrad, mul_nonneg hB₆ hMoment]
    _ ≤ _ := h.2.2.trans (by grw [hExp, hNorm]; simp only [mul_one, le_refl])

/-- The estimates on the two fluctuations and the connecting transformation
on a determining block. The radius is the common block-chart radius. -/
theorem retained_two_moves_of_supported_background (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ rGauge Ctm : ℝ, 0 < rGauge ∧ 0 < Ctm ∧
    ∀ (S : SeqDom), hS S = h → ∀ (hG : G.LieInput) (U : Cfg[S]) (α : ℝ),
      0 ≤ α → (S.L : ℝ)^2 * α ≤ 2 * rGauge → IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
    ∀ (W : Set (Fine[S])) (ΩD : Set (Torus[S])) (V₀ : LBond S → Matˣ),
    ∀ (D : Forms[S] → (retainedLayerBonds S ΩD → Mat))
      (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]),
    ∀ (r δ βb B₆ B₆' : ℝ), 0 < δ → 0 ≤ B₆ → S.L ≤ S.R * S.L ^ S.mM →
      (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      16 * B₆ * (S.toContSeq).c1 (1 / 2) δ * r ≤ min (1 / 256) (rGauge / 2) →
      RetainedComparisonBackgroundAt hG W ΩD U V₀ D F₀ α r δ βb B₆ B₆' →
    ∀ (B₁ B₂ : Rows[S]), (∀ c, B₁ c ∈ G.lieC) → (∀ c, B₂ c ∈ G.lieC) → ‖B₁‖ ≤ r → ‖B₂‖ ≤ r →
    ∀ (p : BPt S),
      let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
      let K₁ := φ B₁
      let K₂ := φ B₂
      let w₁ := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • K₁))
      let w₂ := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • K₂))
      let c₁ := (AverageHolo.moveC U (aC S • K₁)).gauge w₁
      let c₂ := (AverageHolo.moveC U (aC S • K₂)).gauge w₂
      let a := sp S.L S.k p.val.1
      ∃ y : Bp S, S.ef y.val = p.val.2 ∧
        let s := Finset.univ.filter fun b => (B₂ - B₁) b ≠ 0
        let η := 2 * B₆ * retainedComparisonMoment S δ s (B₂ - B₁) y
        let A := gaugeForm S w₁ (retainedTwoMovesRelativeForm S K₁ K₂)
        let w := retainedTwoMovesGauge (S := S) w₁ w₂
        c₂ = (AverageHolo.moveC c₁ (aC S • A)).gauge w ∧
        η ≤ 16 * B₆ * (S.toContSeq).c1 (1 / 2) δ *
          Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) * ‖B₂ - B₁‖ ∧
        ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
          (a * ‖fun i => (K₂ - K₁) i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U (K₂ - K₁) i x‖ ≤ η) ∧
          a * ‖fun i => A i x‖ + ‖(w x : Mat) - 1‖ ≤ Ctm * η := by
  obtain ⟨rGauge, C, hrGauge, hC, hGauge⟩ := retained_two_moves_block_gauge G hGc h hh
  refine ⟨rGauge, C, hrGauge, hC, ?_⟩
  intro S hS hG U α hα hα' hU hPla W ΩD V₀ D F₀ r δ βb B₆ B₆' hδ hB₆ hRM hSum hRadius hBackground
    B₁ B₂ hB₁ hB₂ hNorm₁ hNorm₂ p φ K₁ K₂ w₁ w₂ c₁ c₂ a
  have hAmp (B : Rows[S]) (hB : ∀ c, B c ∈ G.lieC) (hNorm : ‖B‖ ≤ r) (i : Fin 4) (x : Fine[S]) :=
    (twoMoves_background_amplitude hG U φ hBackground.1 hδ hB₆ hRM hSum
      (fun b hb hn => (hBackground.2 b hb hn).1) (fun b hb hn => (hBackground.2 b hb hn).2.1)
      B hB hNorm i x).trans hRadius
  have hFine (B : Rows[S]) (hB : ∀ c, B c ∈ G.lieC) (hNorm : ‖B‖ ≤ r) (i : Fin 4) (x : Fine[S]) :
      ‖aC S • φ B i x‖ ≤ 1 / 256 := by
    have hSpace : a0 S ≤ vectorBlockSpacing S x := by
      have h := S.sp_mono (i := 0) (Nat.zero_le (S.toDomSeq.sc x))
      simpa only [sp, a0, vectorBlockSpacing, mul_comm, pow_zero, one_mul, mul_one] using h
    rw [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
    exact (mul_le_mul_of_nonneg_right hSpace (norm_nonneg _)).trans ((hAmp B hB hNorm i x).trans (min_le_left _ _))
  have hScaled (i : Fin 4) (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
      a * ‖K₁ i x‖ ≤ rGauge / 2 ∧ a * ‖K₂ i x‖ ≤ rGauge / 2 := by
    rw [show a = vectorBlockSpacing S x from (determiningBlock_local_spacing S p x hx).symm]
    exact ⟨(hAmp B₁ hB₁ hNorm₁ i x).trans (min_le_right _ _), (hAmp B₂ hB₂ hNorm₂ i x).trans (min_le_right _ _)⟩
  obtain ⟨y, hy, hScale, hCentre⟩ := determiningBlock_fine_centre S p
  refine ⟨y, hy, ?_⟩
  intro s η A w
  have hs : ∀ c ∉ s, (B₂ - B₁) c = 0 := by
    intro c hc
    by_contra! h
    exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hSeg (x : Fine[S]) (hx : bc S.toDomSeq x = y.val) := retained_comparison_segment hG U φ hδ hB₆ hRM hSum
    (fun b hb hn => (hBackground.2 b hb hn).1) (fun b hb hn => (hBackground.2 b hb hn).2.1)
    B₁ B₂ hB₁ hB₂ hNorm₁ hNorm₂ s hs y x hx
  have hMoment : 0 ≤ retainedComparisonMoment S δ s (B₂ - B₁) y := by
    unfold retainedComparisonMoment
    positivity
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp y.property
  have hCombined (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) :
      a * ‖fun i => (K₂ - K₁) i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U (K₂ - K₁) i x‖ ≤ η := by
    have h := (hSeg x (hCentre x hx)).1
    rw [hScale] at h
    exact h.trans (by dsimp only [η]; nlinarith only [mul_nonneg hB₆ hMoment])
  have hValue (x : Fine[S]) (hx : S.ef x ∈ S.Δy p.val) : a * ‖fun i => (K₂ - K₁) i x‖ ≤ η := by
    have hd : 0 ≤ a^2 * ‖fun i => retainedBackgroundGradient U (K₂ - K₁) i x‖ := by positivity
    linarith only [hCombined x hx, hd]
  have hGeo := hGauge S hS U α hα hα' hU hPla p K₁ K₂ η hη
    (hFine B₁ hB₁ hNorm₁) (hFine B₂ hB₂ hNorm₂) (fun i x hx _ => hScaled i x hx) hValue
  exact ⟨hGeo.1, (hSeg z hz).2.2, fun x hx => ⟨hCombined x hx, hGeo.2 x hx⟩⟩

end

end CoreLean.RetainedVariational
