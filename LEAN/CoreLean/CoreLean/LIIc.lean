import CoreLean.LIIb

/-! # `lem:layer-pair`(ii), LIIc: the contraction of the correction map, and the uniqueness of its fixed point

The ½-Lipschitz estimate of the correction map on the ball of `GaugeCorrectionBound` (from the proof of
`gaugeCorrectionAssembly_with_residual`, with the same hypotheses), and hence: two fixed points in the ball coincide
(the difference `d` satisfies `‖d‖_◇ ≤ ½‖d‖_◇`, and the diamond map is injective).
* `correction_contraction`, `correction_fixed_point_unique`. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  PairConcrete SFBounds SmallFieldBlocks WalkBridge WalkLocal CompressedInverse ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Coarse[" S "]" => BPt S → Mat
local notation "logUnit" => fun W : Matˣ => LogM (W : Mat)

lemma u_correctionBound_neg_sub (S : SeqDom) (U₀ : Cfg[S]) {f g : Scalars[S]}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : GaugeCorrectionBound S U₀ f A) (hg : GaugeCorrectionBound S U₀ g B) :
    GaugeCorrectionBound S U₀ (-f - g) (A + B) := by
  have hu := (correctionDiamondMap_norm_le_iff S U₀ f hA).mpr hf
  have hv := (correctionDiamondMap_norm_le_iff S U₀ g hB).mpr hg
  apply (correctionDiamondMap_norm_le_iff S U₀ _ (add_nonneg hA hB)).mp
  rw [map_sub, map_neg]
  exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hu hv)

lemma u_correctionBound_le (S : SeqDom) (U₀ : Cfg[S]) {f : Scalars[S]} {r t : ℝ}
    (h : GaugeCorrectionBound S U₀ f r) (hrt : r ≤ t) : GaugeCorrectionBound S U₀ f t :=
  ⟨fun x => (h.1 x).trans hrt, fun μ x => (h.2.1 μ x).trans hrt, fun x => (h.2.2 x).trans hrt⟩

lemma u_correctionSource_add (S : SeqDom) (f g : Scalars[S]) {a b : ℝ}
    (hf : ∀ x, vectorBlockSpacing S x ^ 2 * ‖f x‖ ≤ a)
    (hg : ∀ x, vectorBlockSpacing S x ^ 2 * ‖g x‖ ≤ b) (x : Fine[S]) :
    vectorBlockSpacing S x ^ 2 * ‖(f + g) x‖ ≤ a + b := by
  change vectorBlockSpacing S x ^ 2 * ‖f x + g x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (hf x) (hg x)

lemma u_correctionSource_sub (S : SeqDom) (f g : Scalars[S]) {a b : ℝ}
    (hf : ∀ x, vectorBlockSpacing S x ^ 2 * ‖f x‖ ≤ a)
    (hg : ∀ x, vectorBlockSpacing S x ^ 2 * ‖g x‖ ≤ b) (x : Fine[S]) :
    vectorBlockSpacing S x ^ 2 * ‖(f - g) x‖ ≤ a + b := by
  change vectorBlockSpacing S x ^ 2 * ‖f x - g x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (hf x) (hg x)

lemma u_correctionLap_mem_lie {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (U₀ : Cfg[S]) (hU : LatticeKappa.IsGField G U₀) (lam : Scalars[S]) (hLam : ∀ x, lam x ∈ G.lie) :
    ∀ x, Lap (aC S) U₀ lam x ∈ G.lie := by
  have hGrad (μ : Fin 4) (x : Fine[S]) : D0 (aC S) U₀ lam μ x ∈ G.lie := by
    change (a0 S : ℂ)⁻¹ •
      (Ad (U₀ μ x) (lam (x + unit (SequenceAverages.N0 S) μ)) - lam x) ∈ G.lie
    rw [← Complex.ofReal_inv, sub_eq_add_neg]
    exact G.smul_mem_lie (hG.add_mem _
      (GaugeGroup.Ad_mem_lie (hU μ x) (hLam _)) _ (G.neg_mem_lie (hLam x))) _
  exact BlockFormDirichlet.LayerBump.divergence_mem_lie S hG U₀ hU (D0 (aC S) U₀ lam) hGrad

/-- **The ½-Lipschitz estimate of the correction map** (from `gaugeCorrectionAssembly_with_residual`). -/
theorem correction_contraction (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (A₁ : Forms[S])
    (u₁ : Fine[S] → GLN) (Y₂ : Scalars[S] → Coarse[S])
    {β r C B_R C_H : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : LatticeKappa.IsGField G U₀)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : SequenceSymmetry.UnitG' S hG
      (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N))
    (hKD : UnitMD S hG (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N))
    (hLieA : ∀ μ x, A₁ μ x ∈ G.lie)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A₁ μ x‖ ≤ (S.L : ℝ) * β)
    (hD : ∀ μ ν x, vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ (S.L : ℝ) ^ 2 * β)
    (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14) (hrs : 2 * r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hRad : 4 * (S.L : ℝ) ^ 4 * B_R * β ≤ r / 2)
    (hSmall : 16 * (B_R * (32 * 2 ^ 12 * (S.L : ℝ) ^ 2) + (1 + B_R) * C_H * C) *
      ((S.L : ℝ) ^ 4 * β + 2 * r) ≤ 1)
    (hOps : GaugeStepOperatorProperties S hG ΩD U₀ B_R C_H)
    (hY : CorrectionConstraintRemainder S hG ΩD U₀ u₁ r ((S.L : ℝ) * β) C Y₂) :
    ∀ (v w : Scalars[S]) (δ : ℝ), 0 ≤ δ → CorrectionRealSupported S hG ΩD v →
      CorrectionRealSupported S hG ΩD w → GaugeCorrectionBound S U₀ v r →
      GaugeCorrectionBound S U₀ w r → GaugeCorrectionBound S U₀ (v - w) δ →
      GaugeCorrectionBound S U₀ (correctionFixedPointMap S hG ΩD U₀ A₁ Y₂ v -
        correctionFixedPointMap S hG ΩD U₀ A₁ Y₂ w) (1 / 2 * δ) := by
  let H := correctionLift S hG ΩD U₀
  let F := correctionGreen S hG ΩD U₀
  let Z := divergenceRemainder S U₀ A₁
  let Lop := Ds1L (aC S) U₀ ∘ₗ D0L (aC S) U₀
  let source (v : Scalars[S]) := Ds1 (aC S) U₀ A₁ + Z v - Lop (H (Y₂ v))
  let Φ := correctionFixedPointMap S hG ΩD U₀ A₁ Y₂
  let E := correctionRealSubspace S hG ΩD
  let B : ℝ := (S.L : ℝ) ^ 4 * β
  let K : ℝ := (S.L : ℝ) * β
  let C_Z : ℝ := 32 * 2 ^ 12 * (S.L : ℝ) ^ 2
  let Csum := B_R * C_Z + (1 + B_R) * C_H * C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCZ : 0 ≤ C_Z := by dsimp [C_Z]; positivity
  have hCsum : 0 ≤ Csum := by dsimp [Csum]; positivity
  have hKle : K ≤ B := by
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L.trans' (by decide)
    have hL4 : (S.L : ℝ) ≤ (S.L : ℝ) ^ 4 := by
      simpa using (pow_le_pow_right₀ hL (show (1 : ℕ) ≤ 4 by decide))
    exact mul_le_mul_of_nonneg_right hL4 hβ
  have hRsmall : r ≤ (2 : ℝ)⁻¹ ^ 14 := by linarith
  have hZ := gaugeDivergenceEstimates S U₀ A₁ hRM hU.gauge hβ hβs hA hD
  have hInit (x : Fine[S]) : vectorBlockSpacing S x ^ 2 * ‖Ds1 (aC S) U₀ A₁ x‖ ≤ 4 * B :=
    (correctionInputDivergence_bound S U₀ A₁ hRM hU.gauge hD x).trans_eq (by dsimp [B]; ring)
  have hRealOps := gaugeStepOperators_supported_real S hG ΩD U₀ hU.gauge hW hK0 hKD
  have hHreal (v : Scalars[S]) (hv : CorrectionRealSupported S hG ΩD v)
      (hvb : GaugeCorrectionBound S U₀ v r) : CorrectionRealSupported S hG ΩD (H (Y₂ v)) :=
    hRealOps.2 (Y₂ v) (hY.supported_real v hv hvb).2
  have hDsReal (x : Fine[S]) : Ds1 (aC S) U₀ A₁ x ∈ G.lie :=
    BlockFormDirichlet.LayerBump.divergence_mem_lie S hG U₀ hU A₁ hLieA x
  have hSrcReal (v : Scalars[S]) (hv : CorrectionRealSupported S hG ΩD v)
      (hvb : GaugeCorrectionBound S U₀ v r) (x : Fine[S]) : source v x ∈ G.lie := by
    have hA' := correctedField_mem_lie S U₀ A₁ v hβs hRsmall hA hvb hG hU hLieA hv.2
    have hD' := BlockFormDirichlet.LayerBump.divergence_mem_lie S hG U₀ hU _ hA' x
    have hLv := u_correctionLap_mem_lie hG U₀ hU v hv.2 x
    have hLH := u_correctionLap_mem_lie hG U₀ hU (H (Y₂ v)) (hHreal v hv hvb).2 x
    have hZv : Z v x ∈ G.lie := by
      change (Ds1 (aC S) U₀ (correctedField S U₀ A₁ v) x -
        Ds1 (aC S) U₀ A₁ x - Lap (aC S) U₀ v x) ∈ G.lie
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact hG.add_mem _ (hG.add_mem _ hD' _ (G.neg_mem_lie (hDsReal x))) _ (G.neg_mem_lie hLv)
    change (Ds1 (aC S) U₀ A₁ x + Z v x - Lap (aC S) U₀ (H (Y₂ v)) x) ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ (hG.add_mem _ (hDsReal x) _ hZv) _ (G.neg_mem_lie hLH)
  have hMapReal (v : Scalars[S]) (hv : CorrectionRealSupported S hG ΩD v)
      (hvb : GaugeCorrectionBound S U₀ v r) : CorrectionRealSupported S hG ΩD (Φ v) := by
    change (-H (Y₂ v) - F (source v)) ∈ E
    exact E.sub_mem (E.neg_mem (hHreal v hv hvb)) (hRealOps.1 (source v) (hSrcReal v hv hvb))
  have hLip (v w : Scalars[S]) (δ : ℝ) (hδ : 0 ≤ δ)
      (hv : CorrectionRealSupported S hG ΩD v) (hw : CorrectionRealSupported S hG ΩD w)
      (hvb : GaugeCorrectionBound S U₀ v r) (hwb : GaugeCorrectionBound S U₀ w r)
      (hdiff : GaugeCorrectionBound S U₀ (v - w) δ) :
      GaugeCorrectionBound S U₀ (Φ v - Φ w) (1 / 2 * δ) := by
    let A_H := C_H * (8 * C * (K + 2 * r) * δ)
    let A_Z := 8 * C_Z * (B + 2 * r) * δ
    have hAH : 0 ≤ A_H := by dsimp [A_H]; positivity
    have hAZ : 0 ≤ A_Z := by dsimp [A_Z]; positivity
    have hY' := hY.lipschitz v w δ hδ hv hw hvb hwb hdiff
    have hHd : GaugeCorrectionBound S U₀ (H (Y₂ v) - H (Y₂ w)) A_H := by
      rw [← H.map_sub]
      exact hOps.2.2.2 _ (8 * C * (K + 2 * r) * δ) (by positivity) hY'
    have hZ' := (hZ.2 v w r δ hr hrs hδ hvb hwb hdiff)
    have hSrcDiff : source v - source w = Z v - Z w - Lop (H (Y₂ v) - H (Y₂ w)) := by
      rw [Lop.map_sub (H (Y₂ v)) (H (Y₂ w))]
      dsimp only [source]
      abel
    have hW : ∀ x, vectorBlockSpacing S x ^ 2 * ‖(source v - source w) x‖ ≤ A_Z + A_H := by
      rw [hSrcDiff]
      exact u_correctionSource_sub S _ _ hZ' hHd.2.2
    have hg (x : Fine[S]) : (source v - source w) x ∈ G.lieC :=
      (G.lieCSubmodule hG).sub_mem (G.lie_subset_lieC (hSrcReal v hv hvb x))
        (G.lie_subset_lieC (hSrcReal w hw hwb x))
    have hFd := hOps.2.2.1 (source v - source w) (A_Z + A_H) (by positivity) hg hW
    have hPhi : Φ v - Φ w = -(H (Y₂ v) - H (Y₂ w)) - F (source v - source w) := by
      change -H (Y₂ v) - F (source v) - (-H (Y₂ w) - F (source w)) = _
      rw [F.map_sub (source v) (source w)]
      abel
    rw [hPhi]
    have hBound := u_correctionBound_neg_sub S U₀
      (f := H (Y₂ v) - H (Y₂ w)) (g := F (source v - source w)) hAH (by positivity) hHd hFd
    apply u_correctionBound_le S U₀ hBound
    have hAHle : A_H ≤ C_H * (8 * C * (B + 2 * r) * δ) := by dsimp only [A_H]; gcongr
    have hCoeff : A_H + B_R * (A_Z + A_H) ≤ 8 * Csum * (B + 2 * r) * δ := calc
      _ = B_R * A_Z + (1 + B_R) * A_H := by ring
      _ ≤ B_R * A_Z + (1 + B_R) * (C_H * (8 * C * (B + 2 * r) * δ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hAHle (by positivity))
      _ = _ := by dsimp only [A_Z, Csum]; ring
    have hHalf : 8 * Csum * (B + 2 * r) ≤ 1 / 2 := by
      change 16 * Csum * (B + 2 * r) ≤ 1 at hSmall
      linarith only [hSmall]
    exact hCoeff.trans (mul_le_mul_of_nonneg_right hHalf hδ)
  exact hLip


/-- **Two fixed points of a ½-contraction on the ball coincide.** -/
theorem correction_fixed_point_unique (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (Φ : Scalars[S] → Scalars[S]) {r : ℝ}
    (hLip : ∀ (v w : Scalars[S]) (δ : ℝ), 0 ≤ δ → CorrectionRealSupported S hG ΩD v →
      CorrectionRealSupported S hG ΩD w → GaugeCorrectionBound S U₀ v r →
      GaugeCorrectionBound S U₀ w r → GaugeCorrectionBound S U₀ (v - w) δ →
      GaugeCorrectionBound S U₀ (Φ v - Φ w) (1 / 2 * δ))
    (v w : Scalars[S]) (hv : CorrectionRealSupported S hG ΩD v) (hw : CorrectionRealSupported S hG ΩD w)
    (hvb : GaugeCorrectionBound S U₀ v r) (hwb : GaugeCorrectionBound S U₀ w r)
    (hfv : Φ v = v) (hfw : Φ w = w) : v = w := by
  set d := ‖correctionDiamondMap S U₀ (v - w)‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hb : GaugeCorrectionBound S U₀ (v - w) d :=
    (correctionDiamondMap_norm_le_iff S U₀ (v - w) hd0).mp le_rfl
  have h := hLip v w d hd0 hv hw hvb hwb hb
  rw [hfv, hfw] at h
  have h2 := (correctionDiamondMap_norm_le_iff S U₀ (v - w) (by positivity)).mpr h
  have hz : d = 0 := by
    have : d ≤ 1 / 2 * d := h2
    linarith only [this, hd0]
  have h3 : correctionDiamondMap S U₀ (v - w) = 0 := norm_eq_zero.mp hz
  rw [map_sub, sub_eq_zero] at h3
  exact correctionDiamondMap_injective S U₀ h3

end

end CoreLean.RetainedGauge
