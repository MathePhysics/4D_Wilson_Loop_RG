import CoreLean.RetainedLandauGaugeCorrectionResidual
import CoreLean.RetainedLandauGaugeFixedPoint

/-! The quantitative self-map and contraction estimates for the Landau correction. -/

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

private lemma correctionBound_neg_sub (S : SeqDom) (U₀ : Cfg[S]) {f g : Scalars[S]}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : GaugeCorrectionBound S U₀ f A) (hg : GaugeCorrectionBound S U₀ g B) :
    GaugeCorrectionBound S U₀ (-f - g) (A + B) := by
  have hu := (correctionDiamondMap_norm_le_iff S U₀ f hA).mpr hf
  have hv := (correctionDiamondMap_norm_le_iff S U₀ g hB).mpr hg
  apply (correctionDiamondMap_norm_le_iff S U₀ _ (add_nonneg hA hB)).mp
  rw [map_sub, map_neg]
  exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hu hv)

private lemma correctionBound_le (S : SeqDom) (U₀ : Cfg[S]) {f : Scalars[S]} {r t : ℝ}
    (h : GaugeCorrectionBound S U₀ f r) (hrt : r ≤ t) : GaugeCorrectionBound S U₀ f t :=
  ⟨fun x => (h.1 x).trans hrt, fun μ x => (h.2.1 μ x).trans hrt, fun x => (h.2.2 x).trans hrt⟩

private lemma correctionSource_add (S : SeqDom) (f g : Scalars[S]) {a b : ℝ}
    (hf : ∀ x, vectorBlockSpacing S x ^ 2 * ‖f x‖ ≤ a)
    (hg : ∀ x, vectorBlockSpacing S x ^ 2 * ‖g x‖ ≤ b) (x : Fine[S]) :
    vectorBlockSpacing S x ^ 2 * ‖(f + g) x‖ ≤ a + b := by
  change vectorBlockSpacing S x ^ 2 * ‖f x + g x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (hf x) (hg x)

private lemma correctionSource_sub (S : SeqDom) (f g : Scalars[S]) {a b : ℝ}
    (hf : ∀ x, vectorBlockSpacing S x ^ 2 * ‖f x‖ ≤ a)
    (hg : ∀ x, vectorBlockSpacing S x ^ 2 * ‖g x‖ ≤ b) (x : Fine[S]) :
    vectorBlockSpacing S x ^ 2 * ‖(f - g) x‖ ≤ a + b := by
  change vectorBlockSpacing S x ^ 2 * ‖f x - g x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (hf x) (hg x)

private lemma correctionLap_mem_lie {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
    (U₀ : Cfg[S]) (hU : LatticeKappa.IsGField G U₀) (lam : Scalars[S]) (hLam : ∀ x, lam x ∈ G.lie) :
    ∀ x, Lap (aC S) U₀ lam x ∈ G.lie := by
  have hGrad (μ : Fin 4) (x : Fine[S]) : D0 (aC S) U₀ lam μ x ∈ G.lie := by
    change (a0 S : ℂ)⁻¹ •
      (Ad (U₀ μ x) (lam (x + unit (SequenceAverages.N0 S) μ)) - lam x) ∈ G.lie
    rw [← Complex.ofReal_inv, sub_eq_add_neg]
    exact G.smul_mem_lie (hG.add_mem _
      (GaugeGroup.Ad_mem_lie (hU μ x) (hLam _)) _ (G.neg_mem_lie (hLam x))) _
  exact BlockFormDirichlet.LayerBump.divergence_mem_lie S hG U₀ hU (D0 (aC S) U₀ lam) hGrad

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
/-- Solve the actual correction, assuming the quantitative site-factor remainder for the
same supported data. The radius satisfies the manuscript contraction inequalities. -/
theorem gaugeCorrectionAssembly_with_residual (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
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
    ∃ lam : Scalars[S], GaugeCorrectionSolutionAt S hG ΩD U₀ A₁ u₁ r ((S.L : ℝ) * β) lam ∧
      ‖correctionDiamondMap S U₀ lam‖ ≤
        2 * ‖correctionDiamondMap S U₀ (correctionFixedPointMap S hG ΩD U₀ A₁ Y₂ 0)‖ := by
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
    have hLv := correctionLap_mem_lie hG U₀ hU v hv.2 x
    have hLH := correctionLap_mem_lie hG U₀ hU (H (Y₂ v)) (hHreal v hv hvb).2 x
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
  have hMaps (v : Scalars[S]) (hv : CorrectionRealSupported S hG ΩD v)
      (hvb : GaugeCorrectionBound S U₀ v r) : GaugeCorrectionBound S U₀ (Φ v) r := by
    let A_H := C_H * (C * (K + r) * r)
    let A_Z := C_Z * (B + r) * r
    have hAH : 0 ≤ A_H := by dsimp [A_H]; positivity
    have hAZ : 0 ≤ A_Z := by dsimp [A_Z]; positivity
    have hH := hOps.2.2.2 (Y₂ v) (C * (K + r) * r) (by positivity) (hY.value v hv hvb)
    have hW : ∀ x, vectorBlockSpacing S x ^ 2 * ‖source v x‖ ≤ (4 * B + A_Z) + A_H :=
      correctionSource_sub S _ _
        (correctionSource_add S _ _ hInit (hZ.1 v r hr hRsmall hvb)) hH.2.2
    have hF := hOps.2.2.1 (source v) ((4 * B + A_Z) + A_H) (by positivity)
      (fun x => G.lie_subset_lieC (hSrcReal v hv hvb x)) hW
    have hN : GaugeCorrectionBound S U₀ (Φ v) (A_H + B_R * ((4 * B + A_Z) + A_H)) :=
      correctionBound_neg_sub S U₀ (f := H (Y₂ v)) (g := F (source v)) hAH (by positivity) hH hF
    apply correctionBound_le S U₀ hN
    have hAHle : A_H ≤ C_H * (C * (B + r) * r) := by dsimp only [A_H]; gcongr
    have hCoeff : A_H + B_R * (4 * B + A_Z + A_H) ≤ 4 * B_R * B + Csum * (B + r) * r := calc
      _ = 4 * B_R * B + B_R * A_Z + (1 + B_R) * A_H := by ring
      _ ≤ 4 * B_R * B + B_R * A_Z + (1 + B_R) * (C_H * (C * (B + r) * r)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hAHle (by positivity))
      _ = _ := by dsimp only [A_Z, Csum]; ring
    have hRad' : 4 * B_R * B ≤ r / 2 := by dsimp only [B]; linarith only [hRad]
    have hCon : Csum * (B + r) ≤ 1 / 16 := by
      refine (mul_le_mul_of_nonneg_left (show B + r ≤ B + 2 * r by linarith) hCsum).trans ?_
      change 16 * Csum * (B + 2 * r) ≤ 1 at hSmall
      linarith only [hSmall]
    exact hCoeff.trans (by linarith [hRad', mul_le_mul_of_nonneg_right hCon hr])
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
      exact correctionSource_sub S _ _ hZ' hHd.2.2
    have hg (x : Fine[S]) : (source v - source w) x ∈ G.lieC :=
      (G.lieCSubmodule hG).sub_mem (G.lie_subset_lieC (hSrcReal v hv hvb x))
        (G.lie_subset_lieC (hSrcReal w hw hwb x))
    have hFd := hOps.2.2.1 (source v - source w) (A_Z + A_H) (by positivity) hg hW
    have hPhi : Φ v - Φ w = -(H (Y₂ v) - H (Y₂ w)) - F (source v - source w) := by
      change -H (Y₂ v) - F (source v) - (-H (Y₂ w) - F (source w)) = _
      rw [F.map_sub (source v) (source w)]
      abel
    rw [hPhi]
    have hBound := correctionBound_neg_sub S U₀
      (f := H (Y₂ v) - H (Y₂ w)) (g := F (source v - source w)) hAH (by positivity) hHd hFd
    apply correctionBound_le S U₀ hBound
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
  obtain ⟨lam, hLamReal, hLamBound, hFixed⟩ := correction_fixed_point_exists S hG ΩD U₀ Φ hr
    (fun v hv hvb => ⟨hMapReal v hv hvb, hMaps v hv hvb⟩) hLip
  have hSolves := correctionFixedPoint_solves S hG ΩD U₀ A₁ u₁ Y₂ hK0 hKD hOps hY
    lam hLamReal hLamBound hFixed
  refine ⟨lam, ⟨hLamReal, hLamBound, hSolves.1, hSolves.2,
    correctedField_mem_lie S U₀ A₁ lam hβs hRsmall hA hLamBound hG hU hLieA hLamReal.2,
    correctedField_move_eq_gauge S U₀ A₁ lam hβs hRsmall hA hLamBound,
    correctedField_weighted_bound S U₀ A₁ lam hβs hRsmall hA hLamBound⟩, ?_⟩
  exact correction_fixed_point_residual_bound S hG ΩD U₀ Φ hr lam hLamReal hLamBound hFixed hLip

/-- The supported correction with the original quantitative bounds. -/
theorem gaugeCorrectionAssembly (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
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
    GaugeCorrectionAssemblyAt S hG ΩD U₀ A₁ u₁ r ((S.L : ℝ) * β) := by
  obtain ⟨lam, h, _⟩ := gaugeCorrectionAssembly_with_residual S hG ΩD U₀ A₁ u₁ Y₂
    hβ hr hC hBR hCH hRM hU hW hK0 hKD hLieA hA hD hβs hrs hRad hSmall hOps hY
  exact ⟨lam, h⟩

end

end CoreLean.RetainedGauge
