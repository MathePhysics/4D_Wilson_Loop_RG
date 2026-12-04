import CoreLean.RetainedLandauOperatorsPlainCutoff

/-! Assemble the two physical layer and minimiser kernels at one pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump SequenceIndex
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5500000 in
-- The same constant works for both retained inverses.
/-- The physical layer kernels and the pointwise and cutoff minimiser kernels
follow from the weighted pair and the two determining Green estimates. -/
theorem retained_landau_layer_bounds_of_determining {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    (J X : Forms) {α σ δ ρ θ Bfine Clayer BH CQ B : ℝ} (K Bβ : ℝ → ℝ)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (hσ : 0 ≤ σ) (hθ : 0 < θ) (hσθ : σ ≤ θ / 2) (hσρ : σ ≤ ρ) (hδ : δ ≤ σ)
    (hScale : Real.log S.L / RM ≤ σ / 2) (hClayer : 0 ≤ Clayer) (hBfine : 0 ≤ Bfine)
    (hK : ∀ β₀, 0 ≤ β₀ → β₀ < 1 → 0 ≤ K β₀)
    (hRM : 18 * (S.L : ℝ) ≤ RM) (hRM' : 8 * (S.L : ℝ)^2 ≤ RM)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ 2 * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hPair : RetainedLandauWeightedPairData hG ΩD V J ρ θ Bfine Clayer BH CQ)
    (hBL : Clayer * Real.sqrt N * (S.L : ℝ)^2 ≤ B)
    (hBM : 2 * retainedLandauMinimiserCutoffConstant S N σ θ Clayer 2 Bfine ≤ B)
    (hBβ : ∀ β₀, 0 ≤ β₀ → β₀ < 1 →
      retainedLandauMinimiserCutoffConstant S N σ θ Clayer 2
        (retainedLandauArbitraryCutoffLoss S σ * K β₀) ≤ Bβ β₀) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let Fπ := dirichletGpi S hG d
    let F₁ := dirichletG1 hG ΩD V J
    (∀ β₀, 0 ≤ β₀ → β₀ < 1 →
      RetainedLandauDeterminingGreenCutoff V Fπ σ β₀ (K β₀) ∧
        RetainedLandauDeterminingGreenCutoff V F₁ σ β₀ (K β₀)) →
    RetainedLandauLayerKernelBounds hG ΩD V Fπ δ B ∧
      RetainedLandauLayerKernelBounds hG ΩD V F₁ δ B ∧
      RetainedLandauMinimiserKernelBounds (G := G) ΩD U V (dirichletHpi hG ΩD V J) δ B Bβ ∧
      RetainedLandauMinimiserKernelBounds (G := G) ΩD U V (dirichletH1 hG ΩD V J) δ B Bβ := by
  intro d Fπ F₁ hCut
  have h₂ : (2 : ℝ) * S.L ≤ RM := by linarith [(show (0 : ℝ) ≤ S.L by positivity)]
  have hUnitEntry (F : Module.End ℂ Forms) (hF : F = Fπ ∨ F = F₁) :
      let T := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
        (retainedLayerGreenKernel hG V F (ΩD := ΩD))
      IsUnit T ∧
        (∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
          ‖(Ring.inverse T (single p Z)).ofLp b‖ ≤
            Clayer * Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) ∧
        (∀ β₀, 0 ≤ β₀ → β₀ < 1 → RetainedLandauDeterminingGreenCutoff V F σ β₀ (K β₀)) := by
    rcases hF with rfl | rfl
    · exact ⟨hPair.firstLayer.1, hPair.firstLayer.2, fun β₀ hβ hβ' => (hCut β₀ hβ hβ').1⟩
    · exact ⟨hPair.fullLayer.1, hPair.fullLayer.2, fun β₀ hβ hβ' => (hCut β₀ hβ hβ').2⟩
  have hL (F : Module.End ℂ Forms) (hF : F = Fπ ∨ F = F₁) :
      RetainedLandauLayerKernelBounds hG ΩD V F δ B := by
    have h := retained_landau_layer_kernel_inv_bound hG V F hClayer
      (hScale.trans (by linarith only [hσ, hσθ])) h₂ (hUnitEntry F hF).2.1
    intro c p Z hZ
    refine (h c p Z hZ).trans ?_
    have hB : 0 ≤ B := (by positivity : 0 ≤ Clayer * Real.sqrt N * (S.L : ℝ)^2).trans hBL
    have hExp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hδ.trans hσθ)
      (dB_nonneg S (layerInitialCenter c.val) (layerInitialCenter p.val))))
    gcongr
  have hFine (F : Module.End ℂ Forms) (hF : F = Fπ ∨ F = F₁) (p : Bp S) (f : Forms) (M : ℝ)
      (hM : 0 ≤ M) (hf : ∀ i x, fineAveragingWeight S σ 3 p x * ‖f i x‖ ≤ M) :
      dirichletWeightedFieldNorm V σ p (F f) ≤ Bfine * M := by
    rcases hF with rfl | rfl
    · exact (hPair.fineWeighted σ hσ hσρ p f M hM hf).1
    · exact (hPair.fineWeighted σ hσ hσρ p f M hM hf).2
  have hMins := retained_landau_operators_cutoff_of_determining hG U V J X K hWide hU hα hαs hReg hMove
    hσ hθ hσθ hScale hClayer (by norm_num : (0 : ℝ) ≤ 2) hK hRM hRM' hTrans hSum hRow hUnitEntry
  let H (F : Module.End ℂ Forms) : (LBond S → Mat) →ₗ[ℂ] Forms :=
    F ∘ₗ QseqStar S (fun _ => True) logM V ∘ₗ retainedLayerInverseL hG ΩD V F
  have hM (F : Module.End ℂ Forms) (hF : F = Fπ ∨ F = F₁)
      (hHolder : RetainedLandauMinimiserCutoffClaim (G := G) ΩD U V (H F) σ
        (fun β₀ => retainedLandauMinimiserCutoffConstant S N σ θ Clayer 2
          (retainedLandauArbitraryCutoffLoss S σ * K β₀))) :
      RetainedLandauMinimiserKernelBounds (G := G) ΩD U V (H F) δ B Bβ := by
    intro y p Z hZ W
    have hP := retained_landau_minimiser_kernel_pointwise hG V F p Z hσ hθ hσθ hScale
      hClayer (by norm_num : (0 : ℝ) ≤ 2) hBfine hRM hSum hRow (hUnitEntry F hF).1
      (hUnitEntry F hF).2.1 (hFine F hF (layerInitialCenter p.val)) y
    have hExp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (by linarith only [hδ] : δ / 2 ≤ σ / 2) (dB_nonneg S y (layerInitialCenter p.val))))
    have hBM' : 0 ≤ 2 * retainedLandauMinimiserCutoffConstant S N σ θ Clayer 2 Bfine := by
      dsimp only [retainedLandauMinimiserCutoffConstant, averagingWeightLoss, Summation.ContSeq.c1]
      positivity
    constructor
    · intro x hx i κ b
      refine (hP x hx i κ b).trans ?_
      calc
        _ = (2 * retainedLandauMinimiserCutoffConstant S N σ θ Clayer 2 Bfine) *
            p.val.ac⁻¹ ^ 4 * Real.exp (-(σ / 2 * dB S y (layerInitialCenter p.val))) * ‖Z‖ := by
          unfold retainedLandauMinimiserCutoffConstant
          ring
        _ ≤ _ := by
          have : 0 ≤ B := hBM'.trans hBM
          gcongr
    · intro β β₀ hβ hβ₀ hβ₀' ζ Z₀ Zβ hZ₀ hZβ hζ i κ b
      have h := hHolder y p Z hZ β β₀ hβ hβ₀ hβ₀' ζ Z₀ Zβ hZ₀ hZβ hζ i κ b
      have hNonneg : 0 ≤ retainedLandauMinimiserCutoffConstant S N σ θ Clayer 2
          (retainedLandauArbitraryCutoffLoss S σ * K β₀) := by
        have := hK β₀ (hβ.trans hβ₀) hβ₀'
        dsimp only [retainedLandauMinimiserCutoffConstant, averagingWeightLoss,
          retainedLandauArbitraryCutoffLoss, Summation.ContSeq.c1]
        positivity
      have hCoeff := hBβ β₀ (hβ.trans hβ₀) hβ₀'
      have hCoeff' : 0 ≤ Bβ β₀ := hNonneg.trans hCoeff
      have hInv : 0 ≤ spacing[y]⁻¹ := inv_nonneg.mpr (mul_pos (a0_pos S) (aB_pos S y)).le
      refine ⟨h.1.trans ?_, h.2.trans (mul_le_mul_of_nonneg_left ?_
        (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _))⟩ <;>
        have := (p.val.ac_pos).le <;> gcongr
  exact ⟨hL Fπ (Or.inl rfl), hL F₁ (Or.inr rfl),
    hM Fπ (Or.inl rfl) hMins.1, hM F₁ (Or.inr rfl) hMins.2⟩

end

end CoreLean.WalkLocal
