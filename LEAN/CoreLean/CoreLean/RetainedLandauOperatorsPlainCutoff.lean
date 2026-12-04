import CoreLean.RetainedLandauOperatorsSourceCutoff
import CoreLean.RetainedFluctuationPropagatorUniformConstant
import CoreLean.RetainedLandauOperatorsRoughTensorInput

/-! Determining cutoffs for plain sources in both corrected Greens. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
-- Use the larger of the two corrected coefficients and uniform displacement and current bounds.
/-- Both plain-source cutoff bounds with a common uniform coefficient. -/
theorem retained_landau_plain_determining_of_weighted_pair {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r σ β₀ β₁ ε B₀ Bβ B'₀ B'β c C α γ ρ θ Bfine Clayer BH CQ : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₁ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hσ : 0 ≤ σ) (hσr : σ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hε : 0 ≤ ε) (hβε : β₀ + ε ≤ β₁) (hβ₁ : β₁ ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (hV : ∀ i x, V i x ∈ G.complexified)
    (J : Forms) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (hσρ : σ ≤ ρ) (hBfine : 0 ≤ Bfine) (hCQ : 0 ≤ CQ)
    (hPair : RetainedLandauWeightedPairData hG ΩD V J ρ θ Bfine Clayer BH CQ) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let K := retainedFluctuationC5Coefficient S.L N σ (r / 64) 1 C B₀ Bβ B'β c 1 Bfine CQ
    RetainedLandauDeterminingGreenCutoff V (dirichletGpi S hG d) σ β₀ K ∧
      RetainedLandauDeterminingGreenCutoff V (dirichletG1 hG ΩD V J) σ β₀ K := by
  intro d K
  let t := Real.log S.L / RM
  let B := retainedFluctuationC5Coefficient S.L N σ t α C B₀ Bβ B'β c γ Bfine CQ
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have ht' : t ≤ r / 64 := by
    apply (div_le_iff₀ S.RMS_pos).2
    linarith only [hScale]
  have hSpacing (y : Bp S) : spacing[y]^(-2 : ℝ) = spacing[y]⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast, inv_pow]
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hSum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hBK : B ≤ K :=
    retainedFluctuation_C5_coefficient_mono S.L N hσ ht ht' hα hα₁ hC'
      hB₀ hBβ hB'β hc hγ hγ₁ hBfine hCQ
  let W₀ := (S.L : ℝ) ^ (4 : ℝ) * c
  let H := W₀ * (Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2))
  let Kψ := (1 + 12 * (S.L : ℝ) * α) *
    (Real.exp (σ * (8 * S.L + 2)) * ((1 + C * (2 ^ 15 * (S.L : ℝ)^2)) * (S.L : ℝ)^2 +
      1 * C^2 * (S.L : ℝ)^3) * (W₀ * B₀)^2 + H)
  let Extra := (H + W₀ * (2 * B'β * (1 + 2 ^ 15 * (S.L : ℝ)^2)) * Kψ) * (Real.sqrt N * CQ) * Bfine
  have hExtra : 0 ≤ Extra := by dsimp only [Extra, Kψ, H, W₀]; positivity
  constructor
  · intro base f M hM hf y β hβ hβ₀ i κ b
    have hβε' := (add_le_add hβ₀ (le_refl ε)).trans hβε
    have hCut := retainedFluctuation_Gpi_weighted_cutoff_signed hG hProp hPair.units hr hσ hσr
      hScale hSum hRM hTrans hC hB₀ hBβ hB'β hε hβ hβε' (hβε'.trans hβ₁) hWide hU
      X hα hαs hReg hMove J hγ hBfine hCQ hV hJ hJw hPair.firstUnit base
      (hPair.quadraticInput σ hσ hσρ base) f M hM
      (retainedFluctuation_block_source_of_fine_weight σ M base f hf)
      (hPair.fineWeighted σ hσ hσρ base f M hM hf).1 y b i κ
    rw [hSpacing] at hCut
    refine hCut.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hM) (sq_nonneg _))
    exact (le_of_eq (by dsimp only [B, retainedFluctuationC5Coefficient, Extra, Kψ, H, W₀, t]; ring)).trans
      ((sub_le_self _ hExtra).trans hBK)
  · intro base f M hM hf y β hβ hβ₀ i κ b
    have hβε' := (add_le_add hβ₀ (le_refl ε)).trans hβε
    have hCut := retainedFluctuation_G1_weighted_cutoff_signed hG hProp hPair.units hr hσ hσr
      hScale hSum hRM hTrans hC hB₀ hBβ hB'β hε hβ hβε' (hβε'.trans hβ₁) hWide hU
      X hα hαs hReg hMove J hγ hBfine hCQ hV hJ hJw hPair.fullUnit base
      (hPair.quadraticInput σ hσ hσρ base) f M hM
      (retainedFluctuation_block_source_of_fine_weight σ M base f hf)
      (hPair.fineWeighted σ hσ hσρ base f M hM hf).2 y b i κ
    rw [hSpacing] at hCut
    exact hCut.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBK hM) (sq_nonneg _))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
-- Spend the remaining decay on the cubed source spacing.
/-- The physical plain-source gradient cutoff bound for one corrected Green inverse. -/
theorem retained_landau_plain_output_cutoff {G : GaugeGroup N} {D : Set Fine}
    (hWide : WideDom S D) (U V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (X : Forms) {α σ δ β₀ B : ℝ}
    (hU : LatticeKappa.IsGField G U) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S D) U X α) (hMove : V = AverageHolo.moveC U (truncD S D X))
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hσ : 0 ≤ σ) (hβ₀ : β₀ ≤ 1) (hB : 0 ≤ B)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hSlack : 3 * (Real.log S.L / RM) ≤ σ - δ)
    (hF : RetainedLandauDeterminingGreenCutoff V F σ β₀ B) :
    let K := retainedLandauArbitraryCutoffLoss S σ * B * (S.L : ℝ)^6 * Real.exp (σ * (4 * S.L + 2))
    ∀ (y p : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ),
      0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
      ∀ (b : Bool) (i κ : Fin 4) (f : Forms) (M : ℝ), 0 ≤ M →
        (∀ j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f j z = 0) → (∀ j z, ‖f j z‖ ≤ M) →
        ScalarCutoffHolderBound U V y β (fun x => (ζ x : ℂ) • vectorSignedDiff b (aC S) V κ (F f) i x)
          ((K * Real.exp (-(δ * dB S y p))) * (spacing[y] * ((Z₀ + Zβ) * M))) := by
  intro K y p β hβ hβ' ζ Z₀ Zβ hZ₀ hZβ hζ b i κ f M hM hSupp hf
  let C := (S.L : ℝ)^3 * Real.exp (σ * (4 * S.L + 2))
  let M' := C * spacing[p]^3 * M
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hsp (q : Bp S) : 0 < spacing[q] := mul_pos (a0_pos S) (aB_pos S q)
  have hM' : 0 ≤ M' := mul_nonneg (mul_nonneg hC (pow_nonneg (hsp p).le _)) hM
  have hRM' : (S.L : ℝ) ≤ RM := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hL, hRM]
  have hFine (j : Fin 4) (x : Fine) : fineAveragingWeight S σ 3 p x * ‖f j x‖ ≤ M' := by
    let q : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have h := retained_landau_enlarged_source_weight p f 3 hσ hM hRM' hf hSupp q j x (mem_blk_bc S x)
    have hs : 0 < spacing[q] := mul_pos (a0_pos S) (aB_pos S q)
    have h' := (le_inv_mul_iff₀ (pow_pos hs 3)).mp h
    rw [fineAveragingWeight_eq_of_mem_block (y := q) (mem_blk_bc S x) σ 3 p, Real.rpow_ofNat]
    exact (le_of_eq (by ring)).trans h'
  have h := retained_landau_weighted_green_cutoff_of_determining hWide U V F X hU hα hαs hReg hMove
    hRM hσ hβ₀ hB hTrans hF p f M' hM' hFine y β hβ hβ' ζ Z₀ Zβ hZ₀ hZβ hζ i κ b
  have hSpacing := retained_landau_spacing_power y p 3 (ρ := σ) (δ := δ) (by simpa using hSlack)
  have hLoss : 0 ≤ retainedLandauArbitraryCutoffLoss S σ := by
    dsimp only [retainedLandauArbitraryCutoffLoss]; positivity
  have hLe :
      (retainedLandauArbitraryCutoffLoss S σ * B) * (Z₀ + Zβ) * spacing[y]⁻¹ ^ 2 *
          Real.exp (-(σ * dB S y p)) * M' ≤
        (K * Real.exp (-(δ * dB S y p))) * (spacing[y] * ((Z₀ + Zβ) * M)) := by
    calc
      _ = (retainedLandauArbitraryCutoffLoss S σ * B * (Z₀ + Zβ) * spacing[y]⁻¹ ^ 2 * C * M) *
          (spacing[p]^3 * Real.exp (-(σ * dB S y p))) := by dsimp only [M']; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hSpacing (by have := (hsp y).le; positivity)).trans_eq (by
        dsimp only [K, C]
        field_simp [(a0_pos S).ne', (aB_pos S y).ne'] <;> ring)
  exact ⟨h.1.trans hLe, h.2.trans (mul_le_mul_of_nonneg_left hLe
    (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _))⟩

end

end CoreLean.WalkLocal
