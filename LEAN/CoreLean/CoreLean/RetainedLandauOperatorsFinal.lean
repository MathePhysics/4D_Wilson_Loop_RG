import CoreLean.RetainedLandauOperatorsLargeTorus
import CoreLean.RetainedLandauOperatorsLayerBounds
import CoreLean.RetainedLandauOperatorsRoughGradient
import CoreLean.RetainedLandauOperatorsGreenPointwise
import CoreLean.WalkBlockInvSum

/-! The uniform analytic estimates and the Landau operator theorem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump SequenceIndex
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)
local notation "Beta" => {β : ℝ // 0 ≤ β ∧ β < 1}
local notation "Eps" => {ε : ℝ // 0 < ε ∧ ε ≤ 1}

private def betaAux (β : Beta) : Beta :=
  ⟨(1 + β.val) / 2, by constructor <;> linarith only [β.property.1, β.property.2]⟩

private def epsAux (β : Beta) : Eps :=
  ⟨(1 - β.val) / 4, by constructor <;> linarith only [β.property.1, β.property.2]⟩

private def epsRough (β : Beta) : Eps :=
  ⟨(betaAux β).val, by dsimp only [betaAux]; constructor <;> linarith only [β.property.1, β.property.2]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 17500000 in
-- A single smaller exponential rate pays for all physical spacing conversions.
/-- The corrected fine and layer kernels satisfy clause (iii) with
coefficients uniform over the sequences and wide configurations. -/
theorem retained_landau_uniform_estimates {G : GaugeGroup N} (hG : G.LieInput) (R : SeqDom) :
    RetainedLandauUniformEstimates hG R := by
  intro r ρ θ B₀ Bfine Clayer BH CQ C₂ Bmin hr hρ hρr hθ hθρ hB₀ hBfine hClayer hBH hCQ hC₂ hBmin
    Cβ C'₀ C'β hCβ hC'₀ hC'β
  let L := R.L
  let σ := θ / 2
  let δ := σ / 2
  let c := R.toContSeq.c1 1 (r / 4)
  let halfβ : Beta := ⟨1 / 2, by norm_num⟩
  let halfε : Eps := ⟨1 / 2, by norm_num⟩
  let zeroβ : Beta := ⟨0, by norm_num⟩
  let P := retainedLandauRoughSourceConstant L N σ B₀ (Cβ halfβ halfε) (C'₀ halfβ halfε) c 2 C₂ 1 1
  let Pβ (b : Beta) := retainedLandauRoughGradientConstant L N r σ B₀
    (Cβ (betaAux b) (epsAux b)) (C'β (betaAux b) (epsAux b))
    (Cβ (betaAux b) (epsRough b)) (C'₀ (betaAux b) (epsRough b)) c 2 1 1 C₂ CQ
  let K₀ (b : Beta) := retainedFluctuationC5Coefficient L N σ (r / 64) 1 2 B₀
    (Cβ (betaAux b) (epsAux b)) (C'β (betaAux b) (epsAux b)) c 1 Bfine CQ
  let K (β : ℝ) := if hb : 0 ≤ β ∧ β < 1 then K₀ ⟨β, hb⟩ else 0
  let loss := retainedLandauArbitraryCutoffLoss R σ
  let L₂ := (L : ℝ)^2
  let Vadd := 24 * ((L : ℝ)^3 * Real.exp (σ * (8 * L + 2))) * P * L₂
  let Layer := Clayer * Real.sqrt N * L₂
  let Min := 2 * retainedLandauMinimiserCutoffConstant R N σ θ Clayer 2 Bfine
  let B := Bmin + Bfine * (L : ℝ)^3 + (B₀ + P * L₂) + Layer + Min
  let Bβ (β : ℝ) := if hb : 0 ≤ β ∧ β < 1 then
    loss * K β * (L : ℝ)^6 * Real.exp (σ * (4 * L + 2)) + (Cβ ⟨β, hb⟩ halfε + Vadd) +
      retainedLandauMinimiserCutoffConstant R N σ θ Clayer 2 (loss * K β)
    else 0
  let Bmix (ε β : ℝ) := if hε : 0 < ε ∧ ε ≤ 1 then if hb : 0 ≤ β ∧ β < 1 then
    (C'₀ zeroβ ⟨ε, hε⟩ + P * L₂) + (C'β ⟨β, hb⟩ ⟨ε, hε⟩ + loss * Pβ ⟨β, hb⟩ * L₂)
    else 0 else 0
  let e := 1 / (32 * (L : ℝ))
  let ϱ := max (max (8 * (L : ℝ)^2) (18 * (L : ℝ))) (max (64 * Real.log L / σ)
    (max (R.toContSeq.r1 1 (r / 4)) (R.toContSeq.r1 1 (θ / 2))))
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδσ : δ ≤ σ := by dsimp only [δ]; linarith only [hσ]
  have hσρ : σ ≤ ρ := by dsimp only [σ]; linarith only [hθρ, hρ]
  have hσr : σ ≤ (r / 2) / 8 := hσρ.trans (by linarith only [hρr])
  have hδr : δ ≤ r := by dsimp only [δ]; linarith only [hσr, hr]
  have hL : (3 : ℝ) ≤ L := by exact_mod_cast R.three_le_L
  have he : 0 < e := by dsimp only [e]; positivity
  have he₁ : e ≤ 1 := by dsimp only [e]; apply (div_le_one (by positivity)).2; linarith only [hL]
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hLoss : 0 ≤ loss := by dsimp only [loss, retainedLandauArbitraryCutoffLoss]; positivity
  have hP : 0 ≤ P := retainedLandauRoughSourceConstant_nonneg L N hB₀
    (hCβ halfβ halfε) (hC'₀ halfβ halfε) hc (by norm_num) hC₂ zero_le_one zero_le_one
  have hPβ (b : Beta) : 0 ≤ Pβ b := retainedLandauRoughGradientConstant_nonneg L N hB₀
    (hCβ _ _) (hC'β _ _) (hCβ _ _) (hC'₀ _ _) hc (by norm_num) hC₂ hCQ zero_le_one zero_le_one
  have hK₀ (b : Beta) : 0 ≤ K₀ b := by
    have := hCβ (betaAux b) (epsAux b)
    have := hC'β (betaAux b) (epsAux b)
    dsimp only [K₀, retainedFluctuationC5Coefficient]
    positivity
  have hK (β : ℝ) (hb : 0 ≤ β) (hb' : β < 1) : 0 ≤ K β := by
    simp only [K, dif_pos (show 0 ≤ β ∧ β < 1 from ⟨hb, hb'⟩)]
    exact hK₀ ⟨β, hb, hb'⟩
  have hVadd : 0 ≤ Vadd := by dsimp only [Vadd, L₂]; positivity
  have hLayer : 0 ≤ Layer := by dsimp only [Layer, L₂]; positivity
  have hMin : 0 ≤ Min := by
    dsimp only [Min, retainedLandauMinimiserCutoffConstant, averagingWeightLoss, Summation.ContSeq.c1]
    positivity
  have hBp (β : Beta) : 0 ≤ Bβ β.val := by
    dsimp only [Bβ]
    rw [dif_pos β.property]
    have := hK β.val β.property.1 β.property.2
    have := hCβ β halfε
    dsimp only [retainedLandauMinimiserCutoffConstant, averagingWeightLoss, Summation.ContSeq.c1]
    positivity
  have hBm (ε : Eps) (β : Beta) : 0 ≤ Bmix ε.val β.val := by
    dsimp only [Bmix]
    rw [dif_pos ε.property, dif_pos β.property]
    have := hPβ β
    have := hC'₀ zeroβ ε
    have := hC'β β ε
    dsimp only [L₂]
    positivity
  have hBcube : 0 ≤ Bfine * (L : ℝ)^3 := by positivity
  have hPprod : 0 ≤ P * L₂ := by dsimp only [L₂]; positivity
  have hBmin' : Bmin ≤ B := by dsimp only [B]; linarith only [hLayer, hMin, hB₀, hBcube, hPprod]
  refine ⟨e, ϱ, δ, B, he, hδ, hBmin', Bβ, Bmix, ?_, ?_⟩
  · intro β ε hβ hβ' hε hε'
    exact ⟨hBp ⟨β, hβ, hβ'⟩, hBm ⟨ε, hε, hε'⟩ zeroβ, hBm ⟨ε, hε, hε'⟩ ⟨β, hβ, hβ'⟩⟩
  intro S hSL hϱ ΩD hWide U hU X J α γ hα hγ hSmall hReg hJ hJw V hV hPair hRow hQuad hPhys
  have hLS : S.L = L := hSL
  let a := a0 S
  let D := S.ef ⁻¹' ΩD
  let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
  let Fπ := dirichletGpi S hG d
  let F₁ := dirichletG1 hG ΩD V J
  let F₀ := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
  have hα₁ : α ≤ 1 := ((le_add_of_nonneg_right hγ).trans hSmall).trans he₁
  have hγ₁ : γ ≤ 1 := ((le_add_of_nonneg_left hα).trans hSmall).trans he₁
  have hαs : 32 * (S.L : ℝ) * α ≤ 1 := by
    rw [show (S.L : ℝ) = L by exact_mod_cast hLS, mul_comm]
    apply (le_div_iff₀ (by positivity)).mp
    exact (le_add_of_nonneg_right hγ).trans hSmall
  have hRM₈ : 8 * (S.L : ℝ)^2 ≤ RM[S] := by
    rw [show (S.L : ℝ) = L by exact_mod_cast hLS]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hRM₁₈ : 18 * (S.L : ℝ) ≤ RM[S] := by
    rw [show (S.L : ℝ) = L by exact_mod_cast hLS]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hGeom : 64 * Real.log S.L / σ ≤ RM[S] := by
    rw [show Real.log S.L = Real.log L by rw [hLS]]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hGeom' := (div_le_iff₀ hσ).1 hGeom
  have ht : Real.log S.L / RM[S] ≤ σ / 64 := by
    apply (div_le_iff₀ S.RMS_pos).2
    linarith only [hGeom']
  have ht₀ : 0 ≤ Real.log S.L / RM[S] := div_nonneg
    (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hSlack : 3 * (Real.log S.L / RM[S]) ≤ σ - δ := by dsimp only [δ]; linarith only [ht, hσ]
  have hSlack₂ : 2 * (Real.log S.L / RM[S]) ≤ σ - δ := by linarith only [hSlack, ht₀]
  have hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM[S] := by
    have h' := mul_le_mul_of_nonneg_right hσr S.RMS_pos.le
    linarith only [h', hGeom', (mul_nonneg hσ.le S.RMS_pos.le)]
  have hR₁ (u : ℝ) : S.toContSeq.r1 1 u = R.toContSeq.r1 1 u := by
    simp only [Summation.ContSeq.r1, SeqDom.toContSeq, hSL]
  have hcEq (u : ℝ) : S.toContSeq.c1 1 u = R.toContSeq.c1 1 u := by
    simp only [Summation.ContSeq.c1, SeqDom.toContSeq, hSL]
  have hSumR : S.toContSeq.r1 1 (r / 4) ≤ RM[S] := by
    rw [hR₁]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hϱ
  have hSumθ : S.toContSeq.r1 1 (θ / 2) ≤ RM[S] := by
    rw [hR₁]
    exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hϱ
  have hSum (y : Bp S) : (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c := by
    calc
      _ ≤ ∑ p : Bp S, Real.exp (-(r / 4 * dB S y p)) := by
        exact Finset.sum_le_sum fun p _ => Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_right (by linarith only [hr]) (dB_nonneg S y p)))
      _ ≤ c := by
        change _ ≤ R.toContSeq.c1 1 (r / 4)
        rw [← hcEq]
        exact sum_dB_le S (by positivity) hSumR y
  have hRM₃ : (3 : ℝ) * S.L ≤ RM[S] := by linarith [(show (0 : ℝ) ≤ S.L by positivity)]
  have hTrans := retained_landau_vector_transports_at_regular_move hWide hRM₃ U hU X hα hαs hReg
  have hJw' (p : Bp S) (i : Fin 4) (x : Site (SequenceAverages.N0 S))
      (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) :
      (a0 S * aB S p)^3 * ‖J i x‖ ≤ γ := by
    have hX := hJw i x
    rwa [vectorBlockSpacing, show S.toDomSeq.sc x = S.toDomSeq.sc p.1 by
      rw [← bc_of_mem_blk S.toDomSeq p.2 hx, sc_bc]] at hX
  have hFineCut (β₀ : ℝ) (hb : 0 ≤ β₀) (hb' : β₀ < 1) :
      RetainedLandauDeterminingGreenCutoff V Fπ σ β₀ (K β₀) ∧
        RetainedLandauDeterminingGreenCutoff V F₁ σ β₀ (K β₀) := by
    let b : Beta := ⟨β₀, hb, hb'⟩
    have hβε : β₀ + (epsAux b).val ≤ (betaAux b).val := by
      dsimp only [epsAux, betaAux, b]
      linarith only [hb']
    have h := retained_landau_plain_determining_of_weighted_pair hG (hPhys (betaAux b) (epsAux b))
      hr.le hσ.le hσr hScale hSum hRM₈ hTrans (by norm_num) hB₀ (hCβ _ _) (hC'β _ _)
      (epsAux b).property.1.le hβε (betaAux b).property.2.le hWide hU X hα hα₁ hαs hReg rfl hV
      J hγ hγ₁ hJ hJw' hσρ hBfine hCQ hPair
    have hKb : K β₀ = K₀ b := by
      dsimp only [K, b]
      rw [dif_pos (show 0 ≤ β₀ ∧ β₀ < 1 from ⟨hb, hb'⟩)]
    rw [hKb]
    simpa only [K₀, hLS] using h
  let layerK := retainedLandauMinimiserCutoffConstant R N σ θ Clayer 2
  have hLayerK (v : ℝ) : retainedLandauMinimiserCutoffConstant S N σ θ Clayer 2 v = layerK v := by
    simp only [layerK, retainedLandauMinimiserCutoffConstant, hcEq, averagingWeightLoss, hSL]
  have hLossEq : retainedLandauArbitraryCutoffLoss S σ = loss := by
    simp only [loss, retainedLandauArbitraryCutoffLoss, hSL]
  have hLayerAll := retained_landau_layer_bounds_of_determining hG J X (δ := δ) (B := B)
    K Bβ hWide hU hα hαs hReg rfl hσ.le hθ le_rfl hσρ hδσ
    (ht.trans (by linarith only [hσ])) hClayer.le hBfine hK hRM₁₈ hRM₈ hTrans hSumθ hRow hPair
    (by rw [hLS]; change Layer ≤ B; dsimp only [B]; linarith only [hBmin, hMin, hB₀, hBcube, hPprod])
    (by rw [hLayerK]; change Min ≤ B; dsimp only [B]; linarith only [hBmin, hLayer, hB₀, hBcube, hPprod])
    (by
      intro β hb hb'
      rw [hLayerK, hLossEq]
      dsimp only [Bβ]
      rw [dif_pos (show 0 ≤ β ∧ β < 1 from ⟨hb, hb'⟩)]
      have := hK β hb hb'
      have := hCβ ⟨β, hb, hb'⟩ halfε
      exact le_add_of_nonneg_left (by positivity))
    hFineCut
  have hNorm (p : Bp S) (b : Bool) (f : Fin 4 → Forms[S]) (M : ℝ) (hM : 0 ≤ M)
      (hf : ∀ ν j z, ‖f ν j z‖ ≤ M)
      (hSupp : ∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν j z = 0) :
      let q := physicalVectorDivergence b (aC S) V f
      let bound := P * (a * aB S p)^2 * M
      dirichletWeightedFieldNorm V σ p (Fπ q - F₀ q) ≤ bound ∧
        dirichletWeightedFieldNorm V σ p (F₁ q - F₀ q) ≤ bound := by
    intro q bound
    have h := retained_landau_rough_differences_on_enlarged_block hG (hPhys halfβ halfε) hPair.units
      hr.le hσ.le hσr hScale hSum hRM₈ hTrans (by norm_num) hB₀ (hCβ _ _) (hC'₀ _ _)
      (by norm_num [halfε]) (by norm_num [halfβ, halfε]) (by norm_num [halfε])
      hWide hU X hα hαs hReg rfl hV p J hγ hJ hJw' f hM hf hSupp b hσρ hPair hC₂
      (fun u m hm hu => hQuad u σ m p hσ.le hσρ hm hu)
    have hConst := retainedLandauRoughSourceConstant_mono L N (ρ := σ) (C := 2) hB₀ (hCβ halfβ halfε)
      (hC'₀ halfβ halfε) hc (by norm_num) hC₂ hα hγ hα₁ hγ₁
    have hCoeff : retainedLandauRoughSourceConstant S.L N σ B₀ (Cβ halfβ halfε)
        (C'₀ halfβ halfε) c 2 C₂ α γ ≤ P := by rw [hLS]; exact hConst
    have hBound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg (a * aB S p))) hM
    exact ⟨h.1.trans hBound, h.2.trans hBound⟩
  have hGrad (b₀ : Beta) (p : Bp S) (b dsgn : Bool) (i κ : Fin 4) (f : Fin 4 → Forms[S])
      (M β : ℝ) (hM : 0 ≤ M) (hf : ∀ ν j z, ‖f ν j z‖ ≤ M)
      (hSupp : ∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν j z = 0)
      (hβ : 0 ≤ β) (hb : β ≤ b₀.val) (y : Bp S) :
      let q := physicalVectorDivergence dsgn (aC S) V f
      let out (W : Forms[S]) := Real.exp (σ * dB S y p) * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff b (aC S) V κ W i)
      let E := (a * aB S y)⁻¹ ^ 2 * (Pβ b₀ * (a * aB S p)^2 * M)
      out (Fπ q - F₀ q) ≤ E ∧ out (F₁ q - F₀ q) ≤ E := by
    intro q out E
    have hβε : β + (epsAux b₀).val ≤ (epsRough b₀).val := by
      dsimp only [epsAux, epsRough, betaAux]
      linarith only [hb, b₀.property.2]
    have h := retained_landau_rough_gradient_on_enlarged_block hG
      (hPhys (betaAux b₀) (epsAux b₀)) (hPhys (betaAux b₀) (epsRough b₀))
      hr.le hσ.le hσr hScale hSum hRM₈ hTrans (by norm_num) hB₀
      (hCβ _ _) (hC'β _ _) (hCβ _ _) (hC'₀ _ _) hβ hβε (epsAux b₀).property.1.le
      le_rfl (betaAux b₀).property.2.le hWide hU X hα hαs hReg rfl hV p
      J hγ hJ hJw' f hM hf hSupp dsgn hσρ hPair hC₂ hCQ
      (fun u m hm hu => hQuad u σ m p hσ.le hσρ hm hu) y b i κ
    have hConst := retainedLandauRoughGradientConstant_mono L N (r := r) (C := 2) hσ.le hB₀
      (hCβ (betaAux b₀) (epsAux b₀)) (hC'β (betaAux b₀) (epsAux b₀))
      (hCβ (betaAux b₀) (epsRough b₀)) (hC'₀ (betaAux b₀) (epsRough b₀))
      hc (by norm_num) hC₂ hCQ hα hγ hα₁ hγ₁
    have hp : (a * aB S y)^(-2 : ℝ) = (a * aB S y)⁻¹ ^ 2 := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast, inv_pow]
    have hBound := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hConst (sq_nonneg (a * aB S p))) hM)
      (sq_nonneg (a * aB S y)⁻¹)
    exact ⟨h.1.trans (by rw [hLS, hp]; exact hBound), h.2.trans (by rw [hLS, hp]; exact hBound)⟩
  have hGreen (β₀ : Beta) (ε : Eps) (F : Module.End ℂ Forms[S]) (hF : F = Fπ ∨ F = F₁) :
      RetainedLandauGreenBounds U V F δ β₀.val ε.val B (Bβ β₀.val) (Bmix ε.val 0) (Bmix ε.val β₀.val) := by
    have hSpacing (y : Bp S) : 0 ≤ a0 S * aB S y := (mul_pos (a0_pos S) (aB_pos S y)).le
    have hFweight (p : Bp S) (f : Forms[S]) (M : ℝ) (hM : 0 ≤ M)
        (hf : ∀ i x, fineAveragingWeight S σ 3 p x * ‖f i x‖ ≤ M) :
        dirichletWeightedFieldNorm V σ p (F f) ≤ Bfine * M := by
      rcases hF with rfl | rfl
      · exact (hPair.fineWeighted σ hσ.le hσρ p f M hM hf).1
      · exact (hPair.fineWeighted σ hσ.le hσρ p f M hM hf).2
    have hDeter : RetainedLandauDeterminingGreenCutoff V F σ β₀.val (K β₀.val) := by
      rcases hF with rfl | rfl
      · exact (hFineCut β₀.val β₀.property.1 β₀.property.2).1
      · exact (hFineCut β₀.val β₀.property.1 β₀.property.2).2
    have hDiff (p : Bp S) (dsgn : Bool) (f : Fin 4 → Forms[S]) (M : ℝ) (hM : 0 ≤ M)
        (hf : ∀ ν j z, ‖f ν j z‖ ≤ M)
        (hSupp : ∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν j z = 0) :
        let q := physicalVectorDivergence dsgn (aC S) V f
        dirichletWeightedFieldNorm V σ p (F q - F₀ q) ≤ P * (a * aB S p)^2 * M := by
      rcases hF with rfl | rfl
      · exact (hNorm p dsgn f M hM hf hSupp).1
      · exact (hNorm p dsgn f M hM hf hSupp).2
    have hDiffGrad (p : Bp S) (b dsgn : Bool) (i κ : Fin 4) (f : Fin 4 → Forms[S]) (M β : ℝ)
        (hM : 0 ≤ M) (hf : ∀ ν j z, ‖f ν j z‖ ≤ M)
        (hSupp : ∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν j z = 0)
        (hβ : 0 ≤ β) (hb : β ≤ β₀.val) (y : Bp S) :
        let q := physicalVectorDivergence dsgn (aC S) V f
        Real.exp (σ * dB S y p) * scalarCutoffNorm V y β (determiningCutoff y)
          (vectorSignedDiff b (aC S) V κ (F q - F₀ q) i) ≤
          (a * aB S y)⁻¹ ^ 2 * (Pβ β₀ * (a * aB S p)^2 * M) := by
      rcases hF with rfl | rfl
      · exact (hGrad β₀ p b dsgn i κ f M β hM hf hSupp hβ hb y).1
      · exact (hGrad β₀ p b dsgn i κ f M β hM hf hSupp hβ hb y).2
    have hBplain : Bfine * (S.L : ℝ)^3 ≤ B := by
      rw [hLS]
      dsimp only [B]
      linarith only [hBmin, hLayer, hMin, hB₀, hPprod]
    have hBs : B₀ + P * (S.L : ℝ)^2 ≤ B := by
      rw [hLS]
      dsimp only [B]
      linarith only [hBmin, hLayer, hMin, hBcube]
    have hPlain := retained_landau_green_pointwise_of_weighted V F hBfine hSlack hFweight
    have hSource := retained_landau_source_pointwise_of_difference hG F (hPhys zeroβ ε).vector
      hδr hB₀ (hC'₀ _ _) hP hSlack₂ hDiff
    have hOut := retained_landau_plain_output_cutoff hWide U V F X hU hα hαs hReg rfl hRM₈
      hσ.le β₀.property.2.le (hK β₀.val β₀.property.1 β₀.property.2) hTrans hSlack hDeter
    let Vphys := (hPhys β₀ halfε).vector
    let Ephys := (hPhys β₀ ε).vector
    have hPhysMix : VectorPhysicalPropagatorClaims hG ΩD U V r β₀.val ε.val B₀
        (Cβ β₀ halfε) (C'₀ β₀ ε) (C'β β₀ ε) := by
      refine ⟨Ephys.pointwise, Ephys.sourcePointwise, Vphys.outputHolder, ?_, Ephys.blockL2⟩
      intro y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ b d i κ f M hM hf hFm
      exact ⟨(Vphys.sourceHolder y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ b d i κ f M hM hf hFm).1,
        (Ephys.sourceHolder y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ b d i κ f M hM hf hFm).2⟩
    have hMix := retained_landau_source_cutoff_of_differences hG F hPhysMix hWide hU X hα hαs hReg rfl
      hRM₈ hσ.le hδr β₀.property.2.le (hCβ _ _) (hC'β _ _) hP (hPβ β₀) hTrans
      hSlack₂ hDiff hDiffGrad
    have hBp₁ : loss * K β₀.val * (L : ℝ)^6 * Real.exp (σ * (4 * L + 2)) ≤ Bβ β₀.val := by
      dsimp only [Bβ]
      rw [dif_pos β₀.property]
      have := hK β₀.val β₀.property.1 β₀.property.2
      have := hCβ β₀ halfε
      dsimp only [retainedLandauMinimiserCutoffConstant, averagingWeightLoss, Summation.ContSeq.c1]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have hBp₂ : Cβ β₀ halfε + Vadd ≤ Bβ β₀.val := by
      dsimp only [Bβ]
      rw [dif_pos β₀.property]
      have := hK β₀.val β₀.property.1 β₀.property.2
      dsimp only [retainedLandauMinimiserCutoffConstant, averagingWeightLoss, Summation.ContSeq.c1]
      have h₁ : 0 ≤ loss * K β₀.val * (L : ℝ)^6 * Real.exp (σ * (4 * L + 2)) := by positivity
      exact (le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right (by positivity))
    have hMix₀ : C'₀ zeroβ ε + P * L₂ ≤ Bmix ε.val 0 := by
      dsimp only [Bmix]
      rw [dif_pos ε.property, dif_pos zeroβ.property]
      have := hPβ zeroβ
      have := hC'β zeroβ ε
      exact le_add_of_nonneg_right (by dsimp only [L₂]; positivity)
    have hMixβ : C'β β₀ ε + loss * Pβ β₀ * L₂ ≤ Bmix ε.val β₀.val := by
      dsimp only [Bmix]
      rw [dif_pos ε.property, dif_pos β₀.property]
      have := hC'₀ zeroβ ε
      exact le_add_of_nonneg_left (by dsimp only [L₂]; positivity)
    constructor
    · intro y p x hx b i κ f M hM hf hSupp
      obtain ⟨hv, hg⟩ := hPlain y p x hx b i κ f M hM hf hSupp
      exact ⟨hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBplain (Real.exp_pos _).le)
        (mul_nonneg (sq_nonneg _) hM)), hg.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBplain (Real.exp_pos _).le) (mul_nonneg (hSpacing y) hM))⟩
    · intro y p x hx b dsgn i κ f M hM hf
      obtain ⟨hv, hg⟩ := hSource y p x hx b dsgn i κ f M hM hf
      refine ⟨fun hs => (hv hs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBs (Real.exp_pos _).le) (mul_nonneg (hSpacing y) hM)), ?_⟩
      intro hSupp H hH hF
      have hMix₀' : C'₀ zeroβ ε + P * (S.L : ℝ)^2 ≤ Bmix ε.val 0 := by rw [hLS]; exact hMix₀
      exact (hg hSupp H hH hF).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMix₀' (Real.exp_pos _).le) (by positivity))
    · intro y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ b i κ f M hM hSupp hf
      have h := hOut y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ b i κ f M hM hSupp hf
      have h₀ : retainedLandauArbitraryCutoffLoss S σ * K β₀.val * (S.L : ℝ)^6 *
          Real.exp (σ * (4 * S.L + 2)) ≤ Bβ β₀.val := by rwa [hLossEq, hLS]
      have hle := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos (-(δ * dB S y p))).le)
        (mul_nonneg (hSpacing y) (mul_nonneg (add_nonneg hZ₀ hZβ) hM))
      exact ⟨h.1.trans hle, h.2.trans (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (hSpacing y) _))⟩
    · intro y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ b dsgn i κ f M hM hSupp hf
      obtain ⟨hVal, hD⟩ := hMix y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ b dsgn i κ f M hM hSupp hf
      have hv : Cβ β₀ halfε + 24 * ((S.L : ℝ)^3 * Real.exp (σ * (8 * S.L + 2))) * P *
          (S.L : ℝ)^2 ≤ Bβ β₀.val := by rw [hLS]; exact hBp₂
      have hd : C'β β₀ ε + retainedLandauArbitraryCutoffLoss S σ * Pβ β₀ * (S.L : ℝ)^2 ≤
          Bmix ε.val β₀.val := by rw [hLossEq, hLS]; exact hMixβ
      have hle := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hv (Real.exp_pos (-(δ * dB S y p))).le)
        (mul_nonneg (hSpacing y) (mul_nonneg (add_nonneg hZ₀ hZβ) hM))
      refine ⟨⟨hVal.1.trans hle,
        hVal.2.trans (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (hSpacing y) _))⟩, ?_⟩
      intro hβε H hH hF
      have h := hD hβε H hH hF
      have hle' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (Real.exp_pos (-(δ * dB S y p))).le)
        (by positivity : 0 ≤ (Z₀ + Zβ) * (H + M))
      exact ⟨h.1.trans hle', h.2.trans (mul_le_mul_of_nonneg_left hle' (Real.rpow_nonneg (hSpacing y) _))⟩
  refine ⟨?_, hLayerAll⟩
  intro β ε hβ hβ' hε hε'
  exact ⟨hGreen ⟨β, hβ, hβ'⟩ ⟨ε, hε, hε'⟩ Fπ (Or.inl rfl),
    hGreen ⟨β, hβ, hβ'⟩ ⟨ε, hε, hε'⟩ F₁ (Or.inr rfl)⟩

/-- The four-clause Landau theorem on the wide Dirichlet domain in the
large-torus regime of the manuscript. -/
theorem retained_landau_operators (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {ā₀ cPair c₄ cRS cDiv : ℝ} (hā₀ : 0 < ā₀) (hcPair : 0 < cPair) (hc₄ : 0 < c₄)
    (hcRS : 0 < cRS) (hcDiv : 0 < cDiv) :
    ∃ M₁ R₁ : ℕ, 10 ≤ M₁ ∧ 21 * R.L ≤ R₁ ∧ ∃ ϱb : ℝ,
      RetainedLandauOperatorsLargeTorusTheorem hG R.L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv :=
  retained_landau_operators_large_torus_of_uniform_estimates R G hGc hG hconn
    hā₀ hcPair hc₄ hcRS hcDiv (retained_landau_uniform_estimates hG R)

end

end CoreLean.WalkLocal
