import CoreLean.RetainedFluctuationPropagatorFirstCorrectionCutoff
import CoreLean.RetainedFluctuationPropagatorSecondCorrectionCutoff

/-! The weighted cutoff estimate of the corrected Green function. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
  ConcretePairing PairConcrete VecUnits Transports CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => a0 S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (a₀ * aB S p)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)

/-- The order-three fine weight gives the block source hypothesis of the
corrected cutoff estimate. -/
theorem retainedFluctuation_block_source_of_fine_weight
    (ρ M : ℝ) (base : Bp S) (f : Forms)
    (hf : ∀ i x, fineAveragingWeight S ρ 3 base x * ‖f i x‖ ≤ M) :
    ∀ p : Bp S, ∀ i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖f i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M := by
  intro p i x hx
  have h := hf i x
  rw [fineAveragingWeight_eq_of_mem_block hx, Real.rpow_ofNat] at h
  have hs : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  rw [Real.rpow_neg hs.le, Real.rpow_ofNat]
  apply (le_inv_mul_iff₀ (pow_pos hs 3)).2
  calc
    _ = weight[ρ,p,base] * spacing[p]^3 * ‖f i x‖ := by ring
    _ ≤ _ := h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
/-- The two Green corrections on a supported vector field in the weighted
field norm, without applying either corrected inverse. -/
theorem retainedFluctuation_regular_corrections_cutoff_signed {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C γ α CQ : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hβε₀ : β + ε ≤ β₀) (hβε₁ : β + ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hγ : 0 ≤ γ) (hCQ : 0 ≤ CQ)
    (hV : ∀ i x, V i x ∈ G.complexified) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ p : Bp S, ∀ i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (base : Bp S) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let size := dirichletWeightedFieldNorm V ρ base
    let L₄ := (S.L : ℝ) ^ (4 : ℝ) * c
    let B := L₄ * B₀
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let H := L₄ * (Bβ * (1 + Z))
    let E := Real.exp (ρ * (8 * S.L + 2))
    let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
    let Dg := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * (Real.log S.L / RM) + ρ) * (S.L + 4))
    let Fc := 1 + B * (1 + B) * Dg
    let Kgrad := L₄ * (2 * B'β * (1 + Z))
    let Kψ₁ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * (B + 2 * B^2) + H) * (24 * Fc)
    let K₁ := (H * (Real.sqrt N * (6 * Fc)) + Kgrad * Kψ₁) / 2
    let Kψ₂ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * B^2 + H)
    let K₂ := H + Kgrad * Kψ₂
    (∀ A, P A = A → ∀ i x, fineAveragingWeight S ρ 3 base x *
      ‖dirichletDelta2 hG ΩD V J (dirichletPcal hG d A) i x‖ ≤ CQ * size A) →
    ∀ (A : Forms), P A = A → ∀ (y : Bp S) (b : Bool) (i κ : Fin 4),
      let cut (W : Forms) := weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff b (aC S) V κ W i)
      cut (Green[hG,V,ΩD] (dirichletDeltaPi S hG d A)) ≤ spacing[y]^(-2 : ℝ) * ((K₁ * γ) * size A) ∧
        cut (Green[hG,V,ΩD] (dirichletDelta2pi hG ΩD V J A)) ≤
          spacing[y]^(-2 : ℝ) * ((K₂ * (Real.sqrt N * CQ)) * size A) := by
  intro d P size L₄ B Z H E Bcut Dg Fc Kgrad Kψ₁ K₁ Kψ₂ K₂ hSecond
  let cutoff (y : Bp S) (b : Bool) (i κ : Fin 4) (v : Forms) :=
    weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
      (vectorSignedDiff b (aC S) V κ v i)
  have h₁ (A : Forms) (hPA : P A = A) (y : Bp S) (b : Bool) (i κ : Fin 4) :
      cutoff y b i κ (Green[hG,V,ΩD] (dirichletDeltaPi S hG d A)) ≤
        spacing[y] ^ (-2 : ℝ) * ((K₁ * γ) * size A) := by
    have hData := (dirichletWeightedFieldNorm_le_iff V ρ base A).mp (le_rfl : size A ≤ size A)
    have hForward (p : Bp S) (j : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
        weight[ρ,p,base] * ‖Dfw (aC S) V j (A j) x‖ ≤ spacing[p] ^ (-2 : ℤ) * size A := by
      rw [zpow_neg, ← div_eq_inv_mul]
      change weight[ρ,p,base] * ‖Dfw (aC S) V j (A j) x‖ ≤ size A / spacing[p]^2
      apply (le_div_iff₀ (pow_pos (mul_pos (a0_pos S) (aB_pos S p)) 2)).2
      calc
        _ = weight[ρ,p,base] * spacing[p]^2 * ‖Dfw (aC S) V j (A j) x‖ := by ring
        _ ≤ _ := by
          simpa [vectorSignedDiff_apply, signedDiff, aC]
            using hData.2 p true j j x hx
    have hLie : ∀ i x, A i x ∈ G.lieC := by
      rw [← hPA]
      exact QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) A
    have h := retainedFluctuation_first_order_cutoff hG hP hUnits hr hρ hρr hScale hSum hRM hTrans
      hC hB₀ hBβ hB'β hε hβ hβε₀ hβε₁ hWide hU X hα hαs hReg hMove A J
      (dirichletWeightedFieldNorm_nonneg V ρ base A) hγ hV hLie hJ base y hData.1 hForward hJw b i κ
    exact h
  have h₂ (A : Forms) (hPA : P A = A) (y : Bp S) (b : Bool) (i κ : Fin 4) :
      cutoff y b i κ (Green[hG,V,ΩD] (dirichletDelta2pi hG ΩD V J A)) ≤
        spacing[y] ^ (-2 : ℝ) * ((K₂ * (Real.sqrt N * CQ)) * size A) := by
    let f := piF1 hG Set.univ (dirichletDelta2 hG ΩD V J (dirichletPcal hG d A))
    obtain ⟨hEq, hWeight⟩ := retainedFluctuation_delta2pi_projected_source hG ΩD V J A
      hUnits hV base (hSecond A hPA)
    have hMass : 0 ≤ Real.sqrt N * (CQ * size A) := mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hCQ (dirichletWeightedFieldNorm_nonneg V ρ base A))
    have h := retainedFluctuation_PcalT_cutoff hG hP hr hρ hρr hScale hSum hRM hTrans
      hC hB₀ hBβ hB'β hε hβ hβε₀ hβε₁ hWide hU X hα hαs hReg hMove f J
      hMass (QLieC.piF1_mem hG Set.univ _) base y hWeight b i κ
    rw [hEq]
    exact h.trans_eq (by dsimp only [K₂, Kψ₂, Kgrad]; ring)
  intro A hPA y b i κ
  exact ⟨h₁ A hPA y b i κ, h₂ A hPA y b i κ⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5400000 in
/-- The weighted signed-gradient cutoff estimate for the corrected
fine Green operator. The three terms use the plain, current-vertex and
projected quadratic cutoff estimates at the same exponent. -/
theorem retainedFluctuation_corrected_weighted_cutoff_signed {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C γ α Bfine CQ : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hβε₀ : β + ε ≤ β₀) (hβε₁ : β + ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hγ : 0 ≤ γ) (_hBfine : 0 ≤ Bfine) (hCQ : 0 ≤ CQ)
    (hV : ∀ i x, V i x ∈ G.complexified) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ p : Bp S, ∀ i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (F : Module.End ℂ Forms) (q : ℂ)
    (hSupport : ∀ f, piF1 hG (S.ef ⁻¹' ΩD) (F f) = F f)
    (hResolvent : ∀ f,
      let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
      let G₀ := Green[hG,V,ΩD]
      F f = G₀ f + G₀ (dirichletDeltaPi S hG d (F f)) +
        q • G₀ (dirichletDelta2pi hG ΩD V J (F f)))
    (base : Bp S) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let size := dirichletWeightedFieldNorm V ρ base
    let L₄ := (S.L : ℝ) ^ (4 : ℝ) * c
    let B := L₄ * B₀
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let H := L₄ * (Bβ * (1 + Z))
    let E := Real.exp (ρ * (8 * S.L + 2))
    let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
    let Dg := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * (Real.log S.L / RM) + ρ) * (S.L + 4))
    let Fc := 1 + B * (1 + B) * Dg
    let Kgrad := L₄ * (2 * B'β * (1 + Z))
    let Kψ₁ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * (B + 2 * B^2) + H) * (24 * Fc)
    let K₁ := (H * (Real.sqrt N * (6 * Fc)) + Kgrad * Kψ₁) / 2
    let Kψ₂ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * B^2 + H)
    let K₂ := H + Kgrad * Kψ₂
    let C₅ := H * Real.sqrt N + (K₁ * γ + ‖q‖ * (K₂ * (Real.sqrt N * CQ))) * Bfine
    (∀ A, P A = A → ∀ i x, fineAveragingWeight S ρ 3 base x *
      ‖dirichletDelta2 hG ΩD V J (dirichletPcal hG d A) i x‖ ≤ CQ * size A) →
    ∀ (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ p : Bp S, ∀ i x, x ∈ block[p] → weight[ρ,p,base] * ‖f i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M) →
      size (F f) ≤ Bfine * M →
      ∀ y (b : Bool) i κ, weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff b (aC S) V κ (F f) i) ≤ spacing[y] ^ (-2 : ℝ) * (C₅ * M) := by
  intro d P size L₄ B Z H E Bcut Dg Fc Kgrad Kψ₁ K₁ Kψ₂ K₂ C₅ hSecond f M hM hf hSize
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum base)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁, Kψ₁, Kgrad, Fc, Dg, B, H, E, Bcut, L₄]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂, Kψ₂, Kgrad, B, H, E, Bcut, L₄]; positivity
  have hρ' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM :=
    hScale.trans (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' (p : Bp S) : (∑ q : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S p q))) ≤ c := by
    refine (Finset.sum_le_sum fun q _ => ?_).trans (hSum p)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S p q)))
  let cutoff (y : Bp S) (b : Bool) (i κ : Fin 4) (v : Forms) :=
    weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
      (vectorSignedDiff b (aC S) V κ v i)
  have h₀ (y : Bp S) (b : Bool) (i κ : Fin 4) : cutoff y b i κ (Green[hG,V,ΩD] f) ≤
      spacing[y] ^ (-2 : ℝ) * (H * Real.sqrt N * M) := by
    have h := retainedFluctuation_vector_plain_weighted_cutoff_any hG hP.vector hr hρ hρ' hScale'
      hRM hBβ hβ ((le_add_of_nonneg_right hε).trans hβε₀) ((le_add_of_nonneg_right hε).trans hβε₁)
      base y (hSum' y) f hM hf b i κ
    exact h.trans_eq (by dsimp only [H, L₄, Z]; ring)
  have hCorrections := retainedFluctuation_regular_corrections_cutoff_signed hG hP hUnits hr hρ hρr
    hScale hSum hRM hTrans hC hB₀ hBβ hB'β hε hβ hβε₀ hβε₁ hWide hU X hα hαs hReg hMove
    J hγ hCQ hV hJ hJw base hSecond
  intro y b i κ
  let G₀ := Green[hG,V,ΩD]
  let u := G₀ (dirichletDeltaPi S hG d (F f))
  let v := G₀ (dirichletDelta2pi hG ΩD V J (F f))
  have hY : P (F f) = F f := hSupport f
  have hAdd (A B : Forms) : cutoff y b i κ (A + B) ≤ cutoff y b i κ A + cutoff y b i κ B := by
    dsimp only [cutoff]
    rw [map_add, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (retainedFluctuation_cutoffNorm_add_le V y β _ _ _) (Real.exp_pos _).le
  have hScaleCut (A : Forms) : cutoff y b i κ (q • A) ≤ ‖q‖ * cutoff y b i κ A := by
    dsimp only [cutoff]
    rw [map_smul, Pi.smul_apply, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (retainedFluctuation_cutoffNorm_smul_le V y β _ _ _) (Real.exp_pos _).le
  have hsp : 0 ≤ spacing[y] ^ (-2 : ℝ) :=
    Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _
  have hFactor : 0 ≤ K₁ * γ + ‖q‖ * (K₂ * (Real.sqrt N * CQ)) := by positivity
  change cutoff y b i κ (F f) ≤ _
  calc
    _ = cutoff y b i κ (G₀ f + u + q • v) := congrArg (cutoff y b i κ) (hResolvent f)
    _ ≤ cutoff y b i κ (G₀ f) + cutoff y b i κ u + ‖q‖ * cutoff y b i κ v :=
      (hAdd _ _).trans (add_le_add (hAdd _ _) (hScaleCut _))
    _ ≤ spacing[y] ^ (-2 : ℝ) * (H * Real.sqrt N * M) +
        spacing[y] ^ (-2 : ℝ) * ((K₁ * γ) * size (F f)) +
        ‖q‖ * (spacing[y] ^ (-2 : ℝ) * ((K₂ * (Real.sqrt N * CQ)) * size (F f))) :=
      add_le_add (add_le_add (h₀ y b i κ) (hCorrections (F f) hY y b i κ).1)
        (mul_le_mul_of_nonneg_left (hCorrections (F f) hY y b i κ).2 (norm_nonneg _))
    _ = spacing[y] ^ (-2 : ℝ) *
        (H * Real.sqrt N * M + (K₁ * γ + ‖q‖ * (K₂ * (Real.sqrt N * CQ))) * size (F f)) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hSize hFactor)) hsp).trans_eq ?_
      dsimp only [C₅]
      ring

set_option maxRecDepth 4096 in
/-- The weighted signed-gradient cutoff estimate for the corrected
fine Green operator. The three terms use the plain, current-vertex and
projected quadratic cutoff estimates at the same exponent. -/
theorem retainedFluctuation_G1_weighted_cutoff_signed {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C γ α Bfine CQ : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hβε₀ : β + ε ≤ β₀) (hβε₁ : β + ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hγ : 0 ≤ γ) (_hBfine : 0 ≤ Bfine) (hCQ : 0 ≤ CQ)
    (hV : ∀ i x, V i x ∈ G.complexified) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ p : Bp S, ∀ i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (base : Bp S) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := dirichletG1 hG ΩD V J
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let size := dirichletWeightedFieldNorm V ρ base
    let L₄ := (S.L : ℝ) ^ (4 : ℝ) * c
    let B := L₄ * B₀
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let H := L₄ * (Bβ * (1 + Z))
    let E := Real.exp (ρ * (8 * S.L + 2))
    let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
    let Dg := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * (Real.log S.L / RM) + ρ) * (S.L + 4))
    let Fc := 1 + B * (1 + B) * Dg
    let Kgrad := L₄ * (2 * B'β * (1 + Z))
    let Kψ₁ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * (B + 2 * B^2) + H) * (24 * Fc)
    let K₁ := (H * (Real.sqrt N * (6 * Fc)) + Kgrad * Kψ₁) / 2
    let Kψ₂ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * B^2 + H)
    let K₂ := H + Kgrad * Kψ₂
    let C₅ := H * Real.sqrt N + (K₁ * γ + K₂ * (Real.sqrt N * CQ)) * Bfine
    (∀ A, P A = A → ∀ i x, fineAveragingWeight S ρ 3 base x *
      ‖dirichletDelta2 hG ΩD V J (dirichletPcal hG d A) i x‖ ≤ CQ * size A) →
    ∀ (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ p : Bp S, ∀ i x, x ∈ block[p] → weight[ρ,p,base] * ‖f i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M) →
      size (F f) ≤ Bfine * M →
      ∀ y (b : Bool) i κ, weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff b (aC S) V κ (F f) i) ≤ spacing[y] ^ (-2 : ℝ) * (C₅ * M) := by
  intro d F P size L₄ B Z H E Bcut Dg Fc Kgrad Kψ₁ K₁ Kψ₂ K₂ C₅ hSecond f M hM hf hSize y b i κ
  have hSupport (f : Forms) : P (F f) = F f := P_cinv
    (T := dirichletG1Operator hG ΩD V J) (piF1_idem hG (S.ef ⁻¹' ΩD)) f
  have hResolvent := retainedFluctuation_G1_resolvent hG ΩD V J hUnits hFine
  have h := retainedFluctuation_corrected_weighted_cutoff_signed hG hP hUnits hr hρ hρr hScale hSum hRM hTrans
    hC hB₀ hBβ hB'β hε hβ hβε₀ hβε₁ hWide hU X hα hαs hReg hMove J hγ _hBfine hCQ hV hJ hJw
    F 1 hSupport (fun f => by simpa only [one_smul] using hResolvent f)
    base hSecond f M hM hf hSize y b i κ
  simpa only [norm_one, one_mul, C₅, H, L₄, Z, K₁, Kψ₁, K₂, Kψ₂, Kgrad, Bcut, Fc, Dg, E, B]
    using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5400000 in
/-- The weighted backward-gradient cutoff estimate for the corrected
fine Green operator. The three terms use the plain, current-vertex and
projected quadratic cutoff estimates at the same exponent. -/
theorem retainedFluctuation_G1_weighted_cutoff {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C γ α Bfine CQ : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hβε₀ : β + ε ≤ β₀) (hβε₁ : β + ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hγ : 0 ≤ γ) (_hBfine : 0 ≤ Bfine) (hCQ : 0 ≤ CQ)
    (hV : ∀ i x, V i x ∈ G.complexified) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ p : Bp S, ∀ i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (base : Bp S) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := dirichletG1 hG ΩD V J
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let size := dirichletWeightedFieldNorm V ρ base
    let L₄ := (S.L : ℝ) ^ (4 : ℝ) * c
    let B := L₄ * B₀
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let H := L₄ * (Bβ * (1 + Z))
    let E := Real.exp (ρ * (8 * S.L + 2))
    let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
    let Dg := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * (Real.log S.L / RM) + ρ) * (S.L + 4))
    let Fc := 1 + B * (1 + B) * Dg
    let Kgrad := L₄ * (2 * B'β * (1 + Z))
    let Kψ₁ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * (B + 2 * B^2) + H) * (24 * Fc)
    let K₁ := (H * (Real.sqrt N * (6 * Fc)) + Kgrad * Kψ₁) / 2
    let Kψ₂ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * B^2 + H)
    let K₂ := H + Kgrad * Kψ₂
    let C₅ := H * Real.sqrt N + (K₁ * γ + K₂ * (Real.sqrt N * CQ)) * Bfine
    (∀ A, P A = A → ∀ i x, fineAveragingWeight S ρ 3 base x *
      ‖dirichletDelta2 hG ΩD V J (dirichletPcal hG d A) i x‖ ≤ CQ * size A) →
    ∀ (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ p : Bp S, ∀ i x, x ∈ block[p] → weight[ρ,p,base] * ‖f i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M) →
      size (F f) ≤ Bfine * M →
      ∀ y i, weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff false (aC S) V i (F f) i) ≤ spacing[y] ^ (-2 : ℝ) * (C₅ * M) := by
  intro d F P size L₄ B Z H E Bcut Dg Fc Kgrad Kψ₁ K₁ Kψ₂ K₂ C₅ hSecond f M hM hf hSize y i
  exact retainedFluctuation_G1_weighted_cutoff_signed hG hP hUnits hr hρ hρr hScale hSum hRM hTrans
    hC hB₀ hBβ hB'β hε hβ hβε₀ hβε₁ hWide hU X hα hαs hReg hMove J hγ _hBfine hCQ hV hJ hJw
    hFine base hSecond f M hM hf hSize y false i i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5400000 in
/-- The weighted signed-gradient cutoff estimate for the first-order
corrected Green operator. The quadratic term of the resolvent vanishes. -/
theorem retainedFluctuation_Gpi_weighted_cutoff_signed {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C γ α Bfine CQ : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hε : 0 ≤ ε) (hβ : 0 ≤ β) (hβε₀ : β + ε ≤ β₀) (hβε₁ : β + ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (J : Forms) (hγ : 0 ≤ γ) (_hBfine : 0 ≤ Bfine) (hCQ : 0 ≤ CQ)
    (hV : ∀ i x, V i x ∈ G.complexified) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ p : Bp S, ∀ i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (hFine : let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
      IsUnit (ckern (piF1 hG d.ΩD)
        (DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)))
    (base : Bp S) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := dirichletGpi S hG d
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let size := dirichletWeightedFieldNorm V ρ base
    let L₄ := (S.L : ℝ) ^ (4 : ℝ) * c
    let B := L₄ * B₀
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    let H := L₄ * (Bβ * (1 + Z))
    let E := Real.exp (ρ * (8 * S.L + 2))
    let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
    let Dg := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * (Real.log S.L / RM) + ρ) * (S.L + 4))
    let Fc := 1 + B * (1 + B) * Dg
    let Kgrad := L₄ * (2 * B'β * (1 + Z))
    let Kψ₁ := (1 + 12 * (S.L : ℝ) * α) * (E * Bcut * (B + 2 * B^2) + H) * (24 * Fc)
    let K₁ := (H * (Real.sqrt N * (6 * Fc)) + Kgrad * Kψ₁) / 2
    let C₅ := H * Real.sqrt N + (K₁ * γ) * Bfine
    (∀ A, P A = A → ∀ i x, fineAveragingWeight S ρ 3 base x *
      ‖dirichletDelta2 hG ΩD V J (dirichletPcal hG d A) i x‖ ≤ CQ * size A) →
    ∀ (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ p : Bp S, ∀ i x, x ∈ block[p] → weight[ρ,p,base] * ‖f i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M) →
      size (F f) ≤ Bfine * M →
      ∀ y (b : Bool) i κ, weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff b (aC S) V κ (F f) i) ≤ spacing[y] ^ (-2 : ℝ) * (C₅ * M) := by
  intro d F P size L₄ B Z H E Bcut Dg Fc Kgrad Kψ₁ K₁ C₅ hSecond f M hM hf hSize y b i κ
  let T := DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S)
  let D := dirichletDeltaPi S hG d
  have hId : ∀ A, P (P A) = P A := piF1_idem hG (S.ef ⁻¹' ΩD)
  have hSupport (f : Forms) : P (F f) = F f := P_cinv (T := T - D) hId f
  have hResolvent (f : Forms) :
      F f = Green[hG,V,ΩD] f + Green[hG,V,ΩD] (D (F f)) := by
    have hEq : P ((T - D) (F f)) = P f := P_T_cinv hId hFine f
    exact compressed_solution_eq_add P T D hId hUnits.2.2 (hSupport f) hEq
  have h := retainedFluctuation_corrected_weighted_cutoff_signed hG hP hUnits hr hρ hρr hScale hSum hRM hTrans
    hC hB₀ hBβ hB'β hε hβ hβε₀ hβε₁ hWide hU X hα hαs hReg hMove J hγ _hBfine hCQ hV hJ hJw
    F 0 hSupport (fun f => by simpa only [zero_smul, add_zero] using hResolvent f)
    base hSecond f M hM hf hSize y b i κ
  rw [norm_zero, zero_mul, add_zero] at h
  exact h

end

end CoreLean.WalkLocal
