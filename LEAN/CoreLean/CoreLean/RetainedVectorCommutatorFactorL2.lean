module

public import CoreLean.RetainedVectorCommutatorFactorPointwise
public import CoreLean.RetainedWalkUnitsHolder

@[expose] public section

/-! Weighted block estimates for physical vector factor derivatives. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

omit [NeZero N] in
private theorem vectorL2_subadd (J K : Forms) :
    physicalVectorL2 (J + K) ≤ physicalVectorL2 J + physicalVectorL2 K := by
  unfold physicalVectorL2
  exact (mul_le_mul_of_nonneg_left (VecUnits.n2_add J K) (sq_nonneg (a0 S))).trans_eq (mul_add _ _ _)

set_option maxHeartbeats 2000000 in
/-- Compare the value and first signed gradient on the ambient block with
the physical estimates in the local sequence. -/
theorem retained_vector_local_block_output_l2 {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U W : Config N (SequenceAverages.N0 S)} {δ B₀ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let c := cubeC hM hR (q := q)
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalBlockL2Claims (S := T) hG Ω W δ B₀ →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 3 → p.1 ∈ tcube S q.1 c 3 →
      ∀ (ζ : Fine → ℝ), (∀ z, z ∉ block[y] → ζ z = 0) →
      ∀ J : Forms, VecUnits.SuppIn (↑block[p] : Set Fine) J →
      ∀ (b : Bool) (κ : Fin 4),
      let E := B₀ * Real.exp (-(δ * dB S y p))
      let M := ‖ζ‖ * physicalVectorL2 J
      physicalVectorL2 (HL ζ (K J)) ≤ E * (spacing[y]^2 * M) ∧
      physicalVectorL2 (HL ζ (vectorSignedDiff b (aC S) U κ (K J))) ≤ E * (spacing[y] * M) := by
  intro T Ω D c K hUW hOp hPhys y p hy hp ζ hζ J hJ b κ E M
  obtain ⟨yT, hTy, hTyScale, hTyBlk⟩ := retained_walk_unit_local_block hGeo y hy
  obtain ⟨pT, hTp, _, hTpBlk⟩ := retained_walk_unit_local_block hGeo p hp
  have hTySp : a0 T * aB T yT = spacing[y] := congrArg (a0 S * ·) hTyScale
  have hE : Real.exp (-(δ * dB T yT pT)) ≤ Real.exp (-(δ * dB S y p)) := by
    apply Real.exp_le_exp.mpr
    change -(δ * T.dF yT.1 pT.1) ≤ -(δ * S.dF y.1 p.1)
    rw [hTy, hTp]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hGeo.distance y.1 p.1) hδ)
  have hζT (z : Fine) (hz : z ∉ Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1) : ζ z = 0 :=
    hζ z (hTyBlk ▸ hz)
  have hJT : VecUnits.SuppIn
      (↑(Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : Set (Site (SequenceAverages.N0 T))) J :=
    fun μ z hz => hJ μ z (hTpBlk ▸ hz)
  let K' : Module.End ℂ Forms := GsD T hG (fun _ => True) logM W 1 D (aC_ne T)
  have hK : K = K' := hOp.vector
  have hSupp : VecUnits.SuppIn D (K' J) := fun μ z hz => GsD_out hG T W 1 D (aC_ne T) J μ hz
  obtain ⟨hV, hD, _⟩ := (hPhys yT pT b b ζ hζT).1 J hJT
  have hDκ := (physicalVectorL2_le_family (S := S) (fun ν => HL ζ (vectorSignedDiff b (aC S) W ν (K' J))) κ).trans hD
  change physicalVectorL2 (HL ζ (vectorSignedDiff b (aC S) W κ (K' J))) ≤
    (B₀ * Real.exp (-(δ * dB T yT pT))) * ((a0 T * aB T yT) * M) at hDκ
  change physicalVectorL2 (HL ζ (K' J)) ≤
    (B₀ * Real.exp (-(δ * dB T yT pT))) * ((a0 T * aB T yT)^2 * M) at hV
  rw [hTySp] at hV hDκ
  have hCompare (A : ℝ) (hA : 0 ≤ A) : (B₀ * Real.exp (-(δ * dB T yT pT))) * A ≤ E * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hB₀) hA
  have hM' : 0 ≤ M := mul_nonneg (norm_nonneg _) (physicalVectorL2_nonneg _)
  have ha : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hFrame : vectorSignedDiff (T := S) b (aC S) U κ (K' J) =
      vectorSignedDiff (T := S) b (aC S) W κ (K' J) :=
    retained_vector_signedDiff_frame (S := T) b κ hUW (K' J) hSupp
  rw [hK, hFrame]
  exact ⟨hV.trans (hCompare _ (mul_nonneg (sq_nonneg _) hM')),
    hDκ.trans (hCompare _ (mul_nonneg ha hM'))⟩

/-- The two output product terms after applying a supported scalar weight. -/
theorem retained_vector_signed_output_product
    {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hLeib : RetainedWalkCubeLeibniz U j c) (g h : Fine → ℝ) (v : Forms) (b : Bool) (κ : Fin 4) :
    HL g (vectorSignedDiff b (aC S) U κ (HL h v)) =
      HL (fun z => g z * h (walkCubeShift b κ z)) (vectorSignedDiff b (aC S) U κ v) +
        HL (fun z => g z * walkUnitRealCutoffDifference b κ h z) v := by
  funext μ z
  change (g z : ℂ) • vectorSignedDiff (T := S) b (aC S) U κ (HL h v) μ z =
    ((g z * h (walkCubeShift b κ z) : ℝ) : ℂ) • vectorSignedDiff (T := S) b (aC S) U κ v μ z +
      ((g z * walkUnitRealCutoffDifference b κ h z : ℝ) : ℂ) • v μ z
  rw [vectorSignedDiff_apply, vectorSignedDiff_apply]
  change (g z : ℂ) • signedDiff b (aC S) U κ (hmulL h (v μ)) z = _
  rw [(hLeib b κ z h (v μ)).1, ← walkUnitRealCutoffDifference_cast, smul_add, smul_smul, smul_smul]
  simp only [Complex.ofReal_mul]

set_option maxHeartbeats 2200000 in
/-- The differentiated weighted vector factor in block L², using the value
and first gradient from the same clipped local estimates. -/
theorem retained_vector_factor_DF_l2 {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hqD : (toDomainsDirichlet S hM hR hD).InD q)
    (U W : Config N (SequenceAverages.N0 S)) {δ Ch B₀ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch) :
    let hq := inD_of_inDdir S hM hR hD hqD
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let h := hWDir S hM hR hD q
    let c := cubeC hM hR (q := q)
    let m := Ch / sM S q.1
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    let F : Module.End ℂ Forms := HL (N := N) h * K * HL h
    RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD →
    RetainedWalkCubeLeibniz U q.1 c →
    (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ m) →
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalBlockL2Claims (S := T) hG Ω W δ B₀ →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      m * spacing[y] ≤ Ch →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      (∀ i μ x, x ∉ block[p] → Λ i μ x = 0) →
      ∀ (g : Fine → ℝ), (∀ x, x ∉ block[y] → g x = 0) → ∀ (b : Bool) (κ : Fin 4),
      retainedVectorUnitL2 (fun i => HL g (vectorSignedDiff b (aC S) U κ (F (Λ i)))) ≤
        2 * Ch * B₀ * ‖g‖ * spacing[y] * Real.exp (-(δ * dB S y p)) * retainedVectorUnitL2 Λ := by
  intro hq T Ω D h c m K F hGeo hLeib hFirst hUW hOp hPhys y p hy hp hRoom ι _ Λ hSrc g hg b κ
  let a := spacing[y]
  let E := Real.exp (-(δ * dB S y p))
  let C := 2 * Ch * B₀ * ‖g‖ * a * E
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hC : 0 ≤ C := by dsimp only [C, E]; positivity
  refine retained_vector_unitL2_family _ _ hC fun i => ?_
  apply le_of_mul_le_mul_left _ (pow_pos (a0_pos S) 2)
  calc
    _ = physicalVectorL2 (HL g (vectorSignedDiff b (aC S) U κ (F (Λ i)))) := rfl
    _ ≤ C * physicalVectorL2 (Λ i) := ?_
    _ = _ := by unfold physicalVectorL2; ring
  have hCut (z : Fine) : |h z| ≤ 1 := by
    have H := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
    exact (abs_of_nonneg H.1).trans_le H.2
  let φ := walkUnitRealCutoffDifference b κ h
  let g₁ z := g z * h (walkCubeShift b κ z)
  let g₂ z := g z * φ z
  let J : Forms := HL h (Λ i)
  have hφ (z : Fine) : |φ z| ≤ m := by
    have H := hFirst b κ z
    rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H
  have hg₁ : ‖g₁‖ ≤ ‖g‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro z
    rw [show g₁ z = g z * h (walkCubeShift b κ z) from rfl, norm_mul, Real.norm_eq_abs (h _)]
    exact (mul_le_mul (norm_le_pi_norm g z) (hCut _) (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) (sM_pos (S := S) q.1).le
  have hg₂ : ‖g₂‖ ≤ ‖g‖ * m := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hm)).2
    intro z
    rw [show g₂ z = g z * φ z from rfl, norm_mul, Real.norm_eq_abs (φ _)]
    exact mul_le_mul (norm_le_pi_norm g z) (hφ _) (abs_nonneg _) (norm_nonneg _)
  have hJ : physicalVectorL2 J ≤ physicalVectorL2 (Λ i) := by
    unfold physicalVectorL2
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using (VecUnits.n2_HL_le h zero_le_one hCut (Λ i))) (sq_nonneg _)
  have hJp : VecUnits.SuppIn (↑block[p] : Set Fine) J := VecUnits.HL_supp h (hSrc i)
  have hy3 := tcube_mono S q.1 c (by decide : 0 ≤ 3) hy
  have hp3 := tcube_mono S q.1 c (by decide : 0 ≤ 3) hp
  have hb₁ := (retained_vector_local_block_output_l2 hG hM hR hme heM hq hGeo hδ hB₀ hUW hOp hPhys
    y p hy3 hp3 g₁ (fun z hz => by simp only [g₁, hg z hz, zero_mul]) J hJp b κ).2
  have hb₂ := (retained_vector_local_block_output_l2 hG hM hR hme heM hq hGeo hδ hB₀ hUW hOp hPhys
    y p hy3 hp3 g₂ (fun z hz => by simp only [g₂, hg z hz, zero_mul]) J hJp b κ).1
  have hJ₀ := physicalVectorL2_nonneg J
  have hSplit : HL g (vectorSignedDiff b (aC S) U κ (F (Λ i))) =
      HL g₁ (vectorSignedDiff b (aC S) U κ (K J)) + HL g₂ (K J) :=
    retained_vector_signed_output_product hLeib g h (K J) b κ
  rw [hSplit]
  refine (vectorL2_subadd _ _).trans ((add_le_add hb₁ hb₂).trans ?_)
  let X := B₀ * ‖g‖ * E * physicalVectorL2 (Λ i)
  have hΛ₀ := physicalVectorL2_nonneg (Λ i)
  have hX : 0 ≤ X := by dsimp only [X, E]; positivity
  calc
    _ ≤ B₀ * E * (a * (‖g‖ * physicalVectorL2 (Λ i))) +
        B₀ * E * (a^2 * ((‖g‖ * m) * physicalVectorL2 (Λ i))) := by
      change (B₀ * E) * (a * (‖g₁‖ * physicalVectorL2 J)) +
        (B₀ * E) * (a^2 * (‖g₂‖ * physicalVectorL2 J)) ≤ _
      gcongr
    _ = (1 + m * a) * (a * X) := by dsimp only [X]; ring
    _ ≤ (2 * Ch) * (a * X) := mul_le_mul_of_nonneg_right (by linarith only [hRoom, hCh]) (by positivity)
    _ = _ := by dsimp only [C, X]; ring

end

end CoreLean.WalkLocal
