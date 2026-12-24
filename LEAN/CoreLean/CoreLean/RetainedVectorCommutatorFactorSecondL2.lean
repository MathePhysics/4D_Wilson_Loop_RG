module

public import CoreLean.RetainedVectorCommutatorFactorL2
public import CoreLean.WalkVectorDirichletSecondSourceL2

@[expose] public section

/-! Second output differences of the local vector Green response. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks
  RegularAverages Transports ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

/-- The frame comparison for the second signed derivative in weighted
physical L². The transport control is used on the support of the weight. -/
theorem retained_vector_weighted_second_frame_l2
    {D Y : Set Fine} {U W : Config N (SequenceAverages.N0 S)}
    (hUW : ∀ μ z, z ∈ nearD S D → U μ z = W μ z)
    (b d : Bool) (κ ν : Fin 4) (v : Forms) (hv : VecUnits.SuppIn D v)
    (ζ : Fine → ℝ) (hζ : ∀ z ∉ Y, ζ z = 0)
    (hU : ∀ z ∈ Y, ∀ Z, hs (Ad (U κ z) Z) ≤ 2 * hs Z)
    (hW : ∀ z ∈ Y, z ∉ nearD S D → (W κ z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    let F (V : Config N (SequenceAverages.N0 S)) :=
      HL ζ (vectorSignedDiff b (aC S) V κ (vectorSignedDiff d (aC S) V ν v))
    physicalVectorL2 (F U) ≤ 2 * physicalVectorL2 (F W) := by
  intro F
  have hLocal (i : Fin 4) (z : Fine) : hs (F U i z) ≤ 2 * hs (F W i z) := by
    by_cases hz : z ∈ Y
    · change hs ((ζ z : ℂ) • vectorSignedDiff (T := S) b (aC S) U κ
        (vectorSignedDiff d (aC S) U ν v) i z) ≤ 2 *
        hs ((ζ z : ℂ) • vectorSignedDiff (T := S) b (aC S) W κ (vectorSignedDiff d (aC S) W ν v) i z)
      rw [vectorSignedDiff_apply, vectorSignedDiff_apply]
      have hDiff (V : Config N (SequenceAverages.N0 S)) :
          (vectorSignedDiff (T := S) d (aC S) V ν v) i = signedDiff d (aC S) V ν (v i) :=
        funext (vectorSignedDiff_apply d (aC S) V ν v i)
      rw [hDiff U, hDiff W, hs_smul, hs_smul]
      exact (mul_le_mul_of_nonneg_left
        (signedDiff_signedDiff_frame_hs_le_at b d (aC S) κ ν hUW (v i) (hv i) z (hU z hz) (hW z hz))
        (norm_nonneg _)).trans_eq (by ring)
    · have H (V : Config N (SequenceAverages.N0 S)) : F V i z = 0 := by
        change (ζ z : ℂ) • vectorSignedDiff (T := S) b (aC S) V κ
          (vectorSignedDiff d (aC S) V ν v) i z = 0
        rw [hζ z hz, Complex.ofReal_zero, zero_smul]
      rw [H U, H W]
      linarith only [hs_nonneg (0 : Mat)]
  have hSum : VecUnits.n2 (F U) ≤ 2 * VecUnits.n2 (F W) := by
    have hSq : (∑ w : Fin 4 × Fine, hs2 (F U w.1 w.2)) ≤ (2 : ℝ)^2 * ∑ w : Fin 4 × Fine, hs2 (F W w.1 w.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← hs_sq, ← hs_sq, ← mul_pow]
      exact pow_le_pow_left₀ (hs_nonneg _) (hLocal w.1 w.2) 2
    unfold VecUnits.n2
    exact (Real.sqrt_le_sqrt hSq).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
  unfold physicalVectorL2
  exact (mul_le_mul_of_nonneg_left hSum (sq_nonneg (a0 S))).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
/-- The second output gradient of the physical local vector inverse at
the manuscript's rate, with the collar comparison factor two. -/
theorem retained_vector_local_block_second_l2 {G : GaugeGroup N} (hG : G.LieInput)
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
    (∀ ν z, z ∉ nearD T D → (W ν z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalBlockL2Claims (S := T) hG Ω W δ B₀ →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 3 → p.1 ∈ tcube S q.1 c 3 →
      ∀ (ζ : Fine → ℝ), (∀ z, z ∉ block[y] → ζ z = 0) →
      ∀ J : Forms, VecUnits.SuppIn (↑block[p] : Set Fine) J →
      ∀ (b d : Bool) (κ ν : Fin 4),
      (∀ z ∈ block[y], ∀ Z, hs (Ad (U κ z) Z) ≤ 2 * hs Z) →
      physicalVectorL2 (HL ζ (vectorSignedDiff b (aC S) U κ (vectorSignedDiff d (aC S) U ν (K J)))) ≤
        (2 * B₀ * Real.exp (-(δ * dB S y p))) * (‖ζ‖ * physicalVectorL2 J) := by
  intro T Ω D c K hUW hW hOp hPhys y p hy hp ζ hζ J hJ b d κ ν hU
  obtain ⟨yT, hTy, _, hTyBlk⟩ := retained_walk_unit_local_block hGeo y hy
  obtain ⟨pT, hTp, _, hTpBlk⟩ := retained_walk_unit_local_block hGeo p hp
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
  let Y : Set (Site (SequenceAverages.N0 T)) := (↑block[y] : Set Fine)
  have hFrame := retained_vector_weighted_second_frame_l2 (S := T) (Y := Y) hUW b d κ ν (K' J)
    hSupp ζ hζ hU (fun z _ => hW κ z)
  rw [hK]
  refine hFrame.trans ?_
  let F (k : Fin 4 × Fin 4) := HL ζ
    (vectorSignedDiff (T := S) b (aC S) W k.1 (vectorSignedDiff d (aC S) W k.2 (K' J)))
  have hL := ((hPhys yT pT b d ζ hζT).1 J hJT).2.2
  change physicalVectorFamilyL2 F ≤
    (B₀ * Real.exp (-(δ * dB T yT pT))) * (‖ζ‖ * physicalVectorL2 J) at hL
  refine (mul_le_mul_of_nonneg_left ((physicalVectorL2_le_family F (κ, ν)).trans hL) (by norm_num)).trans ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hB₀)
    (mul_nonneg (norm_nonneg ζ) (physicalVectorL2_nonneg J))
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

/-- Applying the same physical product rule twice gives four terms for
the weighted second output difference. -/
theorem retained_vector_signed_second_output_product
    {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (hLeib : RetainedWalkCubeLeibniz U j c) (g h : Fine → ℝ) (v : Forms) (b d : Bool) (κ ν : Fin 4) :
    let T (z : Fine) := h (walkCubeShift d ν z)
    let φ := walkUnitRealCutoffDifference d ν h
    let D := vectorSignedDiff (T := S) b (aC S) U κ
    let D' := vectorSignedDiff (T := S) d (aC S) U ν
    HL g (D (D' (HL h v))) =
      (HL (fun z => g z * T (walkCubeShift b κ z)) (D (D' v)) +
        HL (fun z => g z * walkUnitRealCutoffDifference b κ T z) (D' v)) +
      (HL (fun z => g z * φ (walkCubeShift b κ z)) (D v) +
        HL (fun z => g z * walkUnitRealCutoffDifference b κ φ z) v) := by
  intro T φ D D'
  have hOne (f : Forms) : HL (fun _ : Fine => 1) f = f := by
    funext μ z
    change ((1 : ℝ) : ℂ) • f μ z = f μ z
    simp
  have hInner := retained_vector_signed_output_product hLeib (fun _ => 1) h v d ν
  simp only [hOne, one_mul] at hInner
  change D' (HL h v) = HL T (D' v) + HL φ v at hInner
  rw [hInner, map_add D, map_add]
  rw [retained_vector_signed_output_product hLeib g T (D' v) b κ,
    retained_vector_signed_output_product hLeib g φ v b κ]

set_option maxHeartbeats 3800000 in
/-- The second signed derivative of the weighted cutoff factor, using
the second cutoff difference only where the local inverse has support. -/
theorem retained_vector_factor_DDF_l2_at {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U W : Config N (SequenceAverages.N0 S)} {δ Ch B₀ : ℝ}
    (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let c := cubeC hM hR (q := q)
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    (∀ ν z, z ∉ nearD T D → (W ν z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalBlockL2Claims (S := T) hG Ω W δ B₀ →
    RetainedWalkCubeLeibniz U q.1 c →
    ∀ (h : Fine → ℝ), (∀ z, |h z| ≤ 1) →
    (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1) →
    (∀ b d κ ν z, S.ef z ∈ ΩD →
      ‖walkCubeCutoffDifference b κ (walkUnitRealCutoffDifference d ν h) z‖ ≤ Ch / (sM S q.1)^2) →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p →
      ∀ g : Fine → ℝ, (∀ z, z ∉ block[y] → g z = 0) →
      ∀ A : Forms, VecUnits.SuppIn (↑block[p] : Set Fine) A → ∀ (b d : Bool) (κ ν : Fin 4),
      physicalVectorL2 (HL g (vectorSignedDiff b (aC S) U κ
        (vectorSignedDiff d (aC S) U ν (HL h (K (HL h A)))))) ≤
        5 * Ch * B₀ * ‖g‖ * Real.exp (-(δ * dB S y p)) * physicalVectorL2 A := by
  intro T Ω D c K hUW hW hOp hPhys hLeib h hh hFirst hSecond y p hy hp hNear g hg A hA b d κ ν
  classical
  let a := a0 S * aB S y
  let M := sM S q.1
  let m := Ch / M
  let m₂ := Ch / M^2
  let J : Forms := HL h A
  let v : Forms := K J
  let D₁ := vectorSignedDiff (T := S) b (aC S) U κ
  let D₂ := vectorSignedDiff (T := S) d (aC S) U ν
  let h' z := h (walkCubeShift d ν z)
  let φ := walkUnitRealCutoffDifference d ν h
  let φ₀ z := h' (walkCubeShift b κ z)
  let φ₁ := walkUnitRealCutoffDifference b κ h'
  let φ₂ z := φ (walkCubeShift b κ z)
  let φ₃ := walkUnitRealCutoffDifference b κ φ
  let φD (z : Fine) := if z ∈ D then φ₃ z else 0
  let f₀ z := g z * φ₀ z
  let f₁ z := g z * φ₁ z
  let f₂ z := g z * φ₂ z
  let f₃ z := g z * φD z
  have hMpos : 0 < M := sM_pos (S := S) q.1
  have hCh₀ := zero_le_one.trans hCh
  have hm : 0 ≤ m := div_nonneg hCh₀ hMpos.le
  have hm₂ : 0 ≤ m₂ := div_nonneg hCh₀ (sq_nonneg _)
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have haM : a ≤ M := by
    have H : (Ch / M) * a ≤ Ch := hRoom
    rw [div_mul_eq_mul_div, div_le_iff₀ hMpos] at H
    exact le_of_mul_le_mul_left H (zero_lt_one.trans_le hCh)
  have hRoom₂ : m₂ * a^2 ≤ Ch := by
    have H := pow_le_pow_left₀ (div_nonneg ha hMpos.le) ((div_le_one hMpos).mpr haM) 2
    calc
      _ = Ch * (a / M)^2 := by dsimp only [m₂]; ring
      _ ≤ Ch * 1^2 := mul_le_mul_of_nonneg_left H hCh₀
      _ = Ch := by ring
  have hΦ₀ (z : Fine) : |φ₀ z| ≤ 1 := hh _
  have hΦ₂ (z : Fine) : |φ₂ z| ≤ m := by
    have H := hFirst d ν (walkCubeShift b κ z)
    rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H
  have hΦ₁ (z : Fine) : |φ₁ z| ≤ m := by
    have hComm : walkCubeShift (S := S) d ν (walkCubeShift b κ z) =
        walkCubeShift b κ (walkCubeShift d ν z) := by
      cases b <;> cases d <;> simp [walkCubeShift, sub_eq_add_neg, add_right_comm]
    have H := hFirst b κ (walkCubeShift d ν z)
    rw [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H
    change |(h (walkCubeShift d ν (walkCubeShift b κ z)) - h (walkCubeShift d ν z)) / a0 S| ≤ m
    rw [hComm]
    exact H
  have hΦ₃ (z : Fine) : |φD z| ≤ m₂ := by
    by_cases hz : z ∈ D
    · have H := hSecond b d κ ν z hz.1
      rw [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H
      simpa only [φD, ite_eq_left hz] using H
    · simp only [φD, ite_eq_right hz, abs_zero]
      exact hm₂
  have hGWt : VecUnits.IsWt (↑block[y] : Set Fine) g ‖g‖ :=
    ⟨hg, fun z => by simpa only [← Real.norm_eq_abs] using norm_le_pi_norm g z⟩
  have hF₀ := VecUnits.isWt_mul hGWt φ₀ zero_le_one (fun z _ => hΦ₀ z)
  have hF₁ := VecUnits.isWt_mul hGWt φ₁ hm (fun z _ => hΦ₁ z)
  have hF₂ := VecUnits.isWt_mul hGWt φ₂ hm (fun z _ => hΦ₂ z)
  have hF₃ := VecUnits.isWt_mul hGWt φD hm₂ (fun z _ => hΦ₃ z)
  have normWt (f : Fine → ℝ) {B : ℝ} (hB : 0 ≤ B) (hF : VecUnits.IsWt (↑block[y] : Set Fine) f B) : ‖f‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg hB).mpr fun z => by simpa only [Real.norm_eq_abs] using hF.2 z
  have hf₀ := (normWt f₀ (mul_nonneg (norm_nonneg g) zero_le_one) hF₀).trans_eq (mul_one _)
  have hf₁ := normWt f₁ (mul_nonneg (norm_nonneg g) hm) hF₁
  have hf₂ := normWt f₂ (mul_nonneg (norm_nonneg g) hm) hF₂
  have hf₃ := normWt f₃ (mul_nonneg (norm_nonneg g) hm₂) hF₃
  have hJ : VecUnits.SuppIn (↑block[p] : Set Fine) J := VecUnits.HL_supp h hA
  have hJn : physicalVectorL2 J ≤ physicalVectorL2 A := by
    unfold physicalVectorL2
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using (VecUnits.n2_HL_le h zero_le_one hh A)) (sq_nonneg _)
  have hJ₀ := physicalVectorL2_nonneg J
  have hA₀ := physicalVectorL2_nonneg A
  have hy3 := tcube_mono S q.1 c (by decide : 0 ≤ 3) hy
  have hp3 := tcube_mono S q.1 c (by decide : 0 ≤ 3) hp
  have hU (z : Fine) (hz : z ∈ block[y]) (Z : Mat) : hs (Ad (U κ z) Z) ≤ 2 * hs Z := by
    have hzC := ((hNear.1 y hy).2.2 y (retained_walk_unit_near_self y)).2 hz
    exact ((hLeib true κ z h (fun _ => Z)).2.2 hzC).2
  have h₀ := retained_vector_local_block_second_l2 hG hM hR hme heM hq hGeo hδ hB₀ hUW hW hOp hPhys
    y p hy3 hp3 f₀ hF₀.1 J hJ b d κ ν hU
  have h₁ := (retained_vector_local_block_output_l2 hG hM hR hme heM hq hGeo hδ hB₀ hUW hOp hPhys
    y p hy3 hp3 f₁ hF₁.1 J hJ d ν).2
  have h₂ := (retained_vector_local_block_output_l2 hG hM hR hme heM hq hGeo hδ hB₀ hUW hOp hPhys
    y p hy3 hp3 f₂ hF₂.1 J hJ b κ).2
  have h₃ := (retained_vector_local_block_output_l2 hG hM hR hme heM hq hGeo hδ hB₀ hUW hOp hPhys
    y p hy3 hp3 f₃ hF₃.1 J hJ b κ).1
  have hMask : HL (fun z => g z * φ₃ z) v = HL f₃ v := by
    funext μ z
    by_cases hz : z ∈ D
    · change ((g z * φ₃ z : ℝ) : ℂ) • v μ z = ((g z * φD z : ℝ) : ℂ) • v μ z
      simp only [φD, ite_eq_left hz]
    · have hOut : v μ z = 0 := GsD_out hG T U 1 D (aC_ne T) J μ hz
      change ((g z * φ₃ z : ℝ) : ℂ) • v μ z = ((g z * φD z : ℝ) : ℂ) • v μ z
      rw [hOut, smul_zero, smul_zero]
  have hSplit : HL g (D₁ (D₂ (HL h v))) =
      (HL f₀ (D₁ (D₂ v)) + HL f₁ (D₂ v)) + (HL f₂ (D₁ v) + HL f₃ v) := by
    have H := retained_vector_signed_second_output_product hLeib g h v b d κ ν
    change HL g (D₁ (D₂ (HL h v))) = (HL f₀ (D₁ (D₂ v)) + HL f₁ (D₂ v)) +
      (HL f₂ (D₁ v) + HL (fun z => g z * φ₃ z) v) at H
    rwa [hMask] at H
  have hAdd (J P : Forms) : physicalVectorL2 (J + P) ≤ physicalVectorL2 J + physicalVectorL2 P := by
    unfold physicalVectorL2
    exact (mul_le_mul_of_nonneg_left (VecUnits.n2_add J P) (sq_nonneg (a0 S))).trans_eq (mul_add _ _ _)
  change physicalVectorL2 (HL g (D₁ (D₂ (HL h v)))) ≤ _
  rw [hSplit]
  refine (hAdd _ _).trans (add_le_add ((hAdd _ _).trans (add_le_add h₀ h₁))
    ((hAdd _ _).trans (add_le_add h₂ h₃)) |>.trans ?_)
  let Q := Real.exp (-(δ * dB S y p))
  let X := B₀ * ‖g‖ * Q * physicalVectorL2 A
  have hX : 0 ≤ X := by dsimp only [X, Q]; positivity
  change (2 * B₀ * Q * (‖f₀‖ * physicalVectorL2 J) + B₀ * Q * (a * (‖f₁‖ * physicalVectorL2 J))) +
    (B₀ * Q * (a * (‖f₂‖ * physicalVectorL2 J)) + B₀ * Q * (a^2 * (‖f₃‖ * physicalVectorL2 J))) ≤ _
  calc
    _ ≤ (2 * B₀ * Q * (‖g‖ * physicalVectorL2 A) + B₀ * Q * (a * ((‖g‖ * m) * physicalVectorL2 A))) +
      (B₀ * Q * (a * ((‖g‖ * m) * physicalVectorL2 A)) + B₀ * Q * (a^2 * ((‖g‖ * m₂) * physicalVectorL2 A))) := by
      gcongr
    _ = (2 + m * a + m * a + m₂ * a^2) * X := by dsimp only [X]; ring
    _ ≤ (5 * Ch) * X := mul_le_mul_of_nonneg_right (by linarith only [hRoom, hRoom₂, hCh]) hX
    _ = _ := by dsimp only [X, Q]; ring

set_option maxHeartbeats 1800000 in
/-- Symmetry turns the reversed second output estimate into the second
input estimate and preserves the coefficient in the physical family norm. -/
theorem retained_vector_factor_second_l2_families
    (F : Module.End ℂ Forms) (U : Config N (SequenceAverages.N0 S))
    (hSymm : WalkIdentities.IsAdj (pairForm1 (aC S)) F F)
    (y p : Bp S) (b d : Bool) (κ ν : Fin 4) {K : ℝ} (hK : 0 ≤ K)
    (hOut : ∀ (ζ : Fine → ℝ), (∀ z, z ∉ block[y] → ζ z = 0) →
      ∀ A : Forms, VecUnits.SuppIn (↑block[p] : Set Fine) A →
      physicalVectorL2 (HL ζ (vectorSignedDiff b (aC S) U κ (vectorSignedDiff d (aC S) U ν (F A)))) ≤
        K * ‖ζ‖ * physicalVectorL2 A)
    (hOutRev : ∀ (ζ : Fine → ℝ), (∀ z, z ∉ block[p] → ζ z = 0) →
      ∀ A : Forms, VecUnits.SuppIn (↑block[y] : Set Fine) A →
      physicalVectorL2 (HL ζ (vectorSignedDiff (!d) (aC S) U ν (vectorSignedDiff (!b) (aC S) U κ (F A)))) ≤
        K * ‖ζ‖ * physicalVectorL2 A)
    (g : Fine → ℝ) (hg : ∀ z, z ∉ block[y] → g z = 0)
    {ι : Type} [Fintype ι] (Λ : ι → Forms) (hΛ : ∀ i, VecUnits.SuppIn (↑block[p] : Set Fine) (Λ i)) :
    retainedVectorUnitL2 (fun i => HL g (vectorSignedDiff b (aC S) U κ (vectorSignedDiff d (aC S) U ν (F (Λ i))))) ≤
      (K * ‖g‖) * retainedVectorUnitL2 Λ ∧
    retainedVectorUnitL2 (fun i => HL g (F (vectorSignedDiff b (aC S) U κ (vectorSignedDiff d (aC S) U ν (Λ i))))) ≤
      (K * ‖g‖) * retainedVectorUnitL2 Λ := by
  classical
  have hgn : ∀ z, |g z| ≤ ‖g‖ := fun z => by simpa only [← Real.norm_eq_abs] using norm_le_pi_norm g z
  have hScale (A J : Forms) {C : ℝ} (hA : physicalVectorL2 A ≤ C * physicalVectorL2 J) :
      VecUnits.n2 A ≤ C * VecUnits.n2 J := by
    apply le_of_mul_le_mul_left _ (pow_pos (a0_pos S) 2)
    exact hA.trans_eq (by unfold physicalVectorL2; ring)
  have hC : 0 ≤ K * ‖g‖ := mul_nonneg hK (norm_nonneg _)
  constructor
  · exact retained_vector_unitL2_family _ _ hC fun i => hScale _ _ (hOut g hg (Λ i) (hΛ i))
  · refine retained_vector_unitL2_family _ _ hC fun i => ?_
    let ζ : Fine → ℝ := Set.indicator (↑block[p] : Set Fine) (fun _ => 1)
    have hζ (z : Fine) (hz : z ∉ block[p]) : ζ z = 0 := Set.indicator_of_notMem hz _
    have hζn : ‖ζ‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro z
      by_cases hz : z ∈ (↑block[p] : Set Fine)
      · simp only [ζ, Set.indicator_of_mem hz, norm_one, le_refl]
      · simp only [ζ, Set.indicator_of_notMem hz, norm_zero, zero_le_one]
    have hRep (A : Forms) : HL ζ A = VecUnits.restr (↑block[p] : Set Fine) A := by
      funext μ z
      change (ζ z : ℂ) • A μ z = _
      by_cases hz : z ∈ (↑block[p] : Set Fine)
      · simp [ζ, VecUnits.restr, hz]
      · simp [ζ, VecUnits.restr, hz]
    have hRev (A : Forms) (hA : VecUnits.SuppIn (↑block[y] : Set Fine) A) :
        VecUnits.n2 (VecUnits.restr (↑block[p] : Set Fine)
          (vectorSignedDiff (!d) (aC S) U ν (vectorSignedDiff (!b) (aC S) U κ (F A)))) ≤ K * VecUnits.n2 A := by
      rw [← hRep]
      apply hScale _ _
      exact (hOutRev ζ hζ A hA).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hζn hK) (physicalVectorL2_nonneg _)).trans_eq (by rw [mul_one]))
    let A := F (vectorSignedDiff b (aC S) U κ (vectorSignedDiff d (aC S) U ν (Λ i)))
    have H : VecUnits.n2 (VecUnits.restr (↑block[y] : Set Fine) A) ≤ K * VecUnits.n2 (Λ i) :=
      vector_second_source_l2_of_symmetric F U (aC S) (aC_ne S) b d κ ν y p hK hSymm hRev (Λ i) (hΛ i)
    have hG : HL g A = HL g (VecUnits.restr (↑block[y] : Set Fine) A) := by
      funext μ z
      change (g z : ℂ) • A μ z = (g z : ℂ) • (VecUnits.restr (↑block[y] : Set Fine) A) μ z
      by_cases hz : z ∈ (↑block[y] : Set Fine)
      · simp only [VecUnits.restr, ite_eq_left hz]
      · simp only [hg z hz, Complex.ofReal_zero, zero_smul]
    change VecUnits.n2 (HL g A) ≤ (K * ‖g‖) * VecUnits.n2 (Λ i)
    rw [hG]
    refine (VecUnits.n2_HL_le g (norm_nonneg _) hgn _).trans ?_
    exact (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq (by ring)

end

end CoreLean.WalkLocal
