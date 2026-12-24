module

public import CoreLean.RetainedVectorCommutatorFactorL2

@[expose] public section

/-! Block L² estimates of signed vector sources. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks
  RegularAverages Transports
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
private theorem physicalVectorFamilyL2_single (κ : Fin 4) (J : Forms) :
    physicalVectorFamilyL2 (fun ν : Fin 4 => if ν = κ then J else 0) = physicalVectorL2 J := by
  unfold physicalVectorFamilyL2
  rw [Finset.sum_eq_single κ]
  · simp only [ite_true, Real.sqrt_sq (physicalVectorL2_nonneg J)]
  · intro ν _ hν
    simp [ite_eq_right hν, physicalVectorL2, VecUnits.n2_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

set_option maxHeartbeats 2800000 in
/-- Values and an output derivative of the signed source response, from
the local vector block L² estimates in the clipped frame. -/
theorem retained_vector_local_block_source_l2 {G : GaugeGroup N} (hG : G.LieInput)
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
      ∀ J : Forms, VecUnits.SuppIn (↑block[p] : Set Fine) J → VecUnits.SuppIn D J →
      ∀ (b d : Bool) (κ ν : Fin 4),
      let w := K (vectorSignedDiff d (aC S) U ν J)
      let E := B₀ * Real.exp (-(δ * dB S y p))
      let M := ‖ζ‖ * physicalVectorL2 J
      physicalVectorL2 (HL ζ w) ≤ E * (spacing[y] * M) ∧
      physicalVectorL2 (HL ζ (vectorSignedDiff b (aC S) U κ w)) ≤ E * M := by
  intro T Ω D c K hUW hOp hPhys y p hy hp ζ hζ J hJ hJD b d κ ν w E M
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
  let J' : Fin 4 → Forms := fun μ => if μ = ν then J else 0
  have hJT (μ : Fin 4) : VecUnits.SuppIn
      (↑(Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : Set (Site (SequenceAverages.N0 T))) (J' μ) := by
    intro i z hz
    by_cases hμ : μ = ν
    · simpa only [J', ite_eq_left hμ] using hJ i z (hTpBlk ▸ hz)
    · rw [show J' μ = 0 from ite_eq_right hμ]
      rfl
  let K' : Module.End ℂ Forms := GsD T hG (fun _ => True) logM W 1 D (aC_ne T)
  let v : Forms := K' (vectorSignedDiff d (aC S) W ν J)
  have hK : K = K' := hOp.vector
  have hw : w = v := by
    have hFrame : vectorSignedDiff (T := S) d (aC S) U ν J = vectorSignedDiff (T := S) d (aC S) W ν J :=
      retained_vector_signedDiff_frame (S := T) d ν hUW J hJD
    dsimp only [w, v]
    rw [hK, hFrame]
  have hvSupp : VecUnits.SuppIn D v := fun μ z hz => GsD_out hG T W 1 D (aC_ne T) _ μ hz
  have hFrame : vectorSignedDiff (T := S) b (aC S) U κ v = vectorSignedDiff (T := S) b (aC S) W κ v :=
    retained_vector_signedDiff_frame (S := T) b κ hUW v hvSupp
  let v' := K' (physicalVectorDivergence (S := S) d (aC S) W J')
  have hv : v' = v := congrArg (fun Z : Forms => K' Z) (retained_vector_signed_source_one W d ν J)
  obtain ⟨hV, hD⟩ := (hPhys yT pT b d ζ hζT).2.1 J' hJT
  change physicalVectorL2 (HL ζ v') ≤ (B₀ * Real.exp (-(δ * dB T yT pT))) *
      ((a0 T * aB T yT) * (‖ζ‖ * physicalVectorFamilyL2 J')) at hV
  change physicalVectorFamilyL2 (fun μ => HL ζ (vectorSignedDiff (T := S) b (aC S) W μ v')) ≤
    (B₀ * Real.exp (-(δ * dB T yT pT))) * (‖ζ‖ * physicalVectorFamilyL2 J') at hD
  have hn : physicalVectorFamilyL2 J' = physicalVectorL2 J := physicalVectorFamilyL2_single ν J
  rw [hv, hn, hTySp] at hV
  rw [hv, hn] at hD
  have hM' : 0 ≤ M := mul_nonneg (norm_nonneg _) (physicalVectorL2_nonneg _)
  have ha : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hCompare := mul_le_mul_of_nonneg_left hE hB₀
  rw [hw, hFrame]
  exact ⟨hV.trans (mul_le_mul_of_nonneg_right hCompare (mul_nonneg ha hM')),
    ((physicalVectorL2_le_family (S := S) _ κ).trans hD).trans (mul_le_mul_of_nonneg_right hCompare hM')⟩

omit [NeZero N] in
/-- The signed cutoff correction has the same Hilbert–Schmidt transport
factor as its values. Translation permutes the fine sites. -/
theorem retained_vector_walk_unit_correction_l2
    {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {c : Tor (ellT S.L S.mT)} {δ Ch m : ℝ} {p : Bp S}
    (hp : p.1 ∈ tcube S j c 0) (hNear : RetainedWalkCubeNeighbourhood j c δ Ch p p)
    (hLeib : RetainedWalkCubeLeibniz U j c)
    (h : Fine → ℝ) (b : Bool) (κ : Fin 4) (A : Forms)
    (hFirst : ∀ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ m)
    (hA : VecUnits.SuppIn (walkCubeEnlargedBlock p) A) :
    physicalVectorL2 (fun μ => walkUnitSourceCorrection U h b κ (A μ)) ≤ 2 * m * physicalVectorL2 A := by
  let T : Forms := fun μ => walkCubeShiftTransport U b κ (A μ)
  let φ := walkUnitRealCutoffDifference b κ h
  have hm : 0 ≤ m := (norm_nonneg _).trans (hFirst 0)
  have hφ (z : Fine) : |φ z| ≤ m := by
    have H := hFirst z
    rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H
  let τ : Fine ≃ Fine := if b then Equiv.addRight (unit (SequenceAverages.N0 S) κ) else
    Equiv.subRight (unit (SequenceAverages.N0 S) κ)
  have hτ (z : Fine) : τ z = walkCubeShift b κ z := by cases b <;> rfl
  have hBound (μ : Fin 4) (z : Fine) : hs (T μ z) ≤ 2 * hs (A μ (τ z)) := by
    rw [hτ]
    let z' := walkCubeShift (S := S) b κ z
    by_cases hz : z' ∈ walkCubeEnlargedBlock p
    · have hl : Blocks.dinf z' z ≤ 1 := by
        cases b
        · exact dinf_sub_unit z κ
        · exact dinf_add_unit z κ
      have hs' : Blocks.dinf z' p.1 < S.L ^ S.toDomSeq.sc p.1 := hz
      have hdist := Blocks.dinf_triangle z z' p.1
      rw [Blocks.dinf_comm z z'] at hdist
      have hzC := walkCube_near_region hNear p hp (z := z) (by omega)
      exact ((hLeib b κ z h (A μ)).2.2 hzC).2
    · have h0 := hA μ z' hz
      simp only [T, walkCubeShiftTransport, ← show z' = walkCubeShift b κ z from rfl,
        h0, Ad, mul_zero, zero_mul]
      linarith only [hs_nonneg (0 : Mat)]
  have hSum : VecUnits.n2 T ≤ 2 * VecUnits.n2 A := by
    have hsq : (∑ w : Fin 4 × Fine, hs2 (T w.1 w.2)) ≤
        (2 : ℝ)^2 * ∑ w : Fin 4 × Fine, hs2 (A w.1 w.2) := by
      rw [show (∑ w : Fin 4 × Fine, hs2 (A w.1 w.2)) = ∑ w : Fin 4 × Fine, hs2 (A w.1 (τ w.2)) from
        (Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) τ)
          (fun w : Fin 4 × Fine => hs2 (A w.1 (τ w.2))) (fun w => hs2 (A w.1 w.2)) (fun _ => rfl)).symm,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← hs_sq, ← hs_sq, ← mul_pow]
      exact pow_le_pow_left₀ (hs_nonneg _) (hBound w.1 w.2) 2
    unfold VecUnits.n2
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
  have hCorrection : (fun μ => walkUnitSourceCorrection U h b κ (A μ)) = HL φ T := by
    funext μ z
    change walkCubeCutoffDifference b κ h z • T μ z = (φ z : ℂ) • T μ z
    rw [walkUnitRealCutoffDifference_cast]
  rw [hCorrection]
  have hN := (VecUnits.n2_HL_le φ hm hφ T).trans (mul_le_mul_of_nonneg_left hSum hm)
  unfold physicalVectorL2
  exact (mul_le_mul_of_nonneg_left hN (sq_nonneg (a0 S))).trans_eq (by ring)

omit [NeZero N] in
/-- The counted source decomposition in block L² after a linear operator. -/
theorem retained_vector_walk_unit_source_sum_l2 {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {δ Ch C : ℝ} (hC : 0 ≤ C) (y p : Bp S) (hp : p.1 ∈ tcube S j c 0)
    (hNear : RetainedWalkCubeNeighbourhood j c δ Ch y p)
    (J : Forms)
    (hJ : ∀ i z, S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1 → J i z = 0)
    (G : Module.End ℂ Forms)
    (hBlock : ∀ w ∈ walkCubeNearBlocks p,
      physicalVectorL2 (G (fun i => Set.indicator (↑block[w] : Set Fine) (J i))) ≤
        C * Real.exp (-(δ * dB S y w))) :
    physicalVectorL2 (G J) ≤ (3 * (8 * (S.L : ℝ) + 2)^4) * Real.exp (34 * (S.L : ℝ) * δ) *
      C * Real.exp (-(δ * dB S y p)) := by
  have hSplit : ∑ w ∈ walkCubeNearBlocks p,
      (fun i => Set.indicator (↑block[w] : Set Fine) (J i) : Forms) = J := by
    funext i
    rw [Finset.sum_apply]
    exact retained_walk_unit_source_blocks p (J i) (hJ i)
  have hSelf : Blocks.dinf y.1 y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 := by
    rw [dinf_self'']; omega
  let R := Real.exp (34 * (S.L : ℝ) * δ) * Real.exp (-(δ * dB S y p))
  have hDecay (w : Bp S) (hw : w ∈ walkCubeNearBlocks p) :
      Real.exp (-(δ * dB S y w)) ≤ R := by
    have H := (hNear.2.1 y.1 hSelf w hw).1
    rwa [bc_of_detB S y.2] at H
  have hCard : ((walkCubeNearBlocks p).card : ℝ) ≤ 3 * (8 * (S.L : ℝ) + 2)^4 := by
    exact_mod_cast (hNear.1 p hp).2.1
  have hzero : physicalVectorL2 (0 : Forms) ≤ 0 := by simp [physicalVectorL2, VecUnits.n2_zero]
  have hadd (v w : Forms) : physicalVectorL2 (v + w) ≤ physicalVectorL2 v + physicalVectorL2 w := by
    dsimp only [physicalVectorL2]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (VecUnits.n2_add v w) (sq_nonneg _)
  let A (w : Bp S) := G (fun i => Set.indicator (↑block[w] : Set Fine) (J i))
  calc
    physicalVectorL2 (G J) = physicalVectorL2 (∑ w ∈ walkCubeNearBlocks p, A w) := by
      dsimp only [A]
      rw [← map_sum, hSplit]
    _ ≤ ∑ w ∈ walkCubeNearBlocks p, physicalVectorL2 (A w) :=
      Finset.le_sum_of_subadditive physicalVectorL2 hzero hadd _ A
    _ ≤ ∑ _w ∈ walkCubeNearBlocks p, C * R := Finset.sum_le_sum fun w hw =>
      (hBlock w hw).trans (mul_le_mul_of_nonneg_left (hDecay w hw) hC)
    _ = ((walkCubeNearBlocks p).card : ℝ) * (C * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (8 * (S.L : ℝ) + 2)^4) * (C * R) := by
      apply mul_le_mul_of_nonneg_right hCard
      dsimp only [R]
      positivity
    _ = _ := by dsimp only [R]; ring

set_option maxHeartbeats 2200000 in
/-- The localized response to the differentiated source and its output
gradient, before imposing the output cutoff. -/
theorem retained_vector_local_cutoff_source_l2 {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U W : Config N (SequenceAverages.N0 S)} {δ Ch B₀ : ℝ}
    (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let c := cubeC hM hR (q := q)
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    let m := Ch / sM S q.1
    let C := 1 + 2 * (3 * (8 * (S.L : ℝ) + 2)^4) * Ch * Real.exp (34 * (S.L : ℝ) * δ)
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalBlockL2Claims (S := T) hG Ω W δ B₀ →
    RetainedWalkCubeLeibniz U q.1 c →
    ∀ (h : Fine → ℝ), (∀ z, |h z| ≤ 1) → (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ m) →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch p p →
      ∀ (ζ : Fine → ℝ), (∀ z, z ∉ block[y] → ζ z = 0) →
      ∀ A : Forms, VecUnits.SuppIn (↑block[p] : Set Fine) A → VecUnits.SuppIn (S.ef ⁻¹' ΩD) A →
      ∀ (b d : Bool) (κ ν : Fin 4),
      let w := K (HL h (vectorSignedDiff d (aC S) U ν A))
      let X := B₀ * ‖ζ‖ * Real.exp (-(δ * dB S y p)) * physicalVectorL2 A
      physicalVectorL2 (HL ζ w) ≤ C * spacing[y] * X ∧
      physicalVectorL2 (HL ζ (vectorSignedDiff b (aC S) U κ w)) ≤ C * X := by
  intro T Ω D c K m C hUW hOp hPhys hLeib h hh hFirst y p hy hp hNear hNearP ζ hζ A hA hAD b d κ ν w X
  let a := spacing[y]
  let E := Real.exp (34 * (S.L : ℝ) * δ)
  let Q := Real.exp (-(δ * dB S y p))
  let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
  let J : Forms := HL h A
  let g : Forms := fun μ => walkUnitSourceCorrection U h d ν (A μ)
  let D₁ := vectorSignedDiff (T := S) b (aC S) U κ
  let D₂ := vectorSignedDiff (T := S) d (aC S) U ν
  have hJ : VecUnits.SuppIn (↑block[p] : Set Fine) J := VecUnits.HL_supp h hA
  have hSelf (v : Bp S) : v.1 ∈ block[v] := by
    have hv := mem_blk_bc S v.1
    rwa [bc_of_detB S v.2] at hv
  have hpNear := retained_walk_unit_near_self p
  have hClip (v : Bp S) (hv : v ∈ walkCubeNearBlocks p) :
      (↑block[v] : Set Fine) ⊆ tcube S q.1 c 3 :=
    (((hNearP.1 p hp).2.2 v hv).2).trans (tcube_mono S q.1 c (by decide : 1 ≤ 3))
  have hJD : VecUnits.SuppIn D J := by
    intro μ z hz
    by_cases hzp : z ∈ block[p]
    · have hz' : z ∉ S.ef ⁻¹' ΩD := fun hz' => hz ((hGeo.clipped z (hClip p hpNear hzp)).mpr hz')
      change (h z : ℂ) • A μ z = 0
      rw [hAD μ z hz', smul_zero]
    · exact hJ μ z hzp
  have hAWide : VecUnits.SuppIn (walkCubeEnlargedBlock p) A := by
    intro μ z hz
    apply hA μ z
    intro hz'
    have hd := dinf_le_half S hz'
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
    exact hz (show Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1 by omega)
  have hgSupp (μ : Fin 4) (z : Fine) (hz : S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1) : g μ z = 0 :=
    (retained_walk_unit_source_correction hp hNearP hLeib h d ν (A μ) (hFirst d ν) (hAWide μ) z).1 hz
  have hg : physicalVectorL2 g ≤ 2 * m * physicalVectorL2 A :=
    retained_vector_walk_unit_correction_l2 hp hNearP hLeib h d ν A (hFirst d ν) hAWide
  have hJL : physicalVectorL2 J ≤ physicalVectorL2 A := by
    unfold physicalVectorL2
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using (VecUnits.n2_HL_le h zero_le_one hh A)) (sq_nonneg _)
  have hy3 := tcube_mono S q.1 c (by decide : 0 ≤ 3) hy
  have hp3 := tcube_mono S q.1 c (by decide : 0 ≤ 3) hp
  obtain ⟨hDirectV, hDirectD⟩ := retained_vector_local_block_source_l2 hG hM hR hme heM hq hGeo hδ hB₀
    hUW hOp hPhys y p hy3 hp3 ζ hζ J hJ hJD b d κ ν
  change physicalVectorL2 (HL ζ (K (D₂ J))) ≤ (B₀ * Q) * (a * (‖ζ‖ * physicalVectorL2 J)) at hDirectV
  change physicalVectorL2 (HL ζ (D₁ (K (D₂ J)))) ≤ (B₀ * Q) * (‖ζ‖ * physicalVectorL2 J) at hDirectD
  have hg₀ := physicalVectorL2_nonneg g
  have hJ₀ := physicalVectorL2_nonneg J
  have hA₀ := physicalVectorL2_nonneg A
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have hNc : 0 ≤ Nc := by dsimp only [Nc]; positivity
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hQ : 0 ≤ Q := Real.exp_nonneg _
  have hGnorm (v : Bp S) (hv : v ∈ walkCubeNearBlocks p) :
      let g' : Forms := fun i => Set.indicator (↑block[v] : Set Fine) (g i)
      physicalVectorL2 (HL ζ (K g')) ≤ (B₀ * a^2 * ‖ζ‖ * physicalVectorL2 g) * Real.exp (-(δ * dB S y v)) ∧
      physicalVectorL2 (HL ζ (D₁ (K g'))) ≤ (B₀ * a * ‖ζ‖ * physicalVectorL2 g) * Real.exp (-(δ * dB S y v)) := by
    intro g'
    have hg' : g' = VecUnits.restr (↑block[v] : Set Fine) g := by
      funext μ z
      classical
      by_cases hz : z ∈ (↑block[v] : Set Fine)
      · simp only [g', VecUnits.restr, Set.indicator_of_mem hz, ite_eq_left hz]
      · simp only [g', VecUnits.restr, Set.indicator_of_notMem hz, ite_eq_right hz]
    have hSupp : VecUnits.SuppIn (↑block[v] : Set Fine) g' :=
      fun μ z hz => Set.indicator_of_notMem hz _
    have hnorm : physicalVectorL2 g' ≤ physicalVectorL2 g := by
      rw [hg']
      unfold physicalVectorL2
      exact mul_le_mul_of_nonneg_left (VecUnits.n2_restr_le _ _) (sq_nonneg _)
    obtain ⟨hV, hD⟩ := retained_vector_local_block_output_l2 hG hM hR hme heM hq hGeo hδ hB₀
      hUW hOp hPhys y v hy3 (hClip v hv (hSelf v)) ζ hζ g' hSupp b κ
    let Wt := B₀ * Real.exp (-(δ * dB S y v))
    have hWt : 0 ≤ Wt := mul_nonneg hB₀ (Real.exp_nonneg _)
    change physicalVectorL2 (HL ζ (K g')) ≤ Wt * (a^2 * (‖ζ‖ * physicalVectorL2 g')) at hV
    change physicalVectorL2 (HL ζ (D₁ (K g'))) ≤ Wt * (a * (‖ζ‖ * physicalVectorL2 g')) at hD
    have hFactor (k : ℝ) (hk : 0 ≤ k) :
        Wt * (k * (‖ζ‖ * physicalVectorL2 g')) ≤ Wt * (k * (‖ζ‖ * physicalVectorL2 g)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)) hk) hWt
    constructor
    · refine hV.trans ?_
      calc
        _ ≤ Wt * (a^2 * (‖ζ‖ * physicalVectorL2 g)) := hFactor _ (sq_nonneg _)
        _ = _ := by dsimp only [Wt]; ring
    · refine hD.trans ?_
      calc
        _ ≤ Wt * (a * (‖ζ‖ * physicalVectorL2 g)) := hFactor _ ha
        _ = _ := by dsimp only [Wt]; ring
  let Kv : Module.End ℂ Forms := HL ζ * K
  let Kd : Module.End ℂ Forms := HL ζ * D₁ * K
  have hBlockV (v : Bp S) (hv : v ∈ walkCubeNearBlocks p) :
      let g' : Forms := fun i => Set.indicator (↑block[v] : Set Fine) (g i)
      physicalVectorL2 (Kv g') ≤ (B₀ * a^2 * ‖ζ‖ * physicalVectorL2 g) * Real.exp (-(δ * dB S y v)) := by
    intro g'
    change physicalVectorL2 (HL ζ (K g')) ≤ _
    exact (hGnorm v hv).1
  have hBlockD (v : Bp S) (hv : v ∈ walkCubeNearBlocks p) :
      let g' : Forms := fun i => Set.indicator (↑block[v] : Set Fine) (g i)
      physicalVectorL2 (Kd g') ≤ (B₀ * a * ‖ζ‖ * physicalVectorL2 g) * Real.exp (-(δ * dB S y v)) := by
    intro g'
    change physicalVectorL2 (HL ζ (D₁ (K g'))) ≤ _
    exact (hGnorm v hv).2
  have hCv : 0 ≤ B₀ * a^2 * ‖ζ‖ * physicalVectorL2 g :=
    mul_nonneg (mul_nonneg (mul_nonneg hB₀ (sq_nonneg _)) (norm_nonneg _)) hg₀
  have hCd : 0 ≤ B₀ * a * ‖ζ‖ * physicalVectorL2 g :=
    mul_nonneg (mul_nonneg (mul_nonneg hB₀ ha) (norm_nonneg _)) hg₀
  have hV : physicalVectorL2 (Kv g) ≤ Nc * E * (B₀ * a^2 * ‖ζ‖ * physicalVectorL2 g) * Q :=
    retained_vector_walk_unit_source_sum_l2 (S := S) (N := N) hCv y p hp hNear g hgSupp Kv hBlockV
  have hD : physicalVectorL2 (Kd g) ≤ Nc * E * (B₀ * a * ‖ζ‖ * physicalVectorL2 g) * Q :=
    retained_vector_walk_unit_source_sum_l2 (S := S) (N := N) hCd y p hp hNear g hgSupp Kd hBlockD
  have hErrFactor (k : ℝ) (hk : 0 ≤ k) :
      Nc * E * (B₀ * k * ‖ζ‖ * physicalVectorL2 g) * Q ≤
        Nc * E * (B₀ * k * ‖ζ‖ * (2 * m * physicalVectorL2 A)) * Q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
      (mul_nonneg (mul_nonneg hB₀ hk) (norm_nonneg _))) (mul_nonneg hNc hE)) hQ
  have hErrRoom (k : ℝ) (hk : 0 ≤ k) : 2 * Nc * E * (m * a) * k ≤ 2 * Nc * E * Ch * k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRoom (by positivity)) hk
  have hErrV : physicalVectorL2 (HL ζ (K g)) ≤ 2 * Nc * E * Ch * (a * X) := by
    calc
      _ ≤ Nc * E * (B₀ * a^2 * ‖ζ‖ * physicalVectorL2 g) * Q := hV
      _ ≤ Nc * E * (B₀ * a^2 * ‖ζ‖ * (2 * m * physicalVectorL2 A)) * Q := hErrFactor _ (sq_nonneg _)
      _ = 2 * Nc * E * (m * a) * (a * X) := by dsimp only [X, Q]; ring
      _ ≤ _ := hErrRoom _ (mul_nonneg ha hX)
  have hErrD : physicalVectorL2 (HL ζ (D₁ (K g))) ≤ 2 * Nc * E * Ch * X := by
    calc
      _ ≤ Nc * E * (B₀ * a * ‖ζ‖ * physicalVectorL2 g) * Q := hD
      _ ≤ Nc * E * (B₀ * a * ‖ζ‖ * (2 * m * physicalVectorL2 A)) * Q := hErrFactor _ ha
      _ = 2 * Nc * E * (m * a) * X := by dsimp only [X, Q]; ring
      _ ≤ _ := hErrRoom _ hX
  have hSplit : w = K (D₂ J) - K g := by
    change K (HL h (D₂ A)) = _
    rw [show HL h (D₂ A) = D₂ J - g from retained_vector_walk_unit_source_split hLeib h d ν A, map_sub]
  have hSub (v z : Forms) : physicalVectorL2 (v - z) ≤ physicalVectorL2 v + physicalVectorL2 z := by
    unfold physicalVectorL2
    exact (mul_le_mul_of_nonneg_left (VecUnits.n2_sub v z) (sq_nonneg (a0 S))).trans_eq (mul_add _ _ _)
  have hMainV : physicalVectorL2 (HL ζ (K (D₂ J))) ≤ a * X := by
    exact (hDirectV.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hJL (norm_nonneg _)) ha) (mul_nonneg hB₀ hQ))).trans_eq
      (by dsimp only [X, Q]; ring)
  have hMainD : physicalVectorL2 (HL ζ (D₁ (K (D₂ J)))) ≤ X := by
    exact (hDirectD.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJL (norm_nonneg _))
      (mul_nonneg hB₀ hQ))).trans_eq (by dsimp only [X, Q]; ring)
  constructor
  · have hEq : HL ζ w = HL ζ (K (D₂ J)) - HL ζ (K g) := by rw [hSplit, map_sub]
    rw [hEq]
    refine ((hSub _ _).trans (add_le_add hMainV hErrV)).trans_eq ?_
    change a * X + 2 * Nc * E * Ch * (a * X) = (1 + 2 * Nc * Ch * E) * a * X
    ring
  · have hEq : HL ζ (D₁ w) = HL ζ (D₁ (K (D₂ J))) - HL ζ (D₁ (K g)) := by
      rw [hSplit, map_sub, map_sub]
    change physicalVectorL2 (HL ζ (D₁ w)) ≤ C * X
    rw [hEq]
    refine ((hSub _ _).trans (add_le_add hMainD hErrD)).trans_eq ?_
    change X + 2 * Nc * E * Ch * X = (1 + 2 * Nc * Ch * E) * X
    ring

end

end CoreLean.WalkLocal
