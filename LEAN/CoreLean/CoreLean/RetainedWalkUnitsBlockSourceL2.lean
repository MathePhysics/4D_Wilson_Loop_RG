module

public import CoreLean.RetainedWalkUnitsBlockL2

@[expose] public section

/-! Scalar block estimates for a signed source at the clipped inverse. -/
namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

theorem retained_walk_unit_blockL2_single (p : Bp S) (ν : Fin 4) (f : J) :
    physicalScalarFamilyBlockL2 p (Pi.single ν f) = physicalScalarBlockL2 p f := by
  classical
  unfold physicalScalarFamilyBlockL2
  rw [Finset.sum_eq_single ν]
  · rw [Pi.single_eq_same, Real.sqrt_sq (retained_walk_unit_blockL2_nonneg p f)]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, retained_walk_unit_blockL2_zero, zero_pow (by decide : 2 ≠ 0)]
  · exact fun h => (h (Finset.mem_univ _)).elim

set_option maxHeartbeats 2300000 in
/-- Apply the checked scalar divergence estimate to a single signed direction,
using the physical measure of the ambient determining blocks. -/
theorem retained_walk_unit_local_block_source_l2 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ β ε B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    (g : Fine → ℝ) (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hf : ∀ z, z ∉ block[p] → f z = 0)
    (b d : Bool) (κ ν : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ z, z ∉ D → f z = 0) →
    (∀ i z, z ∈ nearD T D → U i z = W i z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let a := a0 S * aB S y
    let C := B₀ * Real.exp (-(δ * dB S y p)) * (‖g‖ * physicalScalarBlockL2 p f)
    let v : J := Gp T hG (fun _ => True) logM U 1 D (signedDiff (T := S) d (aC S) U ν f)
    let M := physicalScalarBlockL2 y ∘ hmulL g
    M v ≤ C * a ∧ M (signedDiff (T := S) b (aC S) U κ v) ≤ C := by
  intro T Ω D hfD hUW hOps hBounds a C v M
  classical
  obtain ⟨yT, hyT, hyScale, hyBlock⟩ := retained_walk_unit_local_block hGeo y hy
  obtain ⟨pT, hpT, _, hpBlock⟩ := retained_walk_unit_local_block hGeo p hp
  let K : Module.End ℂ J := Gp T hG (fun _ => True) logM W 1 D
  let fT : Form0 N (SequenceAverages.N0 T) := f
  let f₁ : Fin 4 → Form0 N (SequenceAverages.N0 T) := Pi.single ν fT
  let w : J := K (physicalScalarDivergence T W d f₁)
  have hw : v = w := by
    have he : physicalScalarDivergence T W d f₁ = signedDiff (T := T) d (aC S) W ν f :=
      physical_scalar_divergence_single (S := T) W d ν f
    change Gp T hG (fun _ => True) logM U 1 D (signedDiff (T := T) d (aC S) U ν f) =
      K (physicalScalarDivergence T W d f₁)
    rw [hOps.scalar, he, signedDiff_frame_eq d (aC S) ν hUW f hfD]
    rfl
  have hwSupp (z : Fine) (hz : z ∉ D) : w z = 0 := by
    let P : Site (SequenceAverages.N0 T) → Mat := fun t => piProj hG (w t)
    have he : D.indicator P z = w z := congrFun
      (Gp_supp T hG W 1 D (fun _ => True) logM (physicalScalarDivergence T W d f₁)).1 z
    exact he.symm.trans (Set.indicator_of_notMem hz P)
  have hf₁ (i : Fin 4) : (∀ z, f₁ i z ∈ G.lieC) ∧
      (∀ z, z ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1 → f₁ i z = 0) := by
    by_cases hi : i = ν
    · subst i
      have he : f₁ ν = fT := Pi.single_eq_same _ _
      rw [he]
      exact ⟨hfLie, fun z hz => hf z (hpBlock ▸ hz)⟩
    · have he : f₁ i = 0 := Pi.single_eq_of_ne hi _
      rw [he]
      exact ⟨(fun _ => (G.lieCSubmodule hG).zero_mem), fun _ _ => rfl⟩
  obtain ⟨h₀, h₁⟩ := (hBounds.blockL2 yT pT b d g).2.1 f₁ hf₁
  let u (i : Fin 4) := hmulL g (physicalScalarDifference T W b i w)
  let aₜ := a0 T * aB T yT
  let Cₜ := B₀ * Real.exp (-(δ * dB T yT pT)) * (‖g‖ * physicalScalarFamilyBlockL2 pT f₁)
  have h₀' : physicalScalarBlockL2 yT (hmulL g w) ≤ Cₜ * aₜ := by
    change physicalScalarBlockL2 yT (hmulL g w) ≤ (B₀ * Real.exp (-(δ * dB T yT pT))) *
      (aₜ * (‖g‖ * physicalScalarFamilyBlockL2 pT f₁)) at h₀
    exact h₀.trans_eq (by dsimp only [Cₜ]; ac_rfl)
  have h₁' : physicalScalarBlockL2 yT (u κ) ≤ Cₜ :=
    (retained_walk_unit_blockL2_le_family yT u κ).trans h₁
  have hSpan : aₜ = a := congrArg (a0 S * ·) hyScale
  have hDist : dB S y p ≤ dB T yT pT := by
    change S.dF y.1 p.1 ≤ T.dF yT.1 pT.1
    rw [hyT, hpT]
    exact hGeo.distance _ _
  have hE := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))
  have hC : Cₜ ≤ C := by
    have hN : physicalScalarFamilyBlockL2 pT f₁ = physicalScalarBlockL2 p f :=
      (retained_walk_unit_blockL2_single (S := T) pT ν fT).trans
        (retained_walk_unit_blockL2_reblock p f pT hpBlock)
    dsimp only [Cₜ, C]
    rw [hN]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hB₀)
      (mul_nonneg (norm_nonneg _) (retained_walk_unit_blockL2_nonneg p f))
  have hNorm (w : J) : physicalScalarBlockL2 yT w = physicalScalarBlockL2 y w :=
    retained_walk_unit_blockL2_reblock y w yT hyBlock
  have hSigned : signedDiff (T := S) b (aC S) U κ w = physicalScalarDifference T W b κ w :=
    (signedDiff_frame_eq b (aC S) κ hUW w hwSupp).trans (physicalScalarDifference_apply (S := T) W b κ w).symm
  change physicalScalarBlockL2 y (hmulL g v) ≤ C * a ∧
    physicalScalarBlockL2 y (hmulL g (signedDiff (T := S) b (aC S) U κ v)) ≤ C
  rw [hSpan, hNorm] at h₀'
  rw [hw, hSigned]
  exact ⟨h₀'.trans (mul_le_mul_of_nonneg_right hC (mul_nonneg (a0_pos S).le (aB_pos S y).le)),
    (hNorm (u κ)).symm.le.trans (h₁'.trans hC)⟩

/-- The transported cutoff correction costs at most twice the cutoff
derivative in the Hilbert–Schmidt block norms. -/
theorem retained_walk_unit_blockL2_correction
    {U : Cfg} {j : ℕ} {c : Tor (ellT S.L S.mT)} {δ Ch m : ℝ} {p : Bp S}
    (hp : p.1 ∈ tcube S j c 0) (hNear : RetainedWalkCubeNeighbourhood j c δ Ch p p)
    (hLeib : RetainedWalkCubeLeibniz U j c) (h : Fine → ℝ) (b : Bool) (i : Fin 4)
    (f : J) (hf : ∀ z, z ∉ block[p] → f z = 0)
    (hFirst : ∀ z, ‖walkCubeCutoffDifference b i h z‖ ≤ m) (w : Bp S) :
    physicalScalarBlockL2 w (walkUnitSourceCorrection U h b i f) ≤ 2 * m * physicalScalarBlockL2 p f := by
  classical
  let τ : Fine ≃ Fine := if b then Equiv.addRight (unit (SequenceAverages.N0 S) i) else
    Equiv.subRight (unit (SequenceAverages.N0 S) i)
  have hτ (z : Fine) : τ z = walkCubeShift b i z := by cases b <;> rfl
  have hm : 0 ≤ m := (norm_nonneg _).trans (hFirst 0)
  have hShift (z : Fine) : hs (walkCubeShiftTransport U b i f z) ≤ 2 * hs (f (τ z)) := by
    rw [hτ]
    let z' := walkCubeShift (S := S) b i z
    by_cases hz : z' ∈ block[p]
    · have hl : Blocks.dinf z' z ≤ 1 := by
        cases b
        · exact dinf_sub_unit z i
        · exact dinf_add_unit z i
      have hdist := Blocks.dinf_triangle z z' p.1
      rw [Blocks.dinf_comm z z'] at hdist
      have hHalf := dinf_le_half S hz
      have hRoom := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
      have hzC := walkCube_near_region hNear p hp (z := z) (by omega)
      exact ((hLeib b i z h f).2.2 hzC).2
    · have h0 := hf z' hz
      simp only [walkCubeShiftTransport, ← show z' = walkCubeShift b i z from rfl, h0, Ad, mul_zero, zero_mul]
      linarith only [hs_nonneg (0 : Mat)]
  let μ := walkUnitSourceCorrection U h b i f
  have hLocal (z : Fine) : hs (μ z) ≤ (2 * m) * hs (f (τ z)) := by
    change hs (walkCubeCutoffDifference b i h z • walkCubeShiftTransport U b i f z) ≤ _
    rw [RegularAverages.hs_smul]
    exact (mul_le_mul (hFirst z) (hShift z) (hs_nonneg _) hm).trans_eq (by ac_rfl)
  have hsum : (∑ z ∈ block[w], hs2 (μ z)) ≤ (2 * m)^2 * ∑ z ∈ block[p], hs2 (f z) := by
    calc
      _ ≤ (2 * m)^2 * ∑ z ∈ block[w], hs2 (f (τ z)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← hs_sq, ← hs_sq, ← mul_pow]
        exact pow_le_pow_left₀ (hs_nonneg _) (hLocal z) 2
      _ ≤ (2 * m)^2 * ∑ z : Fine, hs2 (f (τ z)) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hs2_nonneg _) (sq_nonneg _)
      _ = (2 * m)^2 * ∑ z : Fine, hs2 (f z) := congrArg ((2 * m)^2 * ·)
        (Fintype.sum_equiv τ (fun z => hs2 (f (τ z))) (fun z => hs2 (f z)) (fun _ => rfl))
      _ = _ := congrArg ((2 * m)^2 * ·) (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
        rw [hf z hz]; simp [hs2, ntr]).symm
  have H := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by norm_num) hm)] at H
  unfold physicalScalarBlockL2 nrm2
  exact (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq (by ac_rfl)

/-- The counted block sum for the response to a localized source. -/
theorem retained_walk_unit_blockL2_source_sum {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {δ Ch A : ℝ} (hA : 0 ≤ A) (y p : Bp S)
    (hp : p.1 ∈ tcube S j c 0)
    (hNear : RetainedWalkCubeNeighbourhood j c δ Ch y p)
    (f : J) (hf : ∀ z, S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1 → f z = 0)
    (K : Module.End ℂ J)
    (hBlock : ∀ w ∈ walkCubeNearBlocks p,
      physicalScalarBlockL2 y (K (Set.indicator (↑block[w] : Set Fine) f)) ≤ A * Real.exp (-(δ * dB S y w))) :
    physicalScalarBlockL2 y (K f) ≤ (3 * (8 * (S.L : ℝ) + 2)^4) * Real.exp (34 * (S.L : ℝ) * δ) *
      A * Real.exp (-(δ * dB S y p)) := by
  have hSelf : Blocks.dinf y.1 y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 := by rw [dinf_self'' S]; omega
  let R := Real.exp (34 * (S.L : ℝ) * δ) * Real.exp (-(δ * dB S y p))
  have hDecay (w : Bp S) (hw : w ∈ walkCubeNearBlocks p) : Real.exp (-(δ * dB S y w)) ≤ R := by
    have H := (hNear.2.1 y.1 hSelf w hw).1
    rwa [bc_of_detB S y.2] at H
  have hCard : ((walkCubeNearBlocks p).card : ℝ) ≤ 3 * (8 * (S.L : ℝ) + 2)^4 := by
    exact_mod_cast (hNear.1 p hp).2.1
  let u (w : Bp S) := K (Set.indicator (↑block[w] : Set Fine) f)
  calc
    _ = physicalScalarBlockL2 y (∑ w ∈ walkCubeNearBlocks p, u w) := by
      dsimp only [u]
      rw [← map_sum, retained_walk_unit_source_blocks p f hf]
    _ ≤ ∑ w ∈ walkCubeNearBlocks p, physicalScalarBlockL2 y (u w) :=
      Finset.le_sum_of_subadditive (physicalScalarBlockL2 y) (retained_walk_unit_blockL2_zero y).le
        (retained_walk_unit_blockL2_add y) _ _
    _ ≤ ∑ _w ∈ walkCubeNearBlocks p, A * R := Finset.sum_le_sum fun w hw =>
      (hBlock w hw).trans (mul_le_mul_of_nonneg_left (hDecay w hw) hA)
    _ = ((walkCubeNearBlocks p).card : ℝ) * (A * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (8 * (S.L : ℝ) + 2)^4) * (A * R) :=
      mul_le_mul_of_nonneg_right hCard (mul_nonneg hA (by dsimp only [R]; positivity))
    _ = _ := by dsimp only [R]; ac_rfl

set_option maxHeartbeats 1800000 in
/-- Sum the value and gradient responses to the same partitioned source. -/
theorem retained_walk_unit_blockL2_paired_sum {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {δ Ch A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) (y p : Bp S) (hp : p.1 ∈ tcube S j c 0)
    (hNear : RetainedWalkCubeNeighbourhood j c δ Ch y p)
    (f : J) (hf : ∀ z, S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf z p.1 → f z = 0)
    (K₀ K₁ : Module.End ℂ J)
    (hBlock : ∀ w ∈ walkCubeNearBlocks p,
      let fw : J := Set.indicator (↑block[w] : Set Fine) f
      let Rw := Real.exp (-(δ * dB S y w))
      physicalScalarBlockL2 y (K₀ fw) ≤ (A * a^2) * Rw ∧
      physicalScalarBlockL2 y (K₁ fw) ≤ (A * a) * Rw) :
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let R := Real.exp (-(δ * dB S y p))
    physicalScalarBlockL2 y (K₀ f) ≤ (n * E * (A * R)) * a^2 ∧
    physicalScalarBlockL2 y (K₁ f) ≤ (n * E * (A * R)) * a := by
  intro n E R
  have hV : physicalScalarBlockL2 y (K₀ f) ≤ n * E * (A * a^2) * R :=
    retained_walk_unit_blockL2_source_sum (S := S) (N := N) (j := j) (c := c) (δ := δ) (Ch := Ch)
      (A := A * a^2) (mul_nonneg hA (sq_nonneg a)) y p hp hNear f hf K₀ (fun w hw => (hBlock w hw).1)
  have hD : physicalScalarBlockL2 y (K₁ f) ≤ n * E * (A * a) * R :=
    retained_walk_unit_blockL2_source_sum (S := S) (N := N) (j := j) (c := c) (δ := δ) (Ch := Ch)
      (A := A * a) (mul_nonneg hA ha) y p hp hNear f hf K₁ (fun w hw => (hBlock w hw).2)
  exact ⟨hV.trans_eq (by ac_rfl), hD.trans_eq (by ac_rfl)⟩

end

end CoreLean.WalkLocal
