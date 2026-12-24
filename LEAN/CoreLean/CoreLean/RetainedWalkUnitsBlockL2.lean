module

public import CoreLean.RetainedWalkUnitsHolder

@[expose] public section

/-! Block Hilbert–Schmidt estimates for the scalar walk factors. -/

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

/-- Multiplication on a block costs at most the supremum of the multiplier. -/
theorem retained_walk_unit_blockL2_mul (y : Bp S) (ζ : Fine → ℝ) (u : J)
    {C : ℝ} (hC : 0 ≤ C) (hζ : ∀ x ∈ block[y], |ζ x| ≤ C) :
    physicalScalarBlockL2 y (hmulL ζ u) ≤ C * physicalScalarBlockL2 y u := by
  have hSum : (∑ x ∈ block[y], hs2 (hmulL ζ u x)) ≤ C^2 * ∑ x ∈ block[y], hs2 (u x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    change hs2 ((ζ x : ℂ) • u x) ≤ _
    rw [hs2_rsmul]
    have h := pow_le_pow_left₀ (abs_nonneg _) (hζ x hx) 2
    exact mul_le_mul_of_nonneg_right (by rwa [sq_abs] at h) (hs2_nonneg _)
  have hs := Real.sqrt_le_sqrt hSum
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC] at hs
  unfold physicalScalarBlockL2 nrm2
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 800000 in
-- Specialize the block norm sum to its two-element family.
/-- The physical block (L^2) norm is compatible with addition. -/
theorem retained_walk_unit_blockL2_add (y : Bp S) (u v : J) :
    physicalScalarBlockL2 y (u + v) ≤ physicalScalarBlockL2 y u + physicalScalarBlockL2 y v := by
  let f : Bool → J := fun b => if b then v else u
  have h := nrm2_sum_le (S := S) y f
  have hsum : (∑ b : Bool, f b) = u + v := by simp [f, add_comm]
  have hnorm : (∑ b : Bool, nrm2 S (f b) y) = nrm2 S u y + nrm2 S v y := by
    rw [Fintype.sum_bool]
    simp only [f, Bool.false_eq_true, ite_false, ite_true, add_comm]
  rw [hsum, hnorm] at h
  unfold physicalScalarBlockL2
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- Reblocking preserves the physical (L^2) norm of the same site set. -/
theorem retained_walk_unit_blockL2_reblock
    {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {e m' : ℕ} {hme : m' + 1 ≤ e} {heM : e + 1 ≤ S.mM}
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    (y : Bp S) (u : J) :
    let T := cubeT hM hR hq hme heM
    ∀ p : Bp T, Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1 = block[y] →
      physicalScalarBlockL2 p u = physicalScalarBlockL2 y u := by
  intro T p hp
  have ha : a0 T = a0 S := rfl
  change (a0 T)^2 * Real.sqrt (∑ x ∈ Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1, hs2 (u x)) =
    (a0 S)^2 * Real.sqrt (∑ x ∈ block[y], hs2 (u x))
  rw [ha, hp]
  rfl

set_option maxHeartbeats 2400000 in
-- Identify the local and ambient block measures before multiplying the cutoffs.
/-- The value estimate in clause (iv), at the physical localized scalar inverse. -/
theorem retained_walk_unit_F_blockL2 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ β ε B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (h g : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (f : J) (hfLie : ∀ z, f z ∈ G.lieC) (hfSupp : ∀ z, z ∉ block[p] → f z = 0) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let v : J := Gp T hG (fun _ => True) logM U 1 D (hmulL h f)
    physicalScalarBlockL2 y (hmulL g (hmulL h v)) ≤ B₀ * Real.exp (-(δ * dB S y p)) *
      (a0 S * aB S y)^2 * ‖g‖ * physicalScalarBlockL2 p f := by
  intro T Ω D hOps hBounds v
  let c := cubeC hM hR (q := q)
  have hBox := tcube_mono S q.1 c (by decide : 0 ≤ 3)
  obtain ⟨yT, hyT, hyScale, hyBlock⟩ := retained_walk_unit_local_block hGeo y (hBox hy)
  obtain ⟨pT, hpT, _, hpBlock⟩ := retained_walk_unit_local_block hGeo p (hBox hp)
  let fₕ := hmulL h f
  let gₕ : Fine → ℝ := fun z => g z * h z
  let w : J := Gp T hG (fun _ => True) logM W 1 D fₕ
  have hv : v = w := congrArg (fun P : Module.End ℂ J => P fₕ) hOps.scalar
  have hLie (z : Fine) : fₕ z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hfLie z)
  have hfₕ (z : Fine) (hz : z ∉ Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : fₕ z = 0 := by
    rw [hpBlock] at hz
    change (h z : ℂ) • f z = 0
    rw [hfSupp z hz, smul_zero]
  have hF : physicalScalarBlockL2 pT fₕ ≤ physicalScalarBlockL2 p f := by
    rw [retained_walk_unit_blockL2_reblock p fₕ pT hpBlock]
    exact (retained_walk_unit_blockL2_mul p h f (by norm_num) (fun z _ => hh z)).trans_eq (one_mul _)
  have hG : ‖gₕ‖ ≤ ‖g‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg g)).mpr
    intro z
    rw [show gₕ z = g z * h z by rfl, norm_mul, Real.norm_eq_abs (h z)]
    exact ((mul_le_mul_of_nonneg_left (hh z) (norm_nonneg _)).trans_eq (mul_one _)).trans
      (norm_le_pi_norm g z)
  have h' := ((hBounds.blockL2 yT pT true true gₕ).1 fₕ ⟨hLie, hfₕ⟩).1
  have hOut : hmulL g (hmulL h v) = hmulL gₕ w := by
    rw [hv]
    funext z
    change (g z : ℂ) • ((h z : ℂ) • w z) = (gₕ z : ℂ) • w z
    rw [smul_smul]
    exact congrArg (fun b : ℂ => b • w z) (Complex.ofReal_mul _ _).symm
  have hSpan : a0 T * aB T yT = a0 S * aB S y := by rw [hyScale]
  have hDist : dB S y p ≤ dB T yT pT := by
    change S.dF y.1 p.1 ≤ T.dF yT.1 pT.1
    rw [hyT, hpT]
    exact hGeo.distance _ _
  have hE := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))
  have hF₀ : 0 ≤ physicalScalarBlockL2 pT fₕ := mul_nonneg (sq_nonneg _) (nrm2_nonneg _ _ _)
  have hMul := mul_le_mul hG hF hF₀ (norm_nonneg g)
  rw [hOut, ← retained_walk_unit_blockL2_reblock y (hmulL gₕ w) yT hyBlock]
  change physicalScalarBlockL2 yT (hmulL gₕ w) ≤ _
  have hw : physicalScalarBlockL2 yT (hmulL gₕ w) ≤
      (B₀ * Real.exp (-(δ * dB T yT pT))) * ((a0 T * aB T yT)^2 * (‖gₕ‖ * physicalScalarBlockL2 pT fₕ)) :=
    h'
  rw [hSpan] at hw
  refine hw.trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hE hB₀) (mul_le_mul_of_nonneg_left hMul (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (norm_nonneg _) hF₀)) (by positivity)).trans_eq (by ring)

theorem retained_walk_unit_blockL2_nonneg (y : Bp S) (u : J) : 0 ≤ physicalScalarBlockL2 y u :=
  mul_nonneg (sq_nonneg _) (nrm2_nonneg S u y)

theorem retained_walk_unit_blockL2_zero (y : Bp S) : physicalScalarBlockL2 y (0 : J) = 0 := by
  simp [physicalScalarBlockL2, nrm2, hs2, ntr]

theorem retained_walk_unit_blockL2_sum {ι : Type*} (s : Finset ι) (y : Bp S) (f : ι → J) :
    physicalScalarBlockL2 y (∑ i ∈ s, f i) ≤ ∑ i ∈ s, physicalScalarBlockL2 y (f i) :=
  Finset.le_sum_of_subadditive (physicalScalarBlockL2 y) (retained_walk_unit_blockL2_zero y).le
    (retained_walk_unit_blockL2_add y) s f

theorem retained_walk_unit_blockL2_le_family {ι : Type*} [Fintype ι]
    (y : Bp S) (u : ι → J) (i : ι) : physicalScalarBlockL2 y (u i) ≤ physicalScalarFamilyBlockL2 y u :=
  le_sqrt_sum_sq (fun κ => physicalScalarBlockL2 y (u κ)) i (retained_walk_unit_blockL2_nonneg y (u i))

theorem retained_walk_unit_blockL2_of_pointwise (y : Bp S) (u v : J) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ block[y], hs (u z) ≤ C * hs (v z)) :
    physicalScalarBlockL2 y u ≤ C * physicalScalarBlockL2 y v := by
  have hSq : (∑ z ∈ block[y], hs2 (u z)) ≤ C^2 * ∑ z ∈ block[y], hs2 (v z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [← hs_sq, ← hs_sq, ← mul_pow]
    exact pow_le_pow_left₀ (hs_nonneg _) (h z hz) 2
  have H := Real.sqrt_le_sqrt hSq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC] at H
  unfold physicalScalarBlockL2 nrm2
  exact (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq (by ring)

theorem retained_walk_unit_blockL2_weighted (y : Bp S) (g : Fine → ℝ) (u v : J)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ z ∈ block[y], hs (u z) ≤ C * hs (v z)) :
    physicalScalarBlockL2 y (hmulL g u) ≤ C * physicalScalarBlockL2 y (hmulL g v) := by
  refine retained_walk_unit_blockL2_of_pointwise y _ _ hC fun z hz => ?_
  change hs ((g z : ℂ) • u z) ≤ C * hs ((g z : ℂ) • v z)
  rw [RegularAverages.hs_smul, RegularAverages.hs_smul]
  exact (mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)).trans_eq (by ac_rfl)

theorem retained_walk_unit_blockL2_sub (y : Bp S) (u w : J) :
    physicalScalarBlockL2 y (u - w) ≤ physicalScalarBlockL2 y u + physicalScalarBlockL2 y w := by
  have hNeg : physicalScalarBlockL2 y (-w) = physicalScalarBlockL2 y w := by
    unfold physicalScalarBlockL2 nrm2
    refine congrArg (fun A : ℝ => (a0 S)^2 * Real.sqrt A) (Finset.sum_congr rfl fun z _ => ?_)
    change hs2 (-w z) = hs2 (w z)
    rw [← hs_sq, ← hs_sq, SupportCont.hs_neg]
  rw [sub_eq_add_neg]
  exact (retained_walk_unit_blockL2_add y u (-w)).trans_eq (congrArg (physicalScalarBlockL2 y u + ·) hNeg)

set_option maxHeartbeats 3500000 in
/-- The value and two output gradients of the same clipped scalar inverse,
in the physical measure of the ambient blocks. -/
theorem retained_walk_unit_local_block_output_l2 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ β ε B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 3)
    (g : Fine → ℝ) (f : J) (hfLie : ∀ z, f z ∈ G.lieC)
    (hf : ∀ z, z ∉ block[p] → f z = 0) (b d : Bool) (κ ν : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ i z, z ∈ nearD T D → U i z = W i z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let a := a0 S * aB S y
    let C := B₀ * Real.exp (-(δ * dB S y p)) * (‖g‖ * physicalScalarBlockL2 p f)
    let v : J := Gp T hG (fun _ => True) logM U 1 D f
    let M := physicalScalarBlockL2 y ∘ hmulL g
    let Δ := signedDiff (T := S) b (aC S) U κ
    let Δ' := signedDiff (T := S) d (aC S) U ν
    M v ≤ C * a^2 ∧ M (Δ v) ≤ C * a ∧
      ((∀ z ∈ block[y], ∀ Z, hs (Ad (U κ z) Z) ≤ 2 * hs Z) →
        (∀ z ∈ block[y], z ∉ nearD T D → (W κ z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
        M (Δ (Δ' v)) ≤ 2 * C) := by
  intro T Ω D hUW hOps hBounds a C v M Δ Δ'
  obtain ⟨yT, hyT, hyScale, hyBlock⟩ := retained_walk_unit_local_block hGeo y hy
  obtain ⟨pT, hpT, _, hpBlock⟩ := retained_walk_unit_local_block hGeo p hp
  let w : J := Gp T hG (fun _ => True) logM W 1 D f
  have hv : v = w := congrArg (fun P : Module.End ℂ J => P f) hOps.scalar
  have hw (z : Fine) (hz : z ∉ D) : w z = 0 := by
    let P : Site (SequenceAverages.N0 T) → Mat := fun t => piProj hG (w t)
    have he : D.indicator P z = w z := congrFun (Gp_supp T hG W 1 D (fun _ => True) logM f).1 z
    exact he.symm.trans (Set.indicator_of_notMem hz P)
  have hSpan : a0 T * aB T yT = a := congrArg (a0 S * ·) hyScale
  have hDist : dB S y p ≤ dB T yT pT := by
    change S.dF y.1 p.1 ≤ T.dF yT.1 pT.1
    rw [hyT, hpT]
    exact hGeo.distance _ _
  have hE := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))
  let Cₜ := B₀ * Real.exp (-(δ * dB T yT pT)) * (‖g‖ * physicalScalarBlockL2 pT f)
  have hC : Cₜ ≤ C := by
    dsimp only [Cₜ, C]
    rw [retained_walk_unit_blockL2_reblock p f pT hpBlock]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hB₀)
      (mul_nonneg (norm_nonneg _) (retained_walk_unit_blockL2_nonneg p f))
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  obtain ⟨h₀, h₁, h₂⟩ := (hBounds.blockL2 yT pT b d g).1 f
    ⟨hfLie, fun z hz => hf z (hpBlock ▸ hz)⟩
  let u₁ (i : Fin 4) := hmulL g (physicalScalarDifference T W b i w)
  let u₂ (i : Fin 4 × Fin 4) := hmulL g (physicalScalarDifference T W b i.1
    (physicalScalarDifference T W d i.2 w))
  have h₀' : physicalScalarBlockL2 yT (hmulL g w) ≤ Cₜ * (a0 T * aB T yT)^2 := by
    change physicalScalarBlockL2 yT (hmulL g w) ≤ (B₀ * Real.exp (-(δ * dB T yT pT))) *
        ((a0 T * aB T yT)^2 * (‖g‖ * physicalScalarBlockL2 pT f)) at h₀
    exact h₀.trans_eq (by dsimp only [Cₜ]; ac_rfl)
  have h₁' : physicalScalarBlockL2 yT (u₁ κ) ≤ Cₜ * (a0 T * aB T yT) := by
    refine (retained_walk_unit_blockL2_le_family yT u₁ κ).trans ?_
    have H : physicalScalarFamilyBlockL2 yT u₁ ≤ (B₀ * Real.exp (-(δ * dB T yT pT))) *
        ((a0 T * aB T yT) * (‖g‖ * physicalScalarBlockL2 pT f)) := h₁
    exact H.trans_eq (by dsimp only [Cₜ]; ac_rfl)
  have h₂' : physicalScalarBlockL2 yT (u₂ (κ, ν)) ≤ Cₜ := by
    exact (retained_walk_unit_blockL2_le_family yT u₂ (κ, ν)).trans h₂
  rw [hSpan] at h₀' h₁'
  have hNorm (u : J) : physicalScalarBlockL2 yT u = physicalScalarBlockL2 y u :=
    retained_walk_unit_blockL2_reblock y u yT hyBlock
  change physicalScalarBlockL2 y (hmulL g v) ≤ C * a^2 ∧
    physicalScalarBlockL2 y (hmulL g (Δ v)) ≤ C * a ∧ _
  rw [hv]
  have hΔ : Δ w = physicalScalarDifference T W b κ w :=
    (signedDiff_frame_eq b (aC S) κ hUW w hw).trans (physicalScalarDifference_apply (S := T) W b κ w).symm
  refine ⟨(hNorm _).symm.le.trans (h₀'.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))), ?_, ?_⟩
  · rw [hΔ]
    exact (hNorm (u₁ κ)).symm.le.trans (h₁'.trans (mul_le_mul_of_nonneg_right hC ha))
  · intro hU hW
    let wW := signedDiff (T := T) b (aC S) W κ (signedDiff (T := T) d (aC S) W ν w)
    have h₁w := physicalScalarDifference_apply (S := T) W d ν w
    have h₂w := physicalScalarDifference_apply (S := T) W b κ (physicalScalarDifference T W d ν w)
    have hW₂ : u₂ (κ, ν) = hmulL g wW := congrArg (hmulL g)
      (h₂w.trans (congrArg (signedDiff (T := T) b (aC S) W κ) h₁w))
    have hFrame := retained_walk_unit_blockL2_weighted y g (Δ (Δ' w)) wW (by norm_num : (0 : ℝ) ≤ 2)
      (fun z hz => signedDiff_signedDiff_frame_hs_le_at (T := T) b d (aC S) κ ν hUW w hw z (hU z hz) (hW z hz))
    rw [← hW₂] at hFrame
    exact hFrame.trans (mul_le_mul_of_nonneg_left
      ((hNorm (u₂ (κ, ν))).symm.le.trans (h₂'.trans hC)) (by norm_num))

end

end CoreLean.WalkLocal
