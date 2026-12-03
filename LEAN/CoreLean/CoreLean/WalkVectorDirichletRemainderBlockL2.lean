import CoreLean.WalkVectorDirichletL2
import CoreLean.WalkVectorDirichletGreenMixedL2

/-! Interpolation of the concrete remainder and its transpose on a
pair of original determining blocks. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  SequenceOperators SequenceSymmetry ConcretePairing PairConcrete CriticalSequence VecUnits CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 2900000 in
-- Interpolate the forward and transposed single-block supremum estimates.
/-- The zero-order block Hilbert–Schmidt kernel bound for the actual
compressed remainder. Both rows come from the forward and transposed
factor estimates, with the retained-domain projections included. -/
theorem vector_dirichlet_remainder_block_l2
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified) (hM3 : 3 ≤ S.mM)
    {b c δ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ * S.dF y.1 z.1)) ≤ c)
    (hsize : (N : ℝ) ^ 3 * (48 * (Real.sqrt N * b) * c) ^ 2 ≤ 1 / 4) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let V := vectorDirichletFactor hM hR hme heM hD hG U
    let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H
      (vectorCubeGreen hM hR hme heM hD hG U) * P
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    UnitG' S hG d → UnitMD S hG d →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q))) →
    (∀ q (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖(P * V q) J i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ q (p : Bp S) (J : Forms) (m : ℝ), P J = J → (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖(P * Vt q) J i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    ∀ y p : Bp S, ∀ f : Forms, SuppIn (↑(block(p.1)) : Set Fine) f →
      n2 (restr (↑(block(y.1)) : Set Fine) (R f)) ≤
        (48 * (N : ℝ) ^ 2 * b) * Real.exp (-(δ * S.dF y.1 p.1)) * n2 f := by
  classical
  dsimp only
  intro hGS hMS hCube hV hVt y p f hf
  let D := S.ef ⁻¹' ΩD
  let P := piF1 hG D
  let L (q : (WalkBridge.toScales S hM hR).Idx) := P * vectorDirichletFactor hM hR hme heM hD hG U q * P
  let Lt (q : (WalkBridge.toScales S hM hR).Idx) := P * vectorDirichletFactorT hG hM hR hme heM hD U q * P
  let A := Asop S hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H
    (vectorCubeGreen hM hR hme heM hD hG U) * P
  let Rt : Op := ∑ q, Lt q
  have hSum : ∑ q, L q = R := by
    dsimp only [R, L, WalkIdentities.RG]
    rw [Finset.mul_sum, Finset.sum_mul]
    rfl
  have hPair (u v : Forms) : ∑ x, ∑ i, ntr (R u i x * v i x) =
      ∑ x, ∑ i, ntr (u i x * Rt v i x) := by
    have he (u v : Forms) : pairForm1 (aC S) u v = (aC S) ^ 4 * ∑ x, ∑ i, ntr (u i x * v i x) := by
      simp only [pairForm1_apply', wpair_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have ha := vector_dirichlet_factor_families_adjoint hG hM hR hme heM hD U hU hGS hMS hCube
    have h := (WalkIdentities.IsAdj.sum Finset.univ ha) u v
    change pairForm1 (aC S) ((∑ q, L q) u) v = pairForm1 (aC S) u (Rt v) at h
    rw [hSum, he, he] at h
    exact mul_left_cancel₀ (pow_ne_zero _ (aC_ne S)) h
  have hRows := (vector_dirichlet_remainder_bounds hG hM hR hme heM hD U hU hM3 hb hc hsum hsize
    hGS hMS hCube hV hVt).1
  let B := 48 * (Real.sqrt N * b) * Real.exp (-(δ * S.dF y.1 p.1))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hSupport (z : Bp S) (v : Forms) (hv : SuppIn (↑(block(z.1)) : Set Fine) v)
      (i : Fin 4) (x : Fine) (hx : bc S.toDomSeq x ≠ z.1) : v i x = 0 :=
    hv i x fun h => hx (bc_of_mem_blk S.toDomSeq z.2 h)
  have hForward (v : Forms) (m : ℝ) (hm : ∀ i x, ‖v i x‖ ≤ m)
      (hv : SuppIn (↑(block(p.1)) : Set Fine) v) (x : Fine) (hx : x ∈ block(y.1)) (i : Fin 4) :
      ‖R v i x‖ ≤ B * m := by
    have he := (hRows p v m hm (hSupport p v hv) i x).1
    rw [bc_of_mem_blk S.toDomSeq y.2 hx] at he
    exact he
  have hTranspose (v : Forms) (m : ℝ) (hm : ∀ i x, ‖v i x‖ ≤ m)
      (hv : SuppIn (↑(block(y.1)) : Set Fine) v) (x : Fine) (hx : x ∈ block(p.1)) (i : Fin 4) :
      ‖Rt v i x‖ ≤ B * m := by
    have he := (hRows y v m hm (hSupport y v hv) i x).2
    rw [bc_of_mem_blk S.toDomSeq p.2 hx, S.dF_comm p.1 y.1] at he
    exact he
  have key := BlockInterp.block_interpolation (1 : ℝ) zero_le_one R Rt hPair
    (block(y.1)) (block(p.1)) hB hB hForward hTranspose f hf
  simp only [one_mul] at key
  rw [n2_restr_finset]
  refine (Real.sqrt_le_sqrt key).trans_eq ?_
  have hn : √(∑ x, ∑ i, hs2 (f i x)) = n2 f := by
    unfold n2
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Real.sqrt_mul (by positivity : 0 ≤ (N : ℝ) ^ 3 * B * B), hn]
  rw [show (N : ℝ) ^ 3 * B * B = ((N : ℝ) ^ 3) * B ^ 2 by ring,
    Real.sqrt_mul (by positivity : 0 ≤ (N : ℝ) ^ 3), Real.sqrt_sq hB]
  have hs : √((N : ℝ) ^ 3) * Real.sqrt N = (N : ℝ) ^ 2 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ (N : ℝ) ^ 3)]
    rw [show (N : ℝ) ^ 3 * N = ((N : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  dsimp only [B]
  rw [show √((N : ℝ) ^ 3) * (48 * (Real.sqrt N * b) * Real.exp (-(δ * S.dF y.1 p.1))) =
    48 * (√((N : ℝ) ^ 3) * Real.sqrt N) * b * Real.exp (-(δ * S.dF y.1 p.1)) by ring, hs]

set_option maxHeartbeats 2600000 in
/-- Small forward and transposed factor bounds imply both the operator norm
contraction and the Hilbert–Schmidt block row of the compressed remainder. -/
theorem vector_dirichlet_remainder_contracting_rows
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified) (hM3 : 3 ≤ S.mM)
    {b δ cR : ℝ} (hb : 0 ≤ b) (hcR : 0 ≤ cR)
    (hConc : (48 * (N : ℝ) ^ 2 * b) * cR ≤ 1 / 2)
    (hSum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(δ * S.dF y.1 p.1)) ≤ cR) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let V := vectorDirichletFactor hM hR hme heM hD hG U
    let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H
      (vectorCubeGreen hM hR hme heM hD hG U) * P
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    UnitG' S hG d → UnitMD S hG d →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q))) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(P * V q) f i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), P f = f → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(P * Vt q) f i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    ‖LinearMap.toContinuousLinearMap R‖ < 1 ∧
      ∀ y p : Bp S, ∀ f : Forms, SuppIn (↑(block(p.1)) : Set Fine) f →
        n2 (restr (↑(block(y.1)) : Set Fine) (R f)) ≤
          (48 * (N : ℝ) ^ 2 * b) * Real.exp (-(δ * S.dF y.1 p.1)) * n2 f := by
  dsimp only
  intro hGS hMS hCube hV hVt
  let B₀ := 48 * (N : ℝ) ^ 2 * b
  change B₀ * cR ≤ 1 / 2 at hConc
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hSq : (N : ℝ) ^ 3 * (48 * (Real.sqrt N * b) * cR) ^ 2 ≤ 1 / 4 := by
    have he : (N : ℝ) ^ 3 * (48 * (Real.sqrt N * b) * cR) ^ 2 = (B₀ * cR) ^ 2 := by
      dsimp only [B₀]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      ring
    rw [he]
    exact (pow_le_pow_left₀ (mul_nonneg hB₀ hcR) hConc 2).trans_eq (by norm_num)
  have hsqrt : Real.sqrt N ≤ (N : ℝ) ^ 2 := by
    refine (Real.sqrt_le_self_iff.mpr (Or.inr hN)).trans ?_
    nlinarith only [hN, mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ N by positivity)]
  have hsmall : 48 * b * cR * Real.sqrt N < 1 := by
    refine ((mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 48 * b * cR)).trans_eq ?_).trans_lt
      (hConc.trans_lt (by norm_num))
    dsimp only [B₀]
    ring
  have hNorm := vector_remainder_compressed_norm_lt_one hM hR hme heM hD hG U hM3 hb hcR hSum
    (fun q p f m hB hS i x => hV q p f m hB
      (fun j z hz => hS j z (fun e => hz (congrArg Subtype.val e))) i x) hsmall
  have hRows := vector_dirichlet_remainder_block_l2 hG hM hR hme heM hD U hU hM3 hb hcR hSum hSq
    hGS hMS hCube hV hVt
  exact ⟨hNorm, hRows⟩

set_option maxHeartbeats 2700000 in
-- The same smallness condition gives the block-profile contraction and the fine-form operator contraction.
/-- The mixed Hilbert–Schmidt bound for the actual vector Green
operator with the zero-order remainder bounds discharged from the
forward and transposed factor estimates. -/
theorem vector_dirichlet_green_mixed_l2_of_factors
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    {Ccut ρ τ C b δ cR cT B : ℝ}
    (hCcut : 0 ≤ Ccut) (hLip : ∀ x z, |prof x - prof z| ≤ Ccut * |x - z|)
    (hτ : 0 ≤ τ) (hρ : 2 * τ ≤ ρ) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hcT : 0 ≤ cT) (hB : 0 ≤ B)
    (hSize : (48 * (N : ℝ) ^ 2 * b) * S.L * cR ≤ 1 / 2)
    (hRate : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) + 2 * τ ≤ δ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ cR)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      τ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C ∧
      ∀ p : Bp T, ∑ i : Bp T, Real.exp (-(τ * T.dF p.1 i.1)) ≤ cT)
    (y p : Bp S) (ν κ : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J)
    (htransport : ∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let V := vectorDirichletFactor hM hR hme heM hD hG U
    let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H
      (vectorCubeGreen hM hR hme heM hD hG U) * P
    let s := SequenceAverages.a0 S
    let Jd := vectorDbw (s : ℂ) U κ J
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
    let E := Real.exp (τ * (8 * S.L + 2))
    let Ch := max 1 (k * S.L)
    let C₀ := 48 * (6 * (E * cT) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ)))
    let C₁ := 48 * C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)
    UnitG' S hG d → UnitMD S hG d →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q))) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(P * V q) f i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), P f = f → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(P * Vt q) f i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ z : Bp S, n2 (restr (↑(block(z.1)) : Set Fine) (R Jd)) ≤
      (s * aB S z)⁻¹ * (B * n2 J) * Real.exp (-(τ * S.dF z.1 p.1))) →
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorDfw (s : ℂ) U ν (cinv P Δ Jd))) ≤
      (C₀ + C₁ * cR * B / (1 - (48 * (N : ℝ) ^ 2 * b) * S.L * cR)) *
        Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  dsimp only
  intro hGS hMS hCube hV hVt hSource
  let B₀ := 48 * (N : ℝ) ^ 2 * b
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hConc : B₀ * cR ≤ 1 / 2 := by
    calc
      _ = 1 * (B₀ * cR) := (one_mul _).symm
      _ ≤ S.L * (B₀ * cR) := mul_le_mul_of_nonneg_right hL (mul_nonneg hB₀ hcR)
      _ = B₀ * S.L * cR := by ring
      _ ≤ _ := hSize
  have hδ : τ ≤ δ := by
    have h := div_nonneg (Real.log_nonneg hL) (by positivity : 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    linarith only [hτ, hRate, h]
  have hSum (z : Bp S) : ∑ p : Bp S, Real.exp (-(δ * S.dF z.1 p.1)) ≤ cR :=
    (Finset.sum_le_sum fun _ _ => Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hδ (S.dF_nonneg _ _)))).trans (hsum z)
  obtain ⟨hNorm, hRows⟩ := vector_dirichlet_remainder_contracting_rows hG hM hR hme heM hD
    U hU hM3 hb hcR hConc hSum hGS hMS hCube hV hVt
  exact vector_dirichlet_green_mixed_l2_of_remainder hG hM hR hme heM hD U hM3 hRM hn
    (fun q hq => (hCube q hq).2.2) hCcut hLip hτ hρ hC hB₀ hcR hcT hB
    (hSize.trans_lt (by norm_num)) hRate hsum hKernel y p ν κ J hJ htransport hNorm hRows hSource

end WalkLocal
end CoreLean


