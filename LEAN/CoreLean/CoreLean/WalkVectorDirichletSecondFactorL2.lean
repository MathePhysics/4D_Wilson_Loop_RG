import CoreLean.WalkClippedVectorSignedGradientL2

/-! Cutoff terms for two output differences of a retained vector factor. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom PartitionUnity SFBounds VecUnits SmallFieldBlocks WalkBridge CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

omit [NeZero N] in
private theorem n2_restr_HL_on_support_le (Y : Finset Fine) (h : Fine → ℝ) (v : Forms)
    {m : ℝ} (hm : 0 ≤ m) (hh : ∀ x ∈ Y, (∃ i, v i x ≠ 0) → |h x| ≤ m) :
    n2 (restr (↑Y : Set Fine) (HL h v)) ≤ m * n2 (restr (↑Y : Set Fine) v) := by
  classical
  let f (x : Fine) : ℂ := if ∃ i, v i x ≠ 0 then h x else 0
  have he : HL h v = fun i x => f x • v i x := by
    funext i x
    by_cases hx : ∃ i, v i x ≠ 0
    · simp [HL_apply, hmul, f, hx]
    · have hz : v i x = 0 := by by_contra hne; exact hx ⟨i, hne⟩
      simp [HL_apply, hmul, f, hz]
  rw [he]
  refine n2_restr_site_smul Y f v hm fun x hx => ?_
  by_cases hv : ∃ i, v i x ≠ 0
  · simpa only [f, if_pos hv, Complex.norm_real, Real.norm_eq_abs] using hh x hx hv
  · simpa only [f, if_neg hv, norm_zero] using hm

set_option maxHeartbeats 4000000 in
/-- Two physical signed output differences of a cutoff Green factor.
The second difference of the cutoff only needs a bound on the support
of the local Green output. -/
theorem clipped_vector_signed_second_cutoff_l2 (U : Config N (SequenceAverages.N0 S)) (P : Op) (b c : Bool)
    {ρ ρ₂ σ C B₂ γ : ℝ} (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂) (hγ : 0 ≤ γ)
    (hP : ClippedVectorL2Kernel S U P ρ C)
    (hPb : ClippedVectorGradientL2Kernel S U P b ρ
      (SequenceAverages.a0 S ^ 2 * C * Real.exp (4 * ρ) * (3 * S.L * γ)))
    (hPc : ClippedVectorGradientL2Kernel S U P c ρ
      (SequenceAverages.a0 S ^ 2 * C * Real.exp (4 * ρ) * (3 * S.L * γ)))
    (hP₂ : ClippedVectorSignedSecondL2Kernel S U P b c ρ₂ B₂)
    (hRate : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ) (hRate₂ : σ ≤ ρ₂)
    (y p : Bp S) (κ ν : Fin 4) (h : Fine → ℝ) (hh : ∀ x, |h x| ≤ 1)
    {m m₂ Ch Ch₂ : ℝ} (hm : 0 ≤ m) (hm₂ : 0 ≤ m₂)
    (hSlope : ∀ x e i, |h (x + sh e i) - h x| ≤ m)
    (hSize : m * aB S y ≤ Ch) (hSize₂ : m₂ * aB S y ^ 2 ≤ Ch₂)
    (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J)
    (hSlope₂ : ∀ x ∈ block(y.1), (∃ i, P (HL h J) i x ≠ 0) →
      |h (x + sh b κ + sh c ν) - h (x + sh b κ) - h (x + sh c ν) + h x| ≤ m₂) :
    let s := SequenceAverages.a0 S
    n2 (restr (↑(block(y.1)) : Set Fine)
      (vectorSignedDiff b (s : ℂ) U κ (vectorSignedDiff c (s : ℂ) U ν (HL h (P (HL h J)))))) ≤
      (B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * Ch + Ch₂)) *
        Real.exp (-(σ * S.dF y.1 p.1)) * n2 J := by
  classical
  let s := SequenceAverages.a0 S
  let Y := block(y.1)
  let g (x : Fine) : ℝ := if x ∈ Y then 1 else 0
  let v := P (HL h J)
  let R := fun f : Forms => restr (↑Y : Set Fine) f
  let D := fun e i => D1L e U i
  let d := S.dF y.1 p.1
  let E := Real.exp (-(σ * d))
  let a := aB S y
  let A := s ^ 2 * C * Real.exp (4 * ρ) * S.L * E * n2 J
  have hs : 0 < s := SequenceAverages.a0_pos S
  have ha : 0 < a := aB_pos S y
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hJn := n2_nonneg J
  have hA : 0 ≤ A := by dsimp only [A, E]; positivity
  have hRestr (f : Forms) : HL g f = R f := by
    funext i x
    by_cases hx : x ∈ Y <;> simp [g, R, HL_apply, hmul, restr, hx]
  have hMul (f : Fine → ℝ) (u : Forms) : HL (fun x => g x * f x) u = R (HL f u) := by
    funext i x
    by_cases hx : x ∈ Y <;> simp [g, R, HL_apply, hmul, restr, hx]
  have hWt : IsWt (↑Y : Set Fine) g 1 := by
    constructor
    · intro x hx
      change x ∉ Y at hx
      simp [g, hx]
    · intro x
      dsimp only [g]
      split_ifs <;> norm_num
  have hJs := HL_supp h hJ
  have hJ₀ : n2 (HL h J) ≤ n2 J := by simpa only [one_mul] using n2_HL_le h zero_le_one hh J
  have hSpacing : aB S p * Real.exp (-(ρ * d)) ≤ S.L * a * E := by
    refine (mul_le_mul_of_nonneg_right (aB_up S y p) (Real.exp_pos _).le).trans ?_
    change (S.L : ℝ) * a * Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * d) *
      Real.exp (-(ρ * d)) ≤ _
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hD := mul_le_mul_of_nonneg_right hRate (dB_nonneg S y p)
    change (σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * d ≤ ρ * d at hD
    change _ ≤ -(σ * d)
    linarith only [hD]
  let K := s ^ 2 * C * Real.exp (4 * ρ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hCommon : K * Real.exp (-(ρ * d)) * aB S p * n2 (HL h J) ≤ a * A := by
    calc
      _ = K * (aB S p * Real.exp (-(ρ * d))) * n2 (HL h J) := by ring
      _ ≤ K * (S.L * a * E) * n2 J :=
        mul_le_mul (mul_le_mul_of_nonneg_left hSpacing hK) hJ₀ (n2_nonneg _)
          (by dsimp only [E]; positivity)
      _ = _ := by dsimp only [K, A]; ring
  have hVal : n2 (R v) ≤ a ^ 2 * A := by
    have h0 : SuppIn (↑(block(p.1)) : Set Fine) (0 : Forms) := fun _ _ _ => rfl
    have hV := (hP.single U P y.2 p.2 κ 0 (HL h J) 0 hJs h0 g (by norm_num) hWt).1
    simp only [map_zero, add_zero, n2_zero, mul_one, hRestr] at hV
    refine (hV.trans_eq ?_).trans ((mul_le_mul_of_nonneg_right hCommon ha.le).trans_eq (by ring))
    dsimp only [K, a, aB, d]; ring
  let M := 3 * S.L * γ
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hGrad (e : Bool) (i : Fin 4) (he : ClippedVectorGradientL2Kernel S U P e ρ (K * M)) :
      n2 (R (D e i v)) ≤ a * M * A := by
    have h := he y p i (HL h J) hJs
    refine (h.trans_eq ?_).trans ((mul_le_mul_of_nonneg_right hCommon hM).trans_eq (by ring))
    ring
  have hScale (e : Bool) (i : Fin 4) (u : Forms) : D e i u = (s : ℂ) • vectorSignedDiff e (s : ℂ) U i u := by
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [vectorSignedDiff_scale, smul_smul, mul_inv_cancel₀ hsc, one_smul]
  have hSmul (c : ℂ) (u : Forms) : R (c • u) = c • R u := by
    funext i x
    simp only [R, restr, Pi.smul_apply]
    split_ifs <;> simp
  have hScale₂ (u : Forms) : n2 (R (D b κ (D c ν u))) =
      s ^ 2 * n2 (R (vectorSignedDiff b (s : ℂ) U κ (vectorSignedDiff c (s : ℂ) U ν u))) := by
    rw [hScale c ν, map_smul, hScale b κ, smul_smul, hSmul, n2_smul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hs.le, pow_two]
  let f₀ (x : Fine) := h (x + sh b κ + sh c ν)
  let f₁ (x : Fine) := f₀ x - h (x + sh c ν)
  let f₂ (x : Fine) := f₀ x - h (x + sh b κ)
  let f₃ (x : Fine) := f₀ x - h (x + sh b κ) - h (x + sh c ν) + h x
  have h₁ (x : Fine) : |f₁ x| ≤ m := by
    dsimp only [f₁, f₀]
    rw [add_right_comm]
    exact hSlope _ b κ
  have h₀ : n2 (R (HL f₀ (D b κ (D c ν v)))) ≤ s ^ 2 * (B₂ * E * n2 J) := by
    refine (n2_restr_HL_on_support_le Y f₀ _ zero_le_one (fun x _ _ => hh _)).trans ?_
    rw [one_mul, hScale₂]
    refine mul_le_mul_of_nonneg_left ((hP₂ y p κ ν (HL h J) hJs).trans ?_) (sq_nonneg _)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB₂) hJ₀ (n2_nonneg _) (by
      dsimp only [E]; positivity)
    exact neg_le_neg (mul_le_mul_of_nonneg_right hRate₂ (dB_nonneg S y p))
  have hFirst (e : Bool) (i : Fin 4) (he : ClippedVectorGradientL2Kernel S U P e ρ (K * M))
      (f : Fine → ℝ) (hf : ∀ x, |f x| ≤ m) :
      n2 (R (HL f (D e i v))) ≤ (M * Ch) * A := by
    refine (n2_restr_HL_on_support_le Y f _ hm (fun x _ _ => hf x)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hGrad e i he) hm).trans ?_
    calc
      _ = m * a * (M * A) := by ring
      _ ≤ Ch * (M * A) := mul_le_mul_of_nonneg_right hSize (by positivity)
      _ = _ := by ring
  have hLast : n2 (R (HL f₃ v)) ≤ Ch₂ * A := by
    refine (n2_restr_HL_on_support_le Y f₃ v hm₂ hSlope₂).trans ?_
    refine (mul_le_mul_of_nonneg_left hVal hm₂).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hSize₂ hA
  have hp : R (D b κ (D c ν (HL h v))) =
      R (HL f₀ (D b κ (D c ν v))) + R (HL f₁ (D c ν v)) + R (HL f₂ (D b κ v)) + R (HL f₃ v) := by
    have he := HL_DD_HL b κ c ν U g h v
    rw [hRestr] at he
    simp only [hMul] at he
    exact he
  have hFinal : n2 (R (D b κ (D c ν (HL h v)))) ≤
      s ^ 2 * ((B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * Ch + Ch₂)) * E * n2 J) := by
    rw [hp]
    have hsum := add_le_add ((n2_add _ _).trans
      (add_le_add ((n2_add _ _).trans (add_le_add h₀ (hFirst c ν hPc f₁ h₁))) (hFirst b κ hPb f₂ fun x => hSlope _ c ν))) hLast
    refine ((n2_add _ _).trans hsum).trans_eq ?_
    dsimp only [A, M]; ring
  rw [hScale₂] at hFinal
  exact le_of_mul_le_mul_left hFinal (sq_pos_of_pos hs)

set_option maxHeartbeats 4000000 in
/-- Two physical forward output differences of a cutoff Green factor.
The second difference of the cutoff only needs a bound on the support
of the local Green output. -/
theorem clipped_vector_second_cutoff_l2 (U : Config N (SequenceAverages.N0 S)) (P : Op)
    {ρ ρ₂ σ C B₂ : ℝ} (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂)
    (hP : ClippedVectorL2Kernel S U P ρ C) (hP₂ : ClippedVectorSecondL2Kernel S U P ρ₂ B₂)
    (hRate : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ) (hRate₂ : σ ≤ ρ₂)
    (y p : Bp S) (κ ν : Fin 4) (h : Fine → ℝ) (hh : ∀ x, |h x| ≤ 1)
    {m m₂ Ch Ch₂ : ℝ} (hm : 0 ≤ m) (hm₂ : 0 ≤ m₂)
    (hSlope : ∀ x i, |h (x + unit _ i) - h x| ≤ m)
    (hSize : m * aB S y ≤ Ch) (hSize₂ : m₂ * aB S y ^ 2 ≤ Ch₂)
    (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J)
    (hSlope₂ : ∀ x ∈ block(y.1), (∃ i, P (HL h J) i x ≠ 0) →
      |h (x + unit _ κ + unit _ ν) - h (x + unit _ κ) - h (x + unit _ ν) + h x| ≤ m₂) :
    let s := SequenceAverages.a0 S
    n2 (restr (↑(block(y.1)) : Set Fine)
      (vectorDfw (s : ℂ) U κ (vectorDfw (s : ℂ) U ν (HL h (P (HL h J)))))) ≤
      (B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * Ch + Ch₂)) *
        Real.exp (-(σ * S.dF y.1 p.1)) * n2 J := by
  have row := clipped_vector_forward_gradient_row U P hP
  have hSigned : ClippedVectorSignedSecondL2Kernel S U P true true ρ₂ B₂ := hP₂
  have hSlope' (x : Fine) (b : Bool) (i : Fin 4) : |h (x + sh b i) - h x| ≤ m := by
    cases b
    · have ht := hSlope (x - unit (SequenceAverages.N0 S) i) i
      rw [sub_add_cancel, abs_sub_comm] at ht
      simpa only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] using ht
    · simpa only [sh, ite_true] using hSlope x i
  simpa only [mul_one, vectorSignedDiff, sh, ite_true] using
    (clipped_vector_signed_second_cutoff_l2 U P true true (γ := 1) hC hB₂ zero_le_one hP
      (by simpa only [mul_one] using row) (by simpa only [mul_one] using row) hSigned hRate hRate₂
      y p κ ν h hh hm hm₂ hSlope' hSize hSize₂ J hJ hSlope₂)

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] in
private theorem second_stencil_block_copy (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (p : Bp S) (hp : p.1 ∈ ptsQ2 hM hR (q := q)) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    ∃ z : Bp T, z.1 = p.1 ∧ aB T z = aB S p ∧
      block(p.1) ⊆ Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1 := by
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  obtain ⟨hz, hsc⟩ := ptsQ2_T hM hR hqt hme heM hM3 hp
  refine ⟨⟨p.1, hz⟩, rfl, ?_, ?_⟩
  · change (S.L : ℝ) ^ T.toDomSeq.sc p.1 = (S.L : ℝ) ^ S.toDomSeq.sc p.1
    rw [hsc]
  · intro x hx
    have hb := bc_of_mem_blk S.toDomSeq p.2 hx
    have hn := near_of_ptsQ2 hM hR hqt hM3 hp hb
    have hbc := (bc_local_eq hM hR hqt hme heM (show _ ≤ 3 * sM S q.1 by
      linarith only [hn, sM_pos (S := S) q.1])).trans hb
    have hm := mem_blk_bc T x
    rwa [hbc] at hm

set_option maxHeartbeats 5000000 in
/-- Two signed output differences of an actual retained vector factor on the
original block lattice. Only the cubes meeting the two-bond stencil contribute. -/
theorem vector_dirichlet_factor_signed_second_l2_original
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (b c : Bool) {C₁ C₂ ρ ρ₂ σ C B₂ γ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hσ : 0 ≤ σ) (hσ₂ : σ ≤ ρ₂) (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂) (hγ : 0 ≤ γ)
    (hKernel : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      σ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧
      ClippedVectorGradientL2Kernel T U P b ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * γ)) ∧
      ClippedVectorGradientL2Kernel T U P c ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * γ)) ∧
      ClippedVectorSignedSecondL2Kernel T U P b c ρ₂ B₂)
    (y p : Bp S) (κ ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let s := SequenceAverages.a0 S
    let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    n2 (restr (↑(block(y.1)) : Set Fine)
      (vectorSignedDiff b (s : ℂ) U κ (vectorSignedDiff c (s : ℂ) U ν (HL h (P (HL h J)))))) ≤
    if y ∈ ptsB2 hM hR q then
      (B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * (k * S.L) + j * (S.L : ℝ) ^ 2)) *
        Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
    else 0 := by
  classical
  let h := hWDir S hM hR hD q
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let s := SequenceAverages.a0 S
  let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
  let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
  let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * (k * S.L) + j * (S.L : ℝ) ^ 2)
  let W := K * Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
  let v := P (HL h J)
  let V := vectorSignedDiff b (s : ℂ) U κ (vectorSignedDiff c (s : ℂ) U ν (HL h v))
  let Y := block(y.1)
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hj : 0 ≤ j := by dsimp only [j]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hW : 0 ≤ W := by have := n2_nonneg J; dsimp only [W]; positivity
  change n2 (restr (↑Y : Set Fine) V) ≤ if y ∈ ptsB2 hM hR q then W else 0
  by_cases hTouch : ∃ x ∈ Y, ∃ z : Fine, Blocks.dinf z x ≤ 2 ∧ h z ≠ 0
  swap
  · have hZ : restr (↑Y : Set Fine) V = 0 := by
      funext i x
      by_cases hx : x ∈ Y
      · have hz (z : Fine) (hd : Blocks.dinf z x ≤ 2) : h z = 0 := by
          by_contra hn
          exact hTouch ⟨x, hx, z, hd, hn⟩
        let u (z : Fine) := HL h v i z
        have hOff (z : Fine) (hd : Blocks.dinf z x ≤ 2) : u z = 0 := by
          simp [u, HL_apply, hmul, hz z hd]
        have hSelf : Blocks.dinf x x ≤ 2 := by rw [dinf_self'' S]; omega
        have hb := dinf_sh_le b κ x
        have hc := dinf_sh_le c ν x
        have hbc := dinf_sh_le c ν (x + sh b κ)
        have h₂ : Blocks.dinf (x + sh b κ + sh c ν) x ≤ 2 :=
          (Blocks.dinf_triangle _ (x + sh b κ) x).trans (by omega)
        have hzAt (e : Bool) (k : Fin 4) (f : Fine → Matrix (Fin N) (Fin N) ℂ) (t : Fine)
            (ht : f t = 0) (ht' : f (t + sh e k) = 0) : signedDiff e (s : ℂ) U k f t = 0 := by
          rw [signedDiff]
          cases e
          · simp only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] at ht'
            simp [Dbw, ht, ht', Ad]
          · simp only [sh, ite_true] at ht'
            simp [Dfw, ht, ht', Ad]
        have hAt0 := hzAt c ν u x (hOff x hSelf) (hOff _ (hc.trans (by omega)))
        have hAt1 := hzAt c ν u (x + sh b κ) (hOff _ (hb.trans (by omega))) (hOff _ h₂)
        have he : V i x = 0 := by
          dsimp only [V]
          rw [vectorSignedDiff_apply, show vectorSignedDiff c (s : ℂ) U ν (HL h v) i =
              signedDiff c (s : ℂ) U ν u from funext
                (fun t => vectorSignedDiff_apply c (s : ℂ) U ν (HL h v) i t)]
          exact hzAt b κ _ x hAt0 hAt1
        simpa [restr, hx] using he
      · simp [restr, hx]
    rw [hZ, n2_zero]
    split_ifs
    · exact hW
    · exact le_rfl
  obtain ⟨x, hx, z, hzx, hz⟩ := hTouch
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra he
    exact hz (by simp [h, hWDir, Domains.hpu, he])
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let r := sM S q.1
  have hr : 0 < r := sM_pos (S := S) q.1
  have hyQ : y.1 ∈ ptsQ2 hM hR (q := q) := Finset.mem_filter.mpr
    ⟨y.2, x, bc_of_mem_blk S.toDomSeq y.2 hx, z, hzx, dir_cutoff_ne_zero hM hR hD hz⟩
  rw [ite_eq_left ((mem_ptsB2 hM hR).mpr hyQ)]
  by_cases hp : p ∈ ptsB hM hR q
  swap
  · have hJ₀ : HL h J = 0 := by
      funext i t
      by_cases ht : h t = 0
      · simp [HL_apply, hmul, ht]
      · have hn : t ∉ block(p.1) := by
          intro hb
          have he : (⟨bc S.toDomSeq t, bc_mem_detB S t⟩ : Bp S) = p :=
            Subtype.ext (bc_of_mem_blk S.toDomSeq p.2 hb)
          exact hp (he ▸ dir_cutoff_block_mem hM hR hD ht)
        simp [HL_apply, hmul, hJ i t hn]
    have hv : v = 0 := by dsimp only [v]; rw [hJ₀, map_zero]
    have hZ : n2 (restr (↑Y : Set Fine) (0 : Forms)) = 0 := by
      rw [n2_restr_finset]
      simp [hs2, ntr]
    dsimp only [V]
    rw [hv, map_zero, map_zero, map_zero, hZ]
    exact hW
  obtain ⟨yT, hyT, hay, hYT⟩ := second_stencil_block_copy hM hR hme heM hD hM3 q hq y hyQ
  obtain ⟨pT, hpT, _, hpB⟩ := second_stencil_block_copy hM hR hme heM hD hM3 q hq p
    (ptsQ_sub_ptsQ2 hM hR ((mem_ptsB hM hR).mp hp))
  let UT : Config N (SequenceAverages.N0 T) := U
  let PT : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := P
  let hT : Site (SequenceAverages.N0 T) → ℝ := h
  let m := k / r * s
  let m₂ := j * s ^ 2 / r ^ 2
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hm₂ : 0 ≤ m₂ := by dsimp only [m₂]; positivity
  have hh (t : Site (SequenceAverages.N0 T)) : |hT t| ≤ 1 := by
    have hmem := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S (show Fine from t))
    change 0 ≤ h (show Fine from t) ∧ h (show Fine from t) ≤ 1 at hmem
    exact (abs_of_nonneg hmem.1).trans_le hmem.2
  have hSlope (t : Site (SequenceAverages.N0 T)) (e : Bool) (i : Fin 4) : |hT (t + sh e i) - hT t| ≤ m := by
    let x : Fine := t
    change |h (x + sh (n := SequenceAverages.N0 S) e i) - h x| ≤
      (776 * max C₁ 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k
    exact dir_cutoff_signed_first hM hR hD hC₁ hLip q x e i
  have hSlope₂ (t : Site (SequenceAverages.N0 T)) (ht : ∃ i, PT (HL hT J) i t ≠ 0) :
      |hT (t + sh b κ + sh c ν) - hT (t + sh b κ) - hT (t + sh c ν) + hT t| ≤ m₂ := by
    obtain ⟨i, hi⟩ := ht
    have hu : S.ef t ∈ ΩD := by
      by_contra hOutside
      have hOut : t ∉ scalarCubeDir (S := S) hM hR hme heM hD q := by
        intro ht
        unfold scalarCubeDir at ht
        rw [dite_eq_left hq] at ht
        exact hOutside ht.1
      apply hi
      change P (HL h J) i t = 0
      rw [show P = _ from vectorCubeGreen_active hM hR hme heM hD hG U q hq]
      exact GsD_out hG T UT 1 _ _ (HL h J) i hOut
    let x : Fine := t
    change |h (x + sh (n := SequenceAverages.N0 S) b κ + sh (n := SequenceAverages.N0 S) c ν) -
      h (x + sh (n := SequenceAverages.N0 S) b κ) - h (x + sh (n := SequenceAverages.N0 S) c ν) + h x| ≤
      (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 /
        (WalkBridge.toScales S hM hR).s q.1 ^ 2
    exact dir_cutoff_signed_second hM hR hD hC₁ hLip hC₂ hDiff q x hu b κ c ν
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRatio : s * aB T yT / r ≤ (S.L : ℝ) := by
    rw [hay]
    let M := (S.L : ℝ) ^ S.mM
    have he : r = M * (S.L : ℝ) ^ (q.1 : ℕ) * s := by
      dsimp only [r, M, sM, sp, s]
      change _ = _ * _ * eta S.L S.k
      push_cast
      ring
    refine (div_le_iff₀ hr).2 ?_
    rw [he]
    have hsc := (ptsQ2_scale hM hR hqt hM3 hyQ).2
    have hpow : aB S y ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL hsc
    have hu := mul_le_mul_of_nonneg_left hpow hs.le
    rw [pow_succ] at hu
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ M from one_le_pow₀ hL)
      (by positivity : 0 ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * s)
    nlinarith only [hu, hm]
  have hSize : m * aB T yT ≤ k * S.L :=
    (le_of_eq (by dsimp only [m]; ring)).trans (mul_le_mul_of_nonneg_left hRatio hk)
  have hSize₂ : m₂ * aB T yT ^ 2 ≤ j * (S.L : ℝ) ^ 2 :=
    (le_of_eq (by dsimp only [m₂]; rw [div_pow]; ring)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := aB_pos T yT; positivity) hRatio 2) hj)
  have hJT : SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : Set (Site (SequenceAverages.N0 T))) J :=
    fun i t ht => hJ i t fun he => ht (hpB he)
  obtain ⟨hRate, hLower, hbRow, hcRow, hSecond⟩ := hKernel hq
  have hLocal := clipped_vector_signed_second_cutoff_l2 UT PT b c hC hB₂ hγ hLower hbRow hcRow hSecond hRate hσ₂
    yT pT κ ν hT hh hm hm₂ hSlope hSize hSize₂ J hJT (fun t _ ht => hSlope₂ t ht)
  have hSigned (e : Bool) (i : Fin 4) (f : Forms) :
      vectorSignedDiff (T := T) e (s : ℂ) UT i f = vectorSignedDiff e (s : ℂ) U i f := by
    funext a t
    cases e
    · exact (vectorDbw_apply (S := T) (s : ℂ) UT i f a t).trans
        (vectorDbw_apply (S := S) (s : ℂ) U i f a t).symm
    · exact (vectorDfw_apply (S := T) (s : ℂ) UT i f a t).trans
        (vectorDfw_apply (S := S) (s : ℂ) U i f a t).symm
  let YT : Finset Fine := Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1
  change n2 (restr (↑YT : Set Fine)
      (vectorSignedDiff (T := T) b (s : ℂ) UT κ (vectorSignedDiff (T := T) c (s : ℂ) UT ν (HL h v)))) ≤
      K * Real.exp (-(σ * T.dF yT.1 pT.1)) * n2 J at hLocal
  rw [hSigned c ν, hSigned b κ] at hLocal
  refine ((n2_restr_mono hYT V).trans hLocal).trans ?_
  have hd : S.dF y.1 p.1 ≤ T.dF yT.1 pT.1 := by
    rw [hyT, hpT]
    exact dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 p.1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hσ))) hK) (n2_nonneg _)

set_option maxHeartbeats 5000000 in
/-- Two forward output differences of an actual retained vector factor on the
original block lattice. Only the cubes meeting the two-bond stencil contribute. -/
theorem vector_dirichlet_factor_Dfw_Dfw_l2_original
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) {C₁ C₂ ρ ρ₂ σ C B₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hσ : 0 ≤ σ) (hσ₂ : σ ≤ ρ₂) (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂)
    (hKernel : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      σ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧ ClippedVectorSecondL2Kernel T U P ρ₂ B₂)
    (y p : Bp S) (κ ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let s := SequenceAverages.a0 S
    let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    n2 (restr (↑(block(y.1)) : Set Fine)
      (vectorDfw (s : ℂ) U κ (vectorDfw (s : ℂ) U ν (HL h (P (HL h J)))))) ≤
    if y ∈ ptsB2 hM hR q then
      (B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * (k * S.L) + j * (S.L : ℝ) ^ 2)) *
        Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
    else 0 := by
  have hAll (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      σ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧
      ClippedVectorGradientL2Kernel T U P true ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * 1)) ∧
      ClippedVectorGradientL2Kernel T U P true ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * 1)) ∧
      ClippedVectorSignedSecondL2Kernel T U P true true ρ₂ B₂ := by
    obtain ⟨hRate, hVal, hSecond⟩ := hKernel hq
    have hRow := clipped_vector_forward_gradient_row _ _ hVal
    exact ⟨hRate, hVal, by simpa only [mul_one] using hRow, by simpa only [mul_one] using hRow, hSecond⟩
  simpa only [vectorSignedDiff, ite_true, mul_one] using
    (vector_dirichlet_factor_signed_second_l2_original hM hR hme heM hD hG U hM3 q true true (γ := 1)
      hC₁ hC₂ hLip hDiff hσ hσ₂ hC hB₂ zero_le_one hAll y p κ ν J hJ)


end WalkLocal
end CoreLean

