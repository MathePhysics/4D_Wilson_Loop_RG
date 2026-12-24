module

public import CoreLean.WalkVectorDirichletMixedCutoff
public import CoreLean.VecWalkUnitsOp

@[expose] public section

/-! Block Hilbert–Schmidt estimates for mixed differences of a retained
vector Green factor. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom PartitionUnity SFBounds VecUnits SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => (Blk S.toDomSeq (S.toDomSeq.sc y) y : Set Fine)

private theorem n2_HL_eq (h : Fine → ℝ) (v : Forms) :
    n2 (HL h v) = √(∑ x, h x ^ 2 * nsq fun i => v i x) := by
  unfold n2 nsq
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [HL_apply, hmul, hs2_rsmul, Finset.mul_sum]

/-- Scaling a form scales its Hilbert–Schmidt norm by the scalar norm. -/
theorem n2_smul (c : ℂ) (v : Forms) : n2 (c • v) = ‖c‖ * n2 v := by
  simp_rw [n2, Pi.smul_apply, RegularAverages.hs2_smul, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- A backward shift is a bijection of the fine sites, so its transported
form costs only the Hilbert–Schmidt bound of the link conjugation. -/
theorem n2_Tsh_false_le (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4) (J : Forms)
    (htransport : ∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) :
    n2 (fun i => Tsh false U κ (J i)) ≤ 2 * n2 J := by
  have hsq : ∑ p : Fin 4 × Fine, hs2 (Tsh false U κ (J p.1) p.2) ≤
      (2 : ℝ) ^ 2 * ∑ p : Fin 4 × Fine, hs2 (J p.1 p.2) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hre : ∑ x : Fine, hs2 (J i (x - unit _ κ)) = ∑ x : Fine, hs2 (J i x) :=
      Fintype.sum_equiv (Equiv.subRight (unit _ κ)) _ _ (fun _ => rfl)
    rw [← Finset.mul_sum, ← hre, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    change hs2 (Ad (U κ (x - unit _ κ))⁻¹ (J i (x - unit _ κ))) ≤ _
    rw [← hs_sq, ← hs_sq, ← mul_pow]
    exact pow_le_pow_left₀ (hs_nonneg _) (htransport _ _) 2
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; rfl)

/-- The two local Green estimates, in the block norms used by the walk
product rule and specialized to one direction of difference on each side. -/
theorem ClippedVectorL2Kernel.single (U : Config N (SequenceAverages.N0 S)) (P : Op)
    {ρ C : ℝ} (hP : ClippedVectorL2Kernel S U P ρ C)
    {y y' : Fine} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    (ν κ : Fin 4) (J K : Forms) (hJ : SuppIn block(y') J) (hK : SuppIn block(y') K)
    (h : Fine → ℝ) {H : ℝ} (hH : 0 ≤ H) (hh : IsWt block(y) h H) :
    let u := (S.L : ℝ) ^ S.toDomSeq.sc y
    let u' := (S.L : ℝ) ^ S.toDomSeq.sc y'
    let B := SequenceAverages.a0 S ^ 2 * C * Real.exp (4 * ρ) * Real.exp (-(ρ * S.dF y y')) * H
    let v := P (J + D1L false U κ K)
    n2 (HL h v) ≤ B * u * (u' * n2 J + n2 K) ∧
    n2 (HL h (D1L true U ν v)) ≤ B * (3 * S.L) * (u' * n2 J + n2 K) := by
  classical
  let Ks : Fin 4 → Forms := Pi.single κ K
  have hKs (μ i) (x : Fine) (hx : x ∉ Blk S.toDomSeq (S.toDomSeq.sc y') y') :
      Ks μ i x = 0 := by
    by_cases he : μ = κ
    · subst μ
      simpa [Ks] using hK i x hx
    · simp [Ks, Pi.single_eq_of_ne he]
  obtain ⟨hv, hg⟩ := hP hy hy' 1 zero_lt_one J Ks hJ hKs h H hH hh.1 hh.2
  have hdiv : (fun i => ∑ μ : Fin 4, Dbw (1 : ℂ) U μ (Ks μ i)) = D1L false U κ K := by
    funext i x
    simp only [D1L_apply, Dd_false, Finset.sum_apply]
    rw [Finset.sum_eq_single κ]
    · simp [Ks]
    · intro μ _ hμ
      simp [Ks, Pi.single_eq_of_ne hμ, Dbw, Ad]
    · simp
  have hnzero : nsq (fun _ : Fin 4 => (0 : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
    simp [nsq, hs2, ntr]
  have hKn : √(∑ x, ∑ μ : Fin 4, nsq fun i => Ks μ i x) = n2 K := by
    unfold n2
    rw [Fintype.sum_prod_type]
    change _ = √(∑ i : Fin 4, ∑ x : Fine, hs2 (K i x))
    have he : (∑ i : Fin 4, ∑ x : Fine, hs2 (K i x)) = ∑ x : Fine, ∑ i : Fin 4, hs2 (K i x) :=
      Finset.sum_comm
    rw [he]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single κ]
    · simp [Ks, nsq]
    · intro μ _ hμ
      simpa [Ks, Pi.single_eq_of_ne hμ] using hnzero
    · simp
  have hJn : √(∑ x, nsq fun i => J i x) = n2 J := by
    unfold n2 nsq
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Complex.ofReal_one, one_mul, one_pow, div_one] at hv hg
  rw [hdiv, hKn, hJn] at hv hg
  constructor
  · rw [n2_HL_eq]
    refine hv.trans_eq ?_
    rw [show Real.exp (4 * ρ) = Real.exp (2 * ρ) * Real.exp (2 * ρ) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  · rw [n2_HL_eq]
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)).trans (hg.trans_eq ?_)
    · simp only [D1L_apply, Dd_true]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun d : Fin 4 => nsq fun i =>
          Dfw 1 U d (P (J + D1L false U κ K) i) x)
          (fun _ _ => nsq_nonneg _) (Finset.mem_univ ν)) (sq_nonneg _)
    · rw [show Real.exp (4 * ρ) = Real.exp (2 * ρ) * Real.exp (2 * ρ) by
        rw [← Real.exp_add]; congr 1; ring]
      ring

/-- The full mixed (L^2) bound on a cutoff Green factor, using the local
Green estimates and the neighbouring blocks met by the translated source.
Both differences are taken at the physical spacing of the sequence. -/
theorem clipped_vector_mixed_cutoff_l2 (U : Config N (SequenceAverages.N0 S)) (P : Op)
    {ρ σ C : ℝ} (hσ : σ ≤ ρ) (hC : 0 ≤ C) (hP : ClippedVectorL2Kernel S U P ρ C)
    (y y' : Bp S) (ν κ : Fin 4) (h g : Fine → ℝ) (hh : ∀ x, |h x| ≤ 1)
    (I : Finset (Bp S))
    (hcover : ∀ x : Fine, x + sh false κ ∈ block(y'.1) → ∃ i ∈ I, x ∈ block(i.1))
    {m Ch Eu Nc H : ℝ} (hCh : 1 ≤ Ch) (hEu : 1 ≤ Eu) (hNc : 1 ≤ Nc) (hI : (I.card : ℝ) ≤ Nc)
    (hm : ∀ x, |h (x + sh true ν) - h x| ≤ m)
    (hm' : ∀ x, |h (x + sh false κ) - h x| ≤ m)
    (hsize : m * (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ Ch)
    (hnear : ∀ i ∈ I,
      (S.L : ℝ) ^ S.toDomSeq.sc i.1 * Real.exp (-(ρ * S.dF y.1 i.1)) ≤
        Eu * (S.L : ℝ) ^ S.toDomSeq.sc y.1 * Real.exp (-(σ * S.dF y.1 y'.1)))
    (hH : 0 ≤ H) (hg : IsWt block(y.1) g H)
    (J : Forms) (hJ : SuppIn block(y'.1) J)
    (htransport : ∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) :
    let a := SequenceAverages.a0 S
    n2 (HL g (vectorDfw (a : ℂ) U ν (HL h (P (HL h (vectorDbw (a : ℂ) U κ J)))))) ≤
      6 * Nc * Ch ^ 2 * Eu * (3 * S.L * C * Real.exp (4 * ρ) * H *
        Real.exp (-(σ * S.dF y.1 y'.1)) * n2 J) := by
  let s := SequenceAverages.a0 S
  let a := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let q (i : Bp S) := Real.exp (-(ρ * S.dF y.1 i.1))
  let Q := Real.exp (-(σ * S.dF y.1 y'.1))
  let u (i : Bp S) := (S.L : ℝ) ^ S.toDomSeq.sc i.1
  let B := s ^ 2 * (3 * S.L) * C * Real.exp (4 * ρ)
  have hs : 0 < s := SequenceAverages.a0_pos S
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL : (1 : ℝ) ≤ 3 * S.L := by
    have h := S.Lpos
    exact_mod_cast (show 1 ≤ 3 * S.L by omega)
  have hdisj (i : Bp S) (_ : i ∈ I) (j : Bp S) (_ : j ∈ I) (hij : i ≠ j) :
      Disjoint block(i.1) block(j.1) := by
    refine Set.disjoint_left.mpr fun x hx hx' => hij (Subtype.ext ?_)
    exact (bc_of_mem_blk S.toDomSeq i.2 hx).symm.trans (bc_of_mem_blk S.toDomSeq j.2 hx')
  have ho (i : Bp S) : SuppIn block(i.1) (0 : Forms) := fun _ _ _ => rfl
  have hQ : q y' ≤ Q := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hσ (S.dF_nonneg y.1 y'.1)]
  have hDiv (ψ : Fine → ℝ) (Ψ : ℝ) (hψ : IsWt block(y.1) ψ Ψ) (f : Forms)
      (hf : SuppIn block(y'.1) f) :
      n2 (HL ψ (P (D1L false U κ f))) ≤ B * a * Ψ * (Q * n2 f) ∧
      n2 (HL ψ (D1L true U ν (P (D1L false U κ f)))) ≤ B * Ψ * (Q * n2 f) := by
    have hΨ := (abs_nonneg (ψ 0)).trans (hψ.2 0)
    have hf₀ := n2_nonneg f
    obtain ⟨hv, hd⟩ := hP.single U P y.2 y'.2 ν κ 0 f (ho y') hf ψ hΨ hψ
    simp only [zero_add, n2_zero, mul_zero] at hv hd
    constructor
    · calc
        _ ≤ s ^ 2 * C * Real.exp (4 * ρ) * q y' * Ψ * a * n2 f := hv
        _ = 1 * ((s ^ 2 * C * Real.exp (4 * ρ) * Ψ * a * n2 f) * q y') := by ring
        _ ≤ (3 * S.L) * ((s ^ 2 * C * Real.exp (4 * ρ) * Ψ * a * n2 f) * q y') :=
          mul_le_mul_of_nonneg_right hL (by dsimp only [q]; positivity)
        _ = B * a * Ψ * (q y' * n2 f) := by dsimp only [B]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ hf₀) (by positivity)
    · calc
        _ ≤ s ^ 2 * C * Real.exp (4 * ρ) * q y' * Ψ * (3 * S.L) * n2 f := hd
        _ = B * Ψ * (q y' * n2 f) := by dsimp only [B]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ hf₀) (by positivity)
  have hPlain (i : Bp S) (hi : i ∈ I) (ψ : Fine → ℝ) (Ψ : ℝ)
      (hψ : IsWt block(y.1) ψ Ψ) (f : Forms) (hf : SuppIn block(i.1) f) :
      n2 (HL ψ (P f)) ≤ B * a ^ 2 * Eu * Ψ * (Q * n2 f) ∧
      n2 (HL ψ (D1L true U ν (P f))) ≤ B * a * Eu * Ψ * (Q * n2 f) := by
    have hΨ := (abs_nonneg (ψ 0)).trans (hψ.2 0)
    have hf₀ := n2_nonneg f
    have hEu₀ : 0 ≤ Eu := zero_le_one.trans hEu
    obtain ⟨hv, hd⟩ := hP.single U P y.2 i.2 ν κ f 0 hf (ho i) ψ hΨ hψ
    simp only [map_zero, add_zero, n2_zero] at hv hd
    have hn : u i * q i ≤ Eu * a * Q := hnear i hi
    constructor
    · refine hv.trans ?_
      change s ^ 2 * C * Real.exp (4 * ρ) * q i * Ψ * a * (u i * n2 f) ≤ B * a ^ 2 * Eu * Ψ * (Q * n2 f)
      dsimp only [B]
      calc
        _ = (s ^ 2 * C * Real.exp (4 * ρ) * Ψ * a * n2 f) * (u i * q i) := by ring
        _ ≤ (s ^ 2 * C * Real.exp (4 * ρ) * Ψ * a * n2 f) * (Eu * a * Q) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 1 * ((s ^ 2 * C * Real.exp (4 * ρ) * Ψ * a * n2 f) * (Eu * a * Q)) := by ring
        _ ≤ (3 * S.L) * ((s ^ 2 * C * Real.exp (4 * ρ) * Ψ * a * n2 f) * (Eu * a * Q)) :=
          mul_le_mul_of_nonneg_right hL (by dsimp only [Q]; positivity)
        _ = _ := by ring
    · refine hd.trans ?_
      change s ^ 2 * C * Real.exp (4 * ρ) * q i * Ψ * (3 * S.L) * (u i * n2 f) ≤ B * a * Eu * Ψ * (Q * n2 f)
      calc
        _ = (B * Ψ * n2 f) * (u i * q i) := by dsimp only [B]; ring
        _ ≤ (B * Ψ * n2 f) * (Eu * a * Q) := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = _ := by ring
  have hT := n2_Tsh_false_le U κ J htransport
  have hunit := op_iv_DFD P true ν false κ U h hh block(y'.1) block(y.1) I
    (fun i => block(i.1)) hdisj hcover hm hm' hsize hCh ha hB (Real.exp_nonneg _) hH hI hNc hEu g hg
    (fun ψ Ψ hψ f hf => (hDiv ψ Ψ hψ f hf).2)
    (fun ψ Ψ hψ f hf => (hDiv ψ Ψ hψ f hf).1)
    (fun i hi ψ Ψ hψ f hf => (hPlain i hi ψ Ψ hψ f hf).2)
    (fun i hi ψ Ψ hψ f hf => (hPlain i hi ψ Ψ hψ f hf).1) J hJ hT
  have hdF (f : Forms) : vectorDfw (s : ℂ) U ν f = (s : ℂ)⁻¹ • D1L true U ν f := by
    funext i x
    simp only [vectorDfw_apply, D1L_apply, Dd_true, Dfw_scale (s : ℂ), Pi.smul_apply]
  have hdB : vectorDbw (s : ℂ) U κ J = (s : ℂ)⁻¹ • D1L false U κ J := by
    funext i x
    simp only [vectorDbw_apply, D1L_apply, Dd_false, Dbw_scale (s : ℂ), Pi.smul_apply]
  change n2 (HL g (vectorDfw (s : ℂ) U ν (HL h (P (HL h (vectorDbw (s : ℂ) U κ J)))))) ≤ _
  rw [hdF, hdB]
  simp only [map_smul, smul_smul, n2_smul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  refine (mul_le_mul_of_nonneg_left hunit (by positivity)).trans_eq ?_
  dsimp only [B, Q]
  field_simp

end WalkLocal
end CoreLean
