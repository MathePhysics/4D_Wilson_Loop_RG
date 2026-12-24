module

public import CoreLean.WalkClippedVectorKernel
public import CoreLean.WalkVFacG2

@[expose] public section

/-! The physical site profiles of a clipped vector Green operator. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
-- The component estimates are extracted from the Hilbert–Schmidt sum.
/-- Physical site profiles for the value and all directional differences
of a clipped vector Green operator on a source supported in one block. -/
theorem clipped_vector_site_profiles (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (F : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ 7 / 8 * dsf1 T N) (hK : ClippedVectorKernel T U F Bv Bg)
    (y₀ : Bp T) (J : Form1 N (SequenceAverages.N0 T)) {m : ℝ}
    (hm : 0 ≤ m) (hJ : ∀ μ x, ‖J μ x‖ ≤ m)
    (hsupp : ∀ μ x, bc T.toDomSeq x ≠ y₀.1 → J μ x = 0) :
    let a := SequenceAverages.a0 T
    let V₀ := 2 * Real.sqrt N * Bv * m * Real.exp (2 * ρ)
    let G₀ := 2 * Real.sqrt N * Bg * m * Real.exp (2 * ρ)
    (∀ k z, ‖F J k z‖ ≤
      a ^ 2 * ((T.L : ℝ) ^ T.toDomSeq.sc z) ^ 2 * V₀ * Real.exp (-(ρ * T.dF z y₀.1))) ∧
    (∀ k ν z, ‖Dfw (a : ℂ) U ν (F J k) z‖ ≤
      a * (T.L : ℝ) ^ T.toDomSeq.sc z * G₀ * Real.exp (-(ρ * T.dF z y₀.1))) := by
  classical
  dsimp only
  let a := SequenceAverages.a0 T
  have ha : 0 ≤ a := (SequenceAverages.a0_pos T).le
  have hsrc (k : Fin 4) (x : Site (SequenceAverages.N0 T))
      (hx : (T.L : ℝ) ^ T.toDomSeq.sc y₀.1 ≤ (Blocks.dinf x y₀.1 : ℝ)) : J k x = 0 := by
    apply hsupp
    intro he
    have h := mem_blk_bc T x
    rw [he] at h
    exact (not_le_of_gt (dinf_lt_of_blk T h)) hx
  have hnsq (x : Site (SequenceAverages.N0 T)) : nsq (fun k => J k x) ≤ (2 * m) ^ 2 := by
    unfold nsq
    calc
      _ ≤ ∑ k : Fin 4, m ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := (hs_le_opNorm (NeZero.pos N) (J k x)).trans (hJ k x)
        rw [← Real.sq_sqrt (hs2_nonneg (J k x))]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hz : DsUc U (0 : Fin 4 → Form1 N (SequenceAverages.N0 T)) = 0 := by
    funext k z
    simp [DsUc, Dbw, Ad]
  have hExp (z : Site (SequenceAverages.N0 T)) :
      Real.exp (-(7 / 8 * dsf1 T N * T.dF (bc T.toDomSeq z) y₀.1)) ≤
        Real.exp (2 * ρ) * Real.exp (-(ρ * T.dF z y₀.1)) := by
    refine (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hρ' (T.dF_nonneg _ _)))).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd := (T.dF_triangle z (bc T.toDomSeq z) y₀.1).trans
      (add_le_add (dF_bc_le T z) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left hd hρ]
  constructor
  · intro k z
    have hv := hK.values (bc_mem_detB T z) y₀.2 (mem_blk_bc T z) (J := J) (K := 0) (Γ := 0)
      (by positivity : 0 ≤ 2 * m) le_rfl hsrc (fun _ _ _ _ => rfl) hnsq
      (by intro i x; simp [nsq, hs2, ntr])
    rw [hz, add_zero, mul_zero, add_zero, sc_bc] at hv
    refine (opNorm_le_sqrt_mul_hs _).trans
      ((mul_le_mul_of_nonneg_left ((hs_le_sqrt_nsq (fun i => F J i z) k).trans hv)
        (Real.sqrt_nonneg _)).trans ?_)
    calc
      _ ≤ Real.sqrt N * (a ^ 2 * (Bv * (Real.exp (2 * ρ) * Real.exp (-(ρ * T.dF z y₀.1))) *
          ((T.L : ℝ) ^ (2 * T.toDomSeq.sc z) * (2 * m)))) := by
        gcongr
        exact hExp z
      _ = _ := by rw [pow_mul']; ring
  · intro k ν z
    have hv := hK.gradient (bc_mem_detB T z) y₀.2 (mem_blk_bc T z) (J := J)
      (by positivity : 0 ≤ 2 * m) hsrc hnsq ν
    rw [sc_bc] at hv
    refine (opNorm_le_sqrt_mul_hs _).trans
      ((mul_le_mul_of_nonneg_left ((hs_le_sqrt_nsq (fun i => Dfw (a : ℂ) U ν (F J i) z) k).trans hv)
        (Real.sqrt_nonneg _)).trans ?_)
    calc
      _ ≤ Real.sqrt N * (a * (Bg * (Real.exp (2 * ρ) * Real.exp (-(ρ * T.dF z y₀.1))) *
          ((T.L : ℝ) ^ T.toDomSeq.sc z * (2 * m)))) := by
        gcongr
        exact hExp z
      _ = _ := by ring

end WalkLocal
end CoreLean
