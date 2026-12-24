module

public import CoreLean.WalkVectorDirichletScaledWeight
public import CoreLean.WalkVectorDirichletContraction

@[expose] public section

/-! The order-minus-two projection rows on a differentiated input. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
/-- An order-minus-two block operator takes an order-one input to a
pointwise inverse-spacing profile. Its two factors of the fine spacing
are made explicit for the physical projection. -/
theorem vector_BB_order_minus_two_of_spacing_one (Q : Op)
    (Yo Yi : Finset (Bp S)) {b ρ σ c m : ℝ}
    (hb : 0 ≤ b) (hσ : 0 ≤ σ) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hRate : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hQ : BB (aB S) (dB S) Q (nrmB1 S) (nrmB1 S) Yo Yi b (-2) ρ)
    (p : Bp S) (J : Forms) (hJ : ∀ i x, ‖J i x‖ ≤
      vectorBlockSpacing S x * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m)
    (i : Fin 4) (x : Fine) :
    ‖Q J i x‖ ≤ (4 * b * SequenceAverages.a0 S ^ 2 * (S.L : ℝ) * c) *
      (vectorBlockSpacing S x)⁻¹ * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let a := SequenceAverages.a0 S
  let L := (S.L : ℝ)
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E (z : Bp S) := Real.exp (-(σ * dB S z p))
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hμ (z : Bp S) : 0 ≤ a * aB S z * E z * m := by
    have h := (aB_pos S z).le
    dsimp only [E]
    positivity
  have hJz (z : Bp S) : nrmB1 S J z ≤ 4 * (a * aB S z * E z * m) := by
    unfold nrmB1
    calc
      _ ≤ ∑ _k : Fin 4, a * aB S z * E z * m := by
        refine Finset.sum_le_sum fun k _ => nrmB_le_of (hμ z) fun t ht => ?_
        have hbc := bc_of_mem_blk S.toDomSeq z.2 ht
        have hsc := sc_of_mem_blk S z.2 ht
        have h := hJ k t
        rw [hbc] at h
        simpa only [vectorBlockSpacing, aB, hsc, E, dB, a] using h
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hX : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := mem_blk_bc S x
  have hSite : ‖Q J i x‖ ≤ nrmB1 S (Q J) y :=
    (norm_le_nrmB (Q J i) y hX).trans
      (Finset.single_le_sum (f := fun j => nrmB S (Q J j) y)
        (fun _ _ => nrmB_nonneg _ _) (Finset.mem_univ i))
  have hSpacing : vectorBlockSpacing S x = a * aB S y := by
    dsimp only [vectorBlockSpacing, aB, a, y]
    rw [sc_bc]
  rw [hSpacing]
  refine hSite.trans ?_
  by_cases hy : y ∈ Yo
  · refine ((hQ J y).2 hy).trans ?_
    let K := 4 * a * L * aB S y * E y * m
    have hK : 0 ≤ K := by have := aB_pos S y; dsimp only [K, E]; positivity
    have hSum : ∑ z ∈ Yi, Real.exp (-(ρ * dB S y z)) * nrmB1 S J z ≤ K * c := by
      calc
        _ ≤ ∑ z ∈ Yi, K * Real.exp (-(ρ / 2 * dB S y z)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hScale : aB S z ≤ L * aB S y * Real.exp (ε * dB S y z) := aB_up S y z
          have he : Real.exp (-(ρ * dB S y z)) * Real.exp (ε * dB S y z) * E z ≤
              E y * Real.exp (-(ρ / 2 * dB S y z)) := by
            dsimp only [E]
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hTri := mul_le_mul_of_nonneg_left (S.dF_triangle y.1 z.1 p.1) hσ
            have hr := mul_le_mul_of_nonneg_right hRate (dB_nonneg S y z)
            dsimp only [dB] at hr ⊢
            linarith only [hTri, hr]
          calc
            _ ≤ Real.exp (-(ρ * dB S y z)) * (4 * (a * aB S z * E z * m)) :=
              mul_le_mul_of_nonneg_left (hJz z) (Real.exp_pos _).le
            _ ≤ Real.exp (-(ρ * dB S y z)) * (4 * (a * (L * aB S y * Real.exp (ε * dB S y z)) * E z * m)) := by
              have hE : 0 ≤ E z := (Real.exp_pos _).le
              gcongr
            _ = (4 * a * L * aB S y * m) *
                (Real.exp (-(ρ * dB S y z)) * Real.exp (ε * dB S y z) * E z) := by ring
            _ ≤ _ := (mul_le_mul_of_nonneg_left he (by have := aB_pos S y; positivity)).trans_eq
              (by dsimp only [K]; ring)
        _ ≤ ∑ z : Bp S, K * Real.exp (-(ρ / 2 * dB S y z)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum y) hK
    refine (mul_le_mul_of_nonneg_left hSum (mul_nonneg hb (zpow_pos (aB_pos S y) _).le)).trans_eq ?_
    change b * aB S y ^ (-2 : ℤ) * (K * c) =
      (4 * b * a ^ 2 * L * c) * (a * aB S y)⁻¹ * E y * m
    dsimp only [K]
    rw [zpow_neg, zpow_ofNat]
    field_simp [ha.ne', (aB_pos S y).ne'] <;> ring
  · rw [(hQ J y).1 hy]
    have h := (aB_pos S y).le
    positivity

end WalkLocal
end CoreLean
