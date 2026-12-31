module

public import CoreLean.LatticeExpCount
public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Exp

/-!
# Shells for the maximum distance on a four-dimensional torus

`Blocks.card_filter_dinf_eq_le` bounds the number of points at distance `t`
by `8 (2 t + 1)³`. Counting a point once for each maximising coordinate also
covers the degenerate shells at zero and at half the period.

`WilsonLoop.sum_exp_dinf_le_polymerRootCount` sums over these shells to bound
the total decay uniformly in the period by the convergent series
`WilsonLoop.polymerRootCount` of [WL] `eq:count-constants`, `eq:root-reduction`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

/-- The shell count in [WL] `eq:root-reduction`. Each of four coordinates can
attain the maximum for at most two residues. -/
theorem Blocks.card_filter_dinf_eq_le {n : ℕ} [NeZero n] (x : Pt n) (t : ℕ) :
    #{y : Pt n | dinf x y = t} ≤ 8 * (2 * t + 1) ^ 3 := by
  classical
  let ball := univ.filter fun z : ZMod n ↦ cd z ≤ t
  let ends := univ.filter fun z : ZMod n ↦ cd z = t
  let face (μ : Fin 4) := Fintype.piFinset fun ν ↦ if ν = μ then ends else ball
  have hb : #ball ≤ 2 * t + 1 := by
    simpa [ball] using card_filter_cd_sub_le (0 : ZMod n) t
  have hf (μ : Fin 4) : #(face μ) ≤ 2 * (2 * t + 1) ^ 3 := by
    unfold face
    rw [Fintype.card_piFinset,
      ← mul_prod_erase univ _ (mem_univ μ), ite_eq_left rfl]
    refine Nat.mul_le_mul (card_cd_fiber_le t) ?_
    calc
      _ ≤ ∏ _ν ∈ univ.erase μ, (2 * t + 1) := prod_le_prod fun ν hν ↦ by
        rw [ite_eq_right (mem_erase.mp hν).1]
        exact hb
      _ = _ := by simp
  have hmap : ∀ y ∈ univ.filter (fun y ↦ dinf x y = t), x - y ∈ univ.biUnion face := by
    intro y hy
    have hd := (mem_filter.mp hy).2
    obtain ⟨μ, -, hμ⟩ := exists_mem_eq_sup univ univ_nonempty fun μ ↦ cd (x μ - y μ)
    refine mem_biUnion.mpr ⟨μ, mem_univ _, Fintype.mem_piFinset.mpr fun ν ↦ ?_⟩
    split_ifs with h
    · subst ν
      exact mem_filter.mpr ⟨mem_univ _, hμ.symm.trans hd⟩
    · exact mem_filter.mpr ⟨mem_univ _, (cd_le_dinf x y ν).trans_eq hd⟩
  refine (card_le_card_of_injOn (x - ·) hmap sub_right_injective.injOn).trans
    ((card_biUnion_le_card_mul _ _ _ fun μ _ ↦ hf μ).trans_eq ?_)
  simp [← mul_assoc]

namespace WilsonLoop

open Blocks

/-- The shell series `C_root` of [WL] `eq:count-constants`, at rate `r = c_p`. -/
def polymerRootCount (r : ℝ) : ℝ :=
  ∑' t : ℕ, 8 * (2 * (t : ℝ) + 1) ^ 3 * Real.exp (-(r * max ((t : ℝ) - 1) 0))

/-- The shell series of [WL] `eq:count-constants` converges at every positive rate. -/
theorem summable_polymerRootCount {r : ℝ} (hr : 0 < r) :
    Summable fun t : ℕ ↦
      8 * (2 * (t : ℝ) + 1) ^ 3 * Real.exp (-(r * max ((t : ℝ) - 1) 0)) := by
  have hs := Real.summable_pow_mul_exp_neg_mul_max_sub 3 (by norm_num : (0 : ℝ) ≤ 1 / 2) 1 hr
  exact (hs.mul_left 64).congr fun t ↦ by ring

/-- The total decay from a cube is bounded independently of the period
([WL] `eq:root-reduction`). -/
theorem sum_exp_dinf_le_polymerRootCount {n : ℕ} [NeZero n] (x : Pt n)
    {r : ℝ} (hr : 0 < r) :
    ∑ y : Pt n, Real.exp (-(r * max ((dinf x y : ℝ) - 1) 0)) ≤ polymerRootCount r := by
  let φ (t : ℕ) := Real.exp (-(r * max ((t : ℝ) - 1) 0))
  rw [sum_comp φ (dinf x)]
  refine le_trans (sum_le_sum fun t _ ↦ ?_)
    ((summable_polymerRootCount hr).sum_le_tsum _ fun _ _ ↦ by positivity)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_dinf_eq_le x t)
    (Real.exp_pos _).le

end WilsonLoop

end CoreLean
