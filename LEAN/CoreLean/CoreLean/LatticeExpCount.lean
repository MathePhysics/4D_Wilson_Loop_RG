module

public import CoreLean.BlockPartition
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Sums of `e^{−t|z − z'|_∞}` over a periodic lattice, uniformly in its size

`Σ_{v ∈ ℤ/N}e^{−s|v|} ≤ 2/(1 − e^{−s})` (every value of `|v|` is taken at most twice) and, since
`|z|_∞ ≥ ¼Σ_σ|z_σ|`, `Σ_{z' ∈ (ℤ/N)⁴}e^{−t|z − z'|_∞} ≤ (2/(1 − e^{−t/4}))⁴`. These are the counting bounds of the test
of Schur on the bonds of a lattice `T^{(n)}`. -/

open Real

namespace CoreLean
namespace Blocks

variable {N : ℕ} [NeZero N]

lemma card_cd_fiber_le (k : ℕ) : (Finset.univ.filter fun v : ZMod N => cd v = k).card ≤ 2 := by
  classical
  have hsub : (Finset.univ.filter fun v : ZMod N => cd v = k) ⊆
      (Finset.univ.filter fun v : ZMod N => v.valMinAbs = k) ∪ (Finset.univ.filter fun v : ZMod N => v.valMinAbs = -k) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
    unfold cd at hv
    rcases Int.natAbs_eq v.valMinAbs with h | h
    · left; rw [h, hv]
    · right; rw [h, hv]
  have hone : ∀ m : ℤ, (Finset.univ.filter fun v : ZMod N => v.valMinAbs = m).card ≤ 1 := by
    intro m
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact ZMod.valMinAbs_inj.1 (ha.trans hb.symm)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
    have := hone k; have := hone (-k); omega))

/-- `Σ_{v ∈ ℤ/N}e^{−s|v|} ≤ 2/(1 − e^{−s})`. -/
lemma sum_exp_cd_le {s : ℝ} (hs : 0 < s) :
    ∑ v : ZMod N, Real.exp (-(s * cd v)) ≤ 2 / (1 - Real.exp (-s)) := by
  classical
  have hr0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hr1 : Real.exp (-s) < 1 := by
    have := Real.exp_lt_exp.2 (show -s < 0 by linarith); rwa [Real.exp_zero] at this
  -- group by the value of `cd`
  have hgroup : ∑ v : ZMod N, Real.exp (-(s * cd v)) =
      ∑ k ∈ Finset.range N, ((Finset.univ.filter fun v : ZMod N => cd v = k).card : ℝ) * Real.exp (-s) ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range N) (g := fun v : ZMod N => cd v)
      (fun v _ => by
        simp only [Finset.mem_range]
        have := cd_le_half v
        have hN := Nat.div_le_self N 2
        have hpos := NeZero.pos N
        omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => Real.exp (-s) ^ k), Finset.sum_const, nsmul_eq_mul]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [hv, ← Real.exp_nat_mul]; ring_nf
  rw [hgroup]
  calc ∑ k ∈ Finset.range N, ((Finset.univ.filter fun v : ZMod N => cd v = k).card : ℝ) * Real.exp (-s) ^ k
      ≤ ∑ k ∈ Finset.range N, 2 * Real.exp (-s) ^ k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by exact_mod_cast card_cd_fiber_le k)
          (pow_nonneg hr0 _)
    _ = 2 * ∑ k ∈ Finset.range N, Real.exp (-s) ^ k := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' k : ℕ, Real.exp (-s) ^ k :=
        mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _ (fun k _ => pow_nonneg hr0 _)
          (summable_geometric_of_lt_one hr0 hr1)) (by norm_num)
    _ = 2 / (1 - Real.exp (-s)) := by rw [tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- `Σ_{z'}e^{−t|z − z'|_∞} ≤ (2/(1 − e^{−t/4}))⁴` on `(ℤ/N)⁴`. -/
lemma sum_exp_dinf_le (z : Pt N) {t : ℝ} (ht : 0 < t) :
    ∑ z' : Pt N, Real.exp (-(t * dinf z z')) ≤ (2 / (1 - Real.exp (-(t / 4)))) ^ 4 := by
  classical
  have hpt : ∀ z' : Pt N, Real.exp (-(t * dinf z z')) ≤ ∏ σ, Real.exp (-((t / 4) * cd (z' σ - z σ))) := by
    intro z'
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    have hle : ∀ σ, (cd (z' σ - z σ) : ℝ) ≤ dinf z z' := fun σ => by
      have := cd_le_dinf z' z σ; rw [dinf_comm] at this; exact_mod_cast this
    have hsum : ∑ σ : Fin 4, (cd (z' σ - z σ) : ℝ) ≤ 4 * dinf z z' := by
      calc ∑ σ : Fin 4, (cd (z' σ - z σ) : ℝ) ≤ ∑ _σ : Fin 4, (dinf z z' : ℝ) := Finset.sum_le_sum fun σ _ => hle σ
        _ = 4 * dinf z z' := by simp
    have : ∑ σ : Fin 4, -((t / 4) * cd (z' σ - z σ)) = -((t / 4) * ∑ σ : Fin 4, (cd (z' σ - z σ) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [this]
    nlinarith
  have hfac : ∑ z' : Pt N, ∏ σ, Real.exp (-((t / 4) * cd (z' σ - z σ))) =
      ∏ σ : Fin 4, ∑ v : ZMod N, Real.exp (-((t / 4) * cd (v - z σ))) := by
    rw [Finset.prod_univ_sum]
    rfl
  have hshift : ∀ σ, ∑ v : ZMod N, Real.exp (-((t / 4) * cd (v - z σ))) = ∑ v : ZMod N, Real.exp (-((t / 4) * cd v)) :=
    fun σ => Fintype.sum_equiv (Equiv.subRight (z σ)) _ _ (fun v => rfl)
  calc ∑ z' : Pt N, Real.exp (-(t * dinf z z'))
      ≤ ∑ z' : Pt N, ∏ σ, Real.exp (-((t / 4) * cd (z' σ - z σ))) := Finset.sum_le_sum fun z' _ => hpt z'
    _ = ∏ σ : Fin 4, ∑ v : ZMod N, Real.exp (-((t / 4) * cd v)) := by
        rw [hfac]; exact Finset.prod_congr rfl fun σ _ => hshift σ
    _ ≤ ∏ _σ : Fin 4, 2 / (1 - Real.exp (-(t / 4))) := by
        gcongr with σ _
        exact sum_exp_cd_le (by linarith)
    _ = (2 / (1 - Real.exp (-(t / 4)))) ^ 4 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Blocks
end CoreLean
