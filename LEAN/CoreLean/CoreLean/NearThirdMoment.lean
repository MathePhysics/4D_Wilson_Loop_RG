module

public import CoreLean.NearKernelZ4
public import CoreLean.BlockLattice
public import CoreLean.PolTorusMoments

@[expose] public section

/-! # The third moments of a reflection-symmetric kernel

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the torus kernel": "For the third moments we use the
reflection `x ↦ −x`: … `Π_{μν}(x) = Π_{μν}(−x + a_j(e_μ − e_ν))` … Substituting `n ↦ s − n`, `s = e_μ − e_ν`, in the third
moment, which changes the set of the representatives only at points with `|n|_∞ ⩾ ½ℓ − 2`, expresses it as minus itself
plus moments of the lower orders multiplied by components of `s`, plus a term of at most `Cℓ⁷M^{10}K₀²E₀e^{−δ(ℓ/2−2)}`".

The expansion `(s − n)^α = Σ_{k ⩽ α}c_k(s)n^k` with `c_α = (−1)^{|α|}` and `|c_k| ⩽ Π_i binom(α_i, k_i)` for `|s_i| ⩽ 1`
(`mono_sub_expand`). For a kernel `K` on `(ℤ/ℓ)⁴` with `K(σ − x) = K(x)`, `nc(σ) = s`, the moment of the order `α`, `|α| = 3`,
satisfies `2M_α = Σ_{k<α}c_kM_k + W` with the sum `W` over the sites where `nc(σ − x) ≠ s − nc(x)`
(`third_moment_le`).
* `coeffK`, `mono_sub_expand`, `third_moment_le`. -/

open Finset

noncomputable section

namespace CoreLean
namespace VanishingMoments

open Polarisation

/-- The coefficient `c_k(s) = Π_i binom(α_i, k_i)s_i^{α_i − k_i}(−1)^{k_i}` of `(s − n)^α`. -/
def coeffK (α k : Fin 4 → ℕ) (s : Z4) : ℝ :=
  ∏ i, ((α i).choose (k i) : ℝ) * ((s i : ℝ) ^ (α i - k i)) * (-1) ^ (k i)

/-- **`(s − n)^α = Σ_{k ⩽ α}c_k(s)n^k`.** -/
lemma mono_sub_expand (α : Fin 4 → ℕ) (s n : Z4) :
    ∏ i, ((s i : ℝ) - (n i : ℝ)) ^ α i =
      ∑ k ∈ Fintype.piFinset (fun i => range (α i + 1)), coeffK α k s * mono k n := by
  have h1 : ∀ i, ((s i : ℝ) - (n i : ℝ)) ^ α i =
      ∑ m ∈ range (α i + 1), ((α i).choose m : ℝ) * (s i : ℝ) ^ (α i - m) * (-1) ^ m * (n i : ℝ) ^ m := fun i => by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [neg_pow]; ring
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold coeffK mono
  rw [← Finset.prod_mul_distrib]

variable {n : ℕ} [NeZero n]

lemma coeffK_self (α : Fin 4 → ℕ) (s : Z4) : coeffK α α s = (-1) ^ (∑ i, α i) := by
  unfold coeffK
  simp [Finset.prod_pow_eq_pow_sum]

lemma abs_coeffK_le (α k : Fin 4 → ℕ) {s : Z4} (hs : ∀ i, |(s i : ℝ)| ≤ 1) :
    |coeffK α k s| ≤ ∏ i, ((α i).choose (k i) : ℝ) := by
  unfold coeffK
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast]
  have : |(s i : ℝ)| ^ (α i - k i) ≤ 1 := pow_le_one₀ (abs_nonneg _) (hs i)
  nlinarith [Nat.cast_nonneg (α:=ℝ) ((α i).choose (k i))]

lemma sum_coeffK_le (α : Fin 4 → ℕ) {s : Z4} (hs : ∀ i, |(s i : ℝ)| ≤ 1) :
    ∑ k ∈ Fintype.piFinset (fun i => range (α i + 1)), |coeffK α k s| ≤ 2 ^ (∑ i, α i) := by
  calc ∑ k ∈ Fintype.piFinset (fun i => range (α i + 1)), |coeffK α k s|
      ≤ ∑ k ∈ Fintype.piFinset (fun i => range (α i + 1)), ∏ i, ((α i).choose (k i) : ℝ) :=
        Finset.sum_le_sum fun k _ => abs_coeffK_le α k hs
    _ = ∏ i, ∑ m ∈ range (α i + 1), ((α i).choose m : ℝ) :=
        (Finset.prod_univ_sum (fun i => range (α i + 1)) (fun i m => ((α i).choose m : ℝ))).symm
    _ = ∏ i, (2 : ℝ) ^ α i := by
        refine Finset.prod_congr rfl fun i _ => ?_
        exact_mod_cast Nat.sum_range_choose (α i)
    _ = 2 ^ (∑ i, α i) := Finset.prod_pow_eq_pow_sum _ _ _

/-- **The third moments of a reflection-symmetric kernel**: with `D(x) = nc(σ − x)^α − (s − nc x)^α`,
`2M_α = Σ_{k<α}c_k(s)M_k + Σ_xD(x)K(x)` for `|α| = 3`. -/
lemma third_moment_eq (KT : (Fin 4 → ZMod n) → ℂ) (σ : Fin 4 → ZMod n) (hsym : ∀ x, KT (σ - x) = KT x)
    (α : Fin 4 → ℕ) (hα : ∑ i, α i = 3) :
    2 • ∑ x, mono α (nc x) • KT x =
      ∑ k ∈ (Fintype.piFinset (fun i => range (α i + 1))).erase α, coeffK α k (nc σ) • ∑ x, mono k (nc x) • KT x +
        ∑ x, (mono α (nc (σ - x)) - ∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i) • KT x := by
  -- the reflection
  have hrefl : ∑ x, mono α (nc x) • KT x = ∑ x, mono α (nc (σ - x)) • KT x := by
    rw [← (Equiv.subLeft σ).sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.subLeft_apply, hsym]
  have hexp : ∀ x : Fin 4 → ZMod n, ∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i =
      -mono α (nc x) + ∑ k ∈ (Fintype.piFinset (fun i => range (α i + 1))).erase α,
        coeffK α k (nc σ) * mono k (nc x) := fun x => by
    rw [mono_sub_expand, ← Finset.add_sum_erase _ _ (Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_self _)),
      coeffK_self, hα]
    ring
  have hsplit : ∑ x, mono α (nc (σ - x)) • KT x = ∑ x, (∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i) • KT x +
      ∑ x, (mono α (nc (σ - x)) - ∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i) • KT x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← add_smul, add_sub_cancel]
  have key : ∑ x, mono α (nc x) • KT x = -∑ x, mono α (nc x) • KT x +
      ∑ k ∈ (Fintype.piFinset (fun i => range (α i + 1))).erase α, coeffK α k (nc σ) • ∑ x, mono k (nc x) • KT x +
        ∑ x, (mono α (nc (σ - x)) - ∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i) • KT x := by
    refine (hrefl.trans hsplit).trans ?_
    congr 1
    simp_rw [hexp, add_smul, neg_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_smul]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [mul_smul, ← Finset.smul_sum]
  rw [two_smul]
  linear_combination key

/-- **The bound of a third moment** by the lower moments and the sum over the wrapping sites. -/
lemma third_moment_le (KT : (Fin 4 → ZMod n) → ℂ) (σ : Fin 4 → ZMod n) (hsym : ∀ x, KT (σ - x) = KT x)
    (hs : ∀ i, |((nc σ) i : ℝ)| ≤ 1) (α : Fin 4 → ℕ) (hα : ∑ i, α i = 3) {η w : ℝ} (hη : 0 ≤ η)
    (hlow : ∀ k : Fin 4 → ℕ, ∑ i, k i < 3 → ‖∑ x, mono k (nc x) • KT x‖ ≤ η)
    (hW : ‖∑ x, (mono α (nc (σ - x)) - ∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i) • KT x‖ ≤ w) :
    ‖∑ x, mono α (nc x) • KT x‖ ≤ (8 * η + w) / 2 := by
  have he := third_moment_eq KT σ hsym α hα
  have hlow' : ∀ k ∈ (Fintype.piFinset (fun i => range (α i + 1))).erase α,
      ‖coeffK α k (nc σ) • ∑ x, mono k (nc x) • KT x‖ ≤ |coeffK α k (nc σ)| * η := fun k hk => by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (hlow k ?_) (abs_nonneg _)
    obtain ⟨hne, hk⟩ := Finset.mem_erase.1 hk
    have hle : ∀ i, k i ≤ α i := fun i => Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hk i))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hle i) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hi⟩
    omega
  have hsum : ∑ k ∈ (Fintype.piFinset (fun i => range (α i + 1))).erase α, |coeffK α k (nc σ)| ≤ 8 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
    have := sum_coeffK_le α hs
    rw [hα] at this
    linarith
  have h2 : ‖(2 : ℕ) • ∑ x, mono α (nc x) • KT x‖ ≤ 8 * η + w := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ hW
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hlow').trans ?_)
    rw [← Finset.sum_mul]
    nlinarith
  rw [nsmul_eq_mul, norm_mul] at h2
  simp only [Nat.cast_ofNat, Complex.norm_ofNat] at h2
  linarith

/-- **The sum over the wrapping sites** (see the module documentation). -/
lemma third_moment_wrap (KT : (Fin 4 → ZMod n) → ℂ) (σ : Fin 4 → ZMod n) (hs : ∀ i, |((nc σ) i : ℝ)| ≤ 1)
    (α : Fin 4 → ℕ) (hα : ∑ i, α i = 3) {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hdec : ∀ x, ‖KT x‖ ≤ C * Real.exp (-δ * n1 (nc x))) :
    ‖∑ x, (mono α (nc (σ - x)) - ∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i) • KT x‖ ≤
      (n : ℝ) ^ 4 * (2 * ((n : ℝ) / 2 + 1) ^ 3 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 1)))) := by
  classical
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hterm : ∀ x : Fin 4 → ZMod n, ‖(mono α (nc (σ - x)) - ∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i) • KT x‖ ≤
      2 * ((n : ℝ) / 2 + 1) ^ 3 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 1))) := fun x => by
    by_cases hw : ∀ i, 2 * (1 + |(nc x i : ℝ)|) < n
    · -- no wrapping: `D(x) = 0`
      have hD : mono α (nc (σ - x)) = ∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i := by
        unfold mono
        refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : (σ - x) i = (((nc σ i - nc x i : ℤ)) : ZMod n) := by
          simp [nc, ZMod.coe_valMinAbs]
        have hb : |((nc σ i - nc x i : ℤ) : ℝ)| * 2 < n := by
          have := abs_sub (nc σ i : ℝ) (nc x i : ℝ)
          push_cast; nlinarith [hs i, hw i]
        have h2 : nc (σ - x) i = nc σ i - nc x i := by
          show ((σ - x) i).valMinAbs = _
          rw [h1]
          apply Blocks.valMinAbs_intCast
          · have : -(n : ℝ) < 2 * ((nc σ i - nc x i : ℤ) : ℝ) := by
              have := neg_abs_le ((nc σ i - nc x i : ℤ) : ℝ); linarith
            exact_mod_cast this
          · have : 2 * ((nc σ i - nc x i : ℤ) : ℝ) ≤ n := by
              have := le_abs_self ((nc σ i - nc x i : ℤ) : ℝ); linarith
            exact_mod_cast this
        rw [h2]; push_cast; ring
      rw [hD, sub_self, zero_smul, norm_zero]; positivity
    · -- a wrapping coordinate: the decay
      push Not at hw
      obtain ⟨i, hi⟩ := hw
      have hn1 : (n : ℝ) / 2 - 1 ≤ n1 (nc x) := by
        have := Finset.single_le_sum (f := fun i => |((nc x i : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
        unfold n1; linarith
      have hK : ‖KT x‖ ≤ C * Real.exp (-δ * ((n : ℝ) / 2 - 1)) :=
        (hdec x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC)
      have hm1 : |mono α (nc (σ - x))| ≤ ((n : ℝ) / 2 + 1) ^ 3 := by
        unfold mono
        rw [Finset.abs_prod]
        calc ∏ i, |((nc (σ - x) i : ℤ) : ℝ) ^ α i| ≤ ∏ i, ((n : ℝ) / 2 + 1) ^ α i :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
                rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_nc_le _ i).trans (by linarith)) _
          _ = ((n : ℝ) / 2 + 1) ^ 3 := by rw [Finset.prod_pow_eq_pow_sum, hα]
      have hm2 : |∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i| ≤ ((n : ℝ) / 2 + 1) ^ 3 := by
        rw [Finset.abs_prod]
        calc ∏ i, |(((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i| ≤ ∏ i, ((n : ℝ) / 2 + 1) ^ α i :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
                rw [abs_pow]
                refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
                have := abs_sub (((nc σ) i : ℝ)) (nc x i : ℝ)
                have := hs i
                have := abs_nc_le x i
                linarith
          _ = ((n : ℝ) / 2 + 1) ^ 3 := by rw [Finset.prod_pow_eq_pow_sum, hα]
      rw [norm_smul, Real.norm_eq_abs]
      have hD : |mono α (nc (σ - x)) - ∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i| ≤ 2 * ((n : ℝ) / 2 + 1) ^ 3 := by
        have := abs_sub (mono α (nc (σ - x))) (∏ i, (((nc σ) i : ℝ) - (nc x i : ℝ)) ^ α i)
        linarith
      exact mul_le_mul hD hK (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
  push_cast; ring

end VanishingMoments
end CoreLean

end
