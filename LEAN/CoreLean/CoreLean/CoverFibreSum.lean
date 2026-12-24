module

public import CoreLean.CoverPull
public import CoreLean.LatticeExpCount

@[expose] public section

/-! # Sums over the deck translates

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`: "Every such distance is at least
`|b₋ − b'₋|_∞`, … and at most one of them is less than `½ℓ_𝕋`; … the sum is at most
`e^{−⅛δ'|b₋ − b'₋|_∞/a}(1 + Σ_{m ∈ ℤ⁴ \ {0}}e^{−2|m|_∞}) ⩽ Ce^{−⅛δ'|b₋ − b'₋|_∞/a}`".

For periods `n ∣ n'`, the points `b` of `ℤ/n'` over a point of `ℤ/n` have the distances `|v|` from a point `a`, with
`v ∈ ρ + nℤ` distinct and `|ρ| ⩽ n/2`, so `|v| ⩾ (n/2)|k|` for `v = ρ + nk`, and every value of `|k|` is taken at
most twice; hence `Σ_b e^{−s|b − a|} ⩽ 2/(1 − e^{−sn/2})` (`fibre_exp_sum_1d`), a bound which does not depend on `n'`.
On `(ℤ/n')⁴`, with `|z|_∞ ⩾ ¼Σ_σ|z_σ|`, the sum over a fibre of the reduction is at most `(2/(1 − e^{−tn/8}))⁴`
(`fibre_exp_sum`).
* `fibre_exp_sum_1d`, `fibre_exp_sum`. -/

open Real Finset

noncomputable section

namespace CoreLean
namespace Cover

open Blocks RetainedVariational

variable {n n' : ℕ} [NeZero n] [NeZero n']

/-- **The sum over a fibre of `ℤ/n' → ℤ/n`.** -/
lemma fibre_exp_sum_1d (hd : n ∣ n') (a : ZMod n') (r : ZMod n) {s : ℝ} (hs : 0 < s) :
    ∑ b ∈ univ.filter (fun b : ZMod n' => ZMod.castHom hd (ZMod n) b = r), Real.exp (-(s * cd (b - a))) ≤
      2 / (1 - Real.exp (-(s * n / 2))) := by
  classical
  set q := Real.exp (-(s * n / 2)) with hq
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq]; have := Real.exp_lt_exp.2 (show -(s * n / 2) < 0 by nlinarith); rwa [Real.exp_zero] at this
  set ρ : ℤ := (r - ZMod.castHom hd (ZMod n) a).valMinAbs with hρ
  have hρn : 2 * |ρ| ≤ n := by
    have := ZMod.natAbs_valMinAbs_le (r - ZMod.castHom hd (ZMod n) a)
    rw [hρ, Int.abs_eq_natAbs]; omega
  -- the value `v = ρ + nk` of a point of the fibre
  have hv : ∀ b, ZMod.castHom hd (ZMod n) b = r → (n : ℤ) ∣ (b - a).valMinAbs - ρ := fun b hb => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hρ, ZMod.coe_valMinAbs, sub_eq_zero]
    have e : (((b - a).valMinAbs : ℤ) : ZMod n) = ZMod.castHom hd (ZMod n) (b - a) := by
      rw [← map_intCast (ZMod.castHom hd (ZMod n)), ZMod.coe_valMinAbs]
    rw [e, map_sub, hb]
  set g : ZMod n' → ℕ := fun b => (((b - a).valMinAbs - ρ) / n).natAbs with hgd
  -- `s|v| ⩾ (sn/2)|k|`
  have hbound : ∀ b, ZMod.castHom hd (ZMod n) b = r → Real.exp (-(s * cd (b - a))) ≤ q ^ g b := fun b hb => by
    obtain ⟨k, hk⟩ := hv b hb
    have hg : g b = k.natAbs := by
      simp only [hgd, hk]; rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne n)]
    rw [hg, hq, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have hcd : (cd (b - a) : ℝ) = |((b - a).valMinAbs : ℝ)| := by
      unfold cd; rw [Nat.cast_natAbs, Int.cast_abs]
    have hvk : ((b - a).valMinAbs : ℝ) = ρ + n * k := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hk; push_cast at this; linarith
    have hk' : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hcd, hvk, hk']
    have hρ' : 2 * |(ρ : ℝ)| ≤ n := by exact_mod_cast hρn
    -- `|ρ + nk| ⩾ n|k|/2`
    have key : (n : ℝ) * |(k : ℝ)| / 2 ≤ |(ρ : ℝ) + n * k| := by
      rcases eq_or_ne k 0 with h0 | h0
      · rw [h0]; simp
      · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
        have h2 : (n : ℝ) * |(k : ℝ)| - |(ρ : ℝ)| ≤ |(ρ : ℝ) + n * k| := by
          have := abs_sub_abs_le_abs_sub ((n : ℝ) * k) (-(ρ : ℝ))
          rw [abs_mul, abs_of_pos hn, abs_neg, sub_neg_eq_add, add_comm] at this
          linarith
        nlinarith
    nlinarith [abs_nonneg ((ρ : ℝ) + n * k)]
  -- every value of `g` is taken at most twice on the fibre
  have hcard : ∀ m : ℕ, ((univ.filter fun b : ZMod n' => ZMod.castHom hd (ZMod n) b = r).filter
      fun b => g b = m).card ≤ 2 := fun m => by
    have hsub : ((univ.filter fun b : ZMod n' => ZMod.castHom hd (ZMod n) b = r).filter fun b => g b = m) ⊆
        (univ.filter fun b : ZMod n' => (b - a).valMinAbs = ρ + n * m) ∪
          (univ.filter fun b : ZMod n' => (b - a).valMinAbs = ρ - n * m) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨hb1, hb2⟩ := hb
      obtain ⟨k, hk⟩ := hv b hb1
      have hg : g b = k.natAbs := by
        simp only [hgd, hk]; rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne n)]
      rw [hg] at hb2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have e : (b - a).valMinAbs = ρ + n * k := by linarith [hk]
      subst hb2
      rcases Int.natAbs_eq k with h | h
      · left; rw [e, ← h]
      · right; rw [e]; nth_rewrite 1 [h]; ring
    have hone : ∀ c : ℤ, (univ.filter fun b : ZMod n' => (b - a).valMinAbs = c).card ≤ 1 := fun c => by
      rw [Finset.card_le_one]
      intro b₁ h₁ b₂ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have := congrArg (fun z : ℤ => (z : ZMod n')) (h₁.trans h₂.symm)
      simp only [ZMod.coe_valMinAbs] at this
      exact sub_left_inj.1 this
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add (hone _) (hone _)
  -- grouping by the value of `g`
  have hmaps : ∀ b ∈ univ.filter (fun b : ZMod n' => ZMod.castHom hd (ZMod n) b = r), g b ∈ range (n' + n + 1) := by
    intro b _
    simp only [Finset.mem_range]
    have h1 : ((b - a).valMinAbs - ρ).natAbs ≤ n' + n := by
      have := ZMod.natAbs_valMinAbs_le (b - a)
      have := ZMod.natAbs_valMinAbs_le (r - ZMod.castHom hd (ZMod n) a)
      have := Int.natAbs_sub_le ((b - a).valMinAbs) ρ
      have h3 : n' / 2 ≤ n' := Nat.div_le_self _ _
      have h4 : n / 2 ≤ n := Nat.div_le_self _ _
      omega
    have h2 : g b ≤ ((b - a).valMinAbs - ρ).natAbs := by
      simp only [hgd]; exact Int.natAbs_ediv_le_natAbs _ _
    omega
  calc ∑ b ∈ univ.filter (fun b : ZMod n' => ZMod.castHom hd (ZMod n) b = r), Real.exp (-(s * cd (b - a)))
      ≤ ∑ b ∈ univ.filter (fun b : ZMod n' => ZMod.castHom hd (ZMod n) b = r), q ^ g b :=
        Finset.sum_le_sum fun b hb => hbound b (Finset.mem_filter.1 hb).2
    _ = ∑ m ∈ range (n' + n + 1), ∑ b ∈ (univ.filter (fun b : ZMod n' => ZMod.castHom hd (ZMod n) b = r)).filter
          (fun b => g b = m), q ^ g b := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ m ∈ range (n' + n + 1), (((univ.filter (fun b : ZMod n' => ZMod.castHom hd (ZMod n) b = r)).filter
          (fun b => g b = m)).card : ℝ) * q ^ m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => q ^ m) (fun b hb => by rw [(Finset.mem_filter.1 hb).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ range (n' + n + 1), 2 * q ^ m :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hcard m) (pow_nonneg hq0 _)
    _ = 2 * ∑ m ∈ range (n' + n + 1), q ^ m := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' m : ℕ, q ^ m :=
        mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _ (fun m _ => pow_nonneg hq0 _)
          (summable_geometric_of_lt_one hq0 hq1)) (by norm_num)
    _ = 2 / (1 - q) := by rw [tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- **The sum over a fibre of the reduction `(ℤ/n')⁴ → (ℤ/n)⁴`.** -/
lemma fibre_exp_sum (hd : n ∣ n') (y : Site n') (x : Site n) {t : ℝ} (ht : 0 < t) :
    ∑ y' ∈ univ.filter (fun y' : Site n' => criticalRegularPeriodReduction hd y' = x),
      Real.exp (-(t * dinf y y')) ≤ (2 / (1 - Real.exp (-(t * n / 8)))) ^ 4 := by
  classical
  have hpt : ∀ z' : Site n', Real.exp (-(t * dinf y z')) ≤ ∏ σ, Real.exp (-((t / 4) * cd (z' σ - y σ))) := by
    intro z'
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    have hle : ∀ σ, (cd (z' σ - y σ) : ℝ) ≤ dinf y z' := fun σ => by
      have := cd_le_dinf z' y σ; rw [dinf_comm] at this; exact_mod_cast this
    have hsum : ∑ σ : Fin 4, (cd (z' σ - y σ) : ℝ) ≤ 4 * dinf y z' := by
      calc ∑ σ : Fin 4, (cd (z' σ - y σ) : ℝ) ≤ ∑ _σ : Fin 4, (dinf y z' : ℝ) := Finset.sum_le_sum fun σ _ => hle σ
        _ = 4 * dinf y z' := by simp
    have : ∑ σ : Fin 4, -((t / 4) * cd (z' σ - y σ)) = -((t / 4) * ∑ σ : Fin 4, (cd (z' σ - y σ) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [this]
    nlinarith
  have hfib : univ.filter (fun y' : Site n' => criticalRegularPeriodReduction hd y' = x) =
      Fintype.piFinset fun σ => univ.filter (fun b : ZMod n' => ZMod.castHom hd (ZMod n) b = x σ) := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h σ => congrFun h σ, fun h => funext h⟩
  calc ∑ y' ∈ univ.filter (fun y' : Site n' => criticalRegularPeriodReduction hd y' = x), Real.exp (-(t * dinf y y'))
      ≤ ∑ y' ∈ univ.filter (fun y' : Site n' => criticalRegularPeriodReduction hd y' = x),
          ∏ σ, Real.exp (-((t / 4) * cd (y' σ - y σ))) := Finset.sum_le_sum fun y' _ => hpt y'
    _ = ∏ σ : Fin 4, ∑ b ∈ univ.filter (fun b : ZMod n' => ZMod.castHom hd (ZMod n) b = x σ),
          Real.exp (-((t / 4) * cd (b - y σ))) := by
        rw [hfib, Finset.prod_univ_sum]
    _ ≤ ∏ _σ : Fin 4, 2 / (1 - Real.exp (-((t / 4) * n / 2))) := by
        gcongr with σ _
        exact fibre_exp_sum_1d hd (y σ) (x σ) (by linarith)
    _ = (2 / (1 - Real.exp (-(t * n / 8)))) ^ 4 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, show -(t / 4 * (n : ℝ) / 2) = -(t * n / 8) by ring]

end Cover
end CoreLean

end
