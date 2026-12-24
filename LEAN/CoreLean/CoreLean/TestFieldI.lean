/-
`cor:test-field`(i) of BALABAN_CORE.tex, the counting: "A positive bond `b` … lies in the supports of at most two functions
`φ_c` … Hence `|(𝓕ν)(b)| ≤ C_φΣ_c|ν(c)|` over these bonds, and the first bound follows, the support of `φ_c` having fewer
than `(a_c/a₀)⁴` bonds, all in the layer of `c`" and "It vanishes unless `x` or `x + a₀e_κ` lies in `Δ(y_c)`, which for a
given `c` and `κ` happens for at most `2(a_c/a₀)⁴` sites, and at most four bonds `c` contribute": in abstract form.

* `count_l2`: if `|F(b)| ≤ CΣ_{c∋b}ν_c` with at most `m` indices `c ∋ b`, and `Σ_{b ∈ supp c}w_b ≤ W_c`, then
  `Σ_bw_bF(b)² ≤ mC²Σ_cW_cν_c²` (the inequality of Cauchy–Schwarz for `m` terms);
* `field_first` (`m = 2`, `W_c = a_c²`): `Σ_ba₀⁴a_{j(b)}^{-2}|(𝓕ν)(b)|² ≤ 2C_φ²Σ_ca_c²|ν(c)|²`;
* `field_grad` (`m = 4`, per-term bound `2C_φa_c^{-1}|ν(c)|`, `2(a_c/a₀)⁴` sites, four directions `κ`):
  `‖∇_U𝓕ν‖₂² ≤ 128C_φ²Σ_ca_c²|ν(c)|²`.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace TestField

/-- `(Σ_{i∈s}t_i)² ≤ |s|Σ_{i∈s}t_i²`. -/
lemma sq_sum_le_card {ι : Type*} (s : Finset ι) (t : ι → ℝ) : (∑ i ∈ s, t i) ^ 2 ≤ s.card * ∑ i ∈ s, t i ^ 2 := by
  exact sq_sum_le_card_mul_sum_sq

/-- **The `L²` bound from the counts.** -/
theorem count_l2 {B C : Type*} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] (supp : C → Finset B)
    (w : B → ℝ) (W : C → ℝ) (F : B → ℝ) (ν : C → ℝ) {Cφ : ℝ} {m : ℕ} (hw : ∀ b, 0 ≤ w b) (hν : ∀ c, 0 ≤ ν c)
    (hF : ∀ b, |F b| ≤ Cφ * ∑ c ∈ univ.filter (fun c => b ∈ supp c), ν c)
    (hm : ∀ b, (univ.filter fun c => b ∈ supp c).card ≤ m) (hW : ∀ c, ∑ b ∈ supp c, w b ≤ W c) (hC : 0 ≤ Cφ) :
    ∑ b, w b * F b ^ 2 ≤ m * Cφ ^ 2 * ∑ c, W c * ν c ^ 2 := by
  have h1 : ∀ b, w b * F b ^ 2 ≤ m * Cφ ^ 2 * ∑ c ∈ univ.filter (fun c => b ∈ supp c), w b * ν c ^ 2 := fun b => by
    have hs := sq_sum_le_card (univ.filter fun c => b ∈ supp c) ν
    have hF2 : F b ^ 2 ≤ Cφ ^ 2 * (∑ c ∈ univ.filter (fun c => b ∈ supp c), ν c) ^ 2 := by
      have h0 : 0 ≤ ∑ c ∈ univ.filter (fun c => b ∈ supp c), ν c := Finset.sum_nonneg fun c _ => hν c
      calc F b ^ 2 = |F b| ^ 2 := (sq_abs _).symm
        _ ≤ (Cφ * ∑ c ∈ univ.filter (fun c => b ∈ supp c), ν c) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hF b) 2
        _ = _ := by ring
    have hcard : ((univ.filter fun c => b ∈ supp c).card : ℝ) ≤ m := by exact_mod_cast hm b
    have hsq0 : 0 ≤ ∑ c ∈ univ.filter (fun c => b ∈ supp c), ν c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
    rw [← Finset.mul_sum]
    have : F b ^ 2 ≤ m * Cφ ^ 2 * ∑ c ∈ univ.filter (fun c => b ∈ supp c), ν c ^ 2 := by
      calc F b ^ 2 ≤ Cφ ^ 2 * ((univ.filter fun c => b ∈ supp c).card * ∑ c ∈ univ.filter (fun c => b ∈ supp c), ν c ^ 2) :=
            hF2.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
        _ ≤ Cφ ^ 2 * (m * ∑ c ∈ univ.filter (fun c => b ∈ supp c), ν c ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hsq0) (sq_nonneg _)
        _ = _ := by ring
    calc w b * F b ^ 2 ≤ w b * (m * Cφ ^ 2 * ∑ c ∈ univ.filter (fun c => b ∈ supp c), ν c ^ 2) :=
          mul_le_mul_of_nonneg_left this (hw b)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- exchange the sums
  have e : ∑ b, ∑ c ∈ univ.filter (fun c => b ∈ supp c), w b * ν c ^ 2 = ∑ c, (∑ b ∈ supp c, w b) * ν c ^ 2 := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun c => supp c)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
    · intro b c; simp
  rw [e]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hW c) (sq_nonneg _)

/-- **The first bound of `cor:test-field`(i)** (`m = 2`, `W_c = a_c²`). -/
theorem field_first {B C : Type*} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] (supp : C → Finset B)
    (w : B → ℝ) (ac : C → ℝ) (F : B → ℝ) (ν : C → ℝ) {Cφ : ℝ} (hw : ∀ b, 0 ≤ w b) (hν : ∀ c, 0 ≤ ν c)
    (hF : ∀ b, |F b| ≤ Cφ * ∑ c ∈ univ.filter (fun c => b ∈ supp c), ν c)
    (hm : ∀ b, (univ.filter fun c => b ∈ supp c).card ≤ 2) (hW : ∀ c, ∑ b ∈ supp c, w b ≤ ac c ^ 2) (hC : 0 ≤ Cφ) :
    ∑ b, w b * F b ^ 2 ≤ 2 * Cφ ^ 2 * ∑ c, ac c ^ 2 * ν c ^ 2 := by
  have := count_l2 supp w (fun c => ac c ^ 2) F ν hw hν hF hm hW hC
  simpa using this

/-- **The second bound of `cor:test-field`(i)**: per-term bound `2C_φa_c^{-1}|ν(c)|`, at most four terms, the sites and
directions of a term of total weight at most `8a_c⁴`. -/
theorem field_grad {B C : Type*} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] (supp : C → Finset B)
    (w : B → ℝ) (ac : C → ℝ) (F : B → ℝ) (ν : C → ℝ) {Cφ : ℝ} (hw : ∀ b, 0 ≤ w b) (hν : ∀ c, 0 ≤ ν c)
    (hac : ∀ c, 0 < ac c) (hC : 0 ≤ Cφ)
    (hF : ∀ b, |F b| ≤ ∑ c ∈ univ.filter (fun c => b ∈ supp c), 2 * Cφ * (ac c)⁻¹ * ν c)
    (hm : ∀ b, (univ.filter fun c => b ∈ supp c).card ≤ 4) (hW : ∀ c, ∑ b ∈ supp c, w b ≤ 8 * ac c ^ 4) :
    ∑ b, w b * F b ^ 2 ≤ 128 * Cφ ^ 2 * ∑ c, ac c ^ 2 * ν c ^ 2 := by
  have h := count_l2 supp w (fun c => 8 * ac c ^ 4) F (fun c => 2 * Cφ * (ac c)⁻¹ * ν c) (Cφ := 1) hw
    (fun c => by have := hν c; have := (inv_pos.2 (hac c)).le; positivity) (fun b => by simpa using hF b) hm hW
    zero_le_one
  refine h.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := (hac c).ne'
  field_simp
  ring

end TestField
end CoreLean

end
