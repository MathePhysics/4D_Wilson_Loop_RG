module

public import CoreLean.CoverConstants
public import CoreLean.NearGraphCoord
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # The arithmetic of the constants of `lem:near-function`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`: "The numbers `C, C', …` depend on `L`, `G`, and `β_d`
only".

* `M_ge_54`: `M ⩾ 54`, from `2(27 + L)L^{m_c} ⩽ M`.
* `two_div_le_lin`: `2/(1 − e^{−x}) ⩽ (2 + 2B)M` for `x ⩾ 1/(BM)`, `M ⩾ 1`.
* `nfRate` and its bounds; `inv_nfRate_le`: `1/δ ⩽ (576 + 64/δ_p + 1/δ_ac)M` under `δ₆M ⩾ 1`.
* `exists_pow_two_ge`, `const_le_pow`: a number is at most `M^k` for some `k`, `M ⩾ 2`.
* `ratio_h`: `1/(16h) = R/(16M)`, `h = a_j/a_n`, `R = Ma_n/a_j`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom StepCubes

/-- **`M ⩾ 54`.** -/
lemma M_ge_54 {S : SeqDom} {mc : ℕ} (hM : 2 * (27 + S.L) * S.L ^ mc ≤ S.L ^ S.mM) :
    (54 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
  have h1 : 1 ≤ S.L ^ mc := Nat.one_le_pow _ _ S.Lpos
  have h2 : 54 ≤ S.L ^ S.mM := by nlinarith
  exact_mod_cast h2

/-- **`2/(1 − e^{−x}) ⩽ (2 + 2B)M`** for `x ⩾ 1/(BM)`. -/
lemma two_div_le_lin {B M x : ℝ} (hB : 0 < B) (hM : 1 ≤ M) (hx : 1 / (B * M) ≤ x) :
    2 / (1 - Real.exp (-x)) ≤ (2 + 2 * B) * M := by
  have hBM : 0 < B * M := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  refine (Cover.two_div_one_sub_exp_le hx0).trans ?_
  have hx' : 1 ≤ x * (B * M) := (div_le_iff₀ hBM).1 hx
  have h1 : 2 / x ≤ 2 * (B * M) := by rw [div_le_iff₀ hx0]; nlinarith
  nlinarith

/-- `1/min{a, b} ⩽ 1/a + 1/b`. -/
lemma inv_min_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 / min a b ≤ 1 / a + 1 / b := by
  rcases min_choice a b with h | h <;> rw [h] <;> linarith [one_div_pos.2 ha, one_div_pos.2 hb]

/-- The rate `δ = min{δ₆/64, δ_p/64, 1/(512M), δ_ac}` of `lem:near-function`. -/
def nfRate (δ₆ δp δac M : ℝ) : ℝ := min (min (δ₆ / 64) (δp / 64)) (min (1 / (512 * M)) δac)

lemma nfRate_pos {δ₆ δp δac M : ℝ} (h₆ : 0 < δ₆) (hp : 0 < δp) (hac : 0 < δac) (hM : 0 < M) :
    0 < nfRate δ₆ δp δac M :=
  lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hac)

lemma nfRate_le₆ (δ₆ δp δac M : ℝ) : nfRate δ₆ δp δac M ≤ δ₆ / 64 := (min_le_left _ _).trans (min_le_left _ _)
lemma nfRate_lep (δ₆ δp δac M : ℝ) : nfRate δ₆ δp δac M ≤ δp / 64 := (min_le_left _ _).trans (min_le_right _ _)
lemma nfRate_leM (δ₆ δp δac M : ℝ) : nfRate δ₆ δp δac M ≤ 1 / (512 * M) :=
  (min_le_right _ _).trans (min_le_left _ _)
lemma nfRate_leac (δ₆ δp δac M : ℝ) : nfRate δ₆ δp δac M ≤ δac := (min_le_right _ _).trans (min_le_right _ _)

/-- **`1/δ ⩽ (576 + 64/δ_p + 1/δ_ac)M`** under `δ₆M ⩾ 1`, `M ⩾ 1`. -/
lemma inv_nfRate_le {δ₆ δp δac M : ℝ} (h₆ : 0 < δ₆) (hp : 0 < δp) (hac : 0 < δac) (hM : 1 ≤ M)
    (h₆M : 1 ≤ δ₆ * M) : 1 / nfRate δ₆ δp δac M ≤ (576 + 64 / δp + 1 / δac) * M := by
  have hM0 : 0 < M := by linarith
  unfold nfRate
  refine (inv_min_le (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hac)).trans ?_
  have h1 := inv_min_le (a := δ₆ / 64) (b := δp / 64) (by positivity) (by positivity)
  have h2 := inv_min_le (a := 1 / (512 * M)) (b := δac) (by positivity) hac
  have e1 : 1 / (δ₆ / 64) = 64 / δ₆ := by field_simp
  have e2 : 1 / (δp / 64) = 64 / δp := by field_simp
  have e3 : 1 / (1 / (512 * M)) = 512 * M := by field_simp
  rw [e1, e2] at h1
  rw [e3] at h2
  have h3 : 64 / δ₆ ≤ 64 * M := by rw [div_le_iff₀ h₆]; nlinarith
  have h4 : 64 / δp ≤ 64 / δp * M := le_mul_of_one_le_right (by positivity) hM
  have h5 : 1 / δac ≤ 1 / δac * M := le_mul_of_one_le_right (by positivity) hM
  nlinarith

/-- A number is at most a power of `2`. -/
lemma exists_pow_two_ge (C : ℝ) : ∃ k : ℕ, C ≤ 2 ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  exact ⟨k, hk.le⟩

/-- `C ⩽ 2^k ⩽ M^k` for `M ⩾ 2`. -/
lemma const_le_pow {C M : ℝ} {k : ℕ} (hC : C ≤ 2 ^ k) (hM : 2 ≤ M) : C ≤ M ^ k :=
  hC.trans (pow_le_pow_left₀ (by norm_num) hM k)

/-- **`1/(16h) = R/(16M)`** with `h = a_j/a_n`, `R = Ma_n/a_j`. -/
lemma ratio_h (S : SeqDom) {n j : ℕ} (hjn : j ≤ n) :
    1 / (16 * (sp S.L S.k j / sp S.L S.k n)) = ngR S n j / (16 * (S.L : ℝ) ^ S.mM) := by
  have h := stepSide_eq_ngR S hjn
  unfold stepSide at h
  have hj := sp_pos' (S := S) j
  have hn := sp_pos' (S := S) n
  have hM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by have := S.Lpos; positivity
  field_simp
  linarith

end RetainedSmallField
end CoreLean

end
