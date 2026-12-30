module

public import CoreLean.WilsonLoop.Core.Filling
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lower bounds of a form on the translates of a cube

The last step of the lower bound of the kernels (K5) in the proof of `prop:lumped-real` (Core, `BALABAN_CORE.tex`): "Integrating the local bounds over translates and dividing by the cube volume preserves the squared norm. Each matrix entry acquires the relative volume of intersection of two
cubes displaced by `b_- - b'_-`."

* `lostShare`: the share of a set `Q` of sites which a displacement moves out of `Q`.
* `mul_sum_norm_sq_le_of_translates`: a form which is at least `γ` on the functions supported in each translate of `Q` is at least `γ - ε` on all functions, `ε` a bound of the sums of the kernel over its rows and columns with the weight `lostShare`.
-/

@[expose] public section

open Finset

open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- **The share of `Q` which the displacement `d` moves out of `Q`**: one minus the relative volume of the intersection of `Q` and `Q - d` (Core, the proof of `prop:lumped-real`, the kernels (K5)). -/
def lostShare (Q : Finset Γ) (d : Γ) : ℝ := #{q ∈ Q | q + d ∉ Q} / #Q

omit [Fintype Γ] in
theorem lostShare_nonneg (Q : Finset Γ) (d : Γ) : 0 ≤ lostShare Q d := by
  unfold lostShare
  positivity

/-- The number of the translates of `Q` which contain two points. -/
theorem card_translates_mem_mem {Q : Finset Γ} (hQ : Q.Nonempty) (x y : Γ) : (#{s | x - s ∈ Q ∧ y - s ∈ Q} : ℝ) = #Q * (1 - lostShare Q (y - x)) := by
  have h₀ : (#Q : ℝ) ≠ 0 := by exact_mod_cast hQ.card_pos.ne'
  have h₁ : #{s | x - s ∈ Q ∧ y - s ∈ Q} = #{q ∈ Q | q + (y - x) ∈ Q} := by
    refine card_nbij' (fun s ↦ x - s) (fun q ↦ x - q) (fun s hs ↦ ?_) (fun q hq ↦ ?_) (fun s _ ↦ sub_sub_cancel x s) fun q _ ↦ sub_sub_cancel x q
    · obtain ⟨-, h, h'⟩ := mem_filter.1 hs
      exact mem_filter.2 ⟨h, by rwa [show x - s + (y - x) = y - s by abel]⟩
    · obtain ⟨h, h'⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨mem_univ _, by rwa [sub_sub_cancel], by rwa [show y - (x - q) = q + (y - x) by abel]⟩
  have h₂ := card_filter_add_card_filter_not (s := Q) fun q ↦ q + (y - x) ∈ Q
  rw [h₁, lostShare, mul_sub, mul_one, mul_div_cancel₀ _ h₀, ← h₂]
  push_cast
  ring

variable {β E : Type*} [Fintype β] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **From the translates of a cube to all functions** (Core, the proof of `prop:lumped-real`, the kernels (K5)): let a kernel `K` on `β`, whose indices have the base points `x(b)`, satisfy `⟨f, K f⟩ ≥ γ ‖f‖²` for every function `f` which vanishes unless `x(b)` lies in one translate of `Q`,
and let the sums of `‖K(b, b')‖` over the rows and the columns with the weight `lostShare Q (x(b') - x(b))` be at most `ε`. Then `⟨f, K f⟩ ≥ (γ - ε) ‖f‖²` for every `f`. -/
theorem mul_sum_norm_sq_le_of_translates {Q : Finset Γ} (hQ : Q.Nonempty) (x : β → Γ) (K : β → β → E →L[ℝ] E) {γ ε : ℝ}
    (hloc : ∀ (s : Γ) (f : β → E), (∀ b, x b - s ∉ Q → f b = 0) → γ * ∑ b, ‖f b‖ ^ 2 ≤ ∑ b, ∑ b', ⟪f b, K b b' (f b')⟫_ℝ)
    (hrow : ∀ b, ∑ b', ‖K b b'‖ * lostShare Q (x b' - x b) ≤ ε) (hcol : ∀ b', ∑ b, ‖K b b'‖ * lostShare Q (x b' - x b) ≤ ε) (f : β → E) :
    (γ - ε) * ∑ b, ‖f b‖ ^ 2 ≤ ∑ b, ∑ b', ⟪f b, K b b' (f b')⟫_ℝ := by
  have h₀ : (0 : ℝ) < #Q := by exact_mod_cast hQ.card_pos
  -- the sum of the local bounds over the translates
  have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset Γ)) ↦ hloc s (fun b ↦ if x b - s ∈ Q then f b else 0) fun b hb ↦ ite_eq_right hb
  have hl : ∑ s, γ * ∑ b, ‖if x b - s ∈ Q then f b else 0‖ ^ 2 = #Q * (γ * ∑ b, ‖f b‖ ^ 2) := by
    rw [← mul_sum, sum_comm, mul_left_comm, mul_sum (a := (#Q : ℝ))]
    congr 1
    refine sum_congr rfl fun b _ ↦ ?_
    have hc : #{s | x b - s ∈ Q} = #Q := card_nbij' (fun s ↦ x b - s) (fun q ↦ x b - q) (fun s hs ↦ (mem_filter.1 hs).2) (fun q hq ↦ mem_filter.2 ⟨mem_univ _, by rwa [sub_sub_cancel]⟩) (fun s _ ↦ sub_sub_cancel _ s) fun q _ ↦ sub_sub_cancel _ q
    calc _ = ∑ s, if x b - s ∈ Q then ‖f b‖ ^ 2 else 0 := sum_congr rfl fun s _ ↦ by split_ifs <;> simp
      _ = _ := by rw [← sum_filter, sum_const, hc, nsmul_eq_mul]
  have hr : ∑ s, ∑ b, ∑ b', ⟪if x b - s ∈ Q then f b else 0, K b b' (if x b' - s ∈ Q then f b' else 0)⟫_ℝ = #Q * ∑ b, ∑ b', (1 - lostShare Q (x b' - x b)) * ⟪f b, K b b' (f b')⟫_ℝ := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b' _ ↦ ?_
    rw [← mul_assoc, ← card_translates_mem_mem hQ, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun s _ ↦ ?_
    by_cases h : x b - s ∈ Q <;> by_cases h' : x b' - s ∈ Q <;> simp [h, h']
  rw [hl, hr] at hsum
  replace hsum := le_of_mul_le_mul_left hsum h₀
  -- the error, by Schur's test
  have hterm (b b') : -(lostShare Q (x b' - x b) * ⟪f b, K b b' (f b')⟫_ℝ) ≤ ‖K b b'‖ * lostShare Q (x b' - x b) * (‖f b‖ ^ 2 / 2) + ‖K b b'‖ * lostShare Q (x b' - x b) * (‖f b'‖ ^ 2 / 2) := by
    have h₁ : -⟪f b, K b b' (f b')⟫_ℝ ≤ ‖K b b'‖ * ((‖f b‖ ^ 2 + ‖f b'‖ ^ 2) / 2) := calc
      _ ≤ ‖f b‖ * ‖K b b' (f b')‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖f b‖ * (‖K b b'‖ * ‖f b'‖) := mul_le_mul_of_nonneg_left ((K b b').le_opNorm _) (norm_nonneg _)
      _ = ‖K b b'‖ * (‖f b‖ * ‖f b'‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [two_mul_le_add_sq ‖f b‖ ‖f b'‖]) (norm_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (lostShare_nonneg Q (x b' - x b))
    linarith only [h₂]
  have h₁ : ∑ b, ∑ b', ‖K b b'‖ * lostShare Q (x b' - x b) * (‖f b‖ ^ 2 / 2) ≤ ε * ∑ b, ‖f b‖ ^ 2 / 2 := by
    rw [mul_sum]
    exact sum_le_sum fun b _ ↦ (sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hrow b) (by positivity))
  have h₂ : ∑ b, ∑ b', ‖K b b'‖ * lostShare Q (x b' - x b) * (‖f b'‖ ^ 2 / 2) ≤ ε * ∑ b, ‖f b‖ ^ 2 / 2 := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun b' _ ↦ (sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hcol b') (by positivity))
  have h₃ := sum_le_sum fun b (_ : b ∈ (univ : Finset β)) ↦ sum_le_sum fun b' (_ : b' ∈ (univ : Finset β)) ↦ hterm b b'
  simp only [sum_add_distrib, sum_neg_distrib] at h₃
  simp only [sub_mul, one_mul, sum_sub_distrib] at hsum
  rw [← sum_div] at h₁ h₂
  linarith only [hsum, h₁, h₂, h₃]

end CoreLean.WilsonLoop

end
