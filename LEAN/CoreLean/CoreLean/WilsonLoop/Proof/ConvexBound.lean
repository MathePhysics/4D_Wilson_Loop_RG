module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.Group.Indicator

@[expose] public section

/-!
# A bound on a convex combination with one distinguished term

[WL] `thm:uniform-bound` follows from three results about the terms `ℓ` of the density at the
stopping step:

* the identity at the stopping scale, [WL] `thm:stopping-identity`: the integrals `Z_ℓ` of the
  terms are nonnegative with a positive sum, and
  `W_K(𝒞) = ∑_{ℓ | Z_ℓ > 0} w_ℓ ⟨Ŵ_ℓ⟩_ℓ` with the weights `w_ℓ = Z_ℓ / ∑_{ℓ'} Z_{ℓ'}`;
* the bound on the terms, [WL] `lem:term-bound`: `|Ŵ_ℓ| ≤ e^{B_E + I_*} ∏_{X ∈ Z(ℓ)} ω_A(X)`,
  where the product is empty on the term `ℓ₀` without large fields;
* the weight of the large-field terms, [WL] `prop:large-field-weight`:
  `∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_{X ∈ Z(ℓ)} ω_A(X) ≤ δ_LF Z_{ℓ₀}`.

This file proves the elementary step from bounds of this form to
`|W_K(𝒞)| ≤ e^{B_E + I_*} (1 + δ_LF)` ([WL] `eq:uniform-bound-split`, `eq:uniform-bound`), for
an abstract countable family of terms.  The weights and term expectations of an expansion of a
density are those of `CoreLean.WilsonLoop.TermExpansion` (`Core/TermExpansion.lean`), where the
bound is restated for them.

## Main results

* `CoreLean.WilsonLoop.norm_tsum_weights_le`: a convex combination `∑' ℓ, (Z ℓ / S) • a ℓ` has
  norm at most `A (1 + δ)` if `‖a ℓ‖ ≤ A ω ℓ`, `ω ℓ₀ = 1`, and `∑_{ℓ ≠ ℓ₀} Z ℓ ω ℓ ≤ δ Z ℓ₀`.
* `CoreLean.WilsonLoop.le_norm_tsum_weights`: under the same bounds, with `ω ≥ 1`, its norm is at
  least `(1 - δ) ‖a ℓ₀‖ - A δ` ([WL] `eq:nonvanishing-lower`).

## Implementation notes

The family is indexed by an arbitrary type and summed with `tsum`; for a finite index type the
sums are finite sums (`tsum_fintype`).  The sum over `ℓ ≠ ℓ₀` is written
`∑' ℓ, ({ℓ₀}ᶜ : Set ι).indicator (fun ℓ ↦ Z ℓ * ω ℓ) ℓ`, which needs no decidable equality on
the index type; `Summable.tsum_eq_add_tsum_indicator_compl_singleton` splits off the term `ℓ₀`.
-/

/-- A summable family is its term at `b` plus the sum of the others. -/
theorem Summable.tsum_eq_add_tsum_indicator_compl_singleton {α β : Type*} [AddCommGroup α]
    [TopologicalSpace α] [IsTopologicalAddGroup α] [T2Space α] {f : β → α} (hf : Summable f)
    (b : β) : ∑' n, f n = f b + ∑' n, ({b}ᶜ : Set β).indicator f n := by
  classical
  rw [hf.tsum_eq_add_tsum_ite b]
  congr 2
  ext n
  by_cases h : n = b <;> simp [h]


namespace CoreLean

namespace WilsonLoop

section Seminormed

variable {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bound of one term of a convex combination: if `‖x‖ ≤ A w` when `z > 0`, then
`‖(z / S) • x‖ ≤ A / S * (z w)` for `z, S ≥ 0`. -/
theorem norm_div_smul_le {z w S A : ℝ} {x : E} (hz : 0 ≤ z) (hS : 0 ≤ S)
    (hx : 0 < z → ‖x‖ ≤ A * w) : ‖(z / S) • x‖ ≤ A / S * (z * w) := by
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hz hS)]
  rcases hz.eq_or_lt with h0 | hpos
  · simp [← h0]
  · calc z / S * ‖x‖ ≤ z / S * (A * w) := mul_le_mul_of_nonneg_left (hx hpos) (div_nonneg hz hS)
      _ = A / S * (z * w) := by ring

/-- **The convex-combination bound of [WL] `eq:uniform-bound-split` and `eq:uniform-bound`.**
Let `Z ℓ ≥ 0` be numbers with a positive sum `S = ∑' ℓ, Z ℓ`, and let `ℓ₀` be an index with
`ω ℓ₀ = 1`.  If `‖a ℓ‖ ≤ A ω ℓ` on the terms with `Z ℓ > 0`, the family `Z ℓ ω ℓ` is summable,
and `∑_{ℓ ≠ ℓ₀} Z ℓ ω ℓ ≤ δ Z ℓ₀`, then the convex combination `∑' ℓ, (Z ℓ / S) • a ℓ` has norm
at most `A (1 + δ)`.  The terms with `Z ℓ = 0` vanish, so that the sum is the one of [WL] over
the terms with `Z ℓ > 0`.

In [WL], `Z ℓ` is the integral of the term `ℓ` of the density at the stopping step, `ℓ₀` is the
term without large fields, `a ℓ = ⟨Ŵ_ℓ⟩_ℓ`, `ω ℓ = ∏_{X ∈ Z(ℓ)} ω_A(X)`, `A = e^{B_E + I_*}`,
and `δ = δ_LF`.  The hypothesis `‖a ℓ‖ ≤ A * ω ℓ` is [WL] `lem:term-bound`, a pointwise bound
on `Ŵ_ℓ`, together with the positivity of the functional `⟨·⟩_ℓ`, a normalised integral
against a positive measure; the hypothesis on the weights is
[WL] `prop:large-field-weight`. -/
theorem norm_tsum_weights_le {ℓ₀ : ι} {Z ω : ι → ℝ} {a : ι → E} {A δ : ℝ}
    (hZ : ∀ ℓ, 0 ≤ Z ℓ) (hpos : 0 < ∑' ℓ, Z ℓ) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hω₀ : ω ℓ₀ = 1)
    (ha : ∀ ℓ, 0 < Z ℓ → ‖a ℓ‖ ≤ A * ω ℓ) (hZω : Summable fun ℓ ↦ Z ℓ * ω ℓ)
    (hweight : ∑' ℓ, ({ℓ₀}ᶜ : Set ι).indicator (fun ℓ ↦ Z ℓ * ω ℓ) ℓ ≤ δ * Z ℓ₀) :
    ‖∑' ℓ, (Z ℓ / ∑' ℓ', Z ℓ') • a ℓ‖ ≤ A * (1 + δ) := by
  set S : ℝ := ∑' ℓ, Z ℓ
  have hsum : Summable Z := by
    by_contra h
    exact hpos.ne' (tsum_eq_zero_of_not_summable h)
  have hZ₀ : Z ℓ₀ ≤ S := hsum.le_tsum ℓ₀ fun ℓ _ ↦ hZ ℓ
  -- the term `ℓ₀` and the weight of the others
  have hsplit : ∑' ℓ, Z ℓ * ω ℓ ≤ (1 + δ) * S := by
    rw [hZω.tsum_eq_add_tsum_indicator_compl_singleton ℓ₀, hω₀, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left hZ₀ hδ]
  calc ‖∑' ℓ, (Z ℓ / S) • a ℓ‖
      ≤ A / S * ∑' ℓ, Z ℓ * ω ℓ := tsum_of_norm_bounded (hZω.hasSum.mul_left _)
        fun ℓ ↦ norm_div_smul_le (hZ ℓ) hpos.le (ha ℓ)
    _ ≤ A / S * ((1 + δ) * S) := mul_le_mul_of_nonneg_left hsplit (div_nonneg hA hpos.le)
    _ = A * (1 + δ) := by field_simp

end Seminormed

section Normed

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The lower bound of a convex combination with a distinguished term** ([WL]
`eq:nonvanishing-lower`): let `Z ℓ ≥ 0` with `Z ℓ₀ > 0`, `‖a ℓ‖ ≤ A ω ℓ` on the terms with
`Z ℓ > 0`, `ω ℓ ≥ 1`, and `∑_{ℓ ≠ ℓ₀} Z ℓ ω ℓ ≤ δ Z ℓ₀` with a summable family
`Z ℓ ω ℓ`.  Then the weight of `ℓ₀` is at least `1 - δ`, the other terms contribute at most
`A δ`, and `‖∑' ℓ, (Z ℓ / S) • a ℓ‖ ≥ (1 - δ) ‖a ℓ₀‖ - A δ`, `S = ∑' ℓ, Z ℓ`.  The upper bound
under the same hypotheses is `norm_tsum_weights_le`. -/
theorem le_norm_tsum_weights {ℓ₀ : ι} {Z ω : ι → ℝ} {a : ι → E} {A δ : ℝ}
    (hZ : ∀ ℓ, 0 ≤ Z ℓ) (hZ₀ : 0 < Z ℓ₀) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hω : ∀ ℓ, 1 ≤ ω ℓ)
    (ha : ∀ ℓ, 0 < Z ℓ → ‖a ℓ‖ ≤ A * ω ℓ) (hZω : Summable fun ℓ ↦ Z ℓ * ω ℓ)
    (hweight : ∑' ℓ, ({ℓ₀}ᶜ : Set ι).indicator (fun ℓ ↦ Z ℓ * ω ℓ) ℓ ≤ δ * Z ℓ₀) :
    (1 - δ) * ‖a ℓ₀‖ - A * δ ≤ ‖∑' ℓ, (Z ℓ / ∑' ℓ', Z ℓ') • a ℓ‖ := by
  set s : Set ι := {ℓ₀}ᶜ
  have hZle : ∀ ℓ, Z ℓ ≤ Z ℓ * ω ℓ := fun ℓ ↦ le_mul_of_one_le_right (hZ ℓ) (hω ℓ)
  have hsum : Summable Z := hZω.of_nonneg_of_le hZ hZle
  set S : ℝ := ∑' ℓ, Z ℓ
  have hS₀ : Z ℓ₀ ≤ S := hsum.le_tsum ℓ₀ fun ℓ _ ↦ hZ ℓ
  have hS : 0 < S := hZ₀.trans_le hS₀
  have hite : Summable (s.indicator fun ℓ ↦ Z ℓ * ω ℓ) := hZω.indicator s
  -- the total mass is at most `(1 + δ) Z ℓ₀`, since `ω ≥ 1`
  have hSle : S ≤ (1 + δ) * Z ℓ₀ := by
    have h1 : ∑' ℓ, s.indicator Z ℓ ≤ ∑' ℓ, s.indicator (fun ℓ ↦ Z ℓ * ω ℓ) ℓ :=
      (hsum.indicator s).tsum_le_tsum (fun ℓ ↦ Set.indicator_le_indicator (hZle ℓ)) hite
    rw [show S = Z ℓ₀ + ∑' ℓ, s.indicator Z ℓ from
      hsum.tsum_eq_add_tsum_indicator_compl_singleton ℓ₀]
    nlinarith
  -- the bound of each term, and the summability of the combination
  have hbound : ∀ ℓ, ‖(Z ℓ / S) • a ℓ‖ ≤ A / S * (Z ℓ * ω ℓ) := fun ℓ ↦
    norm_div_smul_le (hZ ℓ) hS.le (ha ℓ)
  have hsumm : Summable fun ℓ ↦ (Z ℓ / S) • a ℓ :=
    Summable.of_norm_bounded (hZω.mul_left (A / S)) hbound
  -- the other terms contribute at most `A δ`
  have hrest : ‖∑' ℓ, s.indicator (fun ℓ ↦ (Z ℓ / S) • a ℓ) ℓ‖ ≤ A * δ := by
    have hb : ∀ ℓ, ‖s.indicator (fun ℓ ↦ (Z ℓ / S) • a ℓ) ℓ‖ ≤
        A / S * s.indicator (fun ℓ ↦ Z ℓ * ω ℓ) ℓ := fun ℓ ↦ by
      by_cases h : ℓ ∈ s
      · simpa [Set.indicator_of_mem h] using hbound ℓ
      · simp [Set.indicator_of_notMem h]
    calc _ ≤ A / S * ∑' ℓ, s.indicator (fun ℓ ↦ Z ℓ * ω ℓ) ℓ :=
          tsum_of_norm_bounded (hite.hasSum.mul_left _) hb
      _ ≤ A / S * (δ * Z ℓ₀) := mul_le_mul_of_nonneg_left hweight (div_nonneg hA hS.le)
      _ = A * δ * (Z ℓ₀ / S) := by ring
      _ ≤ A * δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hS).2 hS₀) (mul_nonneg hA hδ)
      _ = A * δ := mul_one _
  -- the weight of `ℓ₀` is at least `1 - δ`
  have hw₀ : 1 - δ ≤ Z ℓ₀ / S := by
    rw [le_div_iff₀ hS]
    nlinarith [mul_le_mul_of_nonneg_left hSle hδ]
  rw [hsumm.tsum_eq_add_tsum_indicator_compl_singleton ℓ₀]
  set R := ∑' ℓ, s.indicator (fun ℓ ↦ (Z ℓ / S) • a ℓ) ℓ
  have h1 := norm_sub_norm_le ((Z ℓ₀ / S) • a ℓ₀) (-R)
  rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hZ₀.le hS.le)] at h1
  nlinarith [mul_le_mul_of_nonneg_right hw₀ (norm_nonneg (a ℓ₀))]

end Normed

end WilsonLoop

end CoreLean
