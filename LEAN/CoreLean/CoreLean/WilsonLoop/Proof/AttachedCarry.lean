module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSeriesTail
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
# Carrying attached insertions at a fixed family

## Main results

`attached_slot_bound` controls the cost of a nonempty assignment. `fixed_family_le` sums
the configurations over all assignments to a fixed family. `carry_bound` iterates the
ordinary step given the atom and product bounds.

## Implementation notes

Members form a finite type. The classes assignable to each member form a subtype, so
that every assignment is legal by construction. Neither classes nor configurations need
be finite. The geometric estimate enters as a bound on the total weight of each fibre.

## References

Supplement `prop:attached` (ii), (iv), `eq:carry-rates`, `eq:slot-bound`, `eq:fixed-family`,
`eq:composite-mass`, `eq:cross-carry`, `eq:carry-bound`.
-/

@[expose] public section

open Finset Real
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- Supplement `eq:slot-bound` with `z = νσ` and affine upper bound `A + B z` on the
number of cubes. The coefficient of `B` pays for the maximum of `z exp(-7z/32)`. -/
private theorem affine_slot_bound {A B z d t β ε : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (h : β ≤ d * (A + B * z) * t)
    (he : ε = 2 * d * exp 1 * (A + 2 * B)) (he' : ε ≤ 1 / 4) :
    β ≤ 1 / 2 + z / 4 ∧ exp (-(15 / 32 * z)) * (exp β - 1) ≤ ε / 2 * t := by
  have hsmall : d * (A + 2 * B) ≤ 1 / 2 := by
    calc
      _ ≤ d * exp 1 * (A + 2 * B) := by
        gcongr
        exact le_mul_of_one_le_right hd (one_le_exp zero_le_one)
      _ ≤ _ := by linarith only [he, he']
  have hβ' : β ≤ 1 / 2 + z / 4 := by
    calc
      β ≤ d * (A + B * z) := h.trans (mul_le_of_le_one_right (by positivity) ht')
      _ ≤ d * ((A + 2 * B) * (1 + z / 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hd
      _ ≤ 1 / 2 * (1 + z / 2) := by rw [← mul_assoc]; gcongr
      _ = _ := by ring
  refine ⟨hβ', ?_⟩
  have hz' : z * exp (-(7 / 32 * z)) ≤ 2 := by
    have hm := mul_exp_neg_le_exp_neg_one (7 / 32 * z)
    rw [exp_neg (1 : ℝ)] at hm
    have hi : (exp 1)⁻¹ ≤ 7 / 16 := by
      rw [← one_div, div_le_iff₀ (exp_pos _)]
      linarith [exp_one_gt_d9]
    linarith only [hm, hi]
  have ha : (A + B * z) * exp (-(7 / 32 * z)) ≤ A + 2 * B := by
    rw [add_mul, mul_assoc, mul_comm 2 B]
    exact add_le_add (mul_le_of_le_one_right hA (exp_le_one_iff.mpr (by linarith)))
      (mul_le_mul_of_nonneg_left hz' hB)
  calc
    _ ≤ exp (-(15 / 32 * z)) * (β * exp β) :=
      mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp β) (exp_pos _).le
    _ = β * exp (-(15 / 32 * z) + β) := by rw [exp_add]; ring
    _ ≤ d * (A + B * z) * t * exp (1 + -(7 / 32 * z)) :=
      mul_le_mul h (exp_le_exp.mpr (by linarith only [hβ'])) (exp_pos _).le
        (by positivity)
    _ = d * exp 1 * ((A + B * z) * exp (-(7 / 32 * z))) * t := by rw [exp_add]; ring
    _ ≤ d * exp 1 * (A + 2 * B) * t := by gcongr
    _ = _ := by rw [he]; ring

/-- The slot estimate of Supplement `eq:slot-bound`, with the constants of
`eq:carry-rates`. Only the product `d = C_ν E` enters. -/
theorem attached_slot_bound {Λ u L ν σ κ d t β C ε : ℝ}
    (hΛ : 0 ≤ Λ) (hu : 0 ≤ u) (hL : 0 < L) (hν : 0 < ν) (hσ : 0 ≤ σ) (hd : 0 ≤ d)
    (hC : C = 3000 * exp 1 * Λ * (1 + 20 * u / (L * ν)))
    (hκ : κ ≤ 3000 * Λ + 30000 * Λ * u * σ / L)
    (he : ε = 2 * C * d) (he' : ε ≤ 1 / 4)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (h : β ≤ d * κ * t) :
    β ≤ 1 / 2 + ν * σ / 4 ∧
      exp (-(15 / 32 * (ν * σ))) * (exp β - 1) ≤ ε / 2 * t := by
  refine affine_slot_bound (A := 3000 * Λ) (B := 30000 * Λ * u / (L * ν))
    (by positivity) (by positivity) (by positivity) hd ht ht' (h.trans ?_) ?_ he'
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hκ.trans_eq ?_) hd) ht
    field_simp
  · rw [he, hC]
    ring

/-- For the unrestricted class choices of Supplement `eq:fixed-family`, a finite set of
functions is contained in the product of its coordinate images. -/
theorem tsum_pi_prod_le_prod_tsum {D : Type*} [Fintype D] {S : D → Type*}
    (f : ∀ d, S d → ℝ≥0∞) :
    ∑' g : ∀ d, S d, ∏ d, f d (g d) ≤ ∏ d, ∑' s, f d s := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun t ↦ ?_
  let u (d : D) := t.image fun g ↦ g d
  have hsub : t ⊆ Fintype.piFinset u := fun g hg ↦
    Fintype.mem_piFinset.mpr fun _ ↦ mem_image_of_mem _ hg
  refine (sum_le_sum_of_subset hsub).trans ?_
  rw [← prod_univ_sum]
  exact prod_le_prod fun d _ ↦ sum_le_tsum (u d)

/-- Summing over the nonempty finite sets of classes in one slot of Supplement
`eq:fixed-family`, including the case of infinite total weight. -/
theorem tsum_nonempty_finsetProd_le_exp_sub_one {S : Type*} (w : S → ℝ≥0∞) :
    ∑' s : Finset S, (if s.Nonempty then ∏ i ∈ s, w i else 0) ≤
      EReal.exp (∑' i, w i : ℝ≥0∞) - 1 := by
  classical
  by_cases h : ∑' i, w i = ∞
  · simp [h]
  have hw := ne_top_of_tsum_ne_top h
  have hw₀ (i) := ENNReal.toReal_nonneg (a := w i)
  have hs := ENNReal.summable_toReal h
  have ht := (summable_finsetProd_of_summable_nonneg hw₀ hs).indicator
    {s : Finset S | s.Nonempty}
  rw [← EReal.coe_ennreal_toReal h, EReal.exp_coe, ENNReal.tsum_toReal_eq hw,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Real.tsum_nonempty_finsetProd_le hw₀ hs))
  rw [ENNReal.ofReal_tsum_of_nonneg _ ht]
  · refine tsum_le_tsum fun s ↦ ?_
    by_cases h₀ : s = ∅
    · simp [h₀]
    rw [Set.indicator_of_mem (show s.Nonempty from nonempty_iff_ne_empty.mpr h₀),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hw₀ i), ite_eq_left (nonempty_iff_ne_empty.mpr h₀)]
    exact prod_le_prod fun i _ ↦ (ENNReal.ofReal_toReal (hw i)).ge
  · exact fun s ↦ Set.indicator_nonneg (fun t _ ↦ prod_nonneg fun i _ ↦ hw₀ i) s

/-- Supplement `eq:fixed-family`. A configuration assigns a finite subset of `N d` to
each member `d`. The fibre estimate is the input from `eq:composite-mass` and the geometry.
The empty assignment at one member costs exactly its mass in the majorant. -/
theorem fixed_family_le {D S I : Type*} [Fintype D] (N : D → Set S)
    (μ x : D → ℝ≥0∞) (C : ℝ≥0∞) (a : S → ℝ≥0∞) (φ : I → ∀ d, Finset (N d))
    (p : I → ℝ≥0∞)
    (hf : ∀ g, ∑' i : φ ⁻¹' {g}, p i ≤
      ∏ d, μ d * (if (g d).Nonempty then x d * ∏ s ∈ g d, C * a s else 1)) :
    ∑' i, p i ≤ ∏ d, μ d * (1 + x d * (EReal.exp (C * ∑' s : N d, a s : ℝ≥0∞) - 1)) := by
  classical
  let w (d : D) (s : Finset (N d)) :=
    if s.Nonempty then x d * ∏ i ∈ s, C * a i else 1
  rw [← tsum_fiberwise p φ]
  refine (tsum_le_tsum hf).trans ((tsum_pi_prod_le_prod_tsum
    (fun d s ↦ μ d * w d s)).trans (prod_le_prod fun d _ ↦ ?_))
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  rw [tsum_eq_add_tsum_ite ∅, show w d ∅ = 1 by simp [w]]
  have h := tsum_nonempty_finsetProd_le_exp_sub_one (fun i : N d ↦ C * a i)
  rw [ENNReal.tsum_mul_left] at h
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_right h (x d)))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun s ↦ ?_
  by_cases hs : s = ∅ <;> simp [w, nonempty_iff_ne_empty, hs]

/-- The factor of Supplement `eq:fixed-family` after `eq:slot-bound`. Here `β` is the
total class weight in `ℝ≥0∞`, bounded by the real geometric estimate. -/
theorem attached_slot_factor_le {Λ u L ν σ κ d t C ε : ℝ} {x β : ℝ≥0∞}
    (hΛ : 0 ≤ Λ) (hu : 0 ≤ u) (hL : 0 < L) (hν : 0 < ν) (hσ : 0 ≤ σ) (hd : 0 ≤ d)
    (hC : C = 3000 * exp 1 * Λ * (1 + 20 * u / (L * ν)))
    (hκ : κ ≤ 3000 * Λ + 30000 * Λ * u * σ / L)
    (he : ε = 2 * C * d) (he' : ε ≤ 1 / 4)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hβ : (β : EReal) ≤ ↑(d * κ * t))
    (hx : x ≤ ENNReal.ofReal (exp (-(15 / 32 * (ν * σ))))) :
    1 + x * (EReal.exp β - 1) ≤ 1 + ENNReal.ofReal (ε / 2 * t) := by
  have hslot := (attached_slot_bound hΛ hu hL hν hσ hd hC hκ he he' ht ht' le_rfl).2
  have h := ENNReal.ofReal_le_ofReal hslot
  rw [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.ofReal_one] at h
  exact add_le_add le_rfl ((mul_le_mul' hx
    (tsub_le_tsub_right (EReal.exp_le_exp_iff.mpr hβ) 1)).trans h)

/-- Supplement `eq:cross-carry`, summing the fixed-family estimates over subsets of the
insertions present. Use `μ D = exp(c_W) w(D)`, `attached_slot_factor_le` with `t = 1`,
and `cbar` half the supremum of the inflations. -/
theorem cross_carry_le {D : Type*} (s : Finset D) (μ x β : D → ℝ≥0∞)
    (p : Finset D → ℝ≥0∞) {ε cbar : ℝ} (he : 0 ≤ ε) (hc : ε ≤ 2 * cbar)
    (hf : ∀ t ∈ s.powerset, p t ≤ ∏ d ∈ t, μ d * (1 + x d * (EReal.exp (β d) - 1)))
    (hslot : ∀ d ∈ s, 1 + x d * (EReal.exp (β d) - 1) ≤ 1 + ENNReal.ofReal (ε / 2)) :
    ∑ t ∈ s.powerset, p t ≤ ∏ d ∈ s, (1 + μ d * (1 + ENNReal.ofReal (2 * cbar))) := by
  rw [prod_one_add]
  refine sum_le_sum fun t ht ↦ (hf t ht).trans (prod_le_prod fun d hd ↦ ?_)
  exact mul_le_mul_right ((hslot d (mem_powerset.mp ht hd)).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))) _

/-- Ordinary iteration in Supplement `prop:attached` (ii). Each new atom pays its
inflation once. The product over the prefix controls every product of later losses. -/
private theorem carry_le_exp_prod {Z : ℕ → ℝ → ℝ} {A ε δ : ℕ → ℝ} {n : ℕ}
    (h₀ : ∀ v ≥ 1, Z 0 v = 1)
    (hstep : ∀ k < n, ∀ v ≥ 1, Z (k + 1) v ≤
      Z k (v * (1 + δ k)) * exp (v * (1 + ε (k + 1)) * A (k + 1)))
    (hA : ∀ k ≤ n, 0 ≤ A k) (hε : ∀ k < n, ε (k + 1) ≤ 1 / 4)
    (hδ : ∀ k < n, 0 ≤ δ k) {v : ℝ} (hv : 1 ≤ v) :
    Z n v ≤ exp (v * (5 / 4) * (∏ k ∈ range n, (1 + δ k)) * ∑ j ∈ range (n + 1), A j) := by
  induction n generalizing v with
  | zero =>
    rw [h₀ v hv]
    have := hA 0 le_rfl
    have := zero_lt_one.trans_le hv
    rw [sum_range_succ, range_zero, prod_empty, sum_empty, zero_add]
    exact one_le_exp (by positivity)
  | succ n ih =>
    have hv₀ := zero_lt_one.trans_le hv
    have hδ' := hδ n (Nat.lt_succ_self n)
    have hv' : 1 ≤ v * (1 + δ n) := hv.trans
      (le_mul_of_one_le_right hv₀.le (le_add_of_nonneg_right hδ'))
    have hprev := ih (fun k hk ↦ hstep k (by omega)) (fun k hk ↦ hA k (by omega))
      (fun k hk ↦ hε k (by omega)) (fun k hk ↦ hδ k (by omega)) hv'
    refine (hstep n (Nat.lt_succ_self n) v hv).trans
      ((mul_le_mul_of_nonneg_right hprev (exp_pos _).le).trans ?_)
    rw [← exp_add, exp_le_exp, sum_range_succ _ (n + 1), mul_add _ _ (A (n + 1))]
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right ?_ (hA _ le_rfl))
    · rw [prod_range_succ]
      ring
    · have hp : 1 ≤ ∏ k ∈ range (n + 1), (1 + δ k) :=
        one_le_prod₀ fun k hk ↦ le_add_of_nonneg_right (hδ k (mem_range.mp hk))
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hp)
      exact mul_le_mul_of_nonneg_left (by linarith [hε n (by omega)]) hv₀.le

/-- Supplement `eq:carry-bound` through the ordinary steps. The product estimate is
from `eq:carry-rates`. The specialisation at one uses the atom bound of part (i),
summed over the history with volume `V`. -/
theorem carry_bound {Z : ℕ → ℝ → ℝ} {A ε δ : ℕ → ℝ} {n : ℕ}
    (h₀ : ∀ v ≥ 1, Z 0 v = 1)
    (hstep : ∀ k < n, ∀ v ≥ 1, Z (k + 1) v ≤
      Z k (v * (1 + δ k)) * exp (v * (1 + ε (k + 1)) * A (k + 1)))
    (hA : ∀ k ≤ n, 0 ≤ A k) (hε : ∀ k < n, ε (k + 1) ≤ 1 / 4)
    (hδ : ∀ k < n, 0 ≤ δ k) (hp : ∏ k ∈ range n, (1 + δ k) ≤ 3 / 2) :
    (∀ v ≥ 1, Z n v ≤ exp (v * (5 / 4) * (3 / 2) * ∑ j ∈ range (n + 1), A j)) ∧
    ∀ C V : ℝ, ∑ j ∈ range (n + 1), A j ≤ C * V →
      Z n 1 ≤ exp (5 / 4 * (3 / 2) * C * V) := by
  have h (v : ℝ) (hv : 1 ≤ v) :
      Z n v ≤ exp (v * (5 / 4) * (3 / 2) * ∑ j ∈ range (n + 1), A j) := by
    refine (carry_le_exp_prod h₀ hstep hA hε hδ hv).trans (exp_le_exp.mpr ?_)
    have := zero_lt_one.trans_le hv
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
      (sum_nonneg fun k hk ↦ hA k (Nat.le_of_lt_succ (mem_range.mp hk)))
  refine ⟨h, fun C V hV ↦ (h 1 le_rfl).trans (exp_le_exp.mpr ?_)⟩
  rw [one_mul, mul_assoc _ C V]
  exact mul_le_mul_of_nonneg_left hV (by norm_num)

end CoreLean.WilsonLoop
