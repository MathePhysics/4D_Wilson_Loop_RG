module

public import CoreLean.WilsonLoop.Proof.BoundaryFirstRate

/-!
# Centred cell readings at the boundary — Supplement `lem:young-constants`

## Main statements

* `sum_norm_boundary_cells_le` sums the readings at a fixed largest layer `i` and
  term order `j`. The fourth power of the mesh ratio cancels the growth in the
  number of cells from layer `i` to order `j`.
* `eventually_sum_boundary_cells_le` bounds the resulting first-family contribution
  by `B (1 + U) w` throughout the last interval above `b₁ = K - 2 H`.

## Implementation notes

One complex reading represents the centred sum on one cell, including the action
subtraction. Its norm is taken after grouping those terms. The local estimate is
an input. Constructing the cell charts, verifying smoothness and gauge overlap,
and identifying the readings in `F_n` are separate steps.

We pay a single factor `L^(4+β)` to include the direct bounds at lags
zero and one in the same sum as the pullback bounds at larger lags.

## References

Supplement `prop:theorem-two-pullback` (ii), `def:close-densities`,
`eq:comparison-scales` and `lem:young-constants`, [WL] `thm:lf-comparison`.
-/

public section

namespace CoreLean.WilsonLoop.ComparisonScales

open Filter Finset

/-- The direct estimate for the two shortest lags in Supplement `lem:young-constants`
fits the cell decay of `prop:theorem-two-pullback` (ii) after enlarging the constant. -/
private theorem boundary_cell_factor_le {L β : ℝ} (hL : 1 < L) (hβ : 0 < β) (m : ℕ) :
    (if m ≤ 1 then 1 else (L⁻¹ ^ m) ^ (4 + β)) ≤ L ^ (4 + β) * (L⁻¹ ^ m) ^ (4 + β) := by
  have hL₀ := one_pos.trans hL
  split
  · rename_i hm
    rw [← Real.mul_rpow hL₀.le (by positivity), inv_pow, ← div_eq_mul_inv]
    refine Real.one_le_rpow ((one_le_div (by positivity)).mpr ?_) (by positivity)
    simpa only [pow_one] using pow_le_pow_right₀ hL.le hm
  · exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hL.le (by positivity))

/-- The volume cancellation in the first boundary sum of Supplement `lem:young-constants`.
The remaining decay from order `j` to layer `i` has exponent `β`. -/
private theorem boundary_cell_volume_mul {L β : ℝ} (hL : 0 < L) {j i n : ℕ}
    (hj : j ≤ i) (hi : i ≤ n) :
    L ^ (4 * (n - j)) * (L⁻¹ ^ (i - j)) ^ (4 + β) =
      L ^ (4 * (n - i)) * (L ^ (-β)) ^ (i - j) := by
  -- Cancel the four volume powers for one step, then raise to the full lag.
  have hstep : L ^ 4 * (L⁻¹ ^ (4 + β)) = L ^ (-β) := by
    rw [Real.rpow_add (by positivity), Real.rpow_ofNat, Real.rpow_neg_eq_inv_rpow,
      inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hsplit : 4 * (n - j) = 4 * (n - i) + 4 * (i - j) := by omega
  rw [hsplit, pow_add, pow_mul L 4 (i - j), mul_assoc,
    ← Real.rpow_pow_comm (by positivity), ← mul_pow, hstep]

/-- The first family at fixed `j ≤ i ≤ n` in Supplement `lem:young-constants`.
The cell count and the direct bound for `i - j ≤ 1` are assumed here (expected from
`lem:young-constants`). The bound on each centred reading at larger lags is assumed
here (expected from `prop:theorem-two-pullback` (ii) and the domain tail estimate in
`lem:young-constants`). Only cells in `s` need satisfy the bound. -/
theorem sum_norm_boundary_cells_le {ι : Type*} {L β C E : ℝ} (hL : 1 < L) (hβ : 0 < β)
    (hC : 0 ≤ C) (hE : 0 ≤ E) {j i n : ℕ} (hj : j ≤ i) (hi : i ≤ n)
    (s : Finset ι) (f : ι → ℂ) (hc : (s.card : ℝ) ≤ L ^ (4 * (n - j)))
    (hf : ∀ x ∈ s, ‖f x‖ ≤ C * E *
      (if i - j ≤ 1 then 1 else (L⁻¹ ^ (i - j)) ^ (4 + β))) :
    ∑ x ∈ s, ‖f x‖ ≤ C * L ^ (4 + β) * L ^ (4 * (n - i)) * ((L ^ (-β)) ^ (i - j) * E) := by
  have hL₀ := one_pos.trans hL
  have hcell (x : ι) (hx : x ∈ s) :
      ‖f x‖ ≤ C * E * (L ^ (4 + β) * (L⁻¹ ^ (i - j)) ^ (4 + β)) :=
    (hf x hx).trans (mul_le_mul_of_nonneg_left (boundary_cell_factor_le hL hβ _) (by positivity))
  have hsum := s.sum_le_card_nsmul (fun x ↦ ‖f x‖) _ hcell
  rw [nsmul_eq_mul] at hsum
  calc
    _ ≤ L ^ (4 * (n - j)) * (C * E * (L ^ (4 + β) * (L⁻¹ ^ (i - j)) ^ (4 + β))) :=
      hsum.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = C * L ^ (4 + β) * (L ^ (4 * (n - j)) * (L⁻¹ ^ (i - j)) ^ (4 + β)) * E := by
      ac_rfl
    _ = _ := by rw [boundary_cell_volume_mul hL₀ hj hi]; ac_rfl

/-- The weighted first-family sum in Supplement `lem:young-constants` above the boundary
order of `def:close-densities`. The constant and threshold are uniform in `θ ≤ 1/4`,
the trial bound `U`, and the cell sets and readings. The cells of order `j` are in a type `ι j`
depending on the order, for instance the cubes of the grid of order `j`.

The count, direct estimates and local pullback estimates including domain tails are
assumed here (expected from `lem:young-constants` and `prop:theorem-two-pullback` (ii)).
For the nonnegative discrepancies we assume the trial inequality of `lem:young-constants`
with the weights of `eq:comparison-scales`. The bound `G j ≤ 1` through `n` holds for
the reference couplings of [WL] `eq:tube-couplings`. -/
theorem eventually_sum_boundary_cells_le (S : ComparisonScales) {L β t C : ℝ}
    (hL : 1 < L) (hβ : 0 < β) (ht : 0 ≤ t) (ht' : t < 1) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K - 2 * S.intervalLength K < n →
      n ≤ K → ∀ (θ U : ℝ) (G e : ℕ → ℝ), θ ≤ 1 / 4 → 0 ≤ U →
      (∀ j ≤ n, G j ≤ 1) → (∀ j ≤ n, 0 ≤ e j) →
      (∀ j ≤ n, e j ≤ U * comparisonWeight (S.logFactor K) t (S.comparisonRate K) G j) →
      ∀ {ι : ℕ → Type*} (s : ℕ → ∀ j, Finset (ι j)) (f : ℕ → ∀ j, ι j → ℂ),
      (∀ i ≤ n, ∀ j ≤ i, ((s i j).card : ℝ) ≤ L ^ (4 * (n - j))) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ x ∈ s i j, ‖f i j x‖ ≤
        C * (e j + L⁻¹ ^ j + if j < K / 2 then 1 else 0) *
          (if i - j ≤ 1 then 1 else (L⁻¹ ^ (i - j)) ^ (4 + β))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
        (∑ j ∈ range (i + 1), ∑ x ∈ s i j, ‖f i j x‖) ≤ B * (1 + U) * S.comparisonRate K := by
  obtain ⟨B₀, hB₀, hfirst⟩ := S.eventually_sum_boundary_first_le hL hβ ht ht'
  have hL₀ := one_pos.trans hL
  have hA : 0 ≤ C * L ^ (4 + β) := by positivity
  refine ⟨C * L ^ (4 + β) * B₀, mul_nonneg hA hB₀, ?_⟩
  filter_upwards [hfirst] with K hsum n hn hnK θ U G e hθ hU hG he₀ he ι s f hc hf
  specialize hsum n hn hnK θ U G e hθ hU hG he
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsum hA).trans_eq (by ac_rfl))
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  -- Retain the exterior exponential at layer `i` while summing over orders `j`.
  rw [mul_comm _ (Real.exp _), mul_assoc (Real.exp _), mul_left_comm _ (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← mul_assoc, mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  have hji := Nat.le_of_lt_succ (mem_range.mp hj)
  have hE : 0 ≤ e j + L⁻¹ ^ j + if j < K / 2 then 1 else 0 := by
    have := he₀ j (hji.trans hin)
    split <;> positivity
  exact sum_norm_boundary_cells_le hL hβ hC hE hji hin (s i j) (f i j)
    (hc i hin j hji) (hf i hin j hji)

end CoreLean.WilsonLoop.ComparisonScales
