module

import CoreLean.WilsonLoop.Proof.ComparisonKernel
public import CoreLean.WilsonLoop.Proof.EndpointMaximum

/-!
# Endpoint comparison on the retained intervals

## Main result

`RetainedEndpointInputs` collects the common bounds for the endpoint families.
`exists_retained_endpoint_comparison` constructs the recursions and the endpoint bounds
required by `uniform_comparison` from separate estimates for the step and the operation.

## Implementation notes

For `j < b₀` use the trivial pair on the interval ending at `j`. For `b₀ ≤ j` use the
last family from `b₀ - H` through `j`, even when both intervals are available. The rows
are indexed by their endpoint so that no equality between readings on different families
is required. Each sum still includes inputs preceding the lower endpoint.

## References

Supplement `def:close-densities`, `lem:two-run-recursion`, `prop:two-run-density-step`,
`prop:two-run-density-operation` and `lem:young-constants`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

/-- Combine the assumed fresh step and operation bounds of Supplement `eq:two-run-density-step`
and `eq:two-run-density-operation` into one step for the maximum. The assumed lag bound
(expected from Core `lem:collection-depth`) controls the cost of the selected order. -/
private theorem exists_retained_step_le {n : ℕ} {η d E O : ℝ} {I : Finset ℕ}
    {z f q : ℕ → ℝ} (hη : 0 ≤ η) (hd : 1 ≤ d)
    (hI : ∀ k ∈ I, k ≤ n ∧ ((n + 1 - k : ℕ) : ℝ) ≤ d)
    (hz : ∀ i ≤ n, 0 ≤ z i) (hq : ∀ i ≤ n, 0 ≤ q i)
    (hO : 0 ≤ O) (hop : z (n + 1) ≤ f (n + 1) + O)
    (hstep : ∀ x : ℝ, 0 ≤ x → (∀ k ∈ I, z k ≤ x) →
      f (n + 1) ≤ (1 / 2) * x + (∑ i ∈ range (n + 1), q i * z i) + E) :
    ∃ k ≤ n, (1 / 2 : ℝ) / Real.exp (-η / d) ^ (n + 1 - k) ≤ Real.exp η / 2 ∧
      max (f (n + 1)) (z (n + 1)) ≤ (1 / 2) * max (f k) (z k) +
        (∑ i ∈ range (n + 1), q i * max (f i) (z i)) + (E + O) := by
  -- With no surviving order we may use the nonnegative input at n, of lag one.
  obtain ⟨S, hS, hIS, hlag⟩ : ∃ S : Finset ℕ, S.Nonempty ∧ I ⊆ S ∧
      ∀ k ∈ S, k ≤ n ∧ ((n + 1 - k : ℕ) : ℝ) ≤ d := by
    rcases I.eq_empty_or_nonempty with rfl | hi
    · refine ⟨{n}, singleton_nonempty _, empty_subset _, ?_⟩
      simpa using hd
    · exact ⟨I, hi, Subset.rfl, hI⟩
  obtain ⟨k, hk, hcost, -, hmax⟩ :=
    EndpointComparison.exists_recent_max hS hη (one_pos.trans_le hd) hlag z
  have hf := hstep (z k) (hz k hk) fun i hi ↦ hmax i (hIS hi)
  have hsum : ∑ i ∈ range (n + 1), q i * z i ≤
      ∑ i ∈ range (n + 1), q i * max (f i) (z i) :=
    sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (le_max_right _ _)
      (hq i (Nat.le_of_lt_succ (mem_range.mp hi)))
  refine ⟨k, hk, hcost, ?_⟩
  calc
    _ ≤ f (n + 1) + O := max_le (le_add_of_nonneg_right hO) hop
    _ ≤ (1 / 2) * z k + (∑ i ∈ range (n + 1), q i * z i) + (E + O) := by
      rw [← add_assoc]
      exact add_le_add hf le_rfl
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hsum) le_rfl

/-- Common numerical inputs for the retained intervals of Supplement `def:close-densities`.
For each endpoint `j ∈ [J, K]` the family starts at `min j b₀ - H`. We assume the row bounds
of `lem:two-run-recursion` and the individual bounds of `lem:young-constants`. The fresh step
bound (expected from `eq:two-run-density-step`) is assumed for every nonnegative upper bound
on the surviving inputs. The operation bound is assumed here too (expected from
`eq:two-run-density-operation`).

The inclusion of the fixed polynomial tests in the chosen family is assumed as
`p j ≤ z j j` (expected from `def:close-densities` and `prop:two-run-density-step`).
For the last family this includes the tests on common tori beyond the stopping order. -/
structure RetainedEndpointInputs (m : ℕ) (ρ c : ℝ) (H J b₀ K : ℕ) (D : ℝ)
    (θ : ℕ → ℕ → ℝ) (I : ℕ → Finset ℕ) (z f E O : ℕ → ℕ → ℝ) (p : ℕ → ℝ) : Prop where
  /-- The rows of `lem:two-run-recursion` are nonnegative. -/
  row_nonneg : ∀ n < K, ∀ i ≤ n, 0 ≤ θ n i
  /-- The near entries of a row are at most one. -/
  row_le_one : ∀ n < K, ∀ i ≤ n, n < i + m + 1 → θ n i ≤ 1
  /-- The far entries of a row decay geometrically. -/
  row_le_pow : ∀ n < K, ∀ i, i + m + 1 ≤ n → θ n i ≤ 2 * (ρ ^ 2) ^ (n - i)
  /-- The endpoint reading covers the fixed tests. -/
  test_le : ∀ j ∈ Icc J K, p j ≤ z j j
  /-- The earlier readings are nonnegative. -/
  nonneg : ∀ j ∈ Icc J K, ∀ i < j, 0 ≤ z j i
  /-- The individual bound through the lower endpoint. -/
  le_of_le_start : ∀ j ∈ Icc J K, ∀ i ≤ min j b₀ - H, max (f j i) (z j i) ≤ D
  /-- The bounds on the operation increments are nonnegative. -/
  operation_nonneg : ∀ j ∈ Icc J K, ∀ n ∈ Ico (min j b₀ - H) j, 0 ≤ O j n
  /-- The operation bound, expected from `eq:two-run-density-operation`. -/
  operation_le : ∀ j ∈ Icc J K, ∀ n ∈ Ico (min j b₀ - H) j, z j (n + 1) ≤ f j (n + 1) + O j n
  /-- The fresh step bound, expected from `eq:two-run-density-step`. -/
  step_le : ∀ j ∈ Icc J K, ∀ n ∈ Ico (min j b₀ - H) j, ∀ x : ℝ, 0 ≤ x → (∀ k ∈ I n, z j k ≤ x) →
    f j (n + 1) ≤ (1 / 2) * x + (∑ i ∈ range (n + 1), c * θ n i * z j i) + E j n

/-- The retained intervals of Supplement `def:close-densities` give an `EndpointComparison`
and the coverage hypothesis of `uniform_comparison` in `lem:young-constants`. One rate `η`
works for all lag bounds `d ≥ 1` and all endpoints. The error at step `n` includes the
operation at `n + 1`.

We assume the inputs of `RetainedEndpointInputs`, the lag bound on surviving orders
(expected from Core `lem:collection-depth`) and the tail estimate over `H` orders of
`lem:young-constants`. -/
theorem exists_retained_endpoint_comparison {m : ℕ} {ρ c : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hc : 0 ≤ c)
    (hs : c * (2 * (m + 1 : ℝ) + 4 * (1 - ρ)⁻¹) ≤ 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ {H J b₀ K : ℕ} {w D d : ℝ},
    H ≤ J → J ≤ b₀ → 0 < w → 0 ≤ D → 1 ≤ d → D * Real.exp (-η / d) ^ H ≤ w →
    ∀ {θ : ℕ → ℕ → ℝ} {I : ℕ → Finset ℕ} {z f E O : ℕ → ℕ → ℝ} {p : ℕ → ℝ},
    RetainedEndpointInputs m ρ c H J b₀ K D θ I z f E O p →
    (∀ n < K, ∀ k ∈ I n, k ≤ n ∧ ((n + 1 - k : ℕ) : ℝ) ≤ d) →
    ∃ Y : EndpointComparison J K w, Y.a = (fun j ↦ min j b₀ - H) ∧
      Y.F = (fun j n ↦ E j n + O j n) ∧
      ∀ j ∈ Icc J K, p j ≤ Y.v j j ∧ (b₀ ≤ j → max (f j j) (z j j) ≤ Y.v j j) := by
  obtain ⟨η, hη, hrow⟩ := exists_exp_weighted_row_le hρ hρ' hc hs
  refine ⟨η, hη, ?_⟩
  intro H J b₀ K w D d hHJ hJb hw hD hd htail θ I z f E O p hin hI
  have hr := Real.exp_pos (-η / d)
  have hr' : Real.exp (-η / d) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (zero_le_one.trans hd))
  have hdecay (j : ℕ) (hj : j ∈ Icc J K) :
      D * Real.exp (-η / d) ^ (j - (min j b₀ - H)) ≤ w := by
    have hmin := hHJ.trans (le_min (mem_Icc.mp hj).1 hJb)
    have hlen : H ≤ j - (min j b₀ - H) :=
      Nat.le_sub_of_add_le ((Nat.add_sub_of_le hmin).le.trans (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' hlen) hD).trans htail
  have hq (n : ℕ) (hn : n < K) (i : ℕ) (hi : i ≤ n) : 0 ≤ c * θ n i :=
    mul_nonneg hc (hin.row_nonneg n hn i hi)
  obtain ⟨Y, ha, hv, hF, -, -⟩ := EndpointComparison.exists_of_max_le
    (J := J) (K := K) (b := 1 / 2) (A := Real.exp η / 2) hw hD hr hr' (by norm_num)
    (fun j ↦ min j b₀ - H) (fun j i ↦ max (f j i) (z j i))
    (fun j n ↦ E j n + O j n) (fun _ n i ↦ c * θ n i) hin.le_of_le_start hdecay
    (fun _ hj n hn ↦ hq n ((mem_Ico.mp hn).2.trans_le (mem_Icc.mp hj).2))
    (fun _ hj n hn ↦ by
      have hnK := ((mem_Ico.mp hn).2.trans_le (mem_Icc.mp hj).2)
      exact hrow d hd n (θ n) (hin.row_le_one n hnK) (hin.row_le_pow n hnK))
    (fun j hj n hn ↦ by
      have hnj := (mem_Ico.mp hn).2
      have hnK := hnj.trans_le (mem_Icc.mp hj).2
      exact exists_retained_step_le hη.le hd (hI n hnK)
        (fun i hi ↦ hin.nonneg j hj i (hi.trans_lt hnj)) (hq n hnK)
        (hin.operation_nonneg j hj n hn) (hin.operation_le j hj n hn) (hin.step_le j hj n hn))
  refine ⟨Y, ha, hF, fun j hj ↦ ?_⟩
  rw [hv]
  exact ⟨(hin.test_le j hj).trans (le_max_right _ _), fun _ ↦ le_rfl⟩

end CoreLean.WilsonLoop
