module

public import CoreLean.WilsonLoop.Proof.ComparisonWeights

/-!
# The backward sum for the coupling difference of two runs — Supplement `eq:coupling-backward`

The difference `δ_n` of the inverse squared couplings of two runs is at most a multiple of
`∑_{j > n} (E₀ e_j + u_j z_j^pol)`. The bounds `e_j ≤ E m_j` for `0 < j ≤ K` and
`z_j^pol ≤ Z w` for `J ≤ j ≤ K` are assumed here (expected from Supplement `lem:young-constants`),
with `m_j = Λ (j + 1) t^j + ĝ_j w`. The contribution of `w` is bounded both by the square root of
the distance `K - n`, using the coupling slope, and by the distance itself, as in [WL]
`eq:recursion-solution`.

## Main statements

* `IsCouplingSlope.sum_Ioc_comparisonWeight_le`,
  `IsCouplingSlope.sum_Ioc_comparisonWeight_le_linear`: the two bounds for the sum of the weights
  after an order.
* `HasSecondComparisonBounds.sum_backward_le` bounds the backward sum in terms of the sum of
  the weights using only the individual comparison bounds for the second family.
* `exists_abs_coupling_sub_le_of_secondBounds` gives both bounds for the coupling difference,
  with a constant independent of the couplings, the orders and the trial constants `E` and `Z`.
* `HasForwardComparisonBounds.sum_backward_le` and `exists_abs_coupling_sub_le` specialise these
  estimates to the forward comparison.

## References

Supplement `eq:comparison-scales`, `lem:young-constants`, `eq:coupling-backward`,
`prop:two-run-stopping`; [WL] `eq:coupling-differences`, `eq:recursion-solution`.
-/

public section

namespace CoreLean.WilsonLoop

open Finset

variable {K J : ℕ} {G : ℕ → ℝ} {c gbar Λ t w : ℝ}

/-- The sum of the weights after the order `n` is at most a geometric tail and the sum of the
couplings times `w`. -/
private theorem sum_Ioc_comparisonWeight_le_add (hΛ : 0 ≤ Λ) (ht : 0 < t) (ht' : t < 1)
    (G : ℕ → ℝ) (w : ℝ) (n K : ℕ) :
    ∑ j ∈ Ioc n K, comparisonWeight Λ t w G j ≤
      (1 - t)⁻¹ ^ 2 * (Λ * (n + 2) * t ^ (n + 1)) + (∑ j ∈ Ioc n K, G j) * w := by
  simp only [comparisonWeight, sum_add_distrib, ← sum_mul, mul_assoc Λ, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (sum_Ioc_mul_pow_le ht ht' n K) hΛ]

/-- The sum of the weights after the order `n`, without the factor `ĝ_n²` of
`IsCouplingSlope.sq_mul_sum_comparisonWeight_le`. The sum of the couplings is at most
`1 + 2 ((K - n) / c)^{1/2}`, as in the proof of Supplement `lem:young-constants`. -/
theorem IsCouplingSlope.sum_Ioc_comparisonWeight_le (h : IsCouplingSlope G K c gbar)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (ht' : t < 1) (hw : 0 ≤ w) {n : ℕ} (hn : n < K) :
    ∑ j ∈ Ioc n K, comparisonWeight Λ t w G j ≤
      (1 - t)⁻¹ ^ 2 * (Λ * (n + 2) * t ^ (n + 1)) +
        (1 + 2 * √(((K : ℝ) - n) / c)) * w :=
  (sum_Ioc_comparisonWeight_le_add hΛ ht ht' G w n K).trans <| by
    gcongr
    exact h.sum_Ioc_le hn

/-- The sum of the weights after the order `n`, with each coupling bounded by one: the form of
[WL] `eq:recursion-solution`. -/
theorem IsCouplingSlope.sum_Ioc_comparisonWeight_le_linear (h : IsCouplingSlope G K c gbar)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (ht' : t < 1) (hw : 0 ≤ w) {n : ℕ} (hn : n ≤ K) :
    ∑ j ∈ Ioc n K, comparisonWeight Λ t w G j ≤
      (1 - t)⁻¹ ^ 2 * (Λ * (n + 2) * t ^ (n + 1)) + ((K : ℝ) - n) * w := by
  refine (sum_Ioc_comparisonWeight_le_add hΛ ht ht' G w n K).trans ?_
  gcongr
  calc _ ≤ ∑ _j ∈ Ioc n K, (1 : ℝ) :=
        sum_le_sum fun j hj ↦ (h.le_bound j (mem_Ioc.1 hj).2).trans h.bound_le_one
    _ = (K : ℝ) - n := by simp [Nat.cast_sub hn]

/-- The backward sum of Supplement `eq:coupling-backward` uses the individual bounds
`HasSecondComparisonBounds` and assumes `e_i ≤ E m_i` only for `n < i ≤ K` and `z_j^pol ≤ Z w`
for `J ≤ j ≤ K` (expected from `lem:young-constants`). Here `z` measures the error on the fixed
tests, taken on common tori admitting the steps for `j > N`. -/
theorem HasSecondComparisonBounds.sum_backward_le {a Cu Cz : ℝ} {u z : ℕ → ℝ}
    (hX : HasSecondComparisonBounds G J K a Cu Cz u z)
    {e : ℕ → ℝ} {E₀ E Z B : ℝ}
    (h : IsCouplingSlope G K c gbar) (hJ : 2 * J ≤ K) (ha : 0 ≤ a) (hw : (K : ℝ) ^ (1 - a) ≤ w)
    (hCu : 0 ≤ Cu) (hCz : 0 ≤ Cz) (hE₀ : 0 ≤ E₀) (hZ : 0 ≤ Z)
    (hB : ∑ j ∈ range (K + 1), G j ^ a ≤ B)
    (n : ℕ) (he : ∀ i ∈ Ioc n K, e i ≤ E * comparisonWeight Λ t w G i)
    (hz : ∀ j ∈ Icc J K, z j ≤ Z * w) :
    ∑ i ∈ Ioc n K, (E₀ * e i + u i * z i) ≤
      E₀ * (E * ∑ i ∈ Ioc n K, comparisonWeight Λ t w G i) +
        (Cu * Cz * (2 / c) ^ a * w + Cu * B * (Z * w)) := by
  have hw₀ : 0 ≤ w := (Real.rpow_nonneg K.cast_nonneg _).trans hw
  have hlate : ∑ j ∈ Ioc n K with ¬ j < J, u j * z j ≤ Cu * B * (Z * w) := by
    simp only [not_lt]
    calc _ ≤ ∑ j ∈ Ioc n K with J ≤ j, u j * (Z * w) := by
          refine sum_le_sum fun j hj ↦ ?_
          obtain ⟨hj, hJj⟩ := mem_filter.1 hj
          have hjK := (mem_Ioc.1 hj).2
          exact mul_le_mul_of_nonneg_left (hz j (mem_Icc.2 ⟨hJj, hjK⟩)) (hX.second_nonneg j hjK)
      _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hX.sum_second_le hCu hB n) (by positivity)
  rw [sum_add_distrib, ← mul_sum,
    ← sum_filter_add_sum_filter_not (Ioc n K) (· < J) fun i ↦ u i * z i]
  gcongr
  · rw [mul_sum]
    exact sum_le_sum he
  · exact hX.sum_lt_le h hJ ha hw hCu hCz n

/-- The two bounds for the difference `δ_n` of the inverse squared couplings at the orders `n < K`:
with the square root of the distance from `K`, and with the distance itself as in [WL]
`eq:recursion-solution`.

The constant `B` precedes the couplings, the orders, the scales `Λ` and `w`, and the trial constants
`E` and `Z`, which enter only through the factor `1 + E + Z`. Assumed here are the backward sum
(expected from Supplement `eq:coupling-backward`), the bounds on `e_i` for `0 < i ≤ K` and on
`z_j^pol` for `J ≤ j ≤ K` (expected from `lem:young-constants`), and the individual bounds
`HasSecondComparisonBounds`. The sequence `z` measures the error on the fixed tests.
At `n = K` the source has `δ_K = 0`. -/
theorem exists_abs_coupling_sub_le_of_secondBounds {c a t Cu Cz Cδ E₀ : ℝ}
    (hc : 0 < c) (ha : 2 < a) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
    ∀ {K J : ℕ} {G : ℕ → ℝ} {gbar Λ w : ℝ} {u z e δ : ℕ → ℝ},
      IsCouplingSlope G K c gbar → 2 * J ≤ K → 0 ≤ Λ → (K : ℝ) ^ (1 - a) ≤ w →
      HasSecondComparisonBounds G J K a Cu Cz u z →
      (∀ i, 0 < i → i ≤ K → e i ≤ E * comparisonWeight Λ t w G i) →
      (∀ j ∈ Icc J K, z j ≤ Z * w) →
      (∀ n < K, |δ n| ≤ Cδ * ∑ i ∈ Ioc n K, (E₀ * e i + u i * z i)) →
      ∀ n < K, |δ n| ≤ B * (1 + E + Z) * (Λ * (n + 2) * t ^ (n + 1) +
        (1 + √(((K : ℝ) - n) / c)) * w) ∧
        |δ n| ≤ B * (1 + E + Z) * (Λ * (n + 2) * t ^ (n + 1) + ((K : ℝ) - n) * w) := by
  obtain ⟨S, hS, hsum⟩ := IsCouplingSlope.exists_sum_rpow_le hc ha
  set q := (1 - t)⁻¹ ^ 2
  have hq : 0 ≤ q := sq_nonneg _
  set A := Cu * Cz * (2 / c) ^ a
  have hA : 0 ≤ A := by positivity
  refine ⟨Cδ * (E₀ * (q + 2) + A + Cu * S), by positivity, ?_⟩
  intro E Z hE hZ K J G gbar Λ w u z e δ h hJ hΛ hw hX he hlate hδ n hn
  have hw₀ : 0 ≤ w := (Real.rpow_nonneg K.cast_nonneg _).trans hw
  have hback := hX.sum_backward_le h hJ (by linarith) hw hu hz h₀ hZ (hsum h) n
    (fun i hi ↦ he i (Nat.zero_lt_of_lt (mem_Ioc.mp hi).1) (mem_Ioc.mp hi).2) hlate
  set r := Λ * (n + 2) * t ^ (n + 1)
  have hr : 0 ≤ r := by positivity
  -- Both bounds follow from a bound of the sum of the weights with a factor `x ≥ 1` of `w`.
  have key {x : ℝ} (hx : 1 ≤ x)
      (hm : ∑ i ∈ Ioc n K, comparisonWeight Λ t w G i ≤ q * r + 2 * x * w) :
      |δ n| ≤ Cδ * (E₀ * (q + 2) + A + Cu * S) * (1 + E + Z) * (r + x * w) := by
    have hxw : w ≤ x * w := le_mul_of_one_le_left hw₀ hx
    have hT : 0 ≤ r + x * w := by linarith
    have hm' : ∑ i ∈ Ioc n K, comparisonWeight Λ t w G i ≤ (q + 2) * (r + x * w) := by
      linarith [mul_nonneg hq (hw₀.trans hxw)]
    have hwT : w ≤ r + x * w := by linarith
    calc |δ n| ≤ Cδ * (E₀ * (E * ((q + 2) * (r + x * w))) +
          (A * (r + x * w) + Cu * S * (Z * (r + x * w)))) := by
          refine (hδ n hn).trans (mul_le_mul_of_nonneg_left (hback.trans ?_) hd)
          gcongr
      _ = Cδ * (E₀ * (q + 2) * E + A * 1 + Cu * S * Z) * (r + x * w) := by ring
      _ ≤ Cδ * (E₀ * (q + 2) * (1 + E + Z) + A * (1 + E + Z) + Cu * S * (1 + E + Z)) *
          (r + x * w) := by
          gcongr <;> linarith
      _ = _ := by ring
  have hdist : (1 : ℝ) ≤ K - n := by
    have : (n : ℝ) + 1 ≤ K := by exact_mod_cast hn
    linarith
  refine ⟨key (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    ((h.sum_Ioc_comparisonWeight_le hΛ ht ht' hw₀ hn).trans ?_),
    key hdist ((h.sum_Ioc_comparisonWeight_le_linear hΛ ht ht' hw₀ hn.le).trans ?_)⟩
  · gcongr
    linarith
  · gcongr
    linarith

/-- The sum in Supplement `eq:coupling-backward` under the forward comparison bounds.
The bounds on `e` for `n < i ≤ K` and on `z = z^pol` for `J ≤ j ≤ K` are assumed here
(expected from `lem:young-constants`). -/
theorem HasForwardComparisonBounds.sum_backward_le {a Bp ag Cu Cz Cf E₀ E Z B : ℝ}
    {P : ℕ → ℕ → ℝ} {g u z f e : ℕ → ℝ}
    (hX : HasForwardComparisonBounds G J K Λ t w a Bp ag Cu Cz Cf P g u z f)
    (h : IsCouplingSlope G K c gbar) (hJ : 2 * J ≤ K) (ha : 0 ≤ a) (hw : (K : ℝ) ^ (1 - a) ≤ w)
    (hCu : 0 ≤ Cu) (hCz : 0 ≤ Cz) (hE₀ : 0 ≤ E₀) (hZ : 0 ≤ Z)
    (hB : ∑ j ∈ range (K + 1), G j ^ a ≤ B)
    (n : ℕ) (he : ∀ i ∈ Ioc n K, e i ≤ E * comparisonWeight Λ t w G i)
    (hz : ∀ j ∈ Icc J K, z j ≤ Z * w) :
    ∑ i ∈ Ioc n K, (E₀ * e i + u i * z i) ≤
      E₀ * (E * ∑ i ∈ Ioc n K, comparisonWeight Λ t w G i) +
        (Cu * Cz * (2 / c) ^ a * w + Cu * B * (Z * w)) :=
  hX.secondBounds.sum_backward_le h hJ ha hw hCu hCz hE₀ hZ hB n he hz

/-- Both coupling difference estimates under the forward comparison bounds. The backward
inequality (expected from Supplement `eq:coupling-backward`) and the bounds on `e` for
`0 < i ≤ K` and on `z = z^pol` for `J ≤ j ≤ K` (expected from `lem:young-constants`) are
assumed here. -/
theorem exists_abs_coupling_sub_le {c a t Cu Cz Cδ E₀ : ℝ}
    (hc : 0 < c) (ha : 2 < a) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
    ∀ {K J : ℕ} {G : ℕ → ℝ} {gbar Λ w Bp ag Cf : ℝ}
      {P : ℕ → ℕ → ℝ} {g u z f e δ : ℕ → ℝ},
      IsCouplingSlope G K c gbar → 2 * J ≤ K → 0 ≤ Λ → (K : ℝ) ^ (1 - a) ≤ w →
      HasForwardComparisonBounds G J K Λ t w a Bp ag Cu Cz Cf P g u z f →
      (∀ i, 0 < i → i ≤ K → e i ≤ E * comparisonWeight Λ t w G i) →
      (∀ j ∈ Icc J K, z j ≤ Z * w) →
      (∀ n < K, |δ n| ≤ Cδ * ∑ i ∈ Ioc n K, (E₀ * e i + u i * z i)) →
      ∀ n < K, |δ n| ≤ B * (1 + E + Z) * (Λ * (n + 2) * t ^ (n + 1) +
        (1 + √(((K : ℝ) - n) / c)) * w) ∧
        |δ n| ≤ B * (1 + E + Z) * (Λ * (n + 2) * t ^ (n + 1) + ((K : ℝ) - n) * w) := by
  obtain ⟨B, hB, hbound⟩ := exists_abs_coupling_sub_le_of_secondBounds hc ha ht ht' hu hz hd h₀
  refine ⟨B, hB, ?_⟩
  intro E Z hE hZ K J G gbar Λ w Bp ag Cf P g u z f e δ h hJ hΛ hw hX
  exact hbound hE hZ h hJ hΛ hw hX.secondBounds

end CoreLean.WilsonLoop
