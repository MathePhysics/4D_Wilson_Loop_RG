module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.ODE.DiscreteGronwall
public import CoreLean.WilsonLoop.ForMathlib.Analysis.ODE.GeometricRecursion

/-!
# Uniform comparison on retained intervals

## Main definitions

* `ForwardComparison` combines a forward recurrence with the backward coupling bound.
* `EndpointComparison` gives the recurrence on each retained interval.

## Main statements

`ForwardComparison.e_le_mul_of_zpol_le` and `EndpointComparison.endpoint_le_mul`
control the two maxima. `le_mul_exp_of_birth_recursion` handles the unweighted estimates.
`uniform_comparison` bounds two coupled families of real sequences on a finite interval,
and a third family indexed by its starting order. All comparison constants are explicit.
`uniform_comparison_weights` supplies the two numerical tests from separate bounds on
old and recent orders, with a choice of constants independent of the interval.

The first family feeds back through a sum **over future orders**. Each order of the second
family is an endpoint of its own finite recursion, possibly with a different starting point.

## Implementation notes

The finite maximum principle first bounds the forward errors under a trial bound on
the polynomial tests. A second application closes the endpoint estimate. The unweighted
estimate then follows by applying `discrete_gronwall_const_of_le_Ico` at each birth.

## References

Supplement `lem:young-constants`, `eq:comparison-scales`, `eq:coupling-backward`,
`prop:two-run-density-step` and `prop:two-run-density-operation`.
See also [WL] `eq:coupling-differences`.
-/

public section

open Finset Real

/-- Comparison of one forward step with a backward coupling sum, as in Supplement
`eq:first-comparison` and `eq:coupling-backward`. Both rows can be compared with trial
bounds at the same scale `M`. -/
private theorem le_mul_of_backward_sum {K n : ℕ} {e z m p u k : ℕ → ℝ}
    {E₀ Cδ g f δ M : ℝ} (hM : 1 ≤ M) (hE₀ : 0 ≤ E₀) (hCδ : 0 ≤ Cδ)
    (hg : 0 ≤ g) (hf : 0 ≤ f) (hu : ∀ j ∈ Ioc n K, 0 ≤ u j)
    (hk : ∀ j ≤ n, 0 ≤ k j) (hn : n < K)
    (he : ∀ j ≤ K, e j ≤ M * m j) (hz : ∀ j ∈ Ioc n K, z j ≤ M * p j)
    (hδ : |δ| ≤ Cδ * ∑ j ∈ Ioc n K, (E₀ * e j + u j * z j)) :
    (∑ j ∈ range (n + 1), k j * e j) + g * |δ| + f ≤
      M * ((∑ j ∈ range (n + 1), k j * m j) +
        g * (Cδ * ∑ j ∈ Ioc n K, (E₀ * m j + u j * p j)) + f) := by
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) (le_mul_of_one_le_left hf hM)
  · rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (he j (hjn.trans hn.le)) (hk j hjn)
  · rw [mul_left_comm M g, mul_left_comm M Cδ, mul_sum]
    refine mul_le_mul_of_nonneg_left (hδ.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j hj ↦ ?_) hCδ)) hg
    rw [mul_add, mul_left_comm M E₀, mul_left_comm M (u j)]
    exact add_le_add (mul_le_mul_of_nonneg_left (he j (mem_Ioc.mp hj).2) hE₀)
      (mul_le_mul_of_nonneg_left (hz j hj) (hu j hj))

/-- Sufficient numerical conditions for `hclose` and `hweight` of `uniform_comparison`
(Supplement `lem:young-constants`, `eq:coupling-smallness`). The three row bounds
control the contribution of the first family, the source plus the individual bounds
below `J`, and the contribution from later orders per unit of the second bound.

Given nonnegative `A` and `B`, take `E = 2 * A + 1` and then `Z = 2 + 4 * B * (1 + E)`.
Only after these choices does one need `η ≤ 1 / (4 * Z)`. -/
theorem uniform_comparison_weights {J K : ℕ} {A B E Z E₀ Cδ η w : ℝ}
    {P : ℕ → ℕ → ℝ} {m u g f zpol : ℕ → ℝ}
    (hA : 0 ≤ A) (hE : 2 * A + 1 ≤ E) (hZ : 2 + 4 * B * (1 + E) ≤ Z)
    (hη : η * Z ≤ 1 / 4) (hZ₀ : 0 ≤ Z) (hm : ∀ i ≤ K, 0 < m i)
    (hrow : ∀ n < K, (∑ j ∈ range (n + 1), P n j * m j) +
      g n * (Cδ * ∑ j ∈ Ioc n K, E₀ * m j) ≤ m (n + 1) / 4)
    (hold : ∀ n < K, g n * (Cδ * ∑ j ∈ Ioc n K with j < J, u j * zpol j) + f n ≤
      A * m (n + 1))
    (hlate : ∀ n < K, g n * (Cδ * ∑ j ∈ Ioc n K with J ≤ j, u j * w) ≤ η * m (n + 1)) :
    1 + 4 * (B * (1 + E) + η * Z) ≤ Z ∧
    ∀ n < K, (∑ j ∈ range (n + 1), P n j * (E * m j)) +
      g n * (Cδ * ∑ j ∈ Ioc n K, (E₀ * (E * m j) + u j * (if j < J then zpol j else Z * w))) +
      f n < E * m (n + 1) := by
  refine ⟨by linarith only [hZ, hη], ?_⟩
  intro n hn
  have hsplit : ∑ j ∈ Ioc n K, (E₀ * (E * m j) +
      u j * (if j < J then zpol j else Z * w)) =
      E * (∑ j ∈ Ioc n K, E₀ * m j) + (∑ j ∈ Ioc n K with j < J, u j * zpol j) +
        Z * (∑ j ∈ Ioc n K with J ≤ j, u j * w) := by
    rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases lt_or_ge j J with hj | hj
    · simp only [ite_eq_left hj, ite_eq_right (not_le.mpr hj)]
      ring
    · simp only [ite_eq_right (not_lt.mpr hj), ite_eq_left hj]
      ring
  have hscale : ∑ j ∈ range (n + 1), P n j * (E * m j) =
      E * ∑ j ∈ range (n + 1), P n j * m j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  rw [hsplit, hscale]
  have hEnn : 0 ≤ E := by linarith only [hA, hE]
  have hcost : E / 4 + A + η * Z < E := by linarith only [hA, hE, hη]
  linarith only [mul_le_mul_of_nonneg_left (hrow n hn) hEnn, hold n hn,
    mul_le_mul_of_nonneg_left (hlate n hn) hZ₀, mul_lt_mul_of_pos_right hcost (hm _ hn)]

/-- Forward system of Supplement `eq:first-comparison` and `eq:coupling-backward`.
The trial bound will replace the individual values of `zpol` from order `J` onwards. -/
structure ForwardComparison (J : ℕ) where
  /-- Last common order. -/
  K : ℕ
  /-- Errors of the first family. -/
  e : ℕ → ℝ
  /-- Weights for the first family, as in `eq:comparison-scales`. -/
  m : ℕ → ℝ
  /-- Forward kernel, including the step coefficient. -/
  P : ℕ → ℕ → ℝ
  /-- Coefficient of the coupling error. -/
  g : ℕ → ℝ
  /-- Differences of the inverse squared couplings. -/
  δ : ℕ → ℝ
  /-- Additive errors in the forward step. -/
  f : ℕ → ℝ
  /-- Weights of the second family in the backward sum. -/
  u : ℕ → ℝ
  /-- Second-family errors on the fixed polynomial tests. -/
  zpol : ℕ → ℝ
  /-- Coefficient of the first family in the backward sum. -/
  E₀ : ℝ
  /-- Overall coefficient in the backward sum. -/
  Cδ : ℝ
  /-- The trial weights are positive. -/
  m_pos : ∀ i ≤ K, 0 < m i
  /-- The first family contributes with a nonnegative coefficient. -/
  E₀_nonneg : 0 ≤ E₀
  /-- The backward coefficient is nonnegative. -/
  Cδ_nonneg : 0 ≤ Cδ
  /-- The second family contributes with nonnegative weights. -/
  u_nonneg : ∀ j ≤ K, 0 ≤ u j
  /-- The coupling coefficients are nonnegative. -/
  g_nonneg : ∀ n < K, 0 ≤ g n
  /-- The additive errors are nonnegative. -/
  f_nonneg : ∀ n < K, 0 ≤ f n
  /-- The forward kernel is nonnegative on the rows used. -/
  P_nonneg : ∀ n < K, ∀ j ≤ n, 0 ≤ P n j
  /-- The individual errors below the first retained order are nonnegative. -/
  zpol_nonneg : ∀ j < J, 0 ≤ zpol j
  /-- Supplement `eq:first-comparison`. -/
  step_le : ∀ n < K, e (n + 1) ≤ (∑ j ∈ range (n + 1), P n j * e j) + g n * |δ n| + f n
  /-- Supplement `eq:coupling-backward`. -/
  coupling_le : ∀ n < K, |δ n| ≤ Cδ * ∑ j ∈ Ioc n K, (E₀ * e j + u j * zpol j)

/-- Retained intervals of Supplement `lem:young-constants`. Each endpoint `j` has its own
recursion starting at `a j`, and the initial error has decayed to at most `w` by `j`. -/
structure EndpointComparison (J K : ℕ) (w : ℝ) where
  /-- Lower endpoint of the interval ending at each order. -/
  a : ℕ → ℕ
  /-- Errors along each interval, including earlier inputs. -/
  v : ℕ → ℕ → ℝ
  /-- Kernel on each interval, possibly including a point mass at a maximizing input. -/
  R : ℕ → ℕ → ℕ → ℝ
  /-- Additive errors in each step. -/
  F : ℕ → ℕ → ℝ
  /-- Geometric decay factor. -/
  r : ℝ
  /-- Common initial bound. -/
  D : ℝ
  /-- The unit of comparison is positive. -/
  w_pos : 0 < w
  /-- The decay factor is positive. -/
  r_pos : 0 < r
  /-- The decay factor is at most one. -/
  r_le_one : r ≤ 1
  /-- The initial bound is nonnegative. -/
  D_nonneg : 0 ≤ D
  /-- Individual bounds at and before the start of each interval. -/
  init_le : ∀ j ∈ Icc J K, ∀ i ≤ a j, v j i ≤ D
  /-- The geometric tail is within the comparison unit. -/
  tail_le : ∀ j ∈ Icc J K, D * r ^ (j - a j) ≤ w
  /-- The kernel is nonnegative on the rows used. -/
  R_nonneg : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j, ∀ i ≤ n, 0 ≤ R j n i
  /-- Weighted contraction from Supplement `lem:young-constants`. -/
  row_sum_le : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j,
    ∑ i ∈ range (n + 1), R j n i / r ^ (n + 1 - i) ≤ 3 / 4
  /-- One step on a retained interval, including the operation. -/
  retained_step_le : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j,
    v j (n + 1) ≤ (∑ i ∈ range (n + 1), R j n i * v j i) + F j n

variable {J K b₀ l N : ℕ} {E Z w B η S : ℝ}

/-- Strict trial inequality for Supplement `eq:first-comparison` after substituting
`eq:coupling-backward` with bounds `E * m` and `W`. See `uniform_comparison_weights`. -/
@[expose] def ForwardComparison.IsStrictBound (X : ForwardComparison J) (E W : ℝ) : Prop :=
  ∀ n < X.K, (∑ j ∈ range (n + 1), X.P n j * (E * X.m j)) +
    X.g n * (X.Cδ * ∑ j ∈ Ioc n X.K,
      (X.E₀ * (E * X.m j) + X.u j * (if j < J then X.zpol j else W))) +
    X.f n < E * X.m (n + 1)

/-- Supplement `eq:first-comparison` with feedback through `eq:coupling-backward`.
A factor `T ≥ 1` on the late errors costs at most the same factor on the first family. -/
theorem ForwardComparison.e_le_mul_of_zpol_le (X : ForwardComparison J) {W T : ℝ}
    (hE : 0 < E) (hW : 0 ≤ W) (he₀ : X.e 0 ≤ E * X.m 0)
    (hweight : X.IsStrictBound E W) (hT : 1 ≤ T)
    (hz : ∀ j ∈ Icc J X.K, X.zpol j ≤ T * W) :
    ∀ i ≤ X.K, X.e i ≤ T * E * X.m i := by
  have hmax : ∀ i ∈ Iic X.K, X.e i ≤ T * (E * X.m i) := by
    refine forall_le_mul_of_forall_lt_mul (fun i hi ↦ mul_pos hE (X.m_pos i (mem_Iic.mp hi))) ?_
    intro M hM he i hi
    have hM₁ := hT.trans_lt hM
    have hM₀ := zero_lt_one.trans hM₁
    cases i with
    | zero =>
      exact he₀.trans_lt (lt_mul_of_one_lt_left (mul_pos hE (X.m_pos 0 (Nat.zero_le _))) hM₁)
    | succ n =>
      have hn : n < X.K := mem_Iic.mp hi
      apply (X.step_le n hn).trans_lt
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (hweight n hn) hM₀)
      refine le_mul_of_backward_sum hM₁.le X.E₀_nonneg X.Cδ_nonneg
        (X.g_nonneg n hn) (X.f_nonneg n hn) (fun j hj ↦ X.u_nonneg j (mem_Ioc.mp hj).2)
        (X.P_nonneg n hn) hn (fun j hj ↦ he j (mem_Iic.mpr hj)) ?_ (X.coupling_le n hn)
      intro j hj
      split_ifs with hjJ
      · exact le_mul_of_one_le_left (X.zpol_nonneg j hjJ) hM₁.le
      · exact (hz j (mem_Icc.mpr ⟨le_of_not_gt hjJ, (mem_Ioc.mp hj).2⟩)).trans (by gcongr)
  intro i hi
  rw [mul_assoc]
  exact hmax i (mem_Iic.mpr hi)

/-- The endpoint maximum argument of Supplement `lem:young-constants`. For a trial bound
scaled up by `T > 1`, the additive errors may scale by `T`, but the initial error still
costs only `w`. This gives a strict improvement even at equality in `hclose`. -/
theorem EndpointComparison.endpoint_le_mul (Y : EndpointComparison J K w) {C : ℝ}
    (hZ : 0 < Z) (hC : 0 ≤ C) (hclose : 1 + 4 * C ≤ Z)
    (hF : ∀ T > 1, (∀ j ∈ Icc J K, Y.v j j ≤ T * (Z * w)) →
      ∀ j ∈ Icc J K, ∀ n ∈ Ico (Y.a j) j, Y.F j n ≤ T * C * w) :
    ∀ j ∈ Icc J K, Y.v j j ≤ Z * w := by
  have hw := Y.w_pos
  suffices ∀ j ∈ Icc J K, Y.v j j ≤ 1 * (Z * w) by simpa using this
  refine forall_le_mul_of_forall_lt_mul (x := fun j ↦ Y.v j j) (m := fun _ ↦ Z * w)
    (fun _ _ ↦ mul_pos hZ hw) ?_
  intro T hT hv j hj
  have hT₀ := zero_lt_one.trans hT
  have hbound : Y.v j j ≤ 4 * (T * C * w) + Y.D * Y.r ^ (j - Y.a j) := by
    refine le_add_geometric_of_sum_le (k := Y.R j) (c := 3 / 4) Y.r_pos Y.r_le_one
      (by positivity) Y.D_nonneg (by norm_num) (Y.init_le j hj) (Y.R_nonneg j hj)
      (Y.row_sum_le j hj) ?_
    intro n hn
    apply (Y.retained_step_le j hj n hn).trans
    apply add_le_add_right
    linarith only [hF T hT hv j hj n hn]
  refine lt_of_le_of_lt (hbound.trans (add_le_add_right (Y.tail_le j hj) _)) ?_
  linarith only [mul_lt_mul_of_pos_right hT hw, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hclose hT₀.le) hw.le]

/-- Pass an endpoint bound to the two kinds of tests in Supplement `lem:young-constants`. -/
private theorem le_of_endpoint_le {zpol zMinus z : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {W : ℝ}
    (hJ : J ≤ b₀)
    (hcover : ∀ j ∈ Icc J K, zpol j ≤ v j j ∧ (b₀ ≤ j → max (zMinus j) (z j) ≤ v j j))
    (hv : ∀ j ∈ Icc J K, v j j ≤ W) :
    (∀ j ∈ Icc J K, zpol j ≤ W) ∧ (∀ j ∈ Icc b₀ K, max (zMinus j) (z j) ≤ W) := by
  refine ⟨fun j hj ↦ (hcover j hj).1.trans (hv j hj), ?_⟩
  intro j hj
  have hj' := Icc_subset_Icc_left hJ hj
  exact ((hcover j hj').2 (mem_Icc.mp hj).1).trans (hv j hj')

/-- The unweighted estimate from any birth in Supplement `lem:young-constants`.
This is the per-birth form of `discrete_gronwall_const_of_le_Ico`. A common bound on the
sum of the growth rates gives linear growth in the age for every birth `b`. -/
theorem le_mul_exp_of_birth_recursion {d : ℕ → ℕ → ℝ} {s : ℕ → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hs : ∀ n ∈ Ico l N, 0 ≤ s n) (hS : ∑ n ∈ Ico l N, s n ≤ S)
    (hd : ∀ b ∈ Icc l N, d b b ≤ D ∧
      ∀ i ∈ Ico b N, d b (i + 1) ≤ (1 + s i) * d b i + D) :
    ∀ b i, l ≤ b → b ≤ i → i ≤ N → d b i ≤ exp S * (1 + (i - b : ℕ)) * D := by
  intro b i hb hi hiN
  obtain ⟨h₀, hinc⟩ := hd b (mem_Icc.mpr ⟨hb, hi.trans hiN⟩)
  exact discrete_gronwall_const_of_le_Ico hD hs hS hb hi hiN h₀ hinc

/-- **Uniform comparison on retained intervals**, the sequence argument of Supplement
`lem:young-constants`. The forward system and the endpoint recursions are coupled via
`hcover` and the additive errors `hopF` under trial bounds `U, V`. These errors include
the boundary sum and the birth-weighted errors. The unweighted recursion `hopD` is
needed only at the final bounds. See `uniform_comparison_weights` for the numerical tests
`hweight` and `hclose` from `eq:coupling-smallness`. -/
theorem uniform_comparison (X : ForwardComparison J) (Y : EndpointComparison J X.K w)
    {z zMinus s : ℕ → ℝ} {d : ℕ → ℕ → ℝ}
    (hJ : J ≤ b₀) (hE : 0 < E) (hZ : 0 < Z) (he₀ : X.e 0 ≤ E * X.m 0)
    (hweight : X.IsStrictBound E (Z * w))
    (hcover : ∀ j ∈ Icc J X.K, X.zpol j ≤ Y.v j j ∧
      (b₀ ≤ j → max (zMinus j) (z j) ≤ Y.v j j))
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hclose : 1 + 4 * (B * (1 + E) + η * Z) ≤ Z)
    (hs : ∀ n ∈ Ico l N, 0 ≤ s n) (hS : ∑ n ∈ Ico l N, s n ≤ S)
    (hopF : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (∀ i ≤ X.K, X.e i ≤ U * X.m i) →
      (∀ j ∈ Icc J X.K, X.zpol j ≤ V * w) → (∀ j ∈ Icc b₀ X.K, max (zMinus j) (z j) ≤ V * w) →
      ∀ j ∈ Icc J X.K, ∀ n ∈ Ico (Y.a j) j, Y.F j n ≤ (B * (1 + U) + η * V) * w)
    (hopD : (∀ i ≤ X.K, X.e i ≤ E * X.m i) → (∀ j ∈ Icc J X.K, X.zpol j ≤ Z * w) →
      (∀ j ∈ Icc b₀ X.K, max (zMinus j) (z j) ≤ Z * w) →
      ∀ b ∈ Icc l N, d b b ≤ B * (1 + E + Z) * w ∧
        ∀ i ∈ Ico b N, d b (i + 1) ≤ (1 + s i) * d b i + B * (1 + E + Z) * w) :
    (∀ i ≤ X.K, X.e i ≤ E * X.m i) ∧
    (∀ j ∈ Icc J X.K, X.zpol j ≤ Z * w) ∧
    (∀ i ∈ Icc b₀ X.K, max (zMinus i) (z i) ≤ Z * w) ∧
    ∀ b i, l ≤ b → b ≤ i → i ≤ N →
      d b i ≤ exp S * B * (1 + E + Z) * (1 + (i - b : ℕ)) * w := by
  have hw := Y.w_pos
  have first {T : ℝ} := X.e_le_mul_of_zpol_le (T := T) hE (by positivity) he₀ hweight
  have hend := Y.endpoint_le_mul hZ (by positivity) hclose fun T hT hv j hj n hn ↦ by
    obtain ⟨hp, hz⟩ := le_of_endpoint_le hJ hcover hv
    have he := first hT.le hp
    have hT₀ := zero_lt_one.trans hT
    simp only [← mul_assoc] at hp hz
    apply (hopF _ _ (by positivity) (by positivity) he hp hz j hj n hn).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hT.le hB]) hw.le
  obtain ⟨hp, hz⟩ := le_of_endpoint_le hJ hcover hend
  have he : ∀ i ≤ X.K, X.e i ≤ E * X.m i := by simpa using first le_rfl (by simpa using hp)
  have hd := le_mul_exp_of_birth_recursion (by positivity) hs hS (hopD he hp hz)
  exact ⟨he, hp, hz, fun b i hb hi hiN ↦ (hd b i hb hi hiN).trans_eq (by ring)⟩
