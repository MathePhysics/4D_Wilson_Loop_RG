module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.OneChange
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.PairedMultilinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Sums over compatible families with one changed member — Supplement `eq:attached-distance`

The attached groups of a term form a compatible family `s`, and the weights of the groups multiply.
For two runs with weights `a_i` and `b_i` the Supplement bounds the sum over the families of the
larger product (`eq:joint-mass`), and the sum of the differences by assigning each difference to one
member (`eq:attached-distance`): multiply the bound `d_i` of the change at a member by a variable
`z`, and bound the coefficient of `z` by the positive sum with the weights `m_i + z d_i`, divided
by `z`.

## Main statements

* `Finset.sum_max_prod_le`: the larger product is at most the sum of the two.
* `Finset.sum_sum_mul_prod_erase_le`: the sum with one changed member, and
  `Finset.sum_sum_mul_prod_erase_le_mul_sum` after assigning each change to its first order.
* `norm_prod_sub_prod_le_integral`, `Finset.sum_norm_prod_sub_prod_le`: the difference of two
  products through the weights `(1 - t) a_i + t b_i`.
* `sum_pairedDist_multilinear_le`: the sum over the families of the interpolation distances of
  their tensors.

## Implementation notes

The compatible families are an arbitrary finite set `T` of finite sets of members.

The estimates do not bound the sums with a common bound `m_i` of the two runs, or with the weights
`(1 - t) a_i + t b_i`, by those of the two runs. If both weights of a group are at most the products
of those of its constituents, then so is their maximum, with the maxima of the weights of the
constituents. This fails for `(1 - t) a_i + t b_i` when a group has two constituents or more: for
weights `1, 1` in one run and `0, 0` in the other, `1 - t` exceeds `(1 - t) ^ 2`. Hence
`Finset.sum_norm_prod_sub_prod_le_of_max` has its hypothesis for the larger weights.

## References

Supplement, `eq:joint-mass`, `eq:attached-distance`, `eq:carry-bound`, `eq:interpolation-distance`.
-/

public section

open Finset intervalIntegral

open scoped ENNReal

variable {ι : Type*}

/-- **The larger of the two products** (Supplement `eq:joint-mass`), summed over the families, is at
most the sum of the two sums. Given `eq:carry-bound` in each run this is the factor two there. -/
theorem Finset.sum_max_prod_le (T : Finset (Finset ι)) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    ∑ s ∈ T, max (∏ i ∈ s, a i) (∏ i ∈ s, b i) ≤ ∑ s ∈ T, ∏ i ∈ s, a i + ∑ s ∈ T, ∏ i ∈ s, b i := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun s _ ↦
    max_le_add_of_nonneg (prod_nonneg fun i _ ↦ ha i) (prod_nonneg fun i _ ↦ hb i)

section OneChange

variable [DecidableEq ι] {m d : ι → ℝ} {z : ℝ}

/-- **The sum with one changed member** (Supplement, "Assignment of a difference" in the proof of
`eq:attached-distance`): the coefficient of `z` in the sum of the products `∏ (m_i + z d_i)` is at
most this sum at any `z > 0`, divided by `z`. -/
theorem Finset.sum_sum_mul_prod_erase_le (T : Finset (Finset ι)) (hz : 0 < z)
    (hm : ∀ i, 0 ≤ m i) (hd : ∀ i, 0 ≤ d i) :
    ∑ s ∈ T, ∑ i ∈ s, d i * ∏ j ∈ s.erase i, m j ≤ z⁻¹ * ∑ s ∈ T, ∏ i ∈ s, (m i + z * d i) := by
  rw [mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  rw [le_inv_mul_iff₀ hz]
  exact (le_add_of_nonneg_left (prod_nonneg fun i _ ↦ hm i)).trans
    (s.prod_add_mul_sum_mul_prod_erase_le hz.le (fun i _ ↦ hm i) fun i _ ↦ hd i)

/-- **Assignment of a difference to its first order** (Supplement, the proof of
`eq:attached-distance`): if the change at a member is at most `∑ k, U_k t_{k,i}`, with `k` the order
at which it first occurs, and the positive sums with the weights `m_i + z t_{k,i}` are at most `Z`,
the sum with one changed member is at most `z⁻¹ Z ∑ k, U_k`. The bound `Z` is assumed here (expected
from the argument of `eq:carry-bound`, applied to the weights `m_i`, with a change of the order `k`
divided by `U_k`; if `m_i` bounds both runs this is not the bound of `eq:joint-mass`). -/
theorem Finset.sum_sum_mul_prod_erase_le_mul_sum {κ : Type*} (T : Finset (Finset ι))
    (K : Finset κ) {U : κ → ℝ} {t : κ → ι → ℝ} {Z : ℝ} (hz : 0 < z) (hm : ∀ i, 0 ≤ m i)
    (hU : ∀ k ∈ K, 0 ≤ U k) (ht : ∀ k ∈ K, ∀ i, 0 ≤ t k i) (hd : ∀ i, d i ≤ ∑ k ∈ K, U k * t k i)
    (hZ : ∀ k ∈ K, ∑ s ∈ T, ∏ i ∈ s, (m i + z * t k i) ≤ Z) :
    ∑ s ∈ T, ∑ i ∈ s, d i * ∏ j ∈ s.erase i, m j ≤ z⁻¹ * Z * ∑ k ∈ K, U k := by
  calc ∑ s ∈ T, ∑ i ∈ s, d i * ∏ j ∈ s.erase i, m j
      ≤ ∑ s ∈ T, ∑ i ∈ s, (∑ k ∈ K, U k * t k i) * ∏ j ∈ s.erase i, m j := by
        gcongr with s _ i _
        · exact prod_nonneg fun j _ ↦ hm j
        · exact hd i
    _ = ∑ k ∈ K, U k * ∑ s ∈ T, ∑ i ∈ s, t k i * ∏ j ∈ s.erase i, m j := by
        simp only [sum_mul, mul_sum, mul_assoc]
        rw [sum_comm (s := K)]
        exact sum_congr rfl fun s _ ↦ sum_comm
    _ ≤ ∑ k ∈ K, U k * (z⁻¹ * Z) := by
        refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hU k hk)
        exact (T.sum_sum_mul_prod_erase_le hz hm (ht k hk)).trans
          (mul_le_mul_of_nonneg_left (hZ k hk) (inv_nonneg.2 hz.le))
    _ = _ := by rw [← sum_mul, mul_comm]

end OneChange

section Interpolation

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [NormedAlgebra ℝ R]
  {x y : ι → R} {a b : ι → ℝ}

/-- **The difference of two products along the segment between the factors**: the weights of the
unchanged factors are the convex combinations `(1 - t) a_j + t b_j` of their two bounds, and not
the larger of the two. -/
theorem norm_prod_sub_prod_le_integral [CompleteSpace R] [DecidableEq ι] (s : Finset ι)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ a i) (hy : ∀ i ∈ s, ‖y i‖ ≤ b i) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤
      ∫ t in (0 : ℝ)..1, ∑ i ∈ s, ‖x i - y i‖ * ∏ j ∈ s.erase i, ((1 - t) * a j + t * b j) := by
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ∏ i ∈ s, (x i + t • (y i - x i)))
      (∑ i ∈ s, (∏ j ∈ s.erase i, (x j + t • (y j - x j))) • (y i - x i)) t := by
    refine HasDerivAt.fun_finsetProd fun i _ ↦ ?_
    simpa using ((hasDerivAt_id t).smul_const (y i - x i)).const_add (x i)
  have hcont : Continuous fun t : ℝ ↦
      ∑ i ∈ s, (∏ j ∈ s.erase i, (x j + t • (y j - x j))) • (y i - x i) := by fun_prop
  have hFTC := integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) (hcont.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at hFTC
  rw [norm_sub_rev, ← hFTC]
  refine norm_integral_le_of_norm_le zero_le_one (.of_forall fun t ht ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  refine norm_sum_le_of_le s fun i _ ↦ ?_
  rw [smul_eq_mul, mul_comm, norm_sub_rev (x i)]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (Finset.norm_prod_le _ _).trans (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_)
  have hj := mem_of_mem_erase hj
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  calc ‖x j + t • (y j - x j)‖ = ‖(1 - t) • x j + t • y j‖ := by
        congr 1
        module
    _ ≤ (1 - t) * ‖x j‖ + t * ‖y j‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg ht.1.le]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx j hj) h1)
        (mul_le_mul_of_nonneg_left (hy j hj) ht.1.le)

variable [CompleteSpace R] {z Z : ℝ}

/-- **The sum over the families of the differences of the products** of two runs (the scalar form of
Supplement `eq:attached-distance`). The bound `Z` of the positive sums with the weights
`(1 - t) a_i + t b_i`, increased by `z` times the change, is assumed here. -/
theorem Finset.sum_norm_prod_sub_prod_le (T : Finset (Finset ι)) (hz : 0 < z)
    (hx : ∀ i, ‖x i‖ ≤ a i) (hy : ∀ i, ‖y i‖ ≤ b i)
    (hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ s ∈ T, ∏ i ∈ s, ((1 - t) * a i + t * b i + z * ‖x i - y i‖) ≤ Z) :
    ∑ s ∈ T, ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ z⁻¹ * Z := by
  classical
  have ha (i) : 0 ≤ a i := (norm_nonneg _).trans (hx i)
  have hb (i) : 0 ≤ b i := (norm_nonneg _).trans (hy i)
  have hint (s : Finset ι) : IntervalIntegrable (fun t : ℝ ↦
      ∑ i ∈ s, ‖x i - y i‖ * ∏ j ∈ s.erase i, ((1 - t) * a j + t * b j)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  calc ∑ s ∈ T, ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖
      ≤ ∫ t in (0 : ℝ)..1, ∑ s ∈ T,
          ∑ i ∈ s, ‖x i - y i‖ * ∏ j ∈ s.erase i, ((1 - t) * a j + t * b j) := by
        rw [integral_finsetSum fun s _ ↦ hint s]
        exact sum_le_sum fun s _ ↦
          norm_prod_sub_prod_le_integral s (fun i _ ↦ hx i) fun i _ ↦ hy i
    _ ≤ ∫ _ in (0 : ℝ)..1, z⁻¹ * Z := by
        refine integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) 0 1)
          intervalIntegrable_const fun t ht ↦ ?_
        refine (T.sum_sum_mul_prod_erase_le hz (fun i ↦ ?_) fun i ↦ norm_nonneg _).trans
          (mul_le_mul_of_nonneg_left (hZ t ht) (inv_nonneg.2 hz.le))
        exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (ha i)) (mul_nonneg ht.1 (hb i))
    _ = z⁻¹ * Z := by simp

/-- `Finset.sum_norm_prod_sub_prod_le` with the larger of the two weights of each member, which
passes to groups with several constituents. The bound `Z` is assumed here. It is not that of
Supplement `eq:joint-mass`, which bounds the sum of the larger products only. -/
theorem Finset.sum_norm_prod_sub_prod_le_of_max (T : Finset (Finset ι)) (hz : 0 < z)
    (hx : ∀ i, ‖x i‖ ≤ a i) (hy : ∀ i, ‖y i‖ ≤ b i)
    (hZ : ∑ s ∈ T, ∏ i ∈ s, (max (a i) (b i) + z * ‖x i - y i‖) ≤ Z) :
    ∑ s ∈ T, ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ z⁻¹ * Z := by
  refine T.sum_norm_prod_sub_prod_le hz hx hy fun t ht ↦ le_trans ?_ hZ
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have ha (i) : 0 ≤ a i := (norm_nonneg _).trans (hx i)
  have hb (i) : 0 ≤ b i := (norm_nonneg _).trans (hy i)
  refine sum_le_sum fun s _ ↦ prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · exact add_nonneg (add_nonneg (mul_nonneg h1 (ha i)) (mul_nonneg ht.1 (hb i)))
      (mul_nonneg hz.le (norm_nonneg _))
  · refine add_le_add_left ?_ _
    exact Convex.combo_le_max (a i) (b i) h1 ht.1 (by ring)

end Interpolation

section PairedDist

variable [DecidableEq ι] {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : ι → Type*}
  {G P : Finset ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace 𝕜 (G s)]

/-- **The distances of the tensors of the families** (Supplement `eq:attached-distance`), reduced to
the sum with one changed member. The tests `P s`, the real paired readings and the approximants
depend on the family `s`. The bounds `m_i` of the readings of a member, in both runs, and `d_i` of
their distances do not. Together with `Finset.sum_sum_mul_prod_erase_le_mul_sum` this gives
`e z⁻¹ Z ∑ U_k`. The bound `Z` is assumed there (expected from the argument of `eq:carry-bound`,
applied to the weights `m_i`; since `m_i` bounds both runs this is not the bound of
`eq:joint-mass`). -/
theorem sum_pairedDist_multilinear_le (T : Finset (Finset ι))
    {V : ∀ (s : Finset ι) (i : s), Submodule 𝕜 (lp (fun _ : P s ↦ E i) ∞)}
    {W : ∀ s, Submodule 𝕜 (lp (fun _ : P s ↦ G s) ∞)} {Q : ∀ s, Set (P s × P s)} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (Φ : ∀ s : Finset ι, ContinuousMultilinearMap 𝕜 (fun i : s ↦ E i) (G s))
    (hΦ : ∀ s ∈ T, ‖Φ s‖ ≤ 1)
    (hW : ∀ s ∈ T, ∀ b : ∀ i : s, V s i,
      ∃ w ∈ W s, ∀ p, w p = Φ s fun i ↦ (b i : lp (fun _ : P s ↦ E i) ∞) p)
    (f : ∀ (s : Finset ι) (i : s), V s i) (F : ∀ s, W s)
    (hF : ∀ s ∈ T, ∀ p, (F s : lp (fun _ : P s ↦ G s) ∞) p =
      Φ s fun i ↦ (f s i : lp (fun _ : P s ↦ E i) ∞) p)
    {m d : ι → ℝ} (hf : ∀ s ∈ T, ∀ i : s, ‖f s i‖ ≤ m i)
    (hd : ∀ s ∈ T, ∀ i : s, pairedDist (V s i) (Q s) θ (f s i) ≤ d i) :
    ∑ s ∈ T, pairedDist (W s) (Q s) θ (F s) ≤
      Real.exp 1 * ∑ s ∈ T, ∑ i ∈ s, d i * ∏ j ∈ s.erase i, m j := by
  rw [mul_sum]
  refine sum_le_sum fun s hs ↦ ?_
  have hm (i) (hi : i ∈ s) : 0 ≤ m i := (norm_nonneg _).trans (hf s hs ⟨i, hi⟩)
  have hd₀ (i) (hi : i ∈ s) : 0 ≤ d i := (pairedDist_nonneg _).trans (hd s hs ⟨i, hi⟩)
  have hS : 0 ≤ ∑ i : s, pairedDist (V s i) (Q s) θ (f s i) / m i := sum_nonneg fun i _ ↦
    div_nonneg (pairedDist_nonneg _) (hm i i.2)
  have hP : 0 ≤ ∏ i ∈ s, m i := prod_nonneg hm
  refine (pairedDist_multilinear_le (Φ s) hθ (hW s hs) (f s) (hf s hs) (F s) (hF s hs)).trans ?_
  rw [prod_coe_sort s m, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
  refine (mul_le_of_le_one_left (mul_nonneg hP hS) (hΦ s hs)).trans ?_
  calc (∏ i ∈ s, m i) * ∑ i : s, pairedDist (V s i) (Q s) θ (f s i) / m i
      ≤ (∏ i ∈ s, m i) * ∑ i : s, d i / m i := by
        gcongr with i _
        · exact hm i i.2
        · exact hd s hs i
    _ = ∑ i ∈ s, (∏ j ∈ s, m j) * (d i / m i) := by
        rw [mul_sum, sum_coe_sort s fun i ↦ (∏ j ∈ s, m j) * (d i / m i)]
    _ ≤ _ := by
        refine sum_le_sum fun i hi ↦ ?_
        have hE : 0 ≤ ∏ j ∈ s.erase i, m j :=
          prod_nonneg fun j hj ↦ hm j (mem_of_mem_erase hj)
        rw [← mul_prod_erase s m hi]
        rcases (hm i hi).eq_or_lt with h | h
        · simpa [← h] using mul_nonneg (hd₀ i hi) hE
        · exact le_of_eq (by field_simp)

end PairedDist
