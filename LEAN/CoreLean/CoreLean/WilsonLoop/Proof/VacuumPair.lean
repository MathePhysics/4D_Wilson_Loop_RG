module

public import CoreLean.WilsonLoop.Cluster.RootMatch
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Complex.ExpMulProd

/-!
# The vacuum factor of a marked polymer on two tori — [WL] `eq:vacuum-factor-pair`

The number `e^{-Ψ⁰_∘(M)}` of a marked polymer `M` contains the sum `Ψ⁰_∘(M)` over all clusters of
vacuum polymers incompatible with `M`. On two tori the clusters which embed in the smaller one
have equal weights and cancel in the difference of the two sums. The others are large, and their
exponential weight makes the two tails small. This file bounds the pair of exponentials in the
norm `N` of `eq:pair-norm`, for two arbitrary families of complex numbers with such a matching.

## Main definitions

* `CoreLean.WilsonLoop.ClusterGas.ofWeight x`: the gas with one position, at which every cluster
  sits, and weights `x`. Its density is `∑' i, x i`.

## Main statements

* `norm_tsum_sub_tsum_le_of_matched`: two weighted sums which agree on matched indices differ by
  at most `e^{-R} (B + B')` if the unmatched nonzero terms have cost at least `R`.
* `pairNorm_exp_neg_le_of_matched_sums`: `eq:vacuum-factor-pair` for matched families, with both
  of its inequalities.

## Implementation notes

In the application the indices are the clusters incompatible with `M` and with its lift,
`u = ι_{T,k+1}/(16M)` and `B = c #(M)`. The weighted sums (expected from Core
`lem:fluctuation-kp`(iv)), the equal weights of the clusters which embed (expected from
`lem:action-two-tori`) and the cost `2u = ι_{T,k+1}/(8M)` of the others (expected from
`lem:torus-condition`) are hypotheses here.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:pair-norm`,
  `lem:pair-norm`, `prop:torus-consistency`(iii), `eq:vacuum-factor-pair`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {K K' E : Type*} [NormedAddCommGroup E]

namespace ClusterGas

/-- The gas with weights `x` in which every cluster has the same single position. Its density is
the sum of the weights, so that the comparison of densities applies to plain sums. -/
@[simps]
def ofWeight (x : K → E) : ClusterGas K Unit E where
  positions _ := {()}
  weight := x

/-- The rooted norms of `ofWeight x` are the norms of the weights. -/
@[simp] lemma rootNorm_ofWeight (x : K → E) (b : Unit) (i : K) :
    (ofWeight x).rootNorm b i = ‖x i‖ :=
  rootNorm_of_mem _ (by simp)

/-- The density of `ofWeight x` is the sum of the weights. -/
@[simp] lemma density_ofWeight [NormedSpace ℝ E] (x : K → E) (b : Unit) :
    (ofWeight x).density b = ∑' i, x i :=
  tsum_congr fun i ↦ by simp [densityTerm_of_mem]

/-- A root bound of `ofWeight x` is a bound on one weighted sum. -/
lemma rootBounded_ofWeight {x : K → E} {D : K → ℝ} {B : ℝ}
    (h : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z) :
    (ofWeight x).RootBounded D B := by
  obtain ⟨z, hz, hs⟩ := h
  intro b
  simpa only [rootNorm_ofWeight] using ⟨hs.summable, hs.tsum_eq.trans_le hz⟩

end ClusterGas

/-- **Two sums which agree on matched indices** (in the proof of [WL] `eq:vacuum-factor-pair`): if
the unmatched nonzero terms have cost at least `R`, and the norms weighted by the exponential of
the cost have sums at most `B` and `B'`, then the sums differ by at most `e^{-R} (B + B')`. -/
theorem norm_tsum_sub_tsum_le_of_matched [NormedSpace ℝ E] [CompleteSpace E]
    (x : K → E) (y : K' → E) {A : Set K} {A' : Set K'} (e : A ≃ A')
    (he : ∀ i : A, x i = y (e i)) {D : K → ℝ} {D' : K' → ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D')
    {B B' R : ℝ}
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z)
    (hy : ∃ z ≤ B', HasSum (fun i ↦ ‖y i‖ * Real.exp (D' i)) z)
    (hl : ∀ i ∉ A, x i ≠ 0 → R ≤ D i) (hr : ∀ i ∉ A', y i ≠ 0 → R ≤ D' i) :
    ‖∑' i, x i - ∑' i, y i‖ ≤ Real.exp (-R) * (B + B') := by
  have m : (ClusterGas.ofWeight x).RootMatch (ClusterGas.ofWeight y) () () D D' R 0 :=
    .ofWeightEq e (by simp) (by simp) (by simp) he (fun i hi _ ↦ hl i hi) (fun i hi _ ↦ hr i hi)
  simpa using m.norm_density_sub_le hD hD' (ClusterGas.rootBounded_ofWeight hx)
    (ClusterGas.rootBounded_ofWeight hy)

/-- A sum of complex numbers whose weighted norms have sum at most `B` has `-Re ≤ B`
(the bound `|Ψ⁰_∘(M)| ≤ c #(M)` in the proof of [WL] `eq:vacuum-factor-pair`). -/
theorem re_neg_tsum_le_of_weighted_sum {x : K → ℂ} {D : K → ℝ} (hD : 0 ≤ D) {B : ℝ}
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z) : (-∑' i, x i).re ≤ B := by
  have h := (ClusterGas.rootBounded_ofWeight hx).norm_density_le hD ()
  rw [ClusterGas.density_ofWeight, ← norm_neg] at h
  exact (Complex.re_le_norm _).trans h

/-- **The vacuum factor in the norm of a pair** ([WL] `eq:vacuum-factor-pair`, both inequalities,
for abstract families): let `x` and `y` agree on matched indices, let the unmatched nonzero terms
have cost at least `2u`, and let the norms weighted by the exponential of the cost have sums at
most `B`. Then the exponentials of the negative sums satisfy
`N(e^{-Σx}, e^{-Σy}) ≤ e^B (1 + 2B e^{-u}) ≤ e^{2B}`, where `N` has the weight `e^u` on the
difference and `2e^{-u} ≤ 1`.

The matching, the cost of the unmatched terms and the two weighted sums are assumed here (expected
from `lem:action-two-tori`, `lem:torus-condition` and Core `lem:fluctuation-kp`(iv)). -/
theorem pairNorm_exp_neg_le_of_matched_sums
    {K K' : Type*} (x : K → ℂ) (y : K' → ℂ) {A : Set K} {A' : Set K'}
    (e : A ≃ A') (he : ∀ i : A, x i = y (e i))
    {D : K → ℝ} {D' : K' → ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D')
    {B u : ℝ} (hu : 2 * Real.exp (-u) ≤ 1)
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z)
    (hy : ∃ z ≤ B, HasSum (fun i ↦ ‖y i‖ * Real.exp (D' i)) z)
    (hl : ∀ i ∉ A, x i ≠ 0 → 2 * u ≤ D i)
    (hr : ∀ i ∉ A', y i ≠ 0 → 2 * u ≤ D' i) :
    pairNorm ℂ (.mk (Real.exp u) (Real.exp_pos _).le)
      (Complex.exp (-(∑' i, x i)), Complex.exp (-(∑' i, y i))) ≤
      Real.exp B * (1 + 2 * B * Real.exp (-u)) ∧
    Real.exp B * (1 + 2 * B * Real.exp (-u)) ≤ Real.exp (2 * B) := by
  have hB : 0 ≤ B := by
    obtain ⟨z, hz, hs⟩ := hx
    exact (hs.nonneg fun i ↦ by positivity).trans hz
  have hxB := re_neg_tsum_le_of_weighted_sum hD hx
  have hyB := re_neg_tsum_le_of_weighted_sum hD' hy
  have hsub : ‖-∑' i, x i - -∑' i, y i‖ ≤ Real.exp (-(2 * u)) * (B + B) := by
    rw [neg_sub_neg, norm_sub_rev]
    exact norm_tsum_sub_tsum_le_of_matched x y e he hD hD' hx hy hl hr
  have hexp : Real.exp u * Real.exp (-(2 * u)) = Real.exp (-u) := by
    rw [← Real.exp_add]
    ring_nf
  constructor
  · rw [pairNorm_apply, NNReal.coe_mk, Complex.norm_exp, Complex.norm_exp]
    calc max (Real.exp (-∑' i, x i).re) (Real.exp (-∑' i, y i).re) +
          Real.exp u * ‖Complex.exp (-∑' i, x i) - Complex.exp (-∑' i, y i)‖
        ≤ Real.exp B + Real.exp u * (Real.exp B * (Real.exp (-(2 * u)) * (B + B))) := by
          gcongr
          · exact max_le (Real.exp_le_exp.2 hxB) (Real.exp_le_exp.2 hyB)
          · exact (Complex.norm_exp_sub_exp_le_of_re_le hxB hyB).trans (by gcongr)
      _ = Real.exp B * (1 + 2 * B * (Real.exp u * Real.exp (-(2 * u)))) := by ring
      _ = Real.exp B * (1 + 2 * B * Real.exp (-u)) := by rw [hexp]
  · calc Real.exp B * (1 + 2 * B * Real.exp (-u))
        ≤ Real.exp B * Real.exp B := by
          gcongr
          nlinarith [Real.add_one_le_exp B, mul_le_mul_of_nonneg_left hu hB]
      _ = Real.exp (2 * B) := by rw [← Real.exp_add, two_mul]

end CoreLean.WilsonLoop
