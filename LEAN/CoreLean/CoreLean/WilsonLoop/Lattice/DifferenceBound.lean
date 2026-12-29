module

public import CoreLean.CovariantDifferenceBounds
public import CoreLean.LatticeKappa

/-!
# The covariant differences are bounded by the values

The covariant differences of `def:differences` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) with a background `U` with values in the group are, up
to the factor `a⁻¹`, differences of transported values, and the transport `Ad_U` preserves the
norm.  So `‖a‖` times each difference is at most the sum of the norms of the values which it reads.
In the units of the spacing of the lattice itself this bounds every difference by the values near
the point.

## Main statements

* `CoreLean.LatticeKappa.IsGField.norm_mul_norm_Dfw_le`, `….norm_mul_norm_Dbw_le`: the forward and
  the backward difference.
* `CoreLean.LatticeKappa.IsGField.norm_mul_norm_D1_le`, `….norm_mul_norm_Ds2_le`,
  `….norm_mul_norm_Lap_le`: the differences `D_U A`, `D^*_U F` and the covariant Laplacian.

## Implementation notes

The bounds for a transport which multiplies the norms by at most `C`
(`CoreLean.norm_mul_norm_Dfw_le_of_norm_Ad_le`, `CoreLean.norm_mul_norm_Dbw_le_of_norm_Ad_le`) are
upstream's, in `CoreLean/CovariantDifferenceBounds.lean`.

Upstream has the case `C = 2` of the first two bounds, for a transport near the group
(`CoreLean.norm_a_dfw_le`, `CoreLean.norm_a_dbw_le` in `CoreLean/VertexAlgebra.lean`, and
`CoreLean.norm_dbw_le` in `CoreLean/CurrentRemainder.lean`, without the factor `‖a‖`).  Those
files cannot import this one; the bounds here are stated for every `C`, so that they contain both
cases.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace LatticeKappa.IsGField

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {U : Config N n} {a : ℂ}

omit [NeZero n] in
/-- `|a (D_{U,μ} f)(x)| ≤ |f(x + e_μ)| + |f(x)|`. -/
theorem norm_mul_norm_Dfw_le (hU : IsGField G U) (ha : a ≠ 0) (μ : Fin 4) (f : Form0 N n)
    (x : Site n) : ‖a‖ * ‖Dfw a U μ f x‖ ≤ ‖f (x + unit n μ)‖ + ‖f x‖ := by
  simpa only [one_mul] using norm_mul_norm_Dfw_le_of_norm_Ad_le ha
    (fun Z ↦ (GaugeGroup.opNorm_Ad (hU μ x) Z).trans_le (one_mul _).ge) f

/-- `|a (D^*_{U,μ} f)(x)| ≤ |f(x - e_μ)| + |f(x)|`. -/
theorem norm_mul_norm_Dbw_le (hU : IsGField G U) (ha : a ≠ 0) (μ : Fin 4) (f : Form0 N n)
    (x : Site n) : ‖a‖ * ‖Dbw a U μ f x‖ ≤ ‖f (x - unit n μ)‖ + ‖f x‖ := by
  simpa only [one_mul] using norm_mul_norm_Dbw_le_of_norm_Ad_le ha
    (fun Z ↦ (GaugeGroup.opNorm_Ad (hU.val_mem _) Z).trans_le (one_mul _).ge) f

omit [NeZero n] in
/-- `|a (D_U A)_{μν}(x)|` is at most the sum of the four values of `A` on the plaquette
`p_{μν}(x)`. -/
theorem norm_mul_norm_D1_le (hU : IsGField G U) (ha : a ≠ 0) (A : Form1 N n) (μ ν : Fin 4)
    (x : Site n) : ‖a‖ * ‖D1 a U A μ ν x‖ ≤
      ‖A ν (x + unit n μ)‖ + ‖A ν x‖ + (‖A μ (x + unit n ν)‖ + ‖A μ x‖) :=
  (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ((mul_add _ _ _).trans_le
    (add_le_add (hU.norm_mul_norm_Dfw_le ha μ _ x) (hU.norm_mul_norm_Dfw_le ha ν _ x)))

/-- `|a (D^*_U F)_μ(x)| ≤ Σ_{ν ≠ μ} (|F_{νμ}(x - e_ν)| + |F_{νμ}(x)|)`. -/
theorem norm_mul_norm_Ds2_le (hU : IsGField G U) (ha : a ≠ 0) (F : Form2 N n) (μ : Fin 4)
    (x : Site n) : ‖a‖ * ‖Ds2 a U F μ x‖ ≤
      ∑ ν, if ν ≠ μ then ‖F ν μ (x - unit n ν)‖ + ‖F ν μ x‖ else 0 := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  split_ifs
  · exact hU.norm_mul_norm_Dbw_le ha ν _ x
  · rw [norm_zero, mul_zero]

/-- `|a (Δ_U f)(x)| ≤ Σ_μ (|(D_{U,μ} f)(x - e_μ)| + |(D_{U,μ} f)(x)|)`. -/
theorem norm_mul_norm_Lap_le (hU : IsGField G U) (ha : a ≠ 0) (f : Form0 N n) (x : Site n) :
    ‖a‖ * ‖Lap a U f x‖ ≤ ∑ μ, (‖Dfw a U μ f (x - unit n μ)‖ + ‖Dfw a U μ f x‖) := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ ↦ hU.norm_mul_norm_Dbw_le ha μ _ x

end LatticeKappa.IsGField

end CoreLean
