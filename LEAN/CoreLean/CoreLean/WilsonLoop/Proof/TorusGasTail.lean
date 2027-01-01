module

import CoreLean.WilsonLoop.Cluster.ContactInteraction
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpScaleSum
public import CoreLean.WilsonLoop.Proof.ReferenceGas

/-!
# Consecutive covers and the limit of the reference gas

## Main statements

* `TorusGasSequence.controlled_of_cover_bound` turns a uniform root bound and consecutive
  comparisons on a fixed cluster type into control of the gas sequence.
* `TorusGasSequence.TorusConsistent.tsum_rootNorm_sub_le_of_cover_bound` and
  `.norm_density_sub_le_of_cover_bound` bound the errors at every cover by twice the
  first term of the remaining series.

## Implementation notes

In [WL] `prop:torus-consistency`(ii), take `x = cᶻ ι_{T,k+1}` at the initial cover.
The growth of the margin motivates the factor `L ^ m` in the exponent (`eq:torus-margin`).
The lower bound `1 ≤ x` is assumed here (expected from `eq:torus-margin-bound` for small
coupling). One can start the sequence at a later cover where this holds.

The factor two applies to the clusters compared along the sequence with the given lifts.
In `eq:torus-limit` the clusters outside the correspondence cost a separate tail on each
side, giving the total coefficient `3 C̄_Z` of [WL].

## References

[WL] `prop:torus-consistency`, `eq:torus-limit`, `eq:density-comparison`.
-/

public section

namespace CoreLean.WilsonLoop
namespace TorusGasSequence

@[deprecated (since := "2027-01-01")]
alias tsum_cover_bound_le := Real.tsum_mul_exp_neg_mul_pow_add_le

/-- Control on the given lifts in [WL] `prop:torus-consistency`(ii). The weighted root bound
is assumed here (expected from `eq:root-bound`), as is the consecutive comparison
(expected from `eq:torus-comparison` and, for changing squares, `lem:locality`(i) and
`eq:cluster-tail`). The root bound ensures summability of the differences independently
of the inequality on their sums. -/
theorem controlled_of_cover_bound {K ι : Type*} (S : TorusGasSequence K ι)
    {D : K → ℝ} {C A x L : ℝ} (hroot : S.RootBounded D C)
    (hD : 0 ≤ D) (hx : 1 ≤ x) (hL : 2 ≤ L)
    (hdiff : ∀ m b, ∑' Γ, (ClusterGas.mk S.positions
      (S.torusWeight m - S.torusWeight (m + 1))).rootNorm b Γ ≤
        A * Real.exp (-(x * L ^ m))) :
    S.Controlled (fun m ↦ A * Real.exp (-(x * L ^ m))) D C := by
  have hs (m : ℕ) (b : ι) := (hroot m).summable_rootNorm hD b
  refine ⟨⟨(Real.summable_exp_neg_mul_pow hx hL).mul_left A, ?_, hdiff⟩, hroot⟩
  exact fun m b ↦ ClusterGas.summable_rootNorm_sub (hs m b) (hs (m + 1) b)

/-- The telescoping part of [WL] `eq:torus-limit` from every cover. Assume consistency
on the fixed cluster type, as constructed in `controlled_of_cover_bound`. -/
theorem TorusConsistent.tsum_rootNorm_sub_le_of_cover_bound {K ι : Type*}
    {S : TorusGasSequence K ι} {A x L : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) (hL : 2 ≤ L)
    (h : S.TorusConsistent (fun m ↦ A * Real.exp (-(x * L ^ m)))) (m : ℕ) (b : ι) :
    ∑' Γ, (ClusterGas.mk S.positions (S.torusWeight m - S.limitWeight)).rootNorm b Γ ≤
      2 * A * Real.exp (-(x * L ^ m)) :=
  (h.summable_and_tsum_rootNorm_sub_le m b).2.trans
    (Real.tsum_mul_exp_neg_mul_pow_add_le hA hx hL m)

/-- The corresponding density error for [WL] `eq:density-comparison` on the same cluster
type. Assume the consecutive comparisons as in `controlled_of_cover_bound` and summability
at the given root on cover `m` (expected from `eq:root-bound`). -/
theorem TorusConsistent.norm_density_sub_le_of_cover_bound {K ι : Type*}
    {S : TorusGasSequence K ι} {A x L : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) (hL : 2 ≤ L)
    (h : S.TorusConsistent (fun m ↦ A * Real.exp (-(x * L ^ m)))) {m : ℕ} {b : ι}
    (hm : Summable ((S.torusGas m).rootNorm b)) :
    ‖(S.torusGas m).density b - S.limitGas.density b‖ ≤ 2 * A * Real.exp (-(x * L ^ m)) :=
  (h.norm_density_sub_le hm).trans (Real.tsum_mul_exp_neg_mul_pow_add_le hA hx hL m)

end TorusGasSequence
end CoreLean.WilsonLoop
