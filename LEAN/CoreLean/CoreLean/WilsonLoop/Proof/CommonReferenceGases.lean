module

public import CoreLean.WilsonLoop.Proof.ReferenceGas
public import CoreLean.WilsonLoop.Proof.SquareCoverPairs

/-!
# Comparing line and corner coefficients of reference gases

In [WL] `sec:coefficients` a cluster on a line or bent path is read on large squares.
The squares and covering tori used to compute the densities may change between tests
in `eq:recover-step`. We compare two such presentations at a fixed step, for the same
choice of representation. The argument applies separately to the ordinary gases and
to the gases of clusters containing a group made by the operation (`def:r-coefficients`).

## Main definitions and statements

* `TorusGasSequence.HasCommonReadings` asks for control of each sequence and comparisons
  on cofinal covers at each traversal. The cluster types can differ.
* `TorusGasSequence.HasCommonReadings.density_eq` identifies the two limit densities.
  The comparison at a traversal only concerns clusters containing that traversal.
* `StepReferenceGases.coefficients_eq_of_common_readings` identifies the line means
  and corner sums used in `eq:step-factor`, even for different positive periods.

## Implementation notes

For each traversal the estimates on the paired clusters and on both complements tend to
zero. This compares the allocated densities directly, without a global correspondence
of the clusters in infinite volume. For the line terms we take the mean over the product
of the periods. The sums over the two original periods can differ.

In applying the result one must compare the gases of the actual step. Existence of
gases with prescribed coefficients in a flat identity alone supplies no comparison of
the activities. The choices of representatives of a character are also external here.

## References

* [WL] `def:dressed-loop`(vi), `eq:pair-norm`, `lem:locality`, `prop:torus-consistency`,
  `eq:torus-comparison`, `eq:root-bound-pair`.
* [WL] `sec:coefficients`, `lem:coefficients`, `def:r-coefficients`, `thm:flat-part`,
  `eq:allocation`, `eq:density-comparison`, `prop:r-flat-part`, `eq:operation-root`.
-/

public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

/-- **The density error on two covers** ([WL] `eq:torus-comparison`, `eq:allocation`).
At a common lower bound `r` for the cost threshold and the pair exponent, the first
term bounds the error on matched clusters and the second bounds the two tails.
The correspondence and pair estimate are assumed in `CoverPairs`. -/
theorem ClusterGas.CoverPairs.norm_density_sub_le {K K' ι ι' : Type*}
    {g : ClusterGas K ι ℂ} {g' : ClusterGas K' ι' ℂ} {b : ι} {b' : ι'}
    {D : K → ℝ} {D' : K' → ℝ} {R s B r C C' : ℝ}
    (h : g.CoverPairs g' b b' D D' R s B) (hr : r ≤ R) (hs : r ≤ s)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hg : g.RootBounded D C) (hg' : g'.RootBounded D' C') :
    ‖g.density b - g'.density b'‖ ≤ Real.exp (-r) * B + Real.exp (-r) * (C + C') := by
  obtain ⟨m⟩ := h.nonempty_rootMatch hr hs
  exact m.norm_density_sub_le hD hD' hg hg'

/-- The allocated density at a traversal converges to that of the limit gas
([WL] `prop:torus-consistency`(ii), `eq:allocation`). The assumed control with nonnegative
cost gives absolute summability at the traversal in infinite volume. -/
theorem TorusGasSequence.Controlled.tendsto_density {K ι : Type*}
    {S : TorusGasSequence K ι} {ε : ℕ → ℝ} {D : K → ℝ} {C : ℝ}
    (h : S.Controlled ε D C) (hD : 0 ≤ D) (b : ι) :
    Tendsto (fun m ↦ (S.torusGas m).density b) atTop (𝓝 (S.limitGas.density b)) :=
  h.consistent.tendsto_density (h.limitGas_rootBounded.summable_rootNorm hD b)

/-- **Comparison at one traversal** ([WL] `eq:torus-comparison`, `eq:density-comparison`).
The control of each sequence and the comparisons on cofinal covers are assumed here
(expected from `lem:locality` and `prop:torus-consistency`). The traversals can have
different names in the two gases. The pair bound is uniform along these covers, while the
common threshold for the two tails and the exponent in `eq:pair-norm` tend to infinity. -/
theorem TorusGasSequence.Controlled.density_eq_of_coverPairs {K K' ι ι' : Type*}
    {S : TorusGasSequence K ι} {T : TorusGasSequence K' ι'}
    {ε ε' : ℕ → ℝ} {D : K → ℝ} {D' : K' → ℝ} {C C' : ℝ}
    (hS : S.Controlled ε D C) (hT : T.Controlled ε' D' C') (hD : 0 ≤ D) (hD' : 0 ≤ D')
    {b : ι} {b' : ι'} {u v : ℕ → ℕ} {r : ℕ → ℝ} {B : ℝ}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) (hr : Tendsto r atTop atTop)
    (hp : ∀ᶠ n in atTop, Nonempty ((S.torusGas (u n)).CoverPairs (T.torusGas (v n))
      b b' D D' (r n) (r n) B)) :
    S.limitGas.density b = T.limitGas.density b' := by
  have hrate : Tendsto (fun n ↦ Real.exp (-r n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hr
  have herr : Tendsto (fun n ↦ Real.exp (-r n) * B + Real.exp (-r n) * (C + C'))
      atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using (hrate.mul_const B).add (hrate.mul_const (C + C'))
  have hsub := ((hS.tendsto_density hD b).comp hu).sub ((hT.tendsto_density hD' b').comp hv)
  refine sub_eq_zero.mp (tendsto_nhds_unique hsub (squeeze_zero_norm' ?_ herr))
  filter_upwards [hp] with n ⟨pairs⟩
  exact pairs.norm_density_sub_le le_rfl le_rfl hD hD' (hS.rootBounded (u n))
    (hT.rootBounded (v n))

/-- **Common readings of a line or bent path** ([WL] `sec:coefficients`,
`def:r-coefficients`). Each sequence has its own consistency errors and root bounds.
These are assumed here (expected from `prop:torus-consistency`, `eq:root-bound` and,
for the operation, `eq:operation-root`).

At each traversal we assume a matching with equal allocation denominators and a bound
on the sum of pair norms. Unmatched clusters there with nonzero weight must cost at
least `r n`. These conditions are expected from `lem:locality`, `eq:root-bound-pair`
and the comparison in `prop:r-flat-part`. For equal paired weights the pair norm reduces
to the ordinary norm at every exponent. The two sequences of indices, the rate and the
pair bound may all depend on the traversal. -/
@[expose]
def TorusGasSequence.HasCommonReadings {K K' : Type*}
    (S : TorusGasSequence K ℤ) (T : TorusGasSequence K' ℤ) : Prop :=
  ∃ (ε ε' : ℕ → ℝ) (D : K → ℝ) (D' : K' → ℝ) (C C' : ℝ), 0 ≤ D ∧ 0 ≤ D' ∧
    S.Controlled ε D C ∧ T.Controlled ε' D' C' ∧
    ∀ b : ℤ, ∃ (u v : ℕ → ℕ) (r : ℕ → ℝ) (B : ℝ),
      Tendsto u atTop atTop ∧ Tendsto v atTop atTop ∧ Tendsto r atTop atTop ∧
      ∀ᶠ n in atTop, Nonempty ((S.torusGas (u n)).CoverPairs (T.torusGas (v n))
        b b D D' (r n) (r n) B)

/-- Common readings give the same density on the whole line or bent path
([WL] `prop:torus-consistency`(ii), `eq:line-coefficient`, `eq:r-coefficients`). -/
theorem TorusGasSequence.HasCommonReadings.density_eq {K K' : Type*}
    {S : TorusGasSequence K ℤ} {T : TorusGasSequence K' ℤ}
    (h : S.HasCommonReadings T) : S.limitGas.density = T.limitGas.density := by
  obtain ⟨ε, ε', D, D', C, C', hD, hD', hS, hT, hp⟩ := h
  funext b
  obtain ⟨u, v, r, B, hu, hv, hr, hpairs⟩ := hp b
  exact hS.density_eq_of_coverPairs hT hD hD' hu hv hr hpairs

/-- **Independence of the mean from the presentation and period** ([WL]
`eq:line-coefficient`, `eq:r-coefficients`). With equal densities, any two nonzero
periods give the same coefficient per traversal. -/
theorem ClusterGas.meanLineCoeff_eq_of_density_eq {K K' E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ClusterGas K ℤ E} {g' : ClusterGas K' ℤ E}
    {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hs : Function.Periodic g.density (p : ℤ)) (ht : Function.Periodic g'.density (q : ℤ))
    (h : g.density = g'.density) : g.meanLineCoeff p = g'.meanLineCoeff q := by
  rw [← g.meanLineCoeff_mul hs hq, ← g'.meanLineCoeff_mul ht hp, Nat.mul_comm q p]
  simp only [meanLineCoeff, lineCoeff, h]

/-- **Comparison at a single corner** ([WL] `eq:corner-coefficient`, `eq:r-coefficients`).
Equal densities on the incoming and outgoing lines and on the bent path give equal
sums of the excess. This is equality of the two `tsum` values. Absolute convergence
in `lem:coefficients`(ii) is a separate conclusion of `cornerCoefficient_spec_of_rootMatch`. -/
theorem StepReferenceGases.cornerCoefficient_eq_of_density_eq {V K J K' J' : Type*}
    {S : StepReferenceGases V K J} {T : StepReferenceGases V K' J'} {v w : V}
    (hin : (S.line v).limitGas.density = (T.line v).limitGas.density)
    (hout : (S.line w).limitGas.density = (T.line w).limitGas.density)
    (hb : (S.bent v w).limitGas.density = (T.bent v w).limitGas.density) :
    S.cornerCoefficient v w = T.cornerCoefficient v w := by
  rw [S.cornerCoefficient_eq_tsum, T.cornerCoefficient_eq_tsum]
  refine tsum_congr fun b ↦ ?_
  simp only [cornerExcess, ClusterGas.cornerExcess, hb, hin, hout]

/-- **Independence of the step coefficients** ([WL] `lem:coefficients`(iii),
`def:r-coefficients`, `prop:r-flat-part`). Assume common readings of the two presentations
and nonzero periods with periodic line densities. Periodicity is assumed here (expected
from `lem:locality`(ii) via `TorusGasSequence.density_limitGas_periodic`).

Only perpendicular pairs are used in `eq:step-factor`. For equality as functions on all
pairs the two families can be completed by zero gases on the unused pairs. -/
theorem StepReferenceGases.coefficients_eq_of_common_readings
    {V K J K' J' : Type*} (S : StepReferenceGases V K J) (T : StepReferenceGases V K' J')
    (hp : S.period ≠ 0) (hp' : T.period ≠ 0)
    (hs : ∀ v, Function.Periodic (S.line v).limitGas.density (S.period : ℤ))
    (ht : ∀ v, Function.Periodic (T.line v).limitGas.density (T.period : ℤ))
    (hl : ∀ v, (S.line v).HasCommonReadings (T.line v))
    (hb : ∀ v w, (S.bent v w).HasCommonReadings (T.bent v w)) :
    S.meanLineCoefficient = T.meanLineCoefficient ∧ S.cornerCoefficient = T.cornerCoefficient := by
  have hline (v : V) := (hl v).density_eq
  constructor
  · funext v
    exact ClusterGas.meanLineCoeff_eq_of_density_eq hp hp' (hs v) (ht v) (hline v)
  · funext v w
    exact cornerCoefficient_eq_of_density_eq (hline v) (hline w) (hb v w).density_eq

end CoreLean.WilsonLoop
