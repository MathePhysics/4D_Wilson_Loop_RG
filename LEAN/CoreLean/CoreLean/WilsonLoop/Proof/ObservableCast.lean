module

public import CoreLean.WilsonLoop.Lattice.GFieldCast
public import CoreLean.WilsonLoop.Proof.Observable

/-!
# Expectations and Wilson loop observables along an equality of sizes

The lattice of the expectation `𝔼_K` of the renormalised expectation `W_K(𝒞)` has
`L^{K-q} · 2 L^{m_T + q}` sites per side (`renormExpect`), the lattice `𝕋_q` of the loops refined
`K - q` times, while the runs of the construction live on the lattices of a cube system, whose
sizes `2 L^{m_𝕋 + k - j}` are equal to it only propositionally ([WL] `sec:two-integrals`: "the
quotient of the two integrals at the step `K'` is the expectation at the cutoff `K`").  This file
transports the expectation and the observable `W_𝒞` of an ensemble along such an equality
(`GField.cast`).

## Main definitions

* `CoreLean.WilsonLoop.Ensemble.castObservable`: the observable `W_𝒞` of an ensemble of the lattice
  with `n` sites per side, read on a lattice with `m = r n` sites per side.

## Main statements

* `CoreLean.WilsonLoop.expect_comp_cast`: the expectation of a function of the transported field is
  the expectation of the function.
* `CoreLean.WilsonLoop.Ensemble.expect_castObservable`: the expectation of the transported
  observable is that of the observable.
* `CoreLean.WilsonLoop.Ensemble.castObservable_smul`,
  `CoreLean.WilsonLoop.Ensemble.norm_castObservable_le_one`,
  `CoreLean.WilsonLoop.Ensemble.continuous_castObservable`: it is gauge invariant, bounded by one
  and continuous.

## References

* [WL] `eq:ensemble-observable`, `eq:lattice-measure`, `sec:two-integrals`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {n m : ℕ}

/-- **The expectation along an equality of sizes**: the expectation of a function of the field
transported to the lattice with `n = m` sites per side is the expectation of the function on that
lattice. -/
theorem expect_comp_cast [CompactSpace G.carrier] [NeZero n] [NeZero m] (h : m = n) (β : ℝ)
    (f : GField G n → ℂ) : expect G m β (fun V ↦ f (V.cast h)) = expect G n β f := by
  subst h
  rfl

namespace Ensemble

variable (E : Ensemble n G) (r : ℕ) (h : m = r * n)

/-- **The observable `W_𝒞` of an ensemble read on a lattice with `m = r n` sites per side**
([WL] `eq:ensemble-observable`): the observable of the lattice `r` times finer than that of the
loops, of the field transported along `m = r n`. -/
def castObservable (V : GField G m) : ℂ :=
  E.observable r (V.cast h)

@[simp]
theorem castObservable_rfl : E.castObservable r (rfl : r * n = r * n) = E.observable r := rfl

/-- The transported observable is bounded by one (`norm_observable_le_one`). -/
theorem norm_castObservable_le_one (V : GField G m) : ‖E.castObservable r h V‖ ≤ 1 :=
  E.norm_observable_le_one r _

/-- The transported observable is continuous (`continuous_observable`). -/
theorem continuous_castObservable : Continuous (E.castObservable r h) :=
  (E.continuous_observable r).comp (GField.continuous_cast h)

/-- The transported observable is measurable (`continuous_castObservable`). -/
theorem measurable_castObservable : Measurable (E.castObservable r h) :=
  (E.continuous_castObservable r h).measurable

/-- **The transported observable is gauge invariant** (`observable_smul`). -/
@[simp]
theorem castObservable_smul [NeZero n] (u : GaugeTransform G.carrier m) (V : GField G m) :
    E.castObservable r h (u • V) = E.castObservable r h V := by
  subst h
  exact E.observable_smul r u V

/-- **The expectation of the transported observable is that of the observable**
(`expect_comp_cast`). -/
theorem expect_castObservable [CompactSpace G.carrier] [NeZero m] [NeZero (r * n)] (β : ℝ) :
    expect G m β (E.castObservable r h) = expect G (r * n) β (E.observable r) :=
  expect_comp_cast h β _

end Ensemble

end WilsonLoop

end CoreLean
