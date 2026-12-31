module

public import CoreLean.WilsonLoop.Core.TermExpansion
public import CoreLean.WilsonLoop.Proof.BackgroundStopping
public import CoreLean.WilsonLoop.Proof.FamilySum

/-!
# Proved results of [WL] at the stopping step which the current route does not use

`CoreLean.WilsonLoop.stoppingAttachments` cites proved statements of [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) about the stopping step which
the Lean proof of the estimates at the stopping step reaches by another route, so that no stated
step uses them:

* `Ensemble.norm_castObservable_sub_observable_averagePow_le` ([WL] `cor:background-stopping`,
  with `lem:coarse-loop`): the observable of an ensemble at a field whose plaquettes are close to
  `1` differs from the observable of its `k`-fold average by at most `∑ᵢ (e^{x(Cᵢ)} - 1)`.  The
  Lean bound of the leading word on the term `ℓ₀` reads the plaquette bound directly
  (`Proof/LeadingWordStopping.lean`).
* `TermExpansion.hasSum_weight_smul_expect` (the convex-combination form of [WL]
  `thm:stopping-identity`): the expectation with respect to a measure expanded into terms is the
  convex combination of the term expectations.  The remaining statement uses the labelled terms
  of the run, whose sum is the field `StoppingTerms.eq_tsum`, proved for them.
* `DressedLoopForm.IsDressed.norm_leadingWord_add_familySum_le` ([WL] `eq:family-sum`, both
  inequalities, with `DressedLoopForm.norm_leadingWord_add_familySum_le_tprod` and
  `DressedLoopForm.tprod_one_add_le_exp_tsum`): the sum over all the families of a dressed loop is
  at most `Π_W (1 + e^{θ(W)} ‖Y_W‖) ≤ exp (Σ_W e^{θ(W)} ‖Y_W‖)`, over all the groups of the term.
  The Lean bound of the loop sums the attached groups apart
  (`DressedLoopForm.IsDressed.norm_leadingWord_add_familySum_le_exp_mul_exp`, the proof of
  `lem:term-bound` on the other terms), and on `ℓ₀` uses the sum without the leading term
  (`DressedLoopForm.IsDressed.norm_familySum_le`).

`CoreLean.WilsonLoop.coreAttachments` (`Proof/CoreAttachments.lean`) cites this theorem, so that
the dependency graph keeps these results below the main theorem.  A result leaves the list when a
cited result or a stated step uses it.  The theorem itself says nothing.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- **Bookkeeping**: the proved results of [WL] at the stopping step which the current route to
the estimates at the stopping step does not use.  See the module docstring. -/
theorem stoppingAttachments : True := by
  -- [WL] `cor:background-stopping`: the background of the terms at the stopping step is close to
  -- a coarse average, in the observable of an ensemble
  have _ := @Ensemble.norm_castObservable_sub_observable_averagePow_le
  -- [WL] `thm:stopping-identity`: the expectation as the convex combination of the expectations
  -- of the terms, with weights summing to one
  have _ := @TermExpansion.hasSum_weight_smul_expect.{0, 0, 0, 0}
  -- [WL] `eq:family-sum` over all the groups of a term, for a dressed loop of the class
  have _ := @DressedLoopForm.IsDressed.norm_leadingWord_add_familySum_le.{0}
  trivial

end CoreLean.WilsonLoop
