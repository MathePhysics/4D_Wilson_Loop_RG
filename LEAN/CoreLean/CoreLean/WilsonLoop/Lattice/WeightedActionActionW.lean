module

public import CoreLean.NearActionTerm
public import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# The weighted action is upstream's `actionW`

The action weighted by sites, `A(w, U) = ∑_p w(x_p) (1 - tr Re U(∂p))`, is defined twice: as
`CoreLean.WilsonLoop.weightedAction` (`Lattice/WeightedAction.lean`, the specialisation of the
action weighted by plaquettes) and as upstream's `CoreLean.actionW` (`NearActionTerm.lean`, the
action of Core `eq:base-point-partition` with the weight `h`).  The two are equal by definition;
this file records it, so that the statements about either apply to the other.

## Main statements

* `CoreLean.WilsonLoop.weightedAction_eq_actionW`: `weightedAction w U = actionW w U`;
  `actionW_eq_weightedAction`, the same as a `simp` lemma towards `weightedAction`.

## Implementation notes

`Lattice/WeightedAction.lean` is imported by most of the library and `NearActionTerm.lean` by a
large part of upstream, so the identification lives in this light file rather than in either.
`CoreLean.WilsonLoop.weightedAction_gauge` is proved there from `plaquetteAction_gauge`; it is
upstream's `CoreLean.actionW_gauge` under this identification.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n]

/-- **The weighted action is upstream's `actionW`**: both are `∑_p w(x_p) (1 - tr Re U(∂p))`
(Core `eq:base-point-partition`, the action in which the term of the plaquette at `x` is multiplied
by `w(x)`). -/
theorem weightedAction_eq_actionW (w : Site n → ℝ) (U : Config N n) :
    weightedAction w U = actionW w U :=
  rfl

/-- **Upstream's `actionW` is the weighted action**, as a `simp` lemma: the simp normal form is
`weightedAction`, the form of the library's `simp` lemmas (`weightedAction_one`, the linearity in
the weight, the reality), so that `simp` brings upstream's statements to it. -/
@[simp]
theorem actionW_eq_weightedAction (w : Site n → ℝ) (U : Config N n) :
    actionW w U = weightedAction w U :=
  rfl

end CoreLean.WilsonLoop
