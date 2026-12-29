module

public import Mathlib.Analysis.Normed.Group.Constructions
public import CoreLean.WilsonLoop.Proof.SoftTestFunction

/-!
# Support of a product of soft test functions

## Main statements

* `norm_lt_of_prod_softChiReal_ne_zero` bounds each coordinate.

## Implementation notes

Use the product over the field's index type, including the empty field. For Lie
algebra coordinates pass the matrices, so the cut-off uses their operator norm.

The home of this lemma is next to `softChiReal_eq_zero_iff` (`Proof/SoftTestFunction.lean`).  It is
here to spare the dependents of that file a rebuild.

## References

* Core, `def:soft-test`, `def:box-weight`, `prop:box-denominator` (“The variable”).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] {κ c : ℝ} {B : ι → E}

/-- Each coordinate is strictly inside the outer radius of a nonzero product of
soft cut-offs (Core, `def:soft-test`). -/
theorem norm_lt_of_prod_softChiReal_ne_zero (hκ : 0 < κ) (hc : 0 < c)
    (h : ∏ i, softChiReal κ (‖B i‖ / c) ≠ 0) (i : ι) :
    ‖B i‖ < (1 + κ) * c :=
  (div_lt_iff₀ hc).mp (lt_of_not_ge (mt (softChiReal_eq_zero hκ)
    (prod_ne_zero_iff.mp h i (mem_univ _))))

end CoreLean.WilsonLoop
