module

public import CoreLean.WilsonLoop.Lattice.Form1SupNorm

/-!
# The cut-off of a form to a set of bonds

The cut-off `Form1.cutOff P A` of a `1`-form `A` to a set of bonds, given by a predicate `P` on the
bonds, is `A` on these bonds and `0` on the others.  It turns a hypothesis on the bonds of `P` into
one at every bond, for the values of the form in a set which contains `0` (`𝔤` or `𝔤ᶜ`, for the
forms of the Core) and for a bound on its size.

The restriction `Form1.restrictOn` of `Lattice/Form1SupNorm.lean` is the case of the bonds with both
ends in a set of sites (`Form1.restrictOn_eq_cutOff`).  The values of `restrictOn`
(`Lattice/Form1RestrictOnValues.lean`) are read off the ones here.  The general case is needed for
sets of bonds which are not of this form, as the images of the bonds of a region.

## Main definitions

* `CoreLean.Form1.cutOff`: the cut-off of a form to a set of bonds.

## Main statements

* `CoreLean.Form1.restrictOn_eq_cutOff`: `restrictOn` is the cut-off to the bonds with both ends in
  a set of sites.
* `CoreLean.Form1.cutOff_apply_mem`: the values of the cut-off lie in `S ∋ 0` if those of the form
  on `P` do.
* `CoreLean.Form1.norm_cutOff_le`: the cut-off is at most `t ≥ 0` if the form is on `P`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:norms`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace Form1

variable {N n : ℕ} {P : Fin 4 → Site n → Prop} {A : Form1 N n}

open Classical in
/-- **The cut-off of a form** to a set of bonds: `A` on the bonds of `P`, and `0` off them. -/
def cutOff (P : Fin 4 → Site n → Prop) (A : Form1 N n) : Form1 N n :=
  fun ν z ↦ if P ν z then A ν z else 0

theorem cutOff_apply_of_mem {ν : Fin 4} {z : Site n} (h : P ν z) : cutOff P A ν z = A ν z :=
  ite_eq_left h

theorem cutOff_apply_of_notMem {ν : Fin 4} {z : Site n} (h : ¬P ν z) : cutOff P A ν z = 0 :=
  ite_eq_right h

/-- **The restriction to the bonds of a set of sites is a cut-off**, to the bonds with both ends in
the set. -/
theorem restrictOn_eq_cutOff (P : Site n → Prop) (A : Form1 N n) :
    restrictOn P A = cutOff (fun ν z ↦ P z ∧ P (z + unit n ν)) A := by
  funext ν z
  by_cases h : P z ∧ P (z + unit n ν)
  · rw [restrictOn_apply_of_mem A h, cutOff_apply_of_mem h]
  · rw [restrictOn_apply_of_notMem A h, cutOff_apply_of_notMem h]

/-- The cut-off to `P` of a form with values in `S ∋ 0` on `P` has values in `S` at every bond. -/
theorem cutOff_apply_mem {S : Set (Matrix (Fin N) (Fin N) ℂ)} (h₀ : 0 ∈ S)
    (hA : ∀ ν z, P ν z → A ν z ∈ S) (ν : Fin 4) (z : Site n) : cutOff P A ν z ∈ S := by
  by_cases h : P ν z
  · exact cutOff_apply_of_mem (A := A) h ▸ hA ν z h
  · exact cutOff_apply_of_notMem (A := A) h ▸ h₀

/-- The cut-off to `P` of a form which is at most `t ≥ 0` on `P` is at most `t`. -/
theorem norm_cutOff_le [NeZero n] {t : ℝ} (ht : 0 ≤ t) (hA : ∀ ν z, P ν z → ‖A ν z‖ ≤ t) :
    ‖cutOff P A‖ ≤ t :=
  (pi_norm_le_iff_of_nonneg ht).2 fun ν ↦ (pi_norm_le_iff_of_nonneg ht).2
    (cutOff_apply_mem (S := {Z | ‖Z‖ ≤ t}) (by simpa using ht) hA ν)

end Form1

end CoreLean
