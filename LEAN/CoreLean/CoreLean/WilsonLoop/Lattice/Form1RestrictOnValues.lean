module

public import CoreLean.WilsonLoop.Lattice.Form1CutOff
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm

/-!
# The values of the restriction of a form to the bonds of a set

The restriction `Form1.restrictOn P A` of a `1`-form to the bonds of a set of sites, extended by
zero, turns a hypothesis on the bonds of the set into one at every bond.  This file proves it for
the values of the form in a set containing `0` (`𝔤` or `𝔤^c`, for the forms of the Core), and for a
bound on its size, from the same facts for the cut-off to a set of bonds
(`Lattice/Form1CutOff.lean`).  It is a complement to `Lattice/Form1SupNorm.lean`, kept apart from
it because most of the library is downstream of that file.

## Main statements

* `CoreLean.Form1.ValuedIn.restrictOn_apply_mem`: the values of the restriction lie in `S ∋ 0` if
  those of the form on the bonds of `P` do.
* `CoreLean.Form1.norm_restrictOn_apply_le`: the restriction is at most `u ≥ 0` if the form is on
  the bonds of `P`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:norms`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace Form1

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The restriction to the bonds of `P`, extended by zero, of a form with values in `S ∋ 0` on the
bonds of `P` has values in `S` at every bond. -/
theorem ValuedIn.restrictOn_apply_mem {n : ℕ} {S : Set Mat} {P : Site n → Prop}
    {A : Form1 N n} (hA : ValuedIn P S A) (h₀ : (0 : Mat) ∈ S) (μ : Fin 4) (x : Site n) :
    restrictOn P A μ x ∈ S :=
  restrictOn_eq_cutOff P A ▸ cutOff_apply_mem h₀ (fun ν z h ↦ hA ν z h.1 h.2) μ x

/-- The restriction to the bonds of `P`, extended by zero, of a form at most `u ≥ 0` on the bonds of
`P` is at most `u` at every bond. -/
theorem norm_restrictOn_apply_le {n : ℕ} [NeZero n] {P : Site n → Prop} {A : Form1 N n}
    {u : ℝ} (hu : 0 ≤ u) (hA : ∀ b ∈ bondsIn P, ‖A b.1 b.2‖ ≤ u) (μ : Fin 4) (x : Site n) :
    ‖restrictOn P A μ x‖ ≤ u :=
  (norm_apply_le _ _ _).trans (restrictOn_eq_cutOff P A ▸ norm_cutOff_le hu fun ν z h ↦ hA (ν, z) h)

end Form1

end CoreLean
