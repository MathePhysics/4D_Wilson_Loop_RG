module

public import CoreLean.SFOneLayerFibre
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Lagrange

@[expose] public section

/-!
# Upstream's one-layer fibre energy through the wedge norm

Upstream's `SFOneLayer.fibre_energy` (`CoreLean/SFOneLayerFibre.lean`) is Lagrange's identity on
`ℂ^4`, `|d|² |a|² - |d^* a|² = ½ Σ_{μν} |d_μ a_ν - d_ν a_μ|²`, written out in coordinates.  This
file reads it through `wedgeNormSq` (`ForMathlib/Analysis/InnerProductSpace/Lagrange.lean`).

## Main statements

* `SFOneLayer.sum_norm_sq_mul_sub_eq_wedgeNormSq`: upstream's `fibre_energy`,
  `|d|² |a|² - |d^* a|² = ‖d ∧ a‖²`.

## Implementation notes

An upstream candidate, for `CoreLean/SFOneLayerFibre.lean`, where `fibre_energy` would be stated
through `wedgeNormSq`; upstream's file is not edited here.
-/

namespace CoreLean.SFOneLayer

/-- Upstream's `fibre_energy` (Lagrange's identity on `ℂ^4`) read through `wedgeNormSq`:
`|d|² |a|² - |d^* a|² = ‖d ∧ a‖²`. -/
theorem sum_norm_sq_mul_sub_eq_wedgeNormSq (d a : Fin 4 → ℂ) :
    (∑ μ, ‖d μ‖ ^ 2) * ∑ μ, ‖a μ‖ ^ 2 - ‖∑ μ, starRingEnd ℂ (d μ) * a μ‖ ^ 2 = wedgeNormSq d a :=
  fibre_energy d a

end CoreLean.SFOneLayer
