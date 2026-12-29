module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.DeviationTest

/-!
# The support of the weight of a box

The weight of the box of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:box-weight`(i), `eq:box-weight`) is
`w^r_X(V_n) = ∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n)) exp(-A(ζ_X, U_{n,X}(V_n))/g_n²)`, with
`V' = V_n (V^r_Λ)⁻¹` on the bonds `b` with an end in the box `Λ`, and `0` where the logarithms or
the configuration are not defined, in particular where `V^r_Λ` is not.  This file defines, for a
region `Z`, a box `Λ`, a lattice symmetry `h` (the isometry `r`) and the numbers `CubeTestParams` of
the plaquette tests, where the weight is defined and its cut-off factor; the weight of the box of a
label (`Label.boxWeight`, `Core/BoxWeight.lean`) is built from them.  `IsBoxWeightSupport` is "the
logarithms and the configuration of `eq:box-weight` are defined and none of its cut-offs vanishes"
(Core, `def:history`(iii)(c)), a condition which reads neither the coupling `g_n` nor the weight
`ζ_X` of the action, so that the histories (`Core/History.lean`) record it without the weight.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.IsBoxWeightDefined`: `V^r_Λ` is defined,
  `‖V'(b) - 1‖ < 1` at every bond `b` with an end in `Λ` (the logarithm converges), and
  `U_{n,Z}(V_n)` is defined.
* `CoreLean.WilsonLoop.CubeTestParams.boxWeightCutoff`: `∏_b χ̄_κ(‖(1/i) log V'(b)‖/c)`.
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxWeightSupport`: the weight is defined, and its cut-off
  factor does not vanish.

## Main statements

* `CubeTestParams.boxWeightCutoff_ne_zero_iff`: the cut-off factor does not vanish iff none of
  its factors does.

## References

* Core, `def:box-weight`(i), `eq:box-weight`, `def:box-background`(iii), `def:history`(iii)(c).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)
  (h : LatticeSymm (C.cellNum n))

/-- **The weight of the box is defined** at the field `V_n` (Core, `eq:box-weight`), for the
region `Z`, the box `Λ`, the number `s` of the critical set of the background `V^r_Λ`
(`boxBackground`) and the lattice symmetry `h` of the isometry `r`: the background `V^r_Λ` is
defined; at every bond `b` of `T^{(n)}` with an end in `Λ`, with `V' = V_n (V^r_Λ)⁻¹`,
`‖V'(b) - 1‖ < 1`, so that the logarithm `(1/i) log V'(b)` (`bondLog`) converges; and the minimiser
with free data `U_{n,Z}(V_n)` is defined.  The first clause is part of "where the logarithm is
defined", since `V'` is formed with `V^r_Λ`; `boxBackground` is the junk value `V_n` elsewhere. -/
@[mk_iff]
structure IsBoxWeightDefined (V : GField G (C.cellNum n)) : Prop where
  /-- The background `V^r_Λ` is defined. -/
  hasBoxBackground : P.HasBoxBackground 𝔱 n hn Z Λ s h V
  /-- `‖V'(b) - 1‖ < 1` on the bonds with an end in `Λ`. -/
  bondDeviation_lt_one : ∀ b ∈ C.bondsMeeting n hn Λ,
    bondDeviation V (P.boxBackground 𝔱 n hn Z Λ s h V) b < 1
  /-- `U_{n,Z}(V_n)` is defined. -/
  isFreeDefined : P.IsFreeDefined 𝔱 n hn Z V

/-- **The cut-off factor of the weight of the box** (Core, `eq:box-weight`):
`∏_b χ̄_κ(‖(1/i) log V'(b)‖/c)`, `V' = V_n (V^r_Λ)⁻¹`, the product over the bonds `b` with an end
in `Λ`, with the softness `κ` and the scale `c` (the Core's `M₀ ε_n`). -/
noncomputable def boxWeightCutoff (κ c : ℝ) (V : GField G (C.cellNum n)) : ℝ :=
  ∏ b ∈ C.bondsMeeting n hn Λ,
    softChiReal κ (‖bondLog V (P.boxBackground 𝔱 n hn Z Λ s h V) b‖ / c)

/-- **The field is in the support of the weight of the box** (Core, `def:history`(iii)(c): "the
logarithms and the configuration of `eq:box-weight` are defined and none of its cut-offs
vanishes"): the weight is defined (`IsBoxWeightDefined`), and its cut-off factor does not vanish.
At the box of a label this is `w^r_X(V_n) ≠ 0` (`Label.isBoxWeightSupport_iff`). -/
def IsBoxWeightSupport (κ c : ℝ) (V : GField G (C.cellNum n)) : Prop :=
  P.IsBoxWeightDefined 𝔱 n hn Z Λ s h V ∧ P.boxWeightCutoff 𝔱 n hn Z Λ s h κ c V ≠ 0

variable {P 𝔱 n hn Z Λ s h}

/-- **The cut-off factor does not vanish iff none of its factors does.** -/
theorem boxWeightCutoff_ne_zero_iff {κ c : ℝ} {V : GField G (C.cellNum n)} :
    P.boxWeightCutoff 𝔱 n hn Z Λ s h κ c V ≠ 0 ↔ ∀ b ∈ C.bondsMeeting n hn Λ,
      softChiReal κ (‖bondLog V (P.boxBackground 𝔱 n hn Z Λ s h V) b‖ / c) ≠ 0 :=
  Finset.prod_ne_zero_iff

end CubeTestParams

end WilsonLoop

end CoreLean
