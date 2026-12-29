module

public import CoreLean.WilsonLoop.Core.AdmissibleSystem
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity

/-!
# The normalisation and remainder of the box

## Main definitions

* `CoreLean.WilsonLoop.Label.boxFreeBonds`: `Λ_X ∖ G_r`, the bonds with an end in `Λ_X` off `G_r`.
* `CoreLean.WilsonLoop.Label.boxRemainder`: the function `I^r_X`.
* `CoreLean.WilsonLoop.Label.boxGaussianLog`: `#(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀)`.
* `CoreLean.WilsonLoop.Label.DenominatorHyp`, `Label.BoxDenominatorProperty`: the hypotheses and the
  conclusion of `prop:box-denominator` at a field.
* `CoreLean.WilsonLoop.Label.DenominatorNumbers`, `Label.IsBoxTested`: the hypotheses on the numbers
  alone, and those on the tests at the field.

## Main statements

* `CoreLean.WilsonLoop.Label.mem_boxFreeBonds` characterises the free bonds by membership
  in the set of bonds meeting the box and exclusion from the gauge tree.
* `CoreLean.WilsonLoop.Label.boxGaussianLog_eq` gives the constant of `eq:box-denominator`
  in the Core’s logarithmic form.
* `CoreLean.WilsonLoop.Label.boxRemainder_glue`: `I^r_X` is a function of the outer field.
* `CoreLean.WilsonLoop.Label.log_boxNormaliser_eq`, `Label.toReal_boxNormaliser_eq_exp`:
  `eq:box-denominator`.

## Implementation notes

These quantities are shared by the change of variables in `Core.BoxNormaliserChart`
and the estimate in `Core.BoxDenominator`. The gauge-fixed density belongs to the latter.

## References

* Core, `prop:box-denominator`, `eq:box-denominator`, `def:box-weight`, `lem:haar-density`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

section Remainder

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
  (R : SignedPerm (Fin 4)) (s : ℝ)

/-- **The bonds `Λ_X ∖ G_r`** (Core, `prop:box-denominator`): the bonds with an end in `Λ_X` which
are not in `G_r`, the variables of the integral `𝒩^r_X`. -/
def boxFreeBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  ℓ.treatedBoxBonds P X \ ℓ.boxGaugeTreeAt P X R

/-- **The constant `#(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀)`** of `eq:box-denominator` and
`eq:box-density` (Core): the terms with `g_n` and `σ₀` of minus the logarithm of the Gaussian
integral over the bonds `Λ_X ∖ G_r`, `σ₀` the density of the Haar measure at `1` in the exponential
coordinates (`haarDensityZero`).  Per bond it is minus the constant `dim 𝔤 log g_n + log σ₀` of
`eq:step-constant` (`haarBondConstant`); `boxGaussianLog_eq` is the Core's form. -/
def boxGaussianLog (hG : G.LieInput) : ℝ :=
  -(#(ℓ.boxFreeBonds P X R) * haarBondConstant hG (𝔫.g n))

/-- The constant of `eq:box-denominator` in the Core's form. -/
theorem boxGaussianLog_eq (hG : G.LieInput) : ℓ.boxGaussianLog P X 𝔫 R hG =
    #(ℓ.boxFreeBonds P X R) * (1 / 2 * Module.finrank ℝ (GaugeGroup.LieSpace hG) *
      Real.log (𝔫.g n ^ (-2 : ℤ)) - Real.log (haarDensityZero hG)) := by
  rw [boxGaussianLog, haarBondConstant, Real.log_zpow]
  push_cast
  ring

/-- **The function `I^r_X`** (Core, `prop:box-denominator`), as the number which
`eq:box-denominator` determines:
`I = -log 𝒩^r_X - A(ζ_X, U^r_0)/g_n² - #(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀)`,
`U^r_0 = U_{n,X}(V^r_Λ)`.  It is a function of the outer field where `V^r_Λ` is defined
(`boxRemainder_glue`), and has the meaning of the Core only there; its bound is
`box_denominator`. -/
def boxRemainder (hG : G.LieInput) (V : GField G (C.cellNum n)) : ℝ :=
  -Real.log (ℓ.boxNormaliser P X 𝔫 R s V).toReal
    - ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2
    - ℓ.boxGaussianLog P X 𝔫 R hG

variable {ℓ P X 𝔫 R s}

/-- The bonds `Λ_X ∖ G_r`: a bond with an end in `Λ_X` which is not in `G_r`. -/
theorem mem_boxFreeBonds {b : Fin 4 × Site (C.cellNum n)} :
    b ∈ ℓ.boxFreeBonds P X R ↔ b ∈ ℓ.treatedBoxBonds P X ∧ b ∉ ℓ.boxGaugeTreeAt P X R :=
  mem_sdiff

/-- **`eq:box-denominator`** (Core, `prop:box-denominator`):
`log 𝒩^r_X = -A(ζ_X, U^r_0)/g_n² - #(Λ_X ∖ G_r) (½ dim 𝔤 log g_n⁻² - log σ₀) - I^r_X`, by the
definition of `I^r_X`.  The bound of `I^r_X` is `box_denominator`. -/
theorem log_boxNormaliser_eq (hG : G.LieInput) (V : GField G (C.cellNum n)) :
    Real.log (ℓ.boxNormaliser P X 𝔫 R s V).toReal =
      -ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2
        - ℓ.boxGaussianLog P X 𝔫 R hG - ℓ.boxRemainder P X 𝔫 R s hG V := by
  rw [boxRemainder]
  ring

/-- `𝒩^r_X` as an exponential (`eq:box-denominator`), where it does not vanish. -/
theorem toReal_boxNormaliser_eq_exp [NeZero N] (hG : G.LieInput) {V : GField G (C.cellNum n)}
    (hN : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    (ℓ.boxNormaliser P X 𝔫 R s V).toReal =
      Real.exp (-ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2
        - ℓ.boxGaussianLog P X 𝔫 R hG - ℓ.boxRemainder P X 𝔫 R s hG V) := by
  rw [← log_boxNormaliser_eq, Real.exp_log (ENNReal.toReal_pos hN (boxNormaliser_ne_top V))]

/-- **`I^r_X` is a function of the outer field** (Core, `prop:box-denominator`), where `V^r_Λ` is
defined. -/
theorem boxRemainder_glue (hG : G.LieInput) {V : GField G (C.cellNum n)}
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (v : ℓ.treatedBoxBonds P X → G.carrier) :
    ℓ.boxRemainder P X 𝔫 R s hG (GField.glue _ v V) = ℓ.boxRemainder P X 𝔫 R s hG V := by
  rw [boxRemainder, boxRemainder, boxNormaliser_glue, boxBackgroundAt_def, boxBackgroundAt_def,
    CubeTestParams.boxBackground_glue hV]

variable (ℓ P X 𝔫 R s) in
/-- **The conclusion of `prop:box-denominator`** (Core) at a field `V_n` and an isometry `r`, with
the bound `c` of `I^r_X` (`c = C₁₄ M⁵`): `𝒩^r_X > 0`, and `|I^r_X| ≤ c` for the function `I^r_X`
which `eq:box-denominator` determines (`log_boxNormaliser_eq`). -/
structure BoxDenominatorProperty (hG : G.LieInput) (V : GField G (C.cellNum n)) (c : ℝ) :
    Prop where
  /-- `𝒩^r_X > 0`. -/
  boxNormaliser_ne_zero : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0
  /-- `|I^r_X| ≤ c`. -/
  abs_boxRemainder_le : |ℓ.boxRemainder P X 𝔫 R s hG V| ≤ c

end Remainder

/-! ### The hypotheses of `prop:box-denominator` -/

/-- **The tests of `prop:box-denominator` do not vanish at `V_n`** (Core, `prop:box-background`):
`χ_{n,Λ}(V_n) ≠ 0`, and the test function `χ_n` of the label on the cubes of `𝗌_n` in
`X ∩ Ω_n^{∼4}` does not vanish at `V_n`. -/
structure IsBoxTested (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝔫 : StageNumbers C G) (V : GField G (C.cellNum n)) : Prop where
  /-- `χ_{n,Λ}(V_n) ≠ 0`. -/
  boxTestFactorAt_ne_zero : ℓ.boxTestFactorAt P X 𝔫 V ≠ 0
  /-- `χ_n(X ∩ Ω_n^{∼4})(V_n) ≠ 0`. -/
  testProduct_ne_zero : 𝔫.cubeTest.testProduct n ℓ.ord_le 𝔫.κs (𝔫.ε n)
    ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites
      (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0

/-- **The hypotheses of `prop:box-denominator` on the numbers** (Core), for an admissible system `S`
with the constants `a` and the reference couplings `ĝ ≤ γ₀`: the numbers `𝔫` have the coupling
`g_n`, the threshold `ε_n` and the softness `κ_s ≤ 1/4` of the system, in the setting of
`thm:minimiser`. -/
structure DenominatorNumbers [NeZero N] {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (a : AdmissibleConstants) (γ₀ : ℝ)
    (S : ParameterSystem) (ĝ : ℕ → ℝ) (𝔫 : StageNumbers S.toCubeSystem G) (n : ℕ) : Prop where
  /-- The system of parameters is admissible (`def:admissible`). -/
  isAdmissible : S.IsAdmissible a ĝ
  /-- The reference couplings are at most `γ₀`. -/
  ref_le : ĝ S.k ≤ γ₀
  /-- `κ_s ≤ 1/4`, a condition of `prop:box-background`. -/
  κs_le : S.κs ≤ 1 / 4
  /-- The plaquette tests are those of the numbers `K` of `thm:minimiser`. -/
  minimiserSetting : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc
  /-- The softness of the tests is the `κ_s` of the system. -/
  κs_eq : 𝔫.κs = S.κs
  /-- The coupling of the order `n` is the `g_n` of the system. -/
  g_eq : 𝔫.g n = S.coupling n
  /-- The threshold of the order `n` is the `ε_n` of the system. -/
  ε_eq : 𝔫.ε n = ENNReal.ofReal (S.ε n)

/-- **The hypotheses of `prop:box-denominator`** (Core) on the numbers `𝔫`
(`Label.DenominatorNumbers`) and a field `V_n`: `X` is small and old, and `χ_{n,Λ}` and the test
function `χ_n` of the label on the cubes of `𝗌_n` in `X ∩ Ω_n^{∼4}` do not vanish at `V_n`
(`Label.IsBoxTested`; "let `V_n` be as in `prop:box-background`"; `box_background`). -/
structure DenominatorHyp [NeZero N] {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (a : AdmissibleConstants) (γ₀ : ℝ)
    (S : ParameterSystem) (ĝ : ℕ → ℝ) (𝔫 : StageNumbers S.toCubeSystem G) {n : ℕ}
    (ℓ : Label S.toCubeSystem n) (P : ROperationParams) (X : Finset (S.pi n ℓ.ord_le).Idx)
    (V : GField G (S.cellNum n)) : Prop
    extends DenominatorNumbers K hr hG eMc a γ₀ S ĝ 𝔫 n, ℓ.IsBoxTested P X 𝔫 V where
  /-- `X` is a small and old component (`def:treated-components`). -/
  isSmallOld : ℓ.IsSmallOld P.toOperationParams X

end Label

end WilsonLoop

end CoreLean
