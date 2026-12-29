module

public import CoreLean.WilsonLoop.Core.CarriedStep
public import CoreLean.WilsonLoop.Core.RIntegratedComplexIntegral

/-!
# The data of the operation for a term with a factor

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) is
applied to the terms of the numerator, which are the terms `τ_t` of the density with a further
factor `W` in the integrand ([WL] `eq:numerator-integral`; Supplement
`S-prop:ensemble-operation`).  The factor changes neither the fields of the term nor their measure,
so the integrals over the old fields (`ROperationData`) are those of `τ_t`.

## Main definitions

* `DensityTerm.ComponentForm.ROperationData.mulIntegrand`: the data of the operation for the term
  with the factor `W`.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.IsConstruction.mulIntegrand`: they are of the
  construction if those of `τ_t` are.
* `DensityTerm.ComponentForm.ROperationData.IsConstruction.complexIntegral_rCoreTerm_mulIntegrand`:
  the operation on the term with the factor is the new term with the carried factor.
* `CoreTerm.IsIntegratedOutSetting.mulIntegrand`: a factor keeps the hypotheses on a term of a fresh
  density.

## References

* Core, `def:r-operation`, `lem:stage-coordinates`; Supplement, `S-prop:ensemble-operation`; [WL]
  `eq:numerator-integral`, `eq:carried-step`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {W : t.Field → ℂ}

/-- The integral over the old fields of a component, for the term with a factor. -/
def ComponentIntegral.mulIntegrand {X : t.label.largeComponents} (K : f.ComponentIntegral P X)
    (hW : Measurable W) : (f.mulIntegrand W hW).ComponentIntegral P X where
  Coord := K.Coord
  ν := K.ν
  point := K.point
  measurable_point := K.measurable_point
  dens := K.dens
  measurable_dens := K.measurable_dens

/-- **The data of the operation for the term with a factor `W`** (Core, `def:r-operation`;
Supplement `S-prop:ensemble-operation`): those of the term. -/
def ROperationData.mulIntegrand (D : f.ROperationData P) (W : t.Field → ℂ) (hW : Measurable W) :
    (f.mulIntegrand W hW).ROperationData P where
  integral X := (D.integral X).mulIntegrand hW
  base := D.base

/-- **The data for the term with a factor are of the construction if those of the term are** (Core,
`lem:stage-coordinates`): the integrand with the factor vanishes where the integrand does. -/
theorem ROperationData.IsConstruction.mulIntegrand [NeZero N] {D : f.ROperationData P}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (h : D.IsConstruction S hL 𝔫 s)
    (hW : Measurable W) : (D.mulIntegrand W hW).IsConstruction S hL 𝔫 s where
  exists_isChangeOfVariables X hXS hX :=
    let ⟨A, hA, hA'⟩ := h.exists_isChangeOfVariables X hXS hX
    ⟨A, ⟨hA.measurableSet, hA.map_oldFields⟩, fun x hx ↦ hA' x (left_ne_zero_of_mul hx)⟩
  isOverSlab := h.isOverSlab
  exists_mass_le := h.exists_mass_le
  mass_ne_zero := h.mass_ne_zero

/-- **The operation on the term with the factor `W` is the new term with the carried factor, as
complex measures** (Core, `lem:r-term`; Supplement `S-prop:ensemble-operation`(ii); [WL]
`eq:carried-step`), for the integrals of the construction and a positive term of a fresh density
(`CoreTerm.IsIntegratedOutSetting`). -/
theorem ROperationData.IsConstruction.complexIntegral_rCoreTerm_mulIntegrand [NeZero N]
    {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {c : DensityConstants C G} {ρ : t.label.RChoice}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (hc : D.IsConstruction S hL 𝔫 s)
    (hρS : ρ.treated ⊆ S) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hS : t.IsIntegratedOutSetting P S 𝔫 r s c)
    (𝔱 : TransportRule G C.toScales) (hpos : t.IsPositive) (hW : Measurable W)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : GField G (C.cellNum n) → E) :
    ((D.mulIntegrand W hW).rCoreTerm hL 𝔫 r s c 𝔱 ρ).complexIntegral g =
      ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).mulIntegrand (D.rCarried hL 𝔫 r s W)
        (D.measurable_rCarried hW)).complexIntegral g :=
  integral_congr_ae ((hc.ae_integrand_mul_rCarried hρS hρ hS hpos W).mono fun y hy ↦
    congrArg (· • g (D.rBlock y)) hy.symm)

end DensityTerm.ComponentForm

/-- **A factor keeps the hypotheses on a term of a fresh density** ([WL] `sec:two-integrals`: the
terms of the numerator are those of the density with one more factor), if the term with the factor
is integrable; the factor need not be bounded. -/
theorem CoreTerm.IsIntegratedOutSetting.mulIntegrand [NeZero N] {t : CoreTerm C G n}
    {P : ROperationParams} {𝔫 : StageNumbers C G}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {c : DensityConstants C G}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (h : t.IsIntegratedOutSetting P S 𝔫 r s c) {W : t.Field → ℂ} (hW : Measurable W)
    (hF : Integrable (fun x ↦ t.integrand x * W x) t.measure) :
    (t.mulIntegrand W hW).IsIntegratedOutSetting P S 𝔫 r s c where
  toHistoryTests_eq := h.toHistoryTests_eq
  hasStageField x hx := h.hasStageField x (left_ne_zero_of_mul hx)
  freshTest_ne_zero x hx := h.freshTest_ne_zero x (left_ne_zero_of_mul hx)
  isBoxWeightMeasurable := h.isBoxWeightMeasurable
  integrable := hF

end WilsonLoop

end CoreLean
