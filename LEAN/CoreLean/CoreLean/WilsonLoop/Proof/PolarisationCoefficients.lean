module

public import CoreLean.WilsonLoop.Core.FamilyPolarisation
public import CoreLean.PolarisationProp

/-!
# Coefficients of the polarisation in the trace and normalised trace conventions

## Main definitions

* `PairSetting.IsPolarisationSetting` collects the conditions on a pair setting in
  Core `prop:polarisation`.
* `IsPolarisationCoeff` and `IsIsometryInvariant` express the trace expansion of the
  polarisation and its invariance under torus isometries.

## Main statement

`WilsonLoop.polarisationCoeff_eq_mul_of_zoneField` converts the coefficients for any two bonds.
It applies to a whole family or a partial sum. Only the germ of the complex function is needed.

## Implementation notes

The fields on single bonds test the complex Hessian. The factor `N` comes from the normalisation
of the scalar product on the real Lie algebra.

## References

Core `def:polarisation`(ii), `prop:polarisation`(ii).
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

namespace RetainedSmallField

/-- The five conditions on the pair setting in Core `prop:polarisation`. Goodness of the
reference constants and the lower bound on the rate are separate hypotheses. -/
structure PairSetting.IsPolarisationSetting {S : SeqDom} (Q : PairSetting hG S)
    {L₀ : ℕ} (P₀ : DerivedConstants hG L₀) : Prop where
  L_eq : S.L = L₀
  sameNumbers : Q.P.SameNumbers P₀
  ϱ_le_layer : Q.P.ϱ ≤ Q.layer.ϱb
  blockSize_le : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM
  βd_le_βb : Q.βd ≤ Q.P.βb

variable (S : SeqDom) {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}

/-- `P` gives the coefficients of the second derivative of `Φ` for the trace pairing
(Core `def:polarisation`(ii), with an arbitrary function of the complex bond fields). -/
def HasTraceHessian (Q : PairSetting hG S) (hj : j ≤ S.k)
    (Φ : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → ℂ)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) : Prop :=
  ∀ B₁ B₂, iteratedFDeriv ℂ 2 Φ 0 ![B₁, B₂] = ∑ b, ∑ b', P b b' *
    Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))

/-- `P` gives the coefficients of the polarisation `polForm S c E` of a family in the chart
`c`, for the trace pairing (Core `def:polarisation`(ii)). -/
def IsPolarisationCoeff (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) : Prop :=
  HasTraceHessian S Q hj (polPhi S c E) P

/-- Invariance under lattice isometries (Core `prop:polarisation`(ii)), with a sign for
each bond whose orientation is reversed. -/
def IsIsometryInvariant (Q : PairSetting hG S) (hj : j ≤ S.k)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ) : Prop :=
  ∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
    (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j)
    (b b' : LBond (zoneT S Q univ j hj)),
    P (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) b)
        (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) b') =
      lbSign r (zoneT S Q univ j hj) b * lbSign r (zoneT S Q univ j hj) b' * P b b'

end RetainedSmallField

namespace WilsonLoop

/-- For the restriction of a complex function to the real fields near zero, the coefficient
for the normalised trace is `N` times the coefficient for the trace (Core `def:polarisation`(ii)).
The calculations in `HasNearBounds.polarisationCoeff_eq` for partial sums and
`RegularTermsPresentation.polarisationKernel_eq` for real functions (after complexification)
are special cases. -/
theorem polarisationCoeff_eq_mul_of_zoneField [Nontrivial (GaugeGroup.LieSpace hG)]
    {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
    {Φ : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → ℂ}
    (hΦ : ContDiffAt ℂ 2 Φ 0) {n : ℕ} [NeZero n] (hn : nn (hS S) S.mT S.k j = n)
    {F : (Fin 4 × Site n → GaugeGroup.LieSpace hG) → ℂ}
    (hF : ∀ᶠ B in 𝓝 0, F B = Φ (zoneField S Q hj hn B))
    {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    (hP : HasTraceHessian S Q hj Φ P) (b b' : Fin 4 × Site n) :
    polarisationCoeff F b b' =
      N * P (levelBondEquiv S Q hj hn b) (levelBondEquiv S Q hj hn b') := by
  classical
  refine polarisationCoeff_eq_of_forall fun X Y ↦ ?_
  rw [polarisation_eq_iteratedFDeriv_of_eventuallyEq_comp (zoneField S Q hj hn) hΦ hF,
    hP, zoneField_single, zoneField_single, sum_sum_mul_trace_single,
    GaugeGroup.LieSpace.coe_toLieC, GaugeGroup.LieSpace.coe_toLieC,
    GaugeGroup.LieSpace.trace_val_mul_val, Complex.real_smul]
  push_cast
  ring

end WilsonLoop

end CoreLean
