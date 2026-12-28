module

public import CoreLean.RetainedSupportMinimiserComparison
public import CoreLean.RetainedBondProjection
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(iii), LP3e: the restriction of `U'` is minimal for `𝖲_Y`

`prop:comparison`(i) in the form `retained_comparison_base_in_orbit`, with a support `W ⊇ Y` of the given sequence
(criticality by `retained_support_critical_iff`) and the support `Y` of `𝖲_Y`.
* `supportedDataFibre_congr`, `supportedMinimal_congr`, `orbit_congr`: the supported fibre reads only the layer bonds
  of the support.
* `restrict_minimal_of_critical`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

theorem supportedDataFibre_congr {S : SeqDom} {W : Set Fine[S]} {V V' : LBond S → GLN}
    (h : ∀ c ∈ retainedLayerBonds S (S.ef '' W), V c = V' c) :
    SupportedDataFibre (N := N) S W V = SupportedDataFibre S W V' := by
  ext U
  constructor <;> intro hU c hc
  · rw [hU c hc, h c hc]
  · rw [hU c hc, ← h c hc]

theorem supportedMinimal_congr {hG : G.LieInput} {S : SeqDom} {W : Set Fine[S]} {V V' : LBond S → GLN} {a : ℝ}
    (h : ∀ c ∈ retainedLayerBonds S (S.ef '' W), V c = V' c) (U : SupportedConfig S W N) :
    SupportedMinimalField S hG W a V U ↔ SupportedMinimalField S hG W a V' U := by
  unfold SupportedMinimalField
  rw [supportedDataFibre_congr h]

theorem orbit_congr {hG : G.LieInput} {S : SeqDom} {W : Set Fine[S]} {V V' : LBond S → GLN} {a α : ℝ}
    (h : ∀ c ∈ retainedLayerBonds S (S.ef '' W), V c = V' c)
    (hO : RetainedSupportedMinimalOrbitAt hG S W V a α) : RetainedSupportedMinimalOrbitAt hG S W V' a α := by
  obtain ⟨X, hReg, hMin, hRep, hCrit⟩ := hO
  refine ⟨X, hReg, (supportedMinimal_congr h X).1 hMin, fun Z => ?_, fun Z hZ => hCrit Z ((supportedMinimal_congr h Z).2 hZ)⟩
  rw [← supportedDataFibre_congr h]
  exact hRep Z

/-- **`prop:comparison`(i)** (see the module documentation). -/
theorem restrict_minimal_of_critical (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) {S : SeqDom} (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (TY : SeqDom) (hL : S.L = TY.L) (hk : S.k = TY.k) (hm : S.mT = TY.mT)
    (hNest : ∀ j (x : Fine[S]), TY.ef (retained_comparison_lattice_size S TY hL hk hm ▸ x) ∈ TY.Ω j →
      S.ef x ∈ S.Ω j)
    (Yf : Set Fine[TY]) (hW : SupportCollar TY Yf) (hRM : 2 * TY.L ≤ TY.R * TY.L ^ TY.mM)
    (W : Set Fine[S]) (hcolW : SupportCollar S W)
    (hYW : ∀ x : Fine[TY], x ∈ Yf → ((retained_comparison_lattice_size S TY hL hk hm).symm ▸ x : Fine[S]) ∈ W)
    (U' : Cfg[S]) {aV0 α : ℝ} (hU : ∀ μ x, U' μ x ∈ G.carrier) (hReg : RetainedBaseFieldBounds (S := S) hG W U' aV0)
    (hCrit : CriticalField S hG U')
    (hOrbit : RetainedSupportedMinimalOrbitAt hG TY Yf
      (layerData TY (retained_comparison_lattice_size S TY hL hk hm ▸ U')) aV0 α) :
    SupportedMinimalField TY hG Yf aV0 (layerData TY (retained_comparison_lattice_size S TY hL hk hm ▸ U'))
        (restrictSupport TY Yf (retained_comparison_lattice_size S TY hL hk hm ▸ U')) ∧
      SupportedRegularField TY hG Yf (restrictSupport TY Yf (retained_comparison_lattice_size S TY hL hk hm ▸ U'))
        α := by
  have hCritU : SupportedCriticalField S hG W (restrictSupport S W U') :=
    (retained_support_critical_iff S hG W hcolW hRMS U').1 hCrit
  exact retained_comparison_base_in_orbit S TY hG (AverageHolo.carrier_le_complexified G hGc hconn) hL hk hm W Yf U'
    hcolW hW hRMS hRM aV0 α hCritU hReg (fun i x _ => hU i x) hNest hYW hOrbit

end RetainedSmallField
end CoreLean

end
