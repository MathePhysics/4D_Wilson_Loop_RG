module

public import CoreLean.LP3d
public import CoreLean.RetainedSupportMinimiserComparison

@[expose] public section

/-! # `lem:layer-pair`(iii), LP3e: the restriction of `U'` is minimal for `𝖲_Y`

`prop:comparison`(i) in the form `retained_comparison_base_in_orbit`, with the support `𝕋` of the given sequence
(collar and criticality by `retained_support_critical_iff`) and the support `Y` of `𝖲_Y`.
* `supportedDataFibre_congr`, `supportedMinimal_congr`, `orbit_congr`: the supported fibre reads only the layer bonds
  of the support.
* `regularField_baseBounds`: `RegularField` gives `RetainedBaseFieldBounds` on `𝕋`.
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

/-- `RegularField` gives the bounds of `RetainedBaseFieldBounds` on `𝕋`. -/
theorem regularField_baseBounds {hG : G.LieInput} (S : SeqDom) (U : Cfg[S]) {α : ℝ} (hα : 0 ≤ α)
    (hU : RegularField S hG U α) : RetainedBaseFieldBounds (S := S) hG Set.univ U α := by
  intro j hj
  refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' _ => ?_⟩
  · by_cases hμν : μ = ν
    · subst hμν
      rw [LatticePaths.plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    · exact (hU.2 j hj).1 μ ν x hμν ⟨hP.1.2, hP.2.1.2, hP.2.2.1.2, hP.2.2.2.2⟩
  · exact (hU.2 j hj).2 μ x hx.2 hx'.2

/-- **`prop:comparison`(i)** (see the module documentation). -/
theorem restrict_minimal_of_critical (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) {S : SeqDom} (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (TY : SeqDom) (hL : S.L = TY.L) (hk : S.k = TY.k) (hm : S.mT = TY.mT)
    (hNest : ∀ j (x : Fine[S]), TY.ef (retained_comparison_lattice_size S TY hL hk hm ▸ x) ∈ TY.Ω j →
      S.ef x ∈ S.Ω j)
    (Yf : Set Fine[TY]) (hW : SupportCollar TY Yf) (hRM : 2 * TY.L ≤ TY.R * TY.L ^ TY.mM)
    (U' : Cfg[S]) {aV0 α : ℝ} (haV0 : 0 ≤ aV0) (hReg : RegularField S hG U' aV0) (hCrit : CriticalField S hG U')
    (hOrbit : RetainedSupportedMinimalOrbitAt hG TY Yf
      (layerData TY (retained_comparison_lattice_size S TY hL hk hm ▸ U')) aV0 α) :
    SupportedMinimalField TY hG Yf aV0 (layerData TY (retained_comparison_lattice_size S TY hL hk hm ▸ U'))
        (restrictSupport TY Yf (retained_comparison_lattice_size S TY hL hk hm ▸ U')) ∧
      SupportedRegularField TY hG Yf (restrictSupport TY Yf (retained_comparison_lattice_size S TY hL hk hm ▸ U'))
        α := by
  have hcol : SupportCollar S (Set.univ : Set Fine[S]) := fun _ _ _ _ => mem_univ _
  have hCritU : SupportedCriticalField S hG Set.univ (restrictSupport S Set.univ U') :=
    (retained_support_critical_iff S hG Set.univ hcol hRMS U').1 hCrit
  exact retained_comparison_base_in_orbit S TY hG (AverageHolo.carrier_le_complexified G hGc hconn) hL hk hm Set.univ Yf U'
    hcol hW hRMS hRM aV0 α hCritU (regularField_baseBounds S U' haV0 hReg) (fun i x _ => hReg.1 i x) hNest
    (fun _ _ => mem_univ _) hOrbit

end RetainedSmallField
end CoreLean

end
