import CoreLean.RetainedSupportOrbitInduction
import CoreLean.RetainedLandauBoxAxial
import CoreLean.RetainedSupportedCriticalCurrent

/-! The supported minimum and its full gauge orbit from the supported comparison. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedAxialRepresentative WalkLocal
  BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

/-- The minimal supported field with the improved regularity bound, and
all of its critical and minimal representatives in the original fibre. -/
def RetainedSupportedMinimalOrbitAt (hG : G.LieInput) (S : SeqDom) (W : Set (Fine[S]))
    (V : LBond S → Matˣ) (aV0 α : ℝ) : Prop :=
  ∃ U : SupportedConfig S W N,
    SupportedRegularField S hG W U α ∧ SupportedMinimalField S hG W aV0 V U ∧
    (∀ X : SupportedConfig S W N,
      (X ∈ SupportedDataFibre S W V ∧ SupportedRegularField S hG W X aV0 ∧ SupportedCriticalField S hG W X) ↔
      ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ X = gaugeSupportedConfig S W u U) ∧
    (∀ X : SupportedConfig S W N, SupportedMinimalField S hG W aV0 V X → SupportedCriticalField S hG W X)

/-- Every regular critical field in the supported orbit minimises the
physical supported action. -/
theorem RetainedSupportedMinimalOrbitAt.minimum_of_critical {hG : G.LieInput}
    {S : SeqDom} {W : Set (Fine[S])} {V : LBond S → Matˣ} {aV0 α : ℝ}
    (h : RetainedSupportedMinimalOrbitAt hG S W V aV0 α) (X : SupportedConfig S W N)
    (hV : X ∈ SupportedDataFibre S W V) (hReg : SupportedRegularField S hG W X aV0)
    (hCrit : SupportedCriticalField S hG W X) : SupportedMinimalField S hG W aV0 V X := by
  obtain ⟨U, _, hMin, hOrbit, _⟩ := h
  obtain ⟨u, _, _, hX⟩ := (hOrbit X).mp ⟨hV, hReg, hCrit⟩
  have hAction : supportAction S W X = supportAction S W U := by
    rw [hX, gaugeSupportedConfig, supportAction_gauge, support_config_restrict]
  exact ⟨hV, hReg, fun Y hy hYr => hAction.trans_le (hMin.2.2 Y hy hYr)⟩

/-- Each member of the critical orbit has the improved plaquette and
current bounds of the minimiser selected by the support theorem. -/
theorem RetainedSupportedMinimalOrbitAt.regular_of_critical {hG : G.LieInput}
    {S : SeqDom} {W : Set (Fine[S])} {V : LBond S → Matˣ} {aV0 α : ℝ}
    (h : RetainedSupportedMinimalOrbitAt hG S W V aV0 α)
    (hComplex : G.carrier ≤ G.complexified) (X : SupportedConfig S W N)
    (hV : X ∈ SupportedDataFibre S W V) (hReg : SupportedRegularField S hG W X aV0)
    (hCrit : SupportedCriticalField S hG W X) : SupportedRegularField S hG W X α := by
  obtain ⟨U,hU,_,hOrbit,_⟩ := h
  obtain ⟨u,hu,_,hX⟩ := (hOrbit X).mp ⟨hV,hReg,hCrit⟩
  rw [hX]
  exact gauge_supported_regular S hG W hComplex u hu U hU

/-- Tightening the cutoff keeps the chosen physical representative. -/
theorem retained_supported_minimal_orbit_shrink_representative {hG : G.LieInput}
    {S : SeqDom} {W : Set (Fine[S])} {V : LBond S → Matˣ} {aV0 aSmall α : ℝ}
    (U : SupportedConfig S W N)
    (hU : SupportedRegularField S hG W U α) (hMin : SupportedMinimalField S hG W aV0 V U)
    (hOrbit : ∀ X : SupportedConfig S W N,
      (X ∈ SupportedDataFibre S W V ∧ SupportedRegularField S hG W X aV0 ∧ SupportedCriticalField S hG W X) ↔
      ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ X = gaugeSupportedConfig S W u U)
    (hCritical : ∀ X : SupportedConfig S W N, SupportedMinimalField S hG W aV0 V X → SupportedCriticalField S hG W X)
    (hComplex : G.carrier ≤ G.complexified) (hSmall : aSmall ≤ aV0) (hα : α ≤ aSmall) :
    SupportedMinimalField S hG W aSmall V U ∧
    (∀ X : SupportedConfig S W N,
      (X ∈ SupportedDataFibre S W V ∧ SupportedRegularField S hG W X aSmall ∧ SupportedCriticalField S hG W X) ↔
      ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ X = gaugeSupportedConfig S W u U) ∧
    (∀ X : SupportedConfig S W N, SupportedMinimalField S hG W aSmall V X → SupportedCriticalField S hG W X) := by
  have hUSmall := retained_supported_regularField_mono hG S W U hα hU
  have hMinSmall : SupportedMinimalField S hG W aSmall V U := by
    refine ⟨hMin.1,hUSmall,fun X hX hReg => ?_⟩
    exact hMin.2.2 X hX (retained_supported_regularField_mono hG S W X hSmall hReg)
  refine ⟨hMinSmall,?_,?_⟩
  · intro X
    constructor
    · rintro ⟨hX,hReg,hCrit⟩
      exact (hOrbit X).mp ⟨hX,retained_supported_regularField_mono hG S W X hSmall hReg,hCrit⟩
    · intro hGauged
      obtain ⟨hX,_,hCrit⟩ := (hOrbit X).mpr hGauged
      obtain ⟨u,hu,_,he⟩ := hGauged
      exact ⟨hX,he.symm ▸ gauge_supported_regular S hG W hComplex u hu U hUSmall,hCrit⟩
  · intro X hX
    have hReg := retained_supported_regularField_mono hG S W X hSmall hX.2.1
    have hEqual := le_antisymm (hX.2.2 U hMin.1 hUSmall) (hMin.2.2 X hX.1 hReg)
    apply hCritical X
    exact ⟨hX.1,hReg,fun Y hY hRegY => hEqual.le.trans (hMin.2.2 Y hY hRegY)⟩

/-- The same minimiser and gauge orbit remain valid at a smaller
regularity cutoff that still contains the improved orbit bound. -/
theorem RetainedSupportedMinimalOrbitAt.shrink_cutoff {hG : G.LieInput}
    {S : SeqDom} {W : Set (Fine[S])} {V : LBond S → Matˣ} {aV0 aSmall α : ℝ}
    (h : RetainedSupportedMinimalOrbitAt hG S W V aV0 α) (hComplex : G.carrier ≤ G.complexified)
    (hSmall : aSmall ≤ aV0) (hα : α ≤ aSmall) :
    RetainedSupportedMinimalOrbitAt hG S W V aSmall α := by
  obtain ⟨U, hU, hMin, hOrbit, hCritical⟩ := h
  exact ⟨U, hU,
    retained_supported_minimal_orbit_shrink_representative U hU hMin hOrbit hCritical hComplex hSmall hα⟩

/-- Gauges that fix the determining points preserve the prescribed supported data. -/
theorem retained_support_gauge_fixed_data (S : SeqDom) (W : Set (Fine[S])) (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V : LBond S → Matˣ) (U : SupportedConfig S W N)
    (hU : U ∈ SupportedDataFibre S W V) (u : Fine[S] → Matˣ) (hu : FixesDetermining S u) :
    gaugeSupportedConfig S W u U ∈ SupportedDataFibre S W V := by
  intro c hc
  let F := supportedConfigValue S W U
  change layerData S (supportedConfigValue S W (restrictSupport S W (F.gauge u))) c = V c
  rw [supportSetting_restricted_data S W hW hRM (F.gauge u) c hc,
    layerData_gauge_fixing_determining S F u hu ((by omega : S.L ≤ 2 * S.L).trans hRM)]
  exact hU c hc

/-- The physical supported action comparison gives the full minimal
orbit once the ascending induction supplies a small critical field. -/
theorem retained_support_minimal_orbit_of_comparison (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cCov : ℝ, 0 < cCov ∧ ∀ S : SeqDom, S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Fine[S])), SupportCollar S W → ∀ (aV0 α : ℝ), 0 ≤ aV0 → aV0 ≤ cCov → α ≤ aV0 →
    ∀ V : LBond S → Matˣ,
    (∃ U : SupportedConfig S W N, U ∈ SupportedDataFibre S W V ∧
      SupportedRegularField S hG W U α ∧ SupportedCriticalField S hG W U) →
    (∀ U ∈ SupportedDataFibre S W V, SupportedRegularField S hG W U aV0 → SupportedCriticalField S hG W U →
      ∀ X ∈ SupportedDataFibre S W V, SupportedRegularField S hG W X aV0 →
      supportAction S W U ≤ supportAction S W X ∧
      (supportAction S W U = supportAction S W X →
        ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ X = gaugeSupportedConfig S W u U)) →
    RetainedSupportedMinimalOrbitAt hG S W V aV0 α := by
  obtain ⟨cCov, hcCov, hCov⟩ := retained_support_problem_covariance hG hGc hconn L hL
  refine ⟨cCov, hcCov, ?_⟩
  intro S hSL hRM W hW aV0 α haV0 haCov hα V hStart hCompare
  obtain ⟨U, hData, hReg, hCrit⟩ := hStart
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (by omega : 2 * S.L ≤ 4 * S.L).trans hRM
  have hReg₀ : SupportedRegularField S hG W U aV0 := by
    refine ⟨hReg.1, ?_⟩
    intro j hj
    obtain ⟨hP, hJ⟩ := hReg.2 j hj
    exact ⟨fun i k x hx => (hP i k x hx).trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _)),
      fun i x hx hx' hs => (hJ i x hx hx' hs).trans
        (div_le_div_of_nonneg_right hα (pow_nonneg (Lattices.sp_pos S.Lpos _).le _))⟩
  have hCmp := hCompare U hData hReg₀ hCrit
  have hMin : SupportedMinimalField S hG W aV0 V U := ⟨hData, hReg₀, fun X hF hR => (hCmp X hF hR).1⟩
  have hGauge (u : Fine[S] → Matˣ) (hu : ∀ x, u x ∈ G.carrier) (hFix : FixesDetermining S u) :
      gaugeSupportedConfig S W u U ∈ SupportedDataFibre S W V ∧
      SupportedRegularField S hG W (gaugeSupportedConfig S W u U) aV0 ∧
      SupportedCriticalField S hG W (gaugeSupportedConfig S W u U) := by
    obtain ⟨hBij, _, hC, _, _⟩ := hCov S hSL hRM₂ W hW aV0 haV0 haCov V u hu
    have hMem : U ∈ SupportedDataFibre S W V ∩ {Y | SupportedRegularField S hG W Y aV0} := ⟨hData, hReg₀⟩
    exact ⟨retained_support_gauge_fixed_data S W hW hRM₂ V U hData u hFix, (hBij.1 hMem).2, hC U hMem hCrit⟩
  refine ⟨U, hReg, hMin, ?_, ?_⟩
  · intro X
    constructor
    · rintro ⟨hF, hR, hC⟩
      exact (hCmp X hF hR).2 (le_antisymm (hCmp X hF hR).1 ((hCompare X hF hR hC U hData hReg₀).1))
    · rintro ⟨u, hu, hFix, rfl⟩
      exact hGauge u hu hFix
  · intro X hMinX
    have he := le_antisymm (hCmp X hMinX.1 hMinX.2.1).1 (hMinX.2.2 U hData hReg₀)
    obtain ⟨u, hu, hFix, rfl⟩ := (hCmp X hMinX.1 hMinX.2.1).2 he
    exact (hGauge u hu hFix).2.2

end

end CoreLean.RetainedVariational
