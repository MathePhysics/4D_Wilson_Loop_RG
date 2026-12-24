module

public import CoreLean.RetainedMinimalOrbitGauge
public import CoreLean.RetainedCriticalRegularSolution

@[expose] public section

/-! The zero solution and admissible axial uniqueness on the regular fibre. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  RetainedAxialRepresentative PairConcrete RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))

omit [NeZero N] in
/-- Applying the physical constraint field to identical data gives zero. -/
theorem minimal_orbit_constraint_self (V : LBond S → Matˣ) :
    constraintField S .mean V V = 0 := by
  have hFactor (j : ℕ) (x : Tor (ellT S.L S.mT)) :
      constraintFactor S .mean V V j x = 1 := by
    cases j with
    | zero => rfl
    | succ j =>
      classical
      simp only [constraintFactor]
      split
      · rfl
      · simp [expMeanLog, LogM_one, expU_zero]
  funext c
  simp [constraintField, hFactor, LogM_one]

/-- The improved critical fields in the regular data fibre are precisely
the determining-set gauge orbit of the chosen critical configuration. -/
theorem retained_minimal_orbit_global_uniqueness (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (V : LBond S → Matˣ) {aV0 αlc a₅ B₅ ε B₂ : ℝ} (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hGauge : RetainedMinimalOrbitGaugeAt hG S aV0)
    (hReg : RegularField S hG U aV0) (hU : U ∈ DataFibre S G V) (hCritical : CriticalField S hG U)
    (hSol : RetainedCriticalConfigurationsConclusion d a₅ B₅)
    (hCompare : RetainedCriticalComparisonAt d a₅)
    (hLandau : ∀ W ∈ DataFibre S G V, RegularField S hG W αlc →
      InAxialGauge S .mean U W → RetainedLandauGaugeAt S hG Ω U W ε B₂)
    (hSmall : B₂ * ε ≤ a₅) :
    RetainedMinimalOrbitUniquenessAt hG U V aV0 αlc := by
  intro hImprove W
  constructor
  · rintro ⟨hWF, hWReg, hWcrit⟩
    obtain ⟨g, hg, hXData, hXReg⟩ := minimal_orbit_axial hG hComplex hRM hGauge hReg hWReg hWF
    let X := W.gauge g
    have hXcrit : CriticalField S hG X := hGauge.critical W hWReg hWcrit g hg.1
    have hXlc : RegularField S hG X αlc := hImprove X hXData hXReg hXcrit
    obtain ⟨u, A, hu, hAdm, hA, hMove, hLandauA, hBounds, hRel⟩ :=
      hLandau X hXData hXlc hg.2.2
    let u' := fun x => (u x)⁻¹
    have hu' : ∀ x, u' x ∈ G.carrier := fun x => G.carrier.inv_mem (hu x)
    have hACrit : CriticalField S hG (AverageHolo.moveC U (aC S • A)) := by
      rw [← hMove]
      exact hGauge.critical X hXReg hXcrit u' hu'
    have hDatum : retainedLinearisingConstraint Ω U A = 0 := by
      funext c
      rw [retained_critical_torus_constraint, hRel, hXData.2, hU.2, minimal_orbit_constraint_self]
      rfl
    have hAn := (critical_regular_field_norm_of_regional S U A hBounds).trans hSmall
    have hAZero := hSol.2.1 A hA hLandauA hAn hACrit
    rw [hDatum, (hSol.2.2 hCritical).2.2] at hAZero
    have hXmove : X = U.gauge u := by
      have hr : (X.gauge u').gauge u = X := by
        simpa only [u', inv_inv] using (gauge_gauge_inv X u')
      calc
        X = (X.gauge u').gauge u := hr.symm
        _ = U.gauge u := by rw [hMove, hAZero, smul_zero, moveC_zero]
    have hXAx : InAxialGauge S .mean U (U.gauge u) := hXmove ▸ hg.2.2
    have he : X = U := hXmove.trans (hCompare.zero_axial u hu hAdm hXAx)
    have hg' : FixesDetermining S (fun x => (g x)⁻¹) := by
      intro p
      simpa only [_root_.inv_one] using congrArg (fun z : Matˣ => z⁻¹) (hg.2.1 p)
    exact ⟨fun x => (g x)⁻¹, fun x => G.carrier.inv_mem (hg.1 x), hg',
      by rw [← he]; exact (gauge_gauge_inv W g).symm⟩
  · rintro ⟨u, hu, hFix, rfl⟩
    have hF := DataFibre.gauge hU hu
    have hEq : gaugeLayerData S V u = V := by
      rw [← hU.2, ← layerData_gauge, layerData_gauge_fixing_determining S U u hFix hRM]
    rw [hEq] at hF
    exact ⟨hF, hReg.gauge hComplex u hu, hGauge.critical U hReg hCritical u hu⟩

end

end CoreLean.RetainedVariational
