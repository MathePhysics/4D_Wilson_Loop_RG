module

public import CoreLean.RetainedBackgroundConstraint
public import CoreLean.RetainedMinimalOrbitGauge
public import CoreLean.RetainedNearbyCritical

@[expose] public section

/-! Real minimality for the actual background solution and its
admissible axial representative. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  RetainedAxialRepresentative RelativeAverage PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Mat)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- The critical representative selected by the nearby-data theorem is
the unique axial point of the minimal orbit of its moved real data. -/
theorem retained_background_real_minimiser (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (V₀ : LBond S → Matˣ)
    (B : Rows) {aV0 s B₅ CJ : ℝ}
    (hU : RegularField S hG U aV0) (hGauge : RetainedMinimalOrbitGaugeAt hG S aV0)
    (hBudget : (1 + CJ) * (1 + 10 * B₅) * s ≤ aV0) :
    let V := retainedBackgroundMovedData V₀ B
    let A := retainedBackgroundSolution d V₀ B
    let Z := AverageHolo.moveC U (aC S • A)
    let w := principalAdmissibleTransformation S .mean U Z
    let W := Z.gauge w
    retainedBackgroundConstraint V₀ B = constraintField S .mean V (layerData S U) →
    RetainedNearbyCriticalConclusion hG S U V s B₅ CJ
      (fun b => retainedCriticalSolution d (fun c => b c.val))
      (fun b => retainedCriticalSolutionOne d (fun c => b c.val)) →
    (∃ U' : Cfg, MinimalField S hG aV0 V U' ∧
      ∀ Y : Cfg, Y ∈ DataFibre S G V → RegularField S hG Y aV0 → CriticalField S hG Y →
        ∃ u : Fine → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ Y = U'.gauge u) →
    (∀ x, w x ∈ G.carrier) ∧ RetainedGauge.Admissible S .mean U w ∧
      InAxialGauge S .mean U W ∧ MinimalField S hG aV0 V W ∧ CriticalField S hG W ∧
      ∀ W' : Cfg, W' ∈ DataFibre S G V → RegularField S hG W' aV0 →
        CriticalField S hG W' → InAxialGauge S .mean U W' → W' = W := by
  intro V A Z w W hEq hNear hOrbit
  have hA : A = retainedCriticalSolution d (fun c => constraintField S .mean V (layerData S U) c.val) := by
    unfold A retainedBackgroundSolution
    rw [hEq]
  obtain ⟨_, _, _, hReal, hAdm, hCrit, hData, hReg⟩ := hNear
  have hw : ∀ x, w x ∈ G.carrier := by dsimp only [w, Z]; rw [hA]; exact hReal
  have hAdm' : IsAdmissibleRepresentative S .mean U Z w := by
    dsimp only [w, Z]
    rw [hA]
    exact hAdm
  have hFibre : W ∈ DataFibre S G V := by
    dsimp only [W, w, Z]
    rw [hA]
    exact hData
  have hCritical : CriticalField S hG W := by
    dsimp only [W, w, Z]
    rw [hA]
    exact hCrit
  have hRegular : RegularField S hG W aV0 := by
    apply retained_regularField_mono hG S W hBudget
    dsimp only [W, w, Z]
    rw [hA]
    exact hReg
  obtain ⟨U', hMin, hOrbit⟩ := hOrbit
  obtain ⟨u, hu, hFix, hW⟩ := hOrbit W hFibre hRegular hCritical
  have hAxial : InAxialGauge S .mean U W := hAdm'.1
  refine ⟨hw, hAdm'.2.1, hAxial, ⟨hFibre, hRegular, ?_⟩, hCritical, ?_⟩
  · intro Y hY hRY
    rw [hW, action_gauge]
    exact hMin.2.2 Y hY hRY
  · intro Y hY hRY hCY hYA
    obtain ⟨v, hv, hVFix, hV⟩ := hOrbit Y hY hRY hCY
    obtain ⟨g, _, hUnique⟩ :=
      retained_axial_representative_unique S .mean U U' (hGauge.axial U hU) (hGauge.axial U' hMin.2.1)
    have huEq : u = g := hUnique u ⟨hu, hFix, hW ▸ hAxial⟩
    have hvEq : v = g := hUnique v ⟨hv, hVFix, hV ▸ hYA⟩
    rw [hV, hW, huEq, hvEq]

end

end CoreLean.RetainedVariational