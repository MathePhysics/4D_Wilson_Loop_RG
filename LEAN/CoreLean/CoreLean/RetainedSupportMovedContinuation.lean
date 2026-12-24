module

public import CoreLean.RetainedSupportAxialLocality
public import CoreLean.RetainedSupportMovedMinimiser

@[expose] public section

/-! The complex moved minimiser is independent of the choice of continuation. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedAxialRepresentative
  WalkLocal PairConcrete BlockFormDirichlet RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => LBond S → Mat
local notation "Torus" => Tor (ellT S.L S.mT)

/-- A moved link in the actual principal gauge is holomorphic in the
Lie-valued data. -/
theorem RetainedSupportMovedMinimiserAt.analyticAt_link {hG : G.LieInput}
    {W : Set Fine} {Ω : Set Torus} {hΩ : S.IsWide Ω} {U : Cfg}
    {V₀ : LBond S → Matˣ} {D : Forms → retainedLayerBonds S Ω → Mat}
    {F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms} {r aV0 Cmm : ℝ}
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ r aV0 Cmm)
    (i : Fin 4) (x : Fine) (B : Rows) (hB : ‖B‖ < r) (hLie : ∀ c, B c ∈ G.lieC) :
    let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
    let Z (E : Rows) := AverageHolo.moveC U (aC S • A E)
    let u (E : Rows) := principalAdmissibleTransformation S .mean U (Z E)
    AnalyticAt ℂ (fun E => ((Z E).gauge (u E) i x : Mat)) B := by
  intro A Z u
  obtain ⟨hA, _, hu, _⟩ := h.2.2 B hB hLie
  have hZ : AnalyticAt ℂ (fun E => (Z E i x : Mat)) B :=
    (moveC_analyticAt U (aC S • A B) i x).comp_of_eq (hA.fun_const_smul (c := aC S)) rfl
  change AnalyticAt ℂ (fun E => ((Z E).gauge (u E) i x : Mat)) B
  simp only [Config.gauge, Units.val_mul]
  exact ((hu x).1.fun_mul hZ).fun_mul (inv_analyticAt ((hu (x + unit _ i)).1))

/-- Real orbit uniqueness and holomorphy identify the two physical
charts on the support throughout their common complex data ball. -/
theorem retained_support_moved_minimiser_continuation (hG : G.LieInput) (hGc : IsClosed G.mats)
    (W : Set Fine) (hW : SupportCollar S W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (Ω Ω' : Set Torus) (hΩ : S.IsWide Ω) (hΩ' : S.IsWide Ω')
    (U U' : Cfg) (hU : restrictSupport S W U = restrictSupport S W U')
    (V₀ : LBond S → Matˣ) (D : Forms → retainedLayerBonds S Ω → Mat)
    (D' : Forms → retainedLayerBonds S Ω' → Mat)
    (F₀ F₀' : lieForms (n := SequenceAverages.N0 S) hG → Forms)
    {r aV0 Cmm Cmm' : ℝ} (hr : 0 < r)
    (hChart : AxialTransportData G S .mean U)
    (hChartMin : ∀ X : SupportedConfig S W N, SupportedRegularField S hG W X aV0 →
      AxialTransportData G S .mean (supportedConfigValue S W X))
    (hOrbit : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) → ∃ α : ℝ,
      RetainedSupportedMinimalOrbitAt hG S W (retainedBackgroundMovedData V₀ B) aV0 α)
    (hMove : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ r aV0 Cmm)
    (hMove' : RetainedSupportMovedMinimiserAt hG W Ω' hΩ' U' V₀ D' F₀' r aV0 Cmm') :
    let Z (B : Rows) := AverageHolo.moveC U (aC S • retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ B)
    let Z' (B : Rows) := AverageHolo.moveC U' (aC S • retainedSupportMovedForm hG W Ω' hΩ' U' V₀ D' F₀' B)
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      restrictSupport S W ((Z B).gauge (principalAdmissibleTransformation S .mean U (Z B))) =
      restrictSupport S W ((Z' B).gauge (principalAdmissibleTransformation S .mean U' (Z' B))) := by
  intro Z Z'
  let X' (B : Rows) := (Z' B).gauge (principalAdmissibleTransformation S .mean U' (Z' B))
  refine retained_support_moved_continuation_eq hG hGc W Ω hΩ U V₀ D F₀ X' (α := aV0) hr ?_ ?_ ?_ ?_
  · intro b B hB hLie
    exact hMove.analyticAt_link b.val.1 b.val.2 B hB hLie
  · intro b B hB hLie
    exact hMove'.analyticAt_link b.val.1 b.val.2 B hB hLie
  · intro B hB hLie
    have hLieC (c : LBond S) : B c ∈ G.lieC := G.lie_subset_lieC (hLie c)
    obtain ⟨_, _, _, _, _, _, hAx, _, hMin, _⟩ := hMove.2.2 B hB hLieC
    obtain ⟨_, _, _, _, _, _, hAx', _, hMin', _⟩ := hMove'.2.2 B hB hLieC
    have ha := retained_support_axial_congr W hW hRM U' U (X' B) (X' B) hU.symm rfl hAx'
    exact ⟨(hMin hLie).2.2.2, hAx, (hMin' hLie).2.2.2, ha⟩
  · intro B hB hLie U₁ U₂ V hMin₁ hAx₁ hMin₂ hAx₂
    obtain ⟨_, h⟩ := hOrbit B hB hLie
    exact h.axial_minimum_unique W hW hRM U U₁ U₂ hChart (hChartMin _ hMin₁.2.1) hMin₁ hMin₂ hAx₁ hAx₂

end

end CoreLean.RetainedVariational
