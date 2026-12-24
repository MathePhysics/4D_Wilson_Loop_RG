module

public import CoreLean.RetainedSupportMovedGauge
public import CoreLean.RetainedBackgroundLayerAnalytic

@[expose] public section

/-! Holomorphy of the moved layer data on a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet LayerBump LatticePaths RelativeAverage BlockHolonomies NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Rows[" S "]" => LBond S → Mat
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The plaquettes on a support furnish the row-box charts for its
holomorphic moved layer data. -/
theorem retained_support_moved_layer_chart_at (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧ ∀ S : SeqDom, S.L = L →
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Fine[S])) (Ω : Set (Torus[S])), S.IsWide Ω → S.ef ⁻¹' Ω ⊆ W →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ r → LatticeKappa.IsGField G U →
      RetainedBaseFieldBounds hG W U α →
    ∀ (A : Forms[S]), landauFieldNorm U (fun _ => 1) A ≤ r →
    ∀ c : LBond S, AnalyticAt ℂ (fun X : Forms[S] =>
      (layerData S (AverageHolo.moveC U (aC S • X)) c : Mat)) A := by
  obtain ⟨r, hr, hRows⟩ := retained_background_moved_layer_analytic_on_rows G hGc L hL
  refine ⟨r, hr, ?_⟩
  intro S hSL hSize hRM W Ω hΩ hW U α hα hαr hU hReg
  apply hRows S hSL hSize hRM U hU α hα hαr
  intro c hc i k x hP
  have hAt (z : Fine[S]) (hz : z ∈ rowBox S c) : z ∈ W ∩ S.toDomSeq.Ω (c.scale - 1) :=
    ⟨hW (rowBox_mem_dirichlet S hRM (retained_nested_wide_margin Ω hΩ) c hc hz),
      S.mem_toDomSeq_Ω.mpr (rowBox_mem_prev S hRM c hz)⟩
  exact (hReg (c.scale - 1) ((Nat.sub_le _ _).trans c.property.1)).1 i k x
    ⟨hAt _ hP.1, hAt _ hP.2.1, hAt _ hP.2.2.1, hAt _ hP.2.2.2⟩

/-- The identity extension is the canonical instance of the continued
layer chart. -/
theorem retained_support_moved_layer_chart (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧ ∀ S : SeqDom, S.L = L →
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Fine[S])) (Ω : Set (Torus[S])), S.IsWide Ω → S.ef ⁻¹' Ω ⊆ W →
    ∀ (U₀ : SupportedConfig S W N) (α : ℝ), 0 ≤ α → α ≤ r → SupportedRegularField S hG W U₀ α →
    ∀ (A : Forms[S]), landauFieldNorm (supportedConfigValue S W U₀) (fun _ => 1) A ≤ r →
    ∀ c : LBond S, AnalyticAt ℂ (fun X : Forms[S] =>
      (layerData S (AverageHolo.moveC (supportedConfigValue S W U₀) (aC S • X)) c : Mat)) A := by
  obtain ⟨r,hr,hChart⟩ := retained_support_moved_layer_chart_at G hG hGc L hL
  refine ⟨r,hr,?_⟩
  intro S hSL hSize hRM W Ω hΩ hW U₀ α hα hαr hReg
  exact hChart S hSL hSize hRM W Ω hΩ hW _ α hα hαr (supportedConfigValue_isGField S G W U₀ hReg.1) hReg.2

/-- The prescribed-data identity at real points of a supported move
extends to its complex Lie data, using only the layer rows of the support. -/
theorem retained_support_moved_layer_eq_of_real (hG : G.LieInput) (hGc : IsClosed G.mats)
    (W : Set (Fine[S])) (U : Cfg[S]) (V₀ : LBond S → Matˣ) (φ : Rows[S] → Forms[S]) {r : ℝ} (hr : 0 < r) :
    let Z (B : Rows[S]) := AverageHolo.moveC U (aC S • φ B)
    let w (B : Rows[S]) := principalAdmissibleTransformation S .mean U (Z B)
    (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ φ B) →
    (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lieC) → ∀ c ∈ retainedLayerBonds S (S.ef '' W),
      AnalyticAt ℂ (fun X : Forms[S] => (layerData S (AverageHolo.moveC U (aC S • X)) c : Mat)) (φ B)) →
    (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lieC) → ∀ x,
      AnalyticAt ℂ (fun X : Forms[S] =>
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • X)) x : Mat)) (φ B)) →
    (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) → ∀ c ∈ retainedLayerBonds S (S.ef '' W),
      layerData S ((Z B).gauge (w B)) c = retainedBackgroundMovedData V₀ B c) →
    ∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lieC) → ∀ c ∈ retainedLayerBonds S (S.ef '' W),
      layerData S ((Z B).gauge (w B)) c = retainedBackgroundMovedData V₀ B c := by
  intro Z w hφ hM hW hReal B hB hLie c hc
  apply Units.ext
  let F (B : Rows[S]) := (layerData S ((Z B).gauge (w B)) c : Mat)
  let H (B : Rows[S]) := (retainedBackgroundMovedData V₀ B c : Mat)
  change F B = H B
  refine retained_background_extend_real_lie_identity hG hGc hr F H ?_ ?_ ?_ B hB hLie
  · intro E hE hLieE
    exact (retained_background_gauged_layer_analytic U (φ E) c (hM E hE hLieE c hc)
      (hW E hE hLieE)).comp_of_eq (hφ E hE hLieE) rfl
  · intro E _ _
    exact retained_background_moved_data_analyticAt V₀ E c
  · intro E hE hLieE
    exact congrArg (fun v : Matˣ => (v : Mat)) (hReal E hE hLieE c hc)

end

end CoreLean.RetainedVariational
