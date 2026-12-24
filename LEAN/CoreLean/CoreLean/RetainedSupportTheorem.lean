module

public import CoreLean.RetainedSupportContinuedBackgroundTheorem
public import CoreLean.RetainedSupportedMinimalOrbit

@[expose] public section

/-! The supported variational theorem with a supplied continuation. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

/-- Gauge covariance of the variational problem on a support (Core, `lem:problem-covariance`, in
the setting of `thm:support`): for `2L ≤ RM` (`2 * S.L ≤ S.R * S.L ^ S.mM`) and every real gauge
transformation `u`, `U ↦ U^u` is a bijection of `𝔘(α) ∩ 𝔙(V₀)` onto `𝔘(α) ∩ 𝔙(V₀^u)` which
preserves the action and maps critical configurations to critical ones and minimal ones to minimal
ones, and `V₀^u` is regular with every constant for which `V₀` is.  The separation `2L ≤ RM`
enters in three places: the layer data on the support are read from the configuration on the
support (`support_layerData_local`), every plaquette of the data is conjugated by the gauge at its
initial site, also when an edge is an exterior average (`dataPlaquette_gauge`), and the critical
condition on the support is the one on the torus (`retained_support_critical_iff`). -/
def RetainedSupportCovarianceTheorem (hG : G.LieInput) (L : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Fine[S])), SupportCollar S W → ∀ (α : ℝ), 0 ≤ α → α ≤ δ →
    ∀ (V₀ : LBond S → Matˣ) (u : Fine[S] → Matˣ), (∀ x, u x ∈ G.carrier) →
      let V' := gaugeLayerData S V₀ u
      let F := fun V => SupportedDataFibre S W V ∩ {U | SupportedRegularField S hG W U α}
      Set.BijOn (gaugeSupportedConfig S W u) (F V₀) (F V') ∧
      (∀ U, supportAction S W (gaugeSupportedConfig S W u U) = supportAction S W U) ∧
      (∀ U ∈ F V₀, SupportedCriticalField S hG W U → SupportedCriticalField S hG W (gaugeSupportedConfig S W u U)) ∧
      (∀ U, SupportedMinimalField S hG W α V₀ U →
        SupportedMinimalField S hG W α V' (gaugeSupportedConfig S W u U)) ∧
      (∀ ε, SupportedRegularData S W V₀ ε → SupportedRegularData S W V' ε)

/-- The physical supported variational and class conclusions at the
selected common minimiser and operator constants. -/
structure RetainedSupportCoreTheoremAt (hG : G.LieInput) (L m₁ R₁ R₂ : ℕ)
    (ρ cBox BBox aV0 aV1 B₃ : ℝ) : Prop where
  covariance : RetainedSupportCovarianceTheorem hG L
  restriction : RetainedSupportRestrictionTheorem hG
  minimalOrbit : RetainedSupportOrbitAtCutoffs hG L m₁ R₂ aV0 aV1 B₃
  regularity : RetainedSupportedMinimiserClassTheoremAt hG L m₁ R₂ aV0 aV1 B₃
  continuedLandauCritical : RetainedSupportContinuedGaugeCriticalTheorem hG L m₁ R₁ R₂ ρ cBox BBox

/-- The full-domain case of the support theorem, including the
holomorphic background and real minimiser on the physical support. -/
structure RetainedSupportTheoremWithContinuation (hG : G.LieInput) (L m₁ R₁ R₂ : ℕ)
    (ρ cBox BBox aV0 aV1 B₃ : ℝ) (βb : ℝ := 1/2) : Prop where
  core : RetainedSupportCoreTheoremAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃
  continuedBackground : RetainedSupportContinuedBackgroundTheorem hG L m₁ R₁ R₂ aV0 aV1 B₃ βb

/-- Assemble the full-domain support theorem on the actual common grid. -/
theorem retained_support_on_grid_with_continued_charts (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L m₁ R₁ R₂ : ℕ)
    (hL : 3 ≤ L) (hm₁ : 2 ≤ m₁) (hR₂ : 5 * L ≤ R₂)
    (ρ cBox BBox aV0 aV1 B₃ : ℝ) (haV0 : 0 < aV0) (haV1 : 0 < aV1) (hB₃ : 1 ≤ B₃)
    (hOrbit : RetainedSupportOrbitAtCutoffs hG L m₁ R₂ aV0 aV1 B₃)
    (hFields : RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ρ cBox BBox) {βb : ℝ} :
    RetainedSupportCoreTheoremAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ ∧
      (RetainedSupportContinuedBackgroundCharts hG L m₁ R₁ R₂ aV0 aV1 B₃ βb →
        RetainedSupportTheoremWithContinuation hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ βb) := by
  have hCore : RetainedSupportCoreTheoremAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ :=
    ⟨retained_support_problem_covariance hG hGc hconn L hL, retained_support_restriction hG, hOrbit,
      retained_supported_minimiser_class_theorem hG L m₁ R₂ aV0 aV1 B₃ (by omega) hB₃ hOrbit,
      retained_support_continued_gauge_critical_of_plaquette_fields hG L m₁ R₁ R₂ (by omega) ρ cBox BBox hFields⟩
  refine ⟨hCore, fun hCharts => ⟨hCore, ?_⟩⟩
  exact retained_support_continued_background_of_charts hG hGc hconn L m₁ R₁ R₂ hL hm₁ hR₂
    aV0 aV1 B₃ haV0 haV1 hB₃ hOrbit hCharts

/-- Select the common physical grid and the exact minimiser up front.
The supplied-continuation background uses the same supported orbit. -/
theorem retained_support_with_continued_charts (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ := 0) :
    ∃ (m₁ R₁ R₂ : ℕ) (ρ cBox BBox aV0 aV1 B₃ : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ R₁ ≤ R₂ ∧ 0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧
      RetainedSupportCoreTheoremAt hG R.L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ ∧
      (RetainedSupportContinuedBackgroundCharts hG R.L m₁ R₁ R₂ aV0 aV1 B₃ →
        RetainedSupportTheoremWithContinuation hG R.L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃) := by
  obtain ⟨m₁, R₁, ρ, cBox, BBox, c₄, Cpf, c₅, a₅, cb, CJ, B₅, C₃,
    hm₁, hm₂, hR₁, _, _, _, hP36, hSupport, _⟩ :=
    retained_supported_minimal_orbit R hG hGc hconn mMin
  obtain ⟨R₂, aV0, aV1, B₃, hR₂, _, haV0, haV1, hB₃, _, _, _, _, _, _, _, _, _, hOrbit⟩ := hSupport
  have hR : 5 * R.L ≤ R₂ := by omega
  have h := retained_support_on_grid_with_continued_charts hG hGc hconn R.L m₁ R₁ R₂
    R.three_le_L hm₂ hR ρ cBox BBox aV0 aV1 B₃ haV0 haV1 hB₃ hOrbit hP36 (βb := 1/2)
  exact ⟨m₁, R₁, R₂, ρ, cBox, BBox, aV0, aV1, B₃, hm₁, hm₂, hR₁, hR₂, haV0, haV1, hB₃, h.1, h.2⟩

end

end CoreLean.RetainedVariational