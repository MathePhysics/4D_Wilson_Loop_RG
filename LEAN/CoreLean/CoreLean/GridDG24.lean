module

public import CoreLean.GridDG23

@[expose] public section

/-! # `lem:derived-grid-maps`, DG8c: the moved configurations at complex points

The functions `B ↦ U'(B')(τb)` (`B'` the carried function, `WGrid.rowMap`) and `B ↦ U(B)(b)` are holomorphic at the
points `B` with values in `𝔤^c` and `‖B‖_∞` below both radii (`chart_moved_analyticAt` and `WGrid.rowMap_analyticAt`),
and they agree at the real ones (`WGrid.moved_real_point`). So they agree at all of them, by `lem:real-points`(i) in
the form `extend_real_identity_weighted` (`WGrid.moved_identity`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput} [NeZero N] (P : DerivedConstants hG G.T.L) {mc m : ℕ}
  (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT)
  (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : P.m₁ ≤ mc)

local notation "M" => minimalSeq G.T P.m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' P.m₁ mc Z' m hm' hmc'
local notation "A" => retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
  (retained_base_cells hm₁)
local notation "Yf" => SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁
  (retained_base_cells hm₁)) ⁻¹' Z
local notation "Yf'" => SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
  (retained_base_cells hm₁)) ⁻¹' Z'
local notation "P'" => P.recast G.hL

/-- **The moved configurations of corresponding moved-minimiser data agree at the complex points**: the general form
of `moved_identity` (see `moved_real_point_gen`). -/
theorem moved_identity_gen (hGc : IsClosed Gg.mats) (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T')
    (hr : ∀ j < m, 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T')
    (hcol : SupportCollar (A) (Yf)) (hcol' : SupportCollar (A') (Yf'))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hRM' : 2 * (A').L ≤ (A').R * (A').L ^ (A').mM)
    {cax : ℝ} (hAxC : ∀ (X : SupportedConfig (A') (Yf') N) (α : ℝ), 0 ≤ α → (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (A') hG (Yf') X α → AxialTransportData Gg (A') .mean (supportedConfigValue (A') (Yf') X))
    (hAxG : G.τ.σ = 1 ∨ ∀ (X : SupportedConfig (A) (Yf) N) (α : ℝ), 0 ≤ α → (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (A) hG (Yf) X α → AxGood (A) (supportedConfigValue (A) (Yf) X))
    (hComplex : Gg.carrier ≤ Gg.complexified)
    {Ω₁ : Set (Tor (ellT (A).L (A).mT))} {Ω₂ : Set (Tor (ellT (A').L (A').mT))}
    (hΩ₁ : (A).IsWide Ω₁) (hΩ₂ : (A').IsWide Ω₂)
    (U₀ : SupportedConfig (A) (Yf) N) (U₀' : SupportedConfig (A') (Yf') N)
    (hax : IsAxialGauge (A) (supportedConfigValue (A) (Yf) U₀))
    (hax' : IsAxialGauge (A') (supportedConfigValue (A') (Yf') U₀'))
    (V₀ : LBond (A) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V₀' : LBond (A') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hV₀ : ∀ c hc hend, V₀' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V₀ c)
    (D₁ : Form1 N (SequenceAverages.N0 (A)) → BlockFormDirichlet.retainedLayerBonds (A) Ω₁ → Mat)
    (F₁ : lieForms (n := SequenceAverages.N0 (A)) hG → Form1 N (SequenceAverages.N0 (A)))
    (D₂ : Form1 N (SequenceAverages.N0 (A')) → BlockFormDirichlet.retainedLayerBonds (A') Ω₂ → Mat)
    (F₂ : lieForms (n := SequenceAverages.N0 (A')) hG → Form1 N (SequenceAverages.N0 (A')))
    {r₁ r₂ a Cmm₁ Cmm₂ : ℝ}
    (hmv : RetainedSupportMovedMinimiserAt (S := (A)) hG (Yf) Ω₁ hΩ₁ (supportedConfigValue (A) (Yf) U₀) V₀ D₁ F₁
      r₁ a Cmm₁)
    (hmv' : RetainedSupportMovedMinimiserAt (S := (A')) hG (Yf') Ω₂ hΩ₂ (supportedConfigValue (A') (Yf') U₀') V₀' D₂
      F₂ r₂ a Cmm₂)
    {r₀ : ℝ} (hOrbAll : ∀ B : LBond (A) → Mat, ‖B‖ < r₀ → ‖B‖ < r₁ → ‖B‖ < r₂ → (∀ c, B c ∈ Gg.lie) →
      ∃ α : ℝ, 0 ≤ α ∧ (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
        RetainedSupportedMinimalOrbitAt hG (A') (Yf')
          (retainedBackgroundMovedData V₀' (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B)) a α)
    (B : LBond (A) → Mat) (hB0 : ‖B‖ < r₀) (hB : ‖B‖ < r₁) (hB' : ‖B‖ < r₂)
    (hBl : ∀ c, B c ∈ Gg.lieC) :
    ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportMovedConfig hG (Yf') Ω₂ hΩ₂ (supportedConfigValue (A') (Yf') U₀') V₀' D₂ F₂
          (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B) (G.τ.σ μ) (G.τ.map x) =
        supportMovedConfig hG (Yf) Ω₁ hΩ₁ (supportedConfigValue (A) (Yf) U₀) V₀ D₁ F₁ B μ x := by
  intro μ x hx
  set r := min r₀ (min r₁ r₂) with hr_def
  have hr0 : 0 < r := lt_min (lt_of_le_of_lt (norm_nonneg B) hB0)
    (lt_min (lt_of_le_of_lt (norm_nonneg B) hB) (lt_of_le_of_lt (norm_nonneg B) hB'))
  have hbox : ∀ X : LBond (A) → Mat, (∀ i, (fun _ => (1 : ℝ)) i * ‖X i‖ < r) →
      ‖X‖ < r₀ ∧ ‖X‖ < r₁ ∧ ‖X‖ < r₂ := by
    intro X hX
    have hn : ‖X‖ < r := (pi_norm_lt_iff hr0).2 fun i => by simpa using hX i
    exact ⟨lt_of_lt_of_le hn (min_le_left _ _), lt_of_lt_of_le hn ((min_le_right _ _).trans (min_le_left _ _)),
      lt_of_lt_of_le hn ((min_le_right _ _).trans (min_le_right _ _))⟩
  have h0C : (0 : Mat) ∈ Gg.lieC := GaugeGroup.lie_subset_lieC Gg.zero_mem_lie
  apply Units.ext
  refine extend_real_identity_weighted (G := Gg) hG hGc (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hr0
    (fun X => ((supportMovedConfig hG (Yf') Ω₂ hΩ₂ (supportedConfigValue (A') (Yf') U₀') V₀' D₂ F₂
      (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X) (G.τ.σ μ) (G.τ.map x) : Matˣ) : Mat))
    (fun X => ((supportMovedConfig hG (Yf) Ω₁ hΩ₁ (supportedConfigValue (A) (Yf) U₀) V₀ D₁ F₁ X μ x : Matˣ) : Mat))
    ?_ ?_ ?_ B ?_ hBl
  · intro X hX hXl
    obtain ⟨-, -, hX'⟩ := hbox X hX
    have hrX : ‖G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X‖ < r₂ :=
      lt_of_le_of_lt (G.norm_rowMap_le hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X) hX'
    have hrXl : ∀ c', G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X c' ∈ Gg.lieC := fun c' =>
      G.rowMap_mem hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X (fun Y => Y ∈ Gg.lieC) h0C hXl c'
    exact (supportMovedConfig_analyticAt (Yf') Ω₂ hΩ₂ _ V₀' D₂ F₂ hmv' _ hrX hrXl (G.τ.σ μ) (G.τ.map x)).comp
      (G.rowMap_analyticAt hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' X)
  · intro X hX hXl
    obtain ⟨-, hX, -⟩ := hbox X hX
    exact supportMovedConfig_analyticAt (Yf) Ω₁ hΩ₁ _ V₀ D₁ F₁ hmv X hX hXl μ x
  · intro X hX hXr
    obtain ⟨hX0, hX1, hX2⟩ := hbox X hX
    obtain ⟨α, hα, hαc, hOrb⟩ := hOrbAll X hX0 hX1 hX2 hXr
    exact congrArg Units.val (G.moved_real_point_gen P hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hrad hr
      hcol hcol' hRM hRM' hAxC hAxG hComplex hΩ₁ hΩ₂ U₀ U₀' hax hax' V₀ V₀' hV₀ D₁ F₁ D₂ F₂ hmv hmv' X hX1 hX2 hXr hα
      hαc hOrb μ x hx)
  · intro i
    exact lt_of_le_of_lt (by simpa using norm_le_pi_norm B i) (lt_min hB0 (lt_min hB hB'))

/-- **The moved configurations of corresponding charts agree at the complex points** (see the module
documentation). -/
theorem moved_identity (hGc : IsClosed Gg.mats) (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T')
    (hr : ∀ j < m, 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T')
    (hcol : SupportCollar (A) (Yf)) (hcol' : SupportCollar (A') (Yf'))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hRM' : 2 * (A').L ≤ (A').R * (A').L ^ (A').mM)
    {cax : ℝ} (hAxC : ∀ (X : SupportedConfig (A') (Yf') N) (α : ℝ), 0 ≤ α → (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (A') hG (Yf') X α → AxialTransportData Gg (A') .mean (supportedConfigValue (A') (Yf') X))
    (hAxG : G.τ.σ = 1 ∨ ∀ (X : SupportedConfig (A) (Yf) N) (α : ℝ), 0 ≤ α → (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (A) hG (Yf) X α → AxGood (A) (supportedConfigValue (A) (Yf) X))
    (hComplex : Gg.carrier ≤ Gg.complexified)
    (U V : SupportedConfig (A) (Yf) N) (U' V' : SupportedConfig (A') (Yf') N)
    (hU' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) U μ x)
    (d : SupportChart hG (M) P hm₁ Z U V) (d' : SupportChart hG (M') (P') hm₁ Z' U' V')
    {r₀ : ℝ} (hOrbAll : ∀ B : LBond (A) → Mat, ‖B‖ < r₀ → ‖B‖ < P.C_d * d.ε₁ → ‖B‖ < P.C_d * d'.ε₁ →
      (∀ c, B c ∈ Gg.lie) →
      ∃ α : ℝ, 0 ≤ α ∧ (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
        RetainedSupportedMinimalOrbitAt hG (A') (Yf')
          (retainedBackgroundMovedData (supportData hG (M') (P') hm₁ Z' U')
            (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B)) P.aV0 α)
    (B : LBond (A) → Mat) (hB0 : ‖B‖ < r₀) (hB : ‖B‖ < P.C_d * d.ε₁) (hB' : ‖B‖ < P.C_d * d'.ε₁)
    (hBl : ∀ c, B c ∈ Gg.lieC) :
    ∀ μ x, x ∈ bondsOf (Yf) μ →
      d'.moved (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B) (G.τ.σ μ) (G.τ.map x) = d.moved B μ x :=
  G.moved_identity_gen P hm hm' hmc hmc' Z Z' hm₁ hGc hZX hZZ hΩ hΩX hmM hsm hsm' hrad hr hcol hcol' hRM hRM' hAxC hAxG
    hComplex d.hΩ d'.hΩ d.U₀ d'.U₀ d.axial d'.axial _ _
    (fun c hc hend => G.layerData_push' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U hZZ U' hU' c hc hend)
    d.D d.F₀ d'.D d'.F₀ d.move d'.move hOrbAll B hB0 hB hB' hBl

end WGrid

end GridMaps
end CoreLean
