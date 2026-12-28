module

public import CoreLean.GridDG21
public import CoreLean.GridDG22

@[expose] public section

/-! # `lem:derived-grid-maps`, DG8b: the moved configurations at a real point

Let `d` be a chart of `def:derived-minimiser` at `(U, 𝐔)` on the minimal sequence of `Z` and `d'` one at `(U', 𝐔')` on
that of `Z'`, `U'` equal to `U` at corresponding bonds, and let `B` be real with `‖B‖_∞` below both radii. Then
`U(B)` is the minimal configuration for the data `e^{iB}V₀` in the axial gauge of the base of `d`, hence in that of `1`
(the base is in the axial gauge), and its push-forward is minimal for the corresponding data `e^{iB'}V₀'`, `B'` the
carried function (`WGrid.minimalField_iff'`, `WGrid.movedData_push`), and in the axial gauge of `1`
(`WGrid.axial_iff'`). So is `U'(B')`, by the chart `d'`. By the uniqueness of the supported axial minimiser
(`RetainedSupportedMinimalOrbitAt.axial_minimum_unique`, `thm:minimiser`(ii) on the support with
`lem:axial-representative`) the two agree on the bonds of the support: `U'(B')(τb) = U(B)(b)` (`WGrid.moved_real_point`).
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

/-- **The moved configurations of corresponding moved-minimiser data agree at real points**: the general form of
`moved_real_point`, for a base `U₀` in the axial gauge, data `V₀`, inner maps `D`, `F₀` on a wide domain `Ω` with the
clauses of `lem:support-moved-minimiser`, and the corresponding objects of the second setting (the data corresponding at
the image bonds). The charts of `def:derived-minimiser`, of the cubes `□₀`, and of the boxes are of this form. -/
theorem moved_real_point_gen (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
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
    (B : LBond (A) → Mat) (hB : ‖B‖ < r₁) (hB' : ‖B‖ < r₂) (hBr : ∀ c, B c ∈ Gg.lie)
    {α : ℝ} (hα : 0 ≤ α) (hαc : (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax)
    (hOrbit : RetainedSupportedMinimalOrbitAt hG (A') (Yf')
      (retainedBackgroundMovedData V₀' (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B)) a α) :
    ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportMovedConfig hG (Yf') Ω₂ hΩ₂ (supportedConfigValue (A') (Yf') U₀') V₀' D₂ F₂
          (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B) (G.τ.σ μ) (G.τ.map x) =
        supportMovedConfig hG (Yf) Ω₁ hΩ₁ (supportedConfigValue (A) (Yf) U₀) V₀ D₁ F₁ B μ x := by
  set rB := G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B with hrB_def
  set W₁ := supportMovedConfig hG (Yf) Ω₁ hΩ₁ (supportedConfigValue (A) (Yf) U₀) V₀ D₁ F₁ B with hW₁
  set W₂ := supportMovedConfig hG (Yf') Ω₂ hΩ₂ (supportedConfigValue (A') (Yf') U₀') V₀' D₂ F₂ rB with hW₂
  -- the first setting at `B`
  obtain ⟨-, -, hAll⟩ := hmv
  obtain ⟨-, -, -, -, -, -, hAx, -, hR, -⟩ := hAll B hB (fun c => GaugeGroup.lie_subset_lieC (hBr c))
  obtain ⟨-, -, -, h₂⟩ := hR hBr
  -- the second setting at `B'`
  have hrBn : ‖rB‖ < r₂ :=
    lt_of_le_of_lt (G.norm_rowMap_le hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B) hB'
  have hrBr : ∀ c', rB c' ∈ Gg.lie := fun c' =>
    G.rowMap_mem hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B (fun X => X ∈ Gg.lie) Gg.zero_mem_lie hBr c'
  obtain ⟨-, -, hAll'⟩ := hmv'
  obtain ⟨-, -, -, -, -, -, hAx', -, hR', -⟩ := hAll' rB hrBn (fun c => GaugeGroup.lie_subset_lieC (hrBr c))
  obtain ⟨-, -, -, h₁⟩ := hR' hrBr
  -- the push-forward of `U(B)` is minimal for the corresponding data
  set X := restrictSupport (A) (Yf) W₁ with hX_def
  set X' := G.pushTo hZX hZZ X with hX'_def
  have h₂z : SupportedMinimalField (A) hG (Yf) a (retainedBackgroundMovedData V₀ (zeroOff (M) (Yf) B)) X :=
    (supportedMinimal_congr (fun c hc => movedData_zeroOff (M) (Yf) _ B c hc) X).2 h₂
  have h₂' : SupportedMinimalField (A') hG (Yf') a (retainedBackgroundMovedData V₀' rB) X' :=
    (G.minimalField_iff' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hG hrad _ _
      (G.movedData_push hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' _ _ hV₀ B) a X hZZ X'
      (G.scv_pushTo hZX hZZ X)).1 h₂z
  -- `X` is as regular as the field of the orbit, so it is good on the chains
  have hgX : G.τ.σ = 1 ∨ AxGood (A) (supportedConfigValue (A) (Yf) X) := hAxG.imp id fun hA =>
    hA X α hα hαc ((G.regularField_iff' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hG α X hZZ X'
      (G.scv_pushTo hZX hZZ X)).2 (regular_of_orbit hComplex hOrbit h₂'))
  -- both are in the axial gauge of `1`
  have hAx₂ : InAxialGauge (A') .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A')))
      (supportedConfigValue (A') (Yf') X') := by
    refine (inAxial_oneC_iff (A') _).2 ?_
    refine (G.axial_iff' hm hm' hmc hmc' Z Z' hm₁ hZX hΩ hΩX hmM hcol hRM hRM' hr X hZZ hcol' X'
      (G.scv_pushTo hZX hZZ X) hgX).1 ?_
    refine (inAxial_oneC_iff (A) _).1 ?_
    exact retained_support_axial_congr (Yf) hcol hRM RelativeAverage.oneC RelativeAverage.oneC W₁
      (supportedConfigValue (A) (Yf) X) rfl (support_config_restrict (A) (Yf) X).symm
      (inAxialGauge_oneC_of_axial (A) hAx hax)
  have hAx₁ : InAxialGauge (A') .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 (A'))) W₂ :=
    inAxialGauge_oneC_of_axial (A') hAx' hax'
  -- the transport data of `U'(B')`
  have hChart₁ : AxialTransportData Gg (A') .mean
      (supportedConfigValue (A') (Yf') (restrictSupport (A') (Yf') W₂)) := by
    obtain ⟨Y₀, hY₀reg, -, hRep, hCrit⟩ := hOrbit
    obtain ⟨u, hu, -, hX₁⟩ := (hRep _).mp ⟨h₁.1, h₁.2.1, hCrit _ h₁⟩
    refine hAxC _ α hα hαc ?_
    have hX₁' : restrictSupport (A') (Yf') W₂ = gaugeSupportedConfig (A') (Yf') u Y₀ := hX₁
    rw [hX₁']
    exact RetainedVariational.gauge_supported_regular (S := (A')) hG (Yf') hComplex u hu Y₀ hY₀reg
  have h₂'' : SupportedMinimalField (A') hG (Yf') a (retainedBackgroundMovedData V₀' rB)
      (restrictSupport (A') (Yf') (supportedConfigValue (A') (Yf') X')) := by
    rw [support_config_restrict (A') (Yf') X']; exact h₂'
  have key := RetainedSupportedMinimalOrbitAt.axial_minimum_unique (Yf') hcol' hRM' hOrbit RelativeAverage.oneC
    W₂ (supportedConfigValue (A') (Yf') X') (WalkFamilies.axialTransportData_oneC Gg (A')) hChart₁ h₁
    h₂'' hAx₁ hAx₂
  rw [support_config_restrict (A') (Yf') X'] at key
  intro μ x hx
  have hτx : G.τ.map x ∈ bondsOf (Yf') (G.τ.σ μ) := by
    rw [← hZZ]; exact G.bondsOf_map hZX hx
  calc W₂ (G.τ.σ μ) (G.τ.map x)
      = supportedConfigValue (A') (Yf') (restrictSupport (A') (Yf') W₂) (G.τ.σ μ) (G.τ.map x) :=
        (support_config_value_on (A') (Yf') _ (G.τ.σ μ) _ hτx).symm
    _ = supportedConfigValue (A') (Yf') X' (G.τ.σ μ) (G.τ.map x) := by rw [key]
    _ = supportedConfigValue (A) (Yf) X μ x := G.scv_pushTo hZX hZZ X μ x hx
    _ = W₁ μ x := support_config_value_on (A) (Yf) _ μ x hx

/-- **The moved configurations of corresponding charts agree at real points** (see the module documentation). -/
theorem moved_real_point (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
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
    (B : LBond (A) → Mat) (hB : ‖B‖ < P.C_d * d.ε₁) (hB' : ‖B‖ < P.C_d * d'.ε₁) (hBr : ∀ c, B c ∈ Gg.lie)
    {α : ℝ} (hα : 0 ≤ α) (hαc : (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax)
    (hOrbit : RetainedSupportedMinimalOrbitAt hG (A') (Yf')
      (retainedBackgroundMovedData (supportData hG (M') (P') hm₁ Z' U')
        (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B)) P.aV0 α) :
    ∀ μ x, x ∈ bondsOf (Yf) μ →
      d'.moved (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B) (G.τ.σ μ) (G.τ.map x) = d.moved B μ x :=
  G.moved_real_point_gen P hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hrad hr hcol hcol' hRM hRM' hAxC hAxG
    hComplex d.hΩ d'.hΩ d.U₀ d'.U₀ d.axial d'.axial _ _
    (fun c hc hend => G.layerData_push' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U hZZ U' hU' c hc hend)
    d.D d.F₀ d'.D d'.F₀ d.move d'.move B hB hB' hBr hα hαc hOrbit

end WGrid

end GridMaps
end CoreLean
