module

public import CoreLean.GridDG21
public import CoreLean.GridDG22

@[expose] public section

/-! # `lem:derived-grid-maps`, DG9: a chart in one setting gives a chart in the other

A chart of `def:derived-minimiser` consists of an admissible `ε₁`, the data of `U` in `G` and regular with `ε₁`, the
deviation defined with `‖B‖_∞ < C_dε₁`, a minimal configuration `U₀` for the data in the axial gauge, and the inner
charts of `lem:support-moved-minimiser` at `U₀`. All but the last are carried by the grid map (`WGrid.data_mem_iff'`,
`WGrid.supportedRegularData_iff`, `WGrid.devDefined_iff'`, `WGrid.devRow_push'` with `WGrid.norm_rowMap_le` and
`WGrid.norm_le_rowMap`, `WGrid.minimalField_iff'`, `WGrid.axial_iff'`), the base being carried to the push-forward or the
pull-back of the base; the inner charts at the carried base are given by the uniform theorem of the constants, the
constants of the two settings being the same (`DerivedConstants.recast`). So a chart at `(U, 𝐔)` gives one at
`(U', 𝐔')` (`WGrid.chart_push`), and conversely (`WGrid.chart_pull`).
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

variable (G : WGrid) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

include hW in
/-- **`supported_agree` for a support `W' = τ(W)`.** -/
theorem supported_agree' (U : SupportedConfig G.T W N) {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : G.τ.map '' W = W') (U' : SupportedConfig G.T' W' N)
    (hU' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x)
    {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X) {r : ℕ}
    (hr : 2 * (r + 1) < SequenceAverages.N0 G.T) (hr' : 2 * (r + 1) < SequenceAverages.N0 G.T') :
    AgreeP G.τ.σ (supportedConfigValue G.T W U) (supportedConfigValue G.T' W' U') x₀ (G.τ.map x₀) r := by
  subst hW'
  obtain rfl := G.eq_pushSupp hW U U' hU'
  exact G.supported_agree hW U _ (fun μ y hy => G.scv_push hW U hy) hx₀ hr hr'

/-- **The pull-back of a configuration on `W' = τ(W)`.** -/
def pullFrom {W' : Set (Site (SequenceAverages.N0 G.T'))} (hW' : G.τ.map '' W = W') (U' : SupportedConfig G.T' W' N) :
    SupportedConfig G.T W N :=
  fun b => U' ⟨(G.τ.σ b.1.1, G.τ.map b.1.2), hW' ▸ G.bondsOf_map hW b.2⟩

/-- The pull-back equals the configuration at corresponding bonds. -/
lemma scv_pullFrom {W' : Set (Site (SequenceAverages.N0 G.T'))} (hW' : G.τ.map '' W = W')
    (U' : SupportedConfig G.T' W' N) (μ : Fin 4) (x : Site (SequenceAverages.N0 G.T)) (hx : x ∈ bondsOf W μ) :
    supportedConfigValue G.T' W' U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W (G.pullFrom hW hW' U') μ x := by
  have hτx : G.τ.map x ∈ bondsOf W' (G.τ.σ μ) := hW' ▸ G.bondsOf_map hW hx
  unfold supportedConfigValue
  rw [dif_pos (show (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' W' from hτx),
    dif_pos (show (μ, x) ∈ supportBondSet G.T W from hx)]
  rfl

end WGrid

/-- The deviation of `def:derived-minimiser` is `devRow`. -/
lemma supportDeviation_eq [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} {Q : SeqDom}
    {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
    (U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N) :
    supportDeviation hG Q P hm Y U V = devRow (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) U V := by
  funext c
  unfold supportDeviation devRow
  split_ifs <;> rfl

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

/-- **A chart at `(U, 𝐔)` gives a chart at the corresponding `(U', 𝐔')`.** -/
theorem chart_push (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hsz : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T) (hsz' : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T')
    (hrad3 : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 3 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 3 + 1) < SequenceAverages.N0 G.T')
    (hr : ∀ j < m, 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T')
    (hcol : SupportCollar (A) (Yf)) (hcol' : SupportCollar (A') (Yf'))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hRM' : 2 * (A').L ≤ (A').R * (A').L ^ (A').mM)
    (hMesh : (M').L * P.R₂ * (M').L ^ P.m₁ ≤ (M').L ^ (M').mM)
    (hϱ : P.ϱ ≤ (((M').R * (M').L ^ (M').mM : ℕ) : ℝ)) (hTor' : 10 * (M').L ^ (M').mM < (M').L ^ (M').mT)
    (hWide' : RetainedSupportWideCollar (M') P.m₁ P.R₂ Z')
    (U V : SupportedConfig (A) (Yf) N) (U' V' : SupportedConfig (A') (Yf') N)
    (hU' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) U μ x)
    (hV' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') V' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) V μ x)
    (hgm : G.τ.σ = 1 ∨ ∀ X : SupportedConfig (A) (Yf) N, SupportedMinimalField (A) hG (Yf) P.aV0
      (supportData hG (M) P hm₁ Z U) X → AxGood (A) (supportedConfigValue (A) (Yf) X))
    (d : SupportChart hG (M) P hm₁ Z U V) : Nonempty (SupportChart hG (M') (P') hm₁ Z' U' V') := by
  set X₀' := G.pushTo hZX hZZ d.U₀ with hX₀'_def
  have hmem' : ∀ c, supportData hG (M') (P') hm₁ Z' U' c ∈ Gg.carrier :=
    (G.data_mem_iff' hm hm' hmc hmc' Z Z' hm₁ hZX hΩ hΩX hmM hsm hsm' hrad hcol hRM hRM' U hZZ hcol' U' hU').1
      d.data_mem
  have hagr : ∀ j, j ≤ m → ∀ x₀ ∈ G.X, AgreeP G.τ.σ (supportedConfigValue (A) (Yf) U)
      (supportedConfigValue (A') (Yf') U') x₀ (G.τ.map x₀) (radL (SequenceAverages.hS (M)) j 3) :=
    fun j hj x₀ hx₀ => G.supported_agree' hZX U hZZ U' hU' hx₀ (hrad3 j hj).1 (hrad3 j hj).2
  have hreg' : SupportedRegularData (A') (Yf') (supportData hG (M') (P') hm₁ Z' U') d.ε₁ :=
    (G.supportedRegularData_iff hm hm' hmc hmc' Z Z' hZX hZZ.symm hΩ hΩX hmM hsz hsz' _ _ hagr d.ε₁).1 d.data
  have hdef' : SupportDeviationDefined hG (M') (P') hm₁ Z' U' V' :=
    (G.devDefined_iff' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U V hZZ U' V' hU' hV').1 d.defined
  have e1 : supportDeviation hG (M') (P') hm₁ Z' U' V' = devRow (A') (Yf') U' V' := supportDeviation_eq U' V'
  have e0 : supportDeviation hG (M) P hm₁ Z U V = devRow (A) (Yf) U V := supportDeviation_eq U V
  have e2 : devRow (A') (Yf') U' V' =
      G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' (devRow (A) (Yf) U V) :=
    G.devRow_push' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U V hZZ U' V' hU' hV'
  have hsmall' : ‖supportDeviation hG (M') (P') hm₁ Z' U' V'‖ < (P').C_d * d.ε₁ := by
    rw [e1, e2]
    refine lt_of_le_of_lt (G.norm_rowMap_le hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' _) ?_
    have h := d.small
    rw [e0] at h
    exact h
  have hVV : ∀ c hc hend, supportData hG (M') (P') hm₁ Z' U'
      (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = supportData hG (M) P hm₁ Z U c :=
    fun c hc hend => G.layerData_push' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U hZZ U' hU' c hc hend
  have hmin' : SupportedMinimalField (A') hG (Yf') P.aV0 (supportData hG (M') (P') hm₁ Z' U') X₀' :=
    (G.minimalField_iff' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hG hrad _ _ hVV P.aV0 d.U₀ hZZ X₀'
      (G.scv_pushTo hZX hZZ d.U₀)).1 d.minimal
  have hax' : IsAxialGauge (A') (supportedConfigValue (A') (Yf') X₀') :=
    (G.axial_iff' hm hm' hmc hmc' Z Z' hm₁ hZX hΩ hΩX hmM hcol hRM hRM' hr d.U₀ hZZ hcol' X₀'
      (G.scv_pushTo hZX hZZ d.U₀) (hgm.imp id fun h => h _ d.minimal)).1 d.axial
  obtain ⟨hΩw, D, F₀, hmove, -, hcont, -⟩ := (P').uniform (M') rfl hm₁ hMesh le_rfl hϱ hTor' Z' hWide' d.ε₁
    d.nonneg d.admissible (supportData hG (M') (P') hm₁ Z' U') X₀' hmem' hreg' hmin'
  exact ⟨⟨d.ε₁, X₀', hΩw, D, F₀, d.nonneg, d.admissible, hmem', hreg', hdef', hsmall', hmin', hax', hmove, hcont⟩⟩

/-- **A chart at `(U', 𝐔')` gives a chart at the corresponding `(U, 𝐔)`.** -/
theorem chart_pull (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (hsz : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T) (hsz' : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T')
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T')
    (hrad3 : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 3 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 3 + 1) < SequenceAverages.N0 G.T')
    (hr : ∀ j < m, 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T')
    (hcol : SupportCollar (A) (Yf)) (hcol' : SupportCollar (A') (Yf'))
    (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM) (hRM' : 2 * (A').L ≤ (A').R * (A').L ^ (A').mM)
    (hMesh : (M).L * P.R₂ * (M).L ^ P.m₁ ≤ (M).L ^ (M).mM)
    (hϱ : P.ϱ ≤ (((M).R * (M).L ^ (M).mM : ℕ) : ℝ)) (hTor : 10 * (M).L ^ (M).mM < (M).L ^ (M).mT)
    (hWide : RetainedSupportWideCollar (M) P.m₁ P.R₂ Z)
    (U V : SupportedConfig (A) (Yf) N) (U' V' : SupportedConfig (A') (Yf') N)
    (hU' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) U μ x)
    (hV' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') V' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) V μ x)
    (hgm : G.τ.σ = 1 ∨ ∀ X : SupportedConfig (A) (Yf) N, SupportedMinimalField (A) hG (Yf) P.aV0
      (supportData hG (M) P hm₁ Z U) X → AxGood (A) (supportedConfigValue (A) (Yf) X))
    (d' : SupportChart hG (M') (P') hm₁ Z' U' V') : Nonempty (SupportChart hG (M) P hm₁ Z U V) := by
  set X₀ := G.pullFrom hZX hZZ d'.U₀ with hX₀_def
  have hX₀ := G.scv_pullFrom hZX hZZ d'.U₀
  have hmem : ∀ c, supportData hG (M) P hm₁ Z U c ∈ Gg.carrier :=
    (G.data_mem_iff' hm hm' hmc hmc' Z Z' hm₁ hZX hΩ hΩX hmM hsm hsm' hrad hcol hRM hRM' U hZZ hcol' U' hU').2
      d'.data_mem
  have hagr : ∀ j, j ≤ m → ∀ x₀ ∈ G.X, AgreeP G.τ.σ (supportedConfigValue (A) (Yf) U)
      (supportedConfigValue (A') (Yf') U') x₀ (G.τ.map x₀) (radL (SequenceAverages.hS (M)) j 3) :=
    fun j hj x₀ hx₀ => G.supported_agree' hZX U hZZ U' hU' hx₀ (hrad3 j hj).1 (hrad3 j hj).2
  have hreg : SupportedRegularData (A) (Yf) (supportData hG (M) P hm₁ Z U) d'.ε₁ :=
    (G.supportedRegularData_iff hm hm' hmc hmc' Z Z' hZX hZZ.symm hΩ hΩX hmM hsz hsz' _ _ hagr d'.ε₁).2 d'.data
  have hdef : SupportDeviationDefined hG (M) P hm₁ Z U V :=
    (G.devDefined_iff' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U V hZZ U' V' hU' hV').2 d'.defined
  have e1 : supportDeviation hG (M') (P') hm₁ Z' U' V' = devRow (A') (Yf') U' V' := supportDeviation_eq U' V'
  have e0 : supportDeviation hG (M) P hm₁ Z U V = devRow (A) (Yf) U V := supportDeviation_eq U V
  have e2 : devRow (A') (Yf') U' V' =
      G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' (devRow (A) (Yf) U V) :=
    G.devRow_push' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U V hZZ U' V' hU' hV'
  have hsmall : ‖supportDeviation hG (M) P hm₁ Z U V‖ < P.C_d * d'.ε₁ := by
    rw [e0]
    refine lt_of_le_of_lt (G.norm_le_rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' _ fun c hc => ?_) ?_
    · unfold devRow
      split_ifs with h
      · exact absurd h hc
      · rfl
    · have h := d'.small
      rw [e1, e2] at h
      exact h
  have hVV : ∀ c hc hend, supportData hG (M') (P') hm₁ Z' U'
      (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = supportData hG (M) P hm₁ Z U c :=
    fun c hc hend => G.layerData_push' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U hZZ U' hU' c hc hend
  have hmin : SupportedMinimalField (A) hG (Yf) P.aV0 (supportData hG (M) P hm₁ Z U) X₀ :=
    (G.minimalField_iff' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hG hrad _ _ hVV P.aV0 X₀ hZZ d'.U₀ hX₀).2
      d'.minimal
  have hax : IsAxialGauge (A) (supportedConfigValue (A) (Yf) X₀) :=
    (G.axial_iff' hm hm' hmc hmc' Z Z' hm₁ hZX hΩ hΩX hmM hcol hRM hRM' hr X₀ hZZ hcol' d'.U₀ hX₀
      (hgm.imp id fun h => h _ hmin)).2 d'.axial
  obtain ⟨hΩw, D, F₀, hmove, -, hcont, -⟩ := P.uniform (M) rfl hm₁ hMesh le_rfl hϱ hTor Z hWide d'.ε₁
    d'.nonneg d'.admissible (supportData hG (M) P hm₁ Z U) X₀ hmem hreg hmin
  exact ⟨⟨d'.ε₁, X₀, hΩw, D, F₀, d'.nonneg, d'.admissible, hmem, hreg, hdef, hsmall, hmin, hax, hmove, hcont⟩⟩

end WGrid

end GridMaps
end CoreLean
