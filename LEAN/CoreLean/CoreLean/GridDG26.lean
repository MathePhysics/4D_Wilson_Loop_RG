module

public import CoreLean.GridDG24
public import CoreLean.GridDG25

@[expose] public section

/-! # `lem:derived-grid-maps`, DG10: the derived configurations correspond

For `U'`, `𝐔'` on the bonds of `Z'` equal to `U`, `𝐔` at corresponding bonds:

* `WGrid.derivedChart_iff`: `U_{m,Z'}(𝐔'; U')` is defined (there is a chart of `def:derived-minimiser`) iff
  `U_{m,Z}(𝐔; U)` is (`WGrid.chart_push`, `WGrid.chart_pull`);
* `WGrid.derived_eq`: then `U_{m,Z'}(𝐔'; U')(τb) = U_{m,Z}(𝐔; U)(b)` at the bonds `b` of `Z` (`eq:derived-grid-maps`):
  the deviation of `(U', 𝐔')` is the carried deviation (`WGrid.devRow_push'`), and the moved configurations of the
  chosen charts agree at it (`WGrid.moved_identity`).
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

/-- **The derived configuration is defined in one setting iff in the other.** -/
theorem derivedChart_iff (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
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
    (hϱ : P.ϱ ≤ (((M).R * (M).L ^ (M).mM : ℕ) : ℝ))
    (hTor : 10 * (M).L ^ (M).mM < (M).L ^ (M).mT) (hTor' : 10 * (M').L ^ (M').mM < (M').L ^ (M').mT)
    (hWide : RetainedSupportWideCollar (M) P.m₁ P.R₂ Z) (hWide' : RetainedSupportWideCollar (M') P.m₁ P.R₂ Z')
    (U V : SupportedConfig (A) (Yf) N) (U' V' : SupportedConfig (A') (Yf') N)
    (hU' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) U μ x)
    (hV' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') V' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) V μ x)
    (hgm : G.τ.σ = 1 ∨ ∀ X : SupportedConfig (A) (Yf) N, SupportedMinimalField (A) hG (Yf) P.aV0
      (supportData hG (M) P hm₁ Z U) X → AxGood (A) (supportedConfigValue (A) (Yf) X)) :
    Nonempty (DerivedChart G.T hG P mc m hm hmc hm₁ Z U V) ↔
      Nonempty (DerivedChart G.T' hG (P') mc m hm' hmc' hm₁ Z' U' V') := by
  have eL : (M').L = (M).L := G.hL
  have hMesh' : (M').L * P.R₂ * (M').L ^ P.m₁ ≤ (M').L ^ (M').mM := by rw [eL]; exact hMesh
  have hϱ' : P.ϱ ≤ (((M').R * (M').L ^ (M').mM : ℕ) : ℝ) := by rw [eL]; exact hϱ
  constructor
  · rintro ⟨d⟩
    obtain ⟨d'⟩ := G.chart_push P hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz' hrad hrad3 hr hcol
      hcol' hRM hRM' hMesh' hϱ' hTor' hWide' U V U' V' hU' hV' hgm d.toSupport
    exact ⟨SupportChart.toDerived (S := G.T') (P := P') (mc := mc) (n := m) (hn := hm') (hmc := hmc') (hm := hm₁)
      (X := Z') d'⟩
  · rintro ⟨d'⟩
    obtain ⟨d⟩ := G.chart_pull P hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz' hrad hrad3 hr hcol
      hcol' hRM hRM' hMesh hϱ hTor hWide U V U' V' hU' hV' hgm d'.toSupport
    exact ⟨SupportChart.toDerived (S := G.T) (P := P) (mc := mc) (n := m) (hn := hm) (hmc := hmc) (hm := hm₁)
      (X := Z) d⟩

/-- **`eq:derived-grid-maps`**: the derived configurations correspond at the bonds of `Z` (see the module
documentation). -/
theorem derived_eq (hGc : IsClosed Gg.mats) (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' (Yf) = Yf')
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
    (hϱ : P.ϱ ≤ (((M).R * (M).L ^ (M).mM : ℕ) : ℝ))
    (hTor' : 10 * (M').L ^ (M').mM < (M').L ^ (M').mT) (hWide' : RetainedSupportWideCollar (M') P.m₁ P.R₂ Z')
    {cax : ℝ} (hAxC : ∀ (X : SupportedConfig (A') (Yf') N) (α : ℝ), 0 ≤ α → (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (A') hG (Yf') X α → AxialTransportData Gg (A') .mean (supportedConfigValue (A') (Yf') X))
    (hAxG : G.τ.σ = 1 ∨ ∀ (X : SupportedConfig (A) (Yf) N) (α : ℝ), 0 ≤ α → (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (A) hG (Yf) X α → AxGood (A) (supportedConfigValue (A) (Yf) X))
    (hComplex : Gg.carrier ≤ Gg.complexified)
    (U V : SupportedConfig (A) (Yf) N) (U' V' : SupportedConfig (A') (Yf') N)
    (hU' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) U μ x)
    (hV' : ∀ μ x, x ∈ bondsOf (Yf) μ →
      supportedConfigValue G.T' (Yf') V' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (Yf) V μ x)
    (hgm : G.τ.σ = 1 ∨ ∀ X : SupportedConfig (A) (Yf) N, SupportedMinimalField (A) hG (Yf) P.aV0
      (supportData hG (M) P hm₁ Z U) X → AxGood (A) (supportedConfigValue (A) (Yf) X))
    {r₀ : ℝ} (hOrb : ∀ B : LBond (A) → Mat, ‖B‖ < r₀ → (∀ c, B c ∈ Gg.lie) →
      ∃ α : ℝ, 0 ≤ α ∧ (((A').L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
        RetainedSupportedMinimalOrbitAt hG (A') (Yf')
          (retainedBackgroundMovedData (supportData hG (M') (P') hm₁ Z' U')
            (G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B)) P.aV0 α)
    (hdev : ‖supportDeviation hG (M) P hm₁ Z U V‖ < r₀)
    (hBl : ∀ c, supportDeviation hG (M) P hm₁ Z U V c ∈ Gg.lieC)
    (hD : Nonempty (DerivedChart G.T hG P mc m hm hmc hm₁ Z U V)) :
    ∀ μ x, x ∈ bondsOf (Yf) μ →
      derivedMinimiserOn G.T' hG (P') mc m hm' hmc' hm₁ Z' U' V' (G.τ.σ μ) (G.τ.map x) =
        derivedMinimiserOn G.T hG P mc m hm hmc hm₁ Z U V μ x := by
  have eL : (M').L = (M).L := G.hL
  have hMesh' : (M').L * P.R₂ * (M').L ^ P.m₁ ≤ (M').L ^ (M').mM := by rw [eL]; exact hMesh
  have hϱ' : P.ϱ ≤ (((M').R * (M').L ^ (M').mM : ℕ) : ℝ) := by rw [eL]; exact hϱ
  have hD' : Nonempty (DerivedChart G.T' hG (P') mc m hm' hmc' hm₁ Z' U' V') := by
    obtain ⟨d'⟩ := G.chart_push P hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz' hrad hrad3 hr hcol
      hcol' hRM hRM' hMesh' hϱ' hTor' hWide' U V U' V' hU' hV' hgm (Classical.choice hD).toSupport
    exact ⟨SupportChart.toDerived (S := G.T') (P := P') (mc := mc) (n := m) (hn := hm') (hmc := hmc') (hm := hm₁)
      (X := Z') d'⟩
  have e : derivedMinimiserOn G.T hG P mc m hm hmc hm₁ Z U V = (Classical.choice hD).config := by
    simp only [derivedMinimiserOn, hD, ↓reduceDIte]
  have e' : derivedMinimiserOn G.T' hG (P') mc m hm' hmc' hm₁ Z' U' V' = (Classical.choice hD').config := by
    simp only [derivedMinimiserOn, hD', ↓reduceDIte]
  have e1 : supportDeviation hG (M') (P') hm₁ Z' U' V' = devRow (A') (Yf') U' V' := supportDeviation_eq U' V'
  have e0 : supportDeviation hG (M) P hm₁ Z U V = devRow (A) (Yf) U V := supportDeviation_eq U V
  have e2 : devRow (A') (Yf') U' V' =
      G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' (devRow (A) (Yf) U V) :=
    G.devRow_push' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U V hZZ U' V' hU' hV'
  let d := (Classical.choice hD).toSupport
  let d' := (Classical.choice hD').toSupport
  have hB : ‖supportDeviation hG (M) P hm₁ Z U V‖ < P.C_d * d.ε₁ := d.small
  have hB' : ‖supportDeviation hG (M') (P') hm₁ Z' U' V'‖ < P.C_d * d'.ε₁ := d'.small
  rw [e1, e2, ← e0] at hB'
  have hBB' : ‖supportDeviation hG (M) P hm₁ Z U V‖ < P.C_d * d'.ε₁ := by
    refine lt_of_le_of_lt ?_ hB'
    rw [e0]
    refine G.norm_le_rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' _ fun c hc => ?_
    unfold devRow
    split_ifs with h
    · exact absurd h hc
    · rfl
  intro μ x hx
  have c1 : (Classical.choice hD).config = d.moved (supportDeviation hG (M) P hm₁ Z U V) := rfl
  have c2 : (Classical.choice hD').config = d'.moved (supportDeviation hG (M') (P') hm₁ Z' U' V') := rfl
  rw [e, e', c1, c2]
  have key := G.moved_identity P hm hm' hmc hmc' Z Z' hm₁ hGc hZX hZZ hΩ hΩX hmM hsm hsm' hrad hr hcol hcol' hRM hRM'
    hAxC hAxG hComplex U V U' V' hU' d d' (fun B hB0 _ _ hBr => hOrb B hB0 hBr) _ hdev hB hBB' hBl μ x hx
  have hdev' : supportDeviation hG (M') (P') hm₁ Z' U' V' =
      G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' (supportDeviation hG (M) P hm₁ Z U V) := by
    rw [e1, e2, e0]
  rw [hdev']
  exact key

end WGrid

end GridMaps
end CoreLean
