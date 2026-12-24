module

public import CoreLean.GridDG16
public import CoreLean.GridDG17
public import CoreLean.GridDG18

@[expose] public section

/-! # `lem:derived-grid-maps`, DG7c: supports equal to the image, and the data in `G`

The support of the second setting is given as a set `W'` equal to `τ(W)` (for the derived configurations,
`W' = 𝐞⁻¹(Z')`). A configuration on `W'` equal to `U` at the corresponding bonds is the push-forward of `U`
(`WGrid.eq_pushSupp`), so the transports of DG6 hold for it (`WGrid.minimalField_iff'`, `WGrid.axial_iff'`), and
`WGrid.data_mem_iff'`: the data lie in `G` at every layer bond in one setting iff they do in the other.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

include hW in
/-- **A configuration on `τ(W)` equal to `U` at the corresponding bonds is the push-forward of `U`.** -/
lemma eq_pushSupp (U : SupportedConfig G.T W N) (U' : SupportedConfig G.T' (G.τ.map '' W) N)
    (hU' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' (G.τ.map '' W) U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x) :
    U' = G.pushSupp hW U := by
  funext b'
  obtain ⟨⟨μ, y'⟩, hb'⟩ := b'
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
  obtain ⟨y, hy, rfl⟩ := G.bondsOf_pre hW hb'
  have h1 := hU' μ y hy
  unfold supportedConfigValue at h1
  rw [dif_pos (show (G.τ.σ μ, G.τ.map y) ∈ supportBondSet G.T' (G.τ.map '' W) from hb'),
    dif_pos (show (μ, y) ∈ supportBondSet G.T W from hy)] at h1
  rw [h1]
  exact (G.pushSupp_apply hW U hy).symm

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  (hm₁ : m₁ ≤ mc) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'
local notation "A" => retainedBaseReblock (minimalSeq G.T m₁ mc Z m hm hmc) m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' m₁ mc Z' m hm' hmc') m₁ hm₁ (retained_base_cells hm₁)

include hW in
/-- **`minimalField_iff` for a support `W' = τ(W)`.** -/
theorem minimalField_iff' [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput)
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T')
    (V : LBond (M) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V' : LBond (M') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hVV : ∀ c hc hend, V' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V c)
    (ε : ℝ) (U : SupportedConfig G.T W N) {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : G.τ.map '' W = W') (U' : SupportedConfig G.T' W' N)
    (hU' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x) :
    SupportedMinimalField (M) hG W ε V U ↔ SupportedMinimalField (M') hG W' ε V' U' := by
  subst hW'
  obtain rfl := G.eq_pushSupp hW U U' hU'
  exact G.minimalField_iff hm hm' hmc hmc' Z Z' hW hG hΩ hΩX hmM hsm hsm' hrad V V' hVV ε U

include hW hΩ hΩX hmM in
/-- **`axial_iff` for a support `W' = τ(W)`.** -/
theorem axial_iff' [NeZero N]
    (hcol : SupportCollar (A) W) (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM)
    (hRM' : 2 * (A').L ≤ (A').R * (A').L ^ (A').mM)
    (hr : ∀ j < m, 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T')
    (U : SupportedConfig G.T W N) {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : G.τ.map '' W = W') (hcol' : SupportCollar (A') W') (U' : SupportedConfig G.T' W' N)
    (hU' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x)
    (hg : G.τ.σ = 1 ∨ AxGood (A) (supportedConfigValue (A) W U)) :
    IsAxialGauge (A) (supportedConfigValue (A) W U) ↔ IsAxialGauge (A') (supportedConfigValue (A') W' U') := by
  subst hW'
  obtain rfl := G.eq_pushSupp hW U U' hU'
  exact G.axial_iff hm hm' hmc hmc' Z Z' hm₁ hW hΩ hΩX hmM hcol hcol' hRM hRM' hr U hg

include hW hΩ hΩX in
/-- **`regularField_iff` for a support `W' = τ(W)`.** -/
theorem regularField_iff' [NeZero N] {Gg : GaugeGroup N} (hG : Gg.LieInput) (ε : ℝ) (U : SupportedConfig G.T W N)
    {W' : Set (Site (SequenceAverages.N0 G.T'))} (hW' : G.τ.map '' W = W') (U' : SupportedConfig G.T' W' N)
    (hU' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x) :
    SupportedRegularField (M) hG W U ε ↔ SupportedRegularField (M') hG W' U' ε := by
  subst hW'
  obtain rfl := G.eq_pushSupp hW U U' hU'
  exact G.regularField_iff hm hm' hmc hmc' Z Z' hW hG hΩ hΩX U ε

include hW hΩ hΩX hmM hsm hsm' in
/-- **The data lie in `G` at every layer bond in one setting iff they do in the other.** -/
theorem data_mem_iff' [NeZero N] {Gg : GaugeGroup N}
    (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (M)) j 0 + 1) < SequenceAverages.N0 G.T')
    (hcol : SupportCollar (A) W) (hRM : 2 * (A).L ≤ (A).R * (A).L ^ (A).mM)
    (hRM' : 2 * (A').L ≤ (A').R * (A').L ^ (A').mM)
    (U : SupportedConfig G.T W N) {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : G.τ.map '' W = W') (hcol' : SupportCollar (A') W') (U' : SupportedConfig G.T' W' N)
    (hU' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x) :
    (∀ c : LBond (A), layerData (A) (supportedConfigValue (A) W U) c ∈ Gg.carrier) ↔
      (∀ c' : LBond (A'), layerData (A') (supportedConfigValue (A') W' U') c' ∈ Gg.carrier) := by
  subst hW'
  obtain rfl := G.eq_pushSupp hW U U' hU'
  constructor
  · intro h c'
    by_cases hc' : c' ∈ BlockFormDirichlet.retainedLayerBonds (A') ((A').ef '' (G.τ.map '' W))
    · obtain ⟨c, hc, hend, hcc, -⟩ := G.rlb_preimage hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' c' hc'
      have e := G.layerData_push hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad U c hc hend
      rw [hcc] at e
      have := h c
      exact e ▸ this
    · rw [layerData_not_rlb (A') hcol' hRM' (G.pushSupp hW U) c' hc']
      exact Gg.carrier.one_mem
  · intro h c
    by_cases hc : c ∈ BlockFormDirichlet.retainedLayerBonds (A) ((A).ef '' W)
    · obtain ⟨h1, h2⟩ := rlb_ends (A) (L₀ := G.S.L) rfl hc
      have e := G.layerData_push hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad U c (hW h1) (hW h2)
      have := h (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c (hW h1) (hW h2))
      exact e ▸ this
    · rw [layerData_not_rlb (A) hcol hRM U c hc]
      exact Gg.carrier.one_mem

end WGrid

end GridMaps
end CoreLean
