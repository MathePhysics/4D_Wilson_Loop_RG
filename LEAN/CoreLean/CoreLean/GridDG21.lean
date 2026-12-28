module

public import CoreLean.GridDG19
public import CoreLean.GridDG20

@[expose] public section

/-! # `lem:derived-grid-maps`, DG7e: the deviations and the moved data correspond

* `WGrid.devMat_push`, `WGrid.devRow_push'`: the deviation of the push-forwards is the carried deviation.
* `WGrid.devDefined_iff'`: the logarithms of the deviation are defined in one setting iff in the other.
* `WGrid.rlb_image_not`: the image of a layer bond with its ends in `X` which is not retained is not retained.
* `zeroOff`, `WGrid.movedData_push`: the data `e^{iB}V₀` moved by `B`, with `B` set to `0` off the retained bonds, at a
  bond with its ends in `X`, are the data moved by the carried function at its image; on the retained bonds they are
  the data moved by `B` (`movedData_zeroOff`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `B` set to `0` off the retained layer bonds of `W`. -/
def zeroOff (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (B : LBond T → Mat) : LBond T → Mat :=
  fun c => if c ∈ BlockFormDirichlet.retainedLayerBonds T (T.ef '' W) then B c else 0

/-- On the retained bonds the data moved by `B` and by `zeroOff B` agree. -/
lemma movedData_zeroOff (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (V₀ : LBond T → Matˣ)
    (B : LBond T → Mat) (c : LBond T) (hc : c ∈ BlockFormDirichlet.retainedLayerBonds T (T.ef '' W)) :
    retainedBackgroundMovedData V₀ (zeroOff T W B) c = retainedBackgroundMovedData V₀ B c := by
  unfold retainedBackgroundMovedData zeroOff
  simp only [hc, ↓reduceIte]

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
  (hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) j 0 + 1) <
      SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) j 0 + 1) < SequenceAverages.N0 G.T')

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'

include hrad in
/-- **The matrices of the deviation correspond.** -/
lemma devMat_push [NeZero N] (U V : SupportedConfig G.T W N) (c : LBond (M))
    (hc : BlockFormDirichlet.LayerBump.initialFine (M) c ∈ G.X)
    (hend : ofs (BlockFormDirichlet.LayerBump.initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X) :
    devMat (M') (G.τ.map '' W) (G.pushSupp hW U) (G.pushSupp hW V)
      (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = devMat (M) W U V c := by
  unfold devMat
  rw [G.layerData_push hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad U c hc hend,
    G.layerData_push hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad V c hc hend]

include hrad in
/-- **The deviation of the push-forwards is the carried deviation.** -/
lemma devRow_push [NeZero N] (U V : SupportedConfig G.T W N) :
    devRow (M') (G.τ.map '' W) (G.pushSupp hW U) (G.pushSupp hW V) =
      G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' (devRow (M) W U V) := by
  funext c'
  by_cases hc' : c' ∈ BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' (G.τ.map '' W))
  · obtain ⟨c, hc, hend, rfl, hcR⟩ := G.rlb_preimage hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' c' hc'
    rw [G.rowMap_apply hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' _ c hcR hc hend]
    unfold devRow
    simp only [hc', hcR, ↓reduceIte]
    rw [G.devMat_push hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad U V c hc hend]
  · rw [G.rowMap_off hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' _ c' hc']
    unfold devRow
    simp only [hc', ↓reduceIte]

include hrad in
/-- **`devRow_push` for a support `W' = τ(W)`.** -/
lemma devRow_push' [NeZero N] (U V : SupportedConfig G.T W N) {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : G.τ.map '' W = W') (U' V' : SupportedConfig G.T' W' N)
    (hU' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x)
    (hV' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' V' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W V μ x) :
    devRow (M') W' U' V' = G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' (devRow (M) W U V) := by
  subst hW'
  obtain rfl := G.eq_pushSupp hW U U' hU'
  obtain rfl := G.eq_pushSupp hW V V' hV'
  exact G.devRow_push hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad U V

include hW hrad in
/-- **`devMat_push` for a support `W' = τ(W)`.** -/
lemma devMat_push' [NeZero N] (U V : SupportedConfig G.T W N) {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : G.τ.map '' W = W') (U' V' : SupportedConfig G.T' W' N)
    (hU' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x)
    (hV' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' V' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W V μ x)
    (c : LBond (M)) (hc : BlockFormDirichlet.LayerBump.initialFine (M) c ∈ G.X)
    (hend : ofs (BlockFormDirichlet.LayerBump.initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X) :
    devMat (M') W' U' V' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = devMat (M) W U V c := by
  subst hW'
  obtain rfl := G.eq_pushSupp hW U U' hU'
  obtain rfl := G.eq_pushSupp hW V V' hV'
  exact G.devMat_push hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad U V c hc hend

include hW hΩ hΩX hmM hsm hsm' hrad in
/-- **The logarithms of the deviation are defined in one setting iff in the other.** -/
lemma devDefined_iff' [NeZero N] (U V : SupportedConfig G.T W N) {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : G.τ.map '' W = W') (U' V' : SupportedConfig G.T' W' N)
    (hU' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x)
    (hV' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' V' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W V μ x) :
    (∀ c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' W),
      spectrum ℂ (devMat (M) W U V c) ⊆ Complex.slitPlane) ↔
    (∀ c' ∈ BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' W'),
      spectrum ℂ (devMat (M') W' U' V' c') ⊆ Complex.slitPlane) := by
  constructor
  · intro h c' hc'
    rw [← hW'] at hc'
    obtain ⟨c, hc, hend, rfl, hcR⟩ := G.rlb_preimage hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' c' hc'
    rw [G.devMat_push' hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad U V hW' U' V' hU' hV' c hc hend]
    exact h c hcR
  · intro h c hcR
    obtain ⟨h1, h2⟩ := rlb_ends (M) (L₀ := G.S.L) rfl hcR
    have hR := G.rlb_image hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' c hcR (hW h1) (hW h2)
    have hR' : G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c (hW h1) (hW h2) ∈
        BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' W') := by
      subst hW'; exact hR
    have := h _ hR'
    rwa [G.devMat_push' hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad U V hW' U' V' hU' hV' c (hW h1) (hW h2)]
      at this

include hW in
/-- **The image of a layer bond which is not retained is not retained.** -/
lemma rlb_image_not (c : LBond (M))
    (hcR : c ∉ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' W))
    (hc : BlockFormDirichlet.LayerBump.initialFine (M) c ∈ G.X)
    (hend : ofs (BlockFormDirichlet.LayerBump.initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X) :
    G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend ∉
      BlockFormDirichlet.retainedLayerBonds (M') ((M').ef '' (G.τ.map '' W)) := by
  intro h
  obtain ⟨c₀, hc₀, hend₀, he, hc₀R⟩ := G.rlb_preimage hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' _ h
  have := G.minLbMap_inj hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' hc₀ hend₀ hc hend he
  subst this
  exact hcR hc₀R

/-- **The moved data correspond**: with `V₀'` the data at the images, the data moved by the carried function at the
image of a bond with its ends in `X` are the data moved by `zeroOff B` at the bond. -/
lemma movedData_push (V₀ : LBond (M) → Matˣ) (V₀' : LBond (M') → Matˣ)
    (hV₀ : ∀ c hc hend, V₀' (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) = V₀ c)
    (B : LBond (M) → Mat) (c : LBond (M))
    (hc : BlockFormDirichlet.LayerBump.initialFine (M) c ∈ G.X)
    (hend : ofs (BlockFormDirichlet.LayerBump.initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X) :
    retainedBackgroundMovedData V₀' (G.rowMap hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B)
        (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) =
      retainedBackgroundMovedData V₀ (zeroOff (M) W B) c := by
  unfold retainedBackgroundMovedData zeroOff
  rw [hV₀]
  by_cases hcR : c ∈ BlockFormDirichlet.retainedLayerBonds (M) ((M).ef '' W)
  · simp only [hcR, ↓reduceIte]
    rw [G.rowMap_apply hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B c hcR hc hend]
  · simp only [hcR, ↓reduceIte]
    rw [G.rowMap_off hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' B _
      (G.rlb_image_not hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' c hcR hc hend)]

end WGrid

end GridMaps
end CoreLean
