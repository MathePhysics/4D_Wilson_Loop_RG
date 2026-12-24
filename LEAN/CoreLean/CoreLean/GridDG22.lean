module

public import CoreLean.GridDG21

@[expose] public section

/-! # `lem:derived-grid-maps`, DG8a: the push-forward onto `W'`, and the axial gauge relative to `1`

* `WGrid.pushTo`: the push-forward of a supported field onto a set `W' = τ(W)`, equal to the field at corresponding
  bonds (`WGrid.scv_pushTo`).
* `WGrid.layerData_push'`: the data of a configuration on `W'` equal to `U` at corresponding bonds, at the image of a
  layer bond with its ends in `X`, are the data of `U` at the bond.
* `inAxial_oneC_iff`: a configuration is in the axial gauge of the trivial configuration iff its transports along the
  chains are `1`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths

variable {N : ℕ}

/-- **A configuration is in the axial gauge of `1` iff its transports along the chains are `1`.** -/
lemma inAxial_oneC_iff [NeZero N] (T : SeqDom) (F : Config N (SequenceAverages.N0 T)) :
    InAxialGauge T .mean (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) F ↔ IsAxialGauge T F := by
  have h1 : ∀ (j : ℕ) (z : Site (nn (hS T) T.mT T.k (j + 1))) (x : Pts (hS T)),
      blockTransport .mean (averaged T (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) j)
        (up (hS T) T.mT T.k j z) (hS T) x = 1 := by
    intro j z x
    rw [RetainedGauge.averaged_oneC]
    exact RelativeAverage.trans_oneC _ _ _
  constructor
  · intro h p j hj z hz x
    rw [h p j hj z hz x, h1]
  · intro h p j hj z hz x
    rw [h p j hj z hz x, h1]

namespace WGrid

variable (G : WGrid) {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)

/-- **The push-forward of a supported field onto a set `W' = τ(W)`.** -/
def pushTo {W' : Set (Site (SequenceAverages.N0 G.T'))} (hW' : G.τ.map '' W = W') (U : SupportedConfig G.T W N) :
    SupportedConfig G.T' W' N :=
  hW' ▸ G.pushSupp hW U

/-- The push-forward onto `W'` equals the field at corresponding bonds. -/
lemma scv_pushTo {W' : Set (Site (SequenceAverages.N0 G.T'))} (hW' : G.τ.map '' W = W')
    (U : SupportedConfig G.T W N) (μ : Fin 4) (x : Site (SequenceAverages.N0 G.T)) (hx : x ∈ bondsOf W μ) :
    supportedConfigValue G.T' W' (G.pushTo hW hW' U) (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x := by
  subst hW'
  exact G.scv_push hW U hx

end WGrid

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

include hW hrad in
/-- **`layerData_push` for a support `W' = τ(W)`.** -/
theorem layerData_push' [NeZero N] (U : SupportedConfig G.T W N) {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : G.τ.map '' W = W') (U' : SupportedConfig G.T' W' N)
    (hU' : ∀ μ x, x ∈ bondsOf W μ →
      supportedConfigValue G.T' W' U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T W U μ x)
    (c : LBond (M)) (hc : BlockFormDirichlet.LayerBump.initialFine (M) c ∈ G.X)
    (hend : ofs (BlockFormDirichlet.LayerBump.initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X) :
    layerData (M') (supportedConfigValue (M') W' U')
      (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) =
      layerData (M) (supportedConfigValue (M) W U) c := by
  subst hW'
  obtain rfl := G.eq_pushSupp hW U U' hU'
  exact G.layerData_push hm hm' hmc hmc' Z Z' hW hΩ hΩX hmM hsm hsm' hrad U c hc hend

end WGrid

end GridMaps
end CoreLean
