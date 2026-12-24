module

public import CoreLean.LR5
public import CoreLean.LAPairPush

@[expose] public section

/-! # The restriction of a transported pair

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the constituents of the first kind are formed at the
restrictions `q|_X` of the pair to the domains `X ⊂ Y` (`restrictPairTo`), and the hypothesis on the old terms is stated
for the transports `τ_*·` of pairs on `X`. The restriction to `τ(X)` of the transport of a pair on `Z` is the transport
of its restriction to `X` (`restrictPairTo_push`): both are pairs on the bonds of `𝐞⁻¹τ(X) = τ(𝐞⁻¹X)`, and at the bond
of `τ(x)` both take the values of the pair at the bond of `x` (`pairConfig_push`, `formValue_push`), a value of a pair at
a bond of its set being the value of its extension at that bond (`supportedConfigValue`, `formValue`).
* `restrictPairTo_push`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths RetainedSmallField RetainedVariational

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

omit [NeZero N] in
lemma val_eq_scv {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))} (U : SupportedConfig S W N)
    (b : supportBondSet S W) : U b = supportedConfigValue S W U b.1.1 b.1.2 := by
  unfold supportedConfigValue; rw [dif_pos b.2]

omit [NeZero N] in
lemma val_eq_formValue {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
    (J : XBonds S X → Matrix (Fin N) (Fin N) ℂ) (b : XBonds S X) : J b = formValue S X J b.1.1 b.1.2 := by
  unfold formValue; rw [dif_pos b.2]

/-- **The restriction of a transported pair is the transport of the restriction** (see the module documentation). -/
theorem restrictPairTo_push {Z X : Set (Tor (ellT G.T.L G.T.mT))} {Z' X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hZZ : fineSet G.T Z ⊆ G.X) (hZZ' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z')
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X') (q : PairOn (N := N) G.T Z) :
    restrictPairTo G.T' Z' X' (pairPush hZZ hZZ' q) = pairPush hXX hXX' (restrictPairTo G.T Z X q) := by
  -- a bond of `X'` is the image of a bond of `X`
  have hbond : ∀ b : XBonds G.T' X', ∃ (μ : Fin 4) (y : Site (SequenceAverages.N0 G.T)), y ∈ G.X ∧
      G.τ.σ μ = b.1.1 ∧ G.τ.map y = b.1.2 ∧ y ∈ bondsOf (fineSet G.T X) μ := fun b => by
    have hb : b.1.2 ∈ bondsOf (fineSet G.T' X') b.1.1 := b.2
    have hb1 : b.1.2 ∈ fineSet G.T' X' := hb.1
    rw [← hXX'] at hb1
    obtain ⟨y, hyX, hy⟩ := hb1
    obtain ⟨μ, hμ⟩ := G.τ.σ.surjective b.1.1
    refine ⟨μ, y, hXX hyX, hμ, hy, ?_⟩
    have h' : G.τ.map y ∈ bondsOf (G.τ.map '' fineSet G.T X) (G.τ.σ μ) := by rw [hXX', hy, hμ]; exact hb
    exact (supportBond_map_iff hXX (hXX hyX) μ).1 h'
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · obtain ⟨μ, y, hyG, hμ, hy, hyb⟩ := hbond b
    rw [val_eq_scv (pairPush hXX hXX' (restrictPairTo G.T Z X q)).1 b]
    show pairConfig G.T' (pairPush hZZ hZZ' q) b.1.1 b.1.2 =
      pairConfig G.T' (pairPush hXX hXX' (restrictPairTo G.T Z X q)) b.1.1 b.1.2
    rw [← hy, ← hμ, pairConfig_push hZZ hZZ' q hyG, pairConfig_push hXX hXX' _ hyG]
    show _ = supportedConfigValue G.T (fineSet G.T X) (restrictSupport G.T (fineSet G.T X) (pairConfig G.T q)) μ y
    unfold supportedConfigValue
    rw [dif_pos (show (μ, y) ∈ supportBondSet G.T (fineSet G.T X) from hyb)]
    rfl
  · obtain ⟨μ, y, hyG, hμ, hy, hyb⟩ := hbond b
    rw [val_eq_formValue (pairPush hXX hXX' (restrictPairTo G.T Z X q)).2 b]
    show formValue G.T' Z' (pairPush hZZ hZZ' q).2 b.1.1 b.1.2 = _
    rw [← hy, ← hμ, formValue_push hZZ hZZ' q hyG, formValue_push hXX hXX' _ hyG]
    show _ = formValue G.T X (restrictForm G.T X (formValue G.T Z q.2)) μ y
    unfold formValue
    rw [dif_pos (show (μ, y) ∈ supportBondSet G.T (fineSet G.T X) from hyb)]
    rfl

end WGrid
end GridMaps
end CoreLean
