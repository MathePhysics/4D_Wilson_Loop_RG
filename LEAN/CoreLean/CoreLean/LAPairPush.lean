module

public import CoreLean.SS5
public import CoreLean.GridDG22
public import CoreLean.LAGradTransport

@[expose] public section

/-! # The transport of pairs on a set under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the hypothesis on the old terms is
`𝐄'^{(j)}(τ(X'), τ_*·, τ(z)) = 𝐄^{(j)}(X', ·, z)` for the pairs `·` on `X'`. A pair on a set `X` is a configuration on
the bonds of its fine sites and data on these bonds (`PairOn`). For `X` with its fine sites in `X̂` (the set of the
grid map) and `X'` with `τ(𝐞⁻¹X) = 𝐞⁻¹X'`, the transport `τ_*q` (`pairPush`) carries the configuration (`pushTo`) and
the data (the transport of the extension by zero, restricted). A bond of `𝐞⁻¹X'` at `τx` corresponds to the bond of
`𝐞⁻¹X` at `x` (`supportBond_map_iff`), so the configuration and the second entry of `τ_*q` at `τx` are those of `q` at
`x`, for every `x ∈ X̂` (`pairConfig_push`, `formValue_push`).
* `supportBond_map_iff`, `pairPush`, `pairConfig_push`, `formValue_push`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths RetainedSmallField RetainedVariational

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **The bonds of a set and of its image correspond** at the sites of `X̂`. -/
lemma supportBond_map_iff {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    G.τ.map x ∈ bondsOf (G.τ.map '' W) (G.τ.σ μ) ↔ x ∈ bondsOf W μ := by
  show (G.τ.map x ∈ G.τ.map '' W ∧ G.τ.map x + unit _ (G.τ.σ μ) ∈ G.τ.map '' W) ↔ (x ∈ W ∧ x + unit _ μ ∈ W)
  rw [G.τ.injOn.mem_image_iff hW hx, add_unit_eq_ofs, add_unit_eq_ofs, ← single_comp_symm G.τ.σ μ 1,
    G.τ.ofs_mem_image_iff hW hx (fun i => (G.single_smallN μ i).1) (fun i => (G.single_smallN μ i).2)]

variable {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
  (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')

/-- **The transport of a pair on `X`** to a pair on `X'`. -/
def pairPush (q : PairOn (N := N) G.T X) : PairOn (N := N) G.T' X' :=
  (G.pushTo hXX hXX' q.1, restrictForm G.T' X' (G.τ.transportF1 (fineSet G.T X) (formValue G.T X q.2)))

/-- **The configuration of the transported pair** at the image of a site of `X̂`. -/
lemma pairConfig_push (q : PairOn (N := N) G.T X) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    pairConfig G.T' (pairPush hXX hXX' q) (G.τ.σ μ) (G.τ.map x) = pairConfig G.T q μ x := by
  by_cases hb : x ∈ bondsOf (fineSet G.T X) μ
  · exact G.scv_pushTo hXX hXX' q.1 μ x hb
  · have hb' : (G.τ.σ μ, G.τ.map x) ∉ supportBondSet G.T' (fineSet G.T' X') := fun h => by
      apply hb
      have h' : G.τ.map x ∈ bondsOf (G.τ.map '' fineSet G.T X) (G.τ.σ μ) := by rw [hXX']; exact h
      exact (supportBond_map_iff hXX hx μ).1 h'
    have hb0 : (μ, x) ∉ supportBondSet G.T (fineSet G.T X) := hb
    show supportedConfigValue G.T' (fineSet G.T' X') _ (G.τ.σ μ) (G.τ.map x) =
      supportedConfigValue G.T (fineSet G.T X) q.1 μ x
    unfold supportedConfigValue
    rw [dif_neg hb', dif_neg hb0]

/-- **The second entry of the transported pair** at the image of a site of `X̂`. -/
lemma formValue_push (q : PairOn (N := N) G.T X) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    formValue G.T' X' (pairPush hXX hXX' q).2 (G.τ.σ μ) (G.τ.map x) = formValue G.T X q.2 μ x := by
  unfold formValue
  by_cases hb : (μ, x) ∈ supportBondSet G.T (fineSet G.T X)
  · have hb' : (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (fineSet G.T' X') := by
      show G.τ.map x ∈ bondsOf (fineSet G.T' X') (G.τ.σ μ)
      rw [← hXX']
      exact (supportBond_map_iff hXX hx μ).2 hb
    rw [dif_pos hb', dif_pos hb]
    show G.τ.transportF1 (fineSet G.T X) (formValue G.T X q.2) (G.τ.σ μ) (G.τ.map x) = _
    rw [transportF1_apply_map hx hb.1]
    unfold formValue
    rw [dif_pos hb]
  · have hb' : (G.τ.σ μ, G.τ.map x) ∉ supportBondSet G.T' (fineSet G.T' X') := fun h => by
      apply hb
      have h' : G.τ.map x ∈ bondsOf (G.τ.map '' fineSet G.T X) (G.τ.σ μ) := by rw [hXX']; exact h
      exact (supportBond_map_iff hXX hx μ).1 h'
    rw [dif_neg hb', dif_neg hb]

end WGrid
end GridMaps
end CoreLean
