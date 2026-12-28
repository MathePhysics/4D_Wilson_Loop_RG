module

public import CoreLean.LAConstituents
public import CoreLean.LASrcTransport
public import CoreLean.LAMovedPairPush
public import CoreLean.UnitLatticeIVIsoPairs

@[expose] public section

/-! # The constituents of the first kind under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "constituents of the first two kinds: `X_τ ⊂ Y` of
level `n + 1`, ... `E^{(j)}` correspond by hypothesis". A constituent of the first kind is
`∫₀¹ ∂_τ 𝐄(X, (t + τζ)·H|_X moved pair, z)|_{τ=0} dt` (`KDirect`, `directTerm`). Under the hypothesis
`𝐄'(X', τ_*p, z') = 𝐄(X, p, z)` for the pairs `p` on `X`: the restrictions `H|_X` of forms agreeing on the bonds of
`𝐞⁻¹X` agree at the corresponding sites (`restrictH_push`), so do the moved forms for cut-offs agreeing there, the moved
pairs of the transported pair are the transported moved pairs (`movedPair_push`), and the functions of `τ` agree; so
the constituents agree (`KDirect_carried`).
* `restrictH_push`, `KDirect_carried`, `KDirect_carried_S`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths RetainedSmallField RetainedVariational

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {X : Set (Tor (ellT G.T.L G.T.mT))}
  {X' : Set (Tor (ellT G.T'.L G.T'.mT))} (hXX : fineSet G.T X ⊆ G.X)
  (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')

include hXX hXX' in
/-- **The restrictions to `X` and `X'` of forms agreeing on the bonds of `𝐞⁻¹X`** agree at the sites of `X̂`. -/
lemma restrictH_push {H : Form1 N (SequenceAverages.N0 G.T)} {H' : Form1 N (SequenceAverages.N0 G.T')}
    (hH : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ → H' (G.τ.σ μ) (G.τ.map y) = H μ y) {y : Site (SequenceAverages.N0 G.T)}
    (hy : y ∈ G.X) (μ : Fin 4) :
    restrictH (S := G.T') X' H' (G.τ.σ μ) (G.τ.map y) = restrictH (S := G.T) X H μ y := by
  unfold restrictH formValue restrictForm
  by_cases hb : (μ, y) ∈ supportBondSet G.T (fineSet G.T X)
  · have hb' : (G.τ.σ μ, G.τ.map y) ∈ supportBondSet G.T' (fineSet G.T' X') := by
      show G.τ.map y ∈ bondsOf (fineSet G.T' X') (G.τ.σ μ)
      rw [← hXX']
      exact (supportBond_map_iff hXX hy μ).2 hb
    rw [dif_pos hb', dif_pos hb]
    exact hH μ y hb
  · have hb' : (G.τ.σ μ, G.τ.map y) ∉ supportBondSet G.T' (fineSet G.T' X') := fun h => by
      apply hb
      have h' : G.τ.map y ∈ bondsOf (G.τ.map '' fineSet G.T X) (G.τ.σ μ) := by rw [hXX']; exact h
      exact (supportBond_map_iff hXX hy μ).1 h'
    rw [dif_neg hb', dif_neg hb]

/-- **The constituents of the first kind agree** (see the module documentation). -/
theorem KDirect_carried {GG : GaugeGroup N} (hG : GG.LieInput) {n : ℕ} (E : TermFamily (N := N) G.T)
    (E' : TermFamily (N := N) G.T') (z : Tor (ellT G.T.L G.T.mT)) (z' : Tor (ellT G.T'.L G.T'.mT))
    (hE : ∀ p : PairOn (N := N) G.T X, E' X' (pairPush hXX hXX' p) z' = E X p z)
    (i : GIdx G.T n) (i' : GIdx G.T' n) (q : PairOn (N := N) G.T X) (H : Form1 N (SequenceAverages.N0 G.T))
    (H' : Form1 N (SequenceAverages.N0 G.T'))
    (hH : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ → H' (G.τ.σ μ) (G.τ.map y) = H μ y)
    (hreg : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) → ofs x w ∈ G.X)
    (hζ : ∀ y ∈ G.X, zetaSite i' (G.τ.map y) = zetaSite i y) :
    KDirect hG E' z' i' (pairPush hXX hXX' q) H' = KDirect hG E z i q H := by
  unfold KDirect
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold directTerm
  congr 1
  funext τ
  -- the moved forms agree at the corresponding sites of `X̂`
  have hB : ∀ y ∈ G.X, ∀ μ, ((t : ℂ) • restrictH (S := G.T') X' H' + τ • zetaField G.T' (zetaSite i') (restrictH (S := G.T') X' H'))
      (G.τ.σ μ) (G.τ.map y) = ((t : ℂ) • restrictH (S := G.T) X H + τ • zetaField G.T (zetaSite i) (restrictH (S := G.T) X H)) μ y :=
    fun y hy μ => by
      simp only [Pi.add_apply, Pi.smul_apply, zetaField]
      rw [restrictH_push hXX hXX' hH hy μ, hζ y hy]
  rw [movedPair_push hG hXX hXX' q _ _ fun x hx w hw => ⟨hreg x hx w hw, fun μ => hB _ (hreg x hx w hw) μ⟩, hE]

include hXX hXX' in
/-- **The constituents of the first kind agree**, for the old terms and the walk indices of the steps `S`, `S'` (the
constituents of `def:constituents`), when the functions `ζ_i`, `ζ_{i'}` agree at the sites within `4` of `𝐞⁻¹X`. -/
theorem KDirect_carried_S {GG : GaugeGroup N} (hG : GG.LieInput) {n : ℕ} (E : TermFamily (N := N) G.S)
    (E' : TermFamily (N := N) G.S') (z : Tor (ellT G.T.L G.T.mT)) (z' : Tor (ellT G.T'.L G.T'.mT))
    (hE : ∀ p : PairOn (N := N) G.T X, E' X' (pairPush hXX hXX' p) z' = E X p z)
    (i : GIdx G.S n) (i' : GIdx G.S' n) (q : PairOn (N := N) G.T X) (H : Form1 N (SequenceAverages.N0 G.T))
    (H' : Form1 N (SequenceAverages.N0 G.T'))
    (hH : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ → H' (G.τ.σ μ) (G.τ.map y) = H μ y)
    (hreg : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) → ofs x w ∈ G.X)
    (hζ : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) →
      zetaSite (S := G.S') i' (G.τ.map (ofs x w)) = zetaSite (S := G.S) i (ofs x w)) :
    KDirect (S := G.S') hG E' z' i' (pairPush hXX hXX' q) H' = KDirect (S := G.S) hG E z i q H := by
  unfold KDirect
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold directTerm
  congr 1
  funext τ
  -- the moved forms agree at the corresponding sites near `𝐞⁻¹X`
  have hB : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ k, |w k| ≤ 4) → ∀ μ,
      ((t : ℂ) • restrictH (S := G.T') X' H' + τ • zetaField G.T' (zetaSite (S := G.S') i') (restrictH (S := G.T') X' H'))
        (G.τ.σ μ) (G.τ.map (ofs x w)) = ((t : ℂ) • restrictH (S := G.T) X H + τ • zetaField G.T (zetaSite (S := G.S) i)
          (restrictH (S := G.T) X H)) μ (ofs x w) :=
    fun x hx w hw μ => by
      simp only [Pi.add_apply, Pi.smul_apply, zetaField]
      rw [restrictH_push hXX hXX' hH (hreg x hx w hw) μ, hζ x hx w hw]
      rfl
  show E' X' (movedPair G.T' hG (pairPush hXX hXX' q) ((t : ℂ) • restrictH (S := G.T') X' H' +
      τ • zetaField G.T' (zetaSite (S := G.S') i') (restrictH (S := G.T') X' H')) 0) z' =
    E X (movedPair G.T hG q ((t : ℂ) • restrictH (S := G.T) X H +
      τ • zetaField G.T (zetaSite (S := G.S) i) (restrictH (S := G.T) X H)) 0) z
  rw [movedPair_push hG hXX hXX' q _ _ fun x hx w hw => ⟨hreg x hx w hw, fun μ => hB x hx w hw μ⟩, hE]

end WGrid
end GridMaps
end CoreLean
