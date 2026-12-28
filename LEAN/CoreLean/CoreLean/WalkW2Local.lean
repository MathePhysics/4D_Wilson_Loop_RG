module

public import CoreLean.WalkW1Fields

@[expose] public section

/-! # (W2) locality of the walk terms of `G′`

BALABAN_CORE.tex, l. 9820–9826. A walk term reads the configuration on the bonds of the fifth enlargements of its
cubes (`scalar_dirichlet_walk_local_on_cubes`), which lie in `X(ω)`, the union of the ninth enlargements. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- The fifth enlargement of a cube of the walk lies in `X(ω)`. -/
lemma tcube5_sub_X {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] {RW : ℕ}
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq) (hc) {z : Cube S hM hR} (hz : z ∈ q :: l) :
    tcube S z.1 (cubeC hM hR (q := z)) 5 ⊆ (scalarWalk hD RW Fact.out q l hq hc).X := by
  intro x hx
  simp only [RWalk.X, Set.mem_iUnion]
  refine ⟨(z, 0), List.mem_map_of_mem (f := fun c => (c, 0)) hz, ?_⟩
  have := sM_pos (S := S) z.1
  have h5 : dist (S.ef x) (cubeC hM hR (q := z)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S z.1 := hx
  show dist (S.ef x) (cubeC hM hR (q := z)) ≤ (((0 + 9 : ℕ) : ℝ) + 1) * sM S z.1
  push_cast at h5 ⊢; linarith

/-- **(W2) locality of a walk term**: it depends on the quadruple on `X(ω)` only. -/
theorem walkTerm_local_quad {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m')
    (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) (RW : ℕ) (q : Cube S hM hR) (l : List (Cube S hM hR))
    (hq) (hc) (Φ Φ' : Quad S N) (h : Φ.EqOn Φ' (scalarWalk hD RW Fact.out q l hq hc).X) :
    let H := hCDir (N := N) S hM hR hD
    let Gl := fun (U : Config N (SequenceAverages.N0 S)) r =>
      cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r)
    let Δ := fun U : Config N (SequenceAverages.N0 S) => DeltaS S.toDomSeq U (Wf S U)
    WalksG.walkTerm (Δ Φ.U) H (Gl Φ.U) q l = WalksG.walkTerm (Δ Φ'.U) H (Gl Φ'.U) q l :=
  scalar_dirichlet_walk_local_on_cubes hM hR hme heM hD Φ.U Φ'.U hM₃ hm he hR₀ Fact.out q l
    fun z hz μ x h1 h2 =>
      (h.2.1 μ x (tcube5_sub_X q l hq hc hz h1) (tcube5_sub_X q l hq hc hz h2)).1

end CoreLean.WalkFamilies
