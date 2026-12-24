module

public import CoreLean.PermCubes

@[expose] public section

/-! # The walks under `θ_σ`

The corner site of a cube of the walk grid is carried, `ciSite(θ_σ□) = θ_σ ciSite(□)` (`ciSite_perm`), and with it the
enlarged cubes, `θ_σ(□̃^r) = (θ_σ□)̃^r` (`mem_enl_perm`): the membership is a bound on each coordinate of the
difference from the corner site, and `θ_σ` permutes the coordinates. A walk of cubes of `𝒟` with their radii is mapped
to the walk of the image cubes of `𝒟` of the permuted sequence, with the same radii (`permWalk`), whose set is the image
of the set of the walk (`permWalk_X`).
* `ciSite_perm`, `mem_enl_perm`, `permWalk`, `permWalk_cubes`, `permWalk_X`. -/

noncomputable section

namespace CoreLean
namespace PermGrid

open Lattices Set PartitionUnity PartitionUnity.Domains WalkBridge WalkLocal GridMaps WalkFamilies

variable (S : SeqDom) (σ : Equiv.Perm (Fin 4)) (n mw : ℕ) (hmw : mw ≤ (RetainedUnit.oldSeq S n).mM)
  (hC : WalkLocal.RetainedBaseCells (RetainedUnit.oldSeq S n) mw)
  {hM : 12 ≤ (WalkFamilies.walkSeq S n mw hmw hC).L ^ (WalkFamilies.walkSeq S n mw hmw hC).mM}
  {hR : 12 * (WalkFamilies.walkSeq S n mw hmw hC).L ≤ (WalkFamilies.walkSeq S n mw hmw hC).R}

/-- **The corner site of the permuted cube is the permuted corner site.** -/
lemma ciSite_perm (q : WalkFamilies.Cube (S := WalkFamilies.walkSeq S n mw hmw hC) hM hR) :
    ciSite (T := walkPerm S σ n mw hmw hC) (hM := hM) (hR := hR) (ePerm _ σ q) =
      AverageHolo.permSite σ (ciSite (T := WalkFamilies.walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q) := by
  funext ν
  rfl

/-- **The enlarged cubes are carried**: `θ_σx ∈ (θ_σ□)̃^r ⟺ x ∈ □̃^r`. -/
lemma mem_enl_perm (q : WalkFamilies.Cube (S := WalkFamilies.walkSeq S n mw hmw hC) hM hR) (r : ℕ)
    (x : Site (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw hC))) :
    AverageHolo.permSite σ x ∈ enl (S := walkPerm S σ n mw hmw hC) (hM := hM) (hR := hR) (ePerm _ σ q) r ↔
      x ∈ enl q r := by
  refine (mem_enl_iff_vma (T := walkPerm S σ n mw hmw hC) (hM := hM) (hR := hR) (ePerm _ σ q) r
    (AverageHolo.permSite σ x)).trans (Iff.trans ?_ (mem_enl_iff_vma q r x).symm)
  have hci : ∀ ν, ciSite (T := walkPerm S σ n mw hmw hC) (hM := hM) (hR := hR) (ePerm _ σ q) ν =
      ciSite (T := WalkFamilies.walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q (σ.symm ν) := fun ν => rfl
  constructor
  · intro h μ
    have := h (σ μ)
    rw [hci] at this
    simp only [AverageHolo.permSite, Equiv.symm_apply_apply] at this
    exact this
  · intro h ν
    rw [hci]
    exact h (σ.symm ν)

/-- **The permuted walk**: the image cubes with the same radii. -/
def permWalk {RW : ℕ}
    (hD : GridDirichlet (WalkFamilies.walkSeq S n mw hmw hC) hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (hD' : GridDirichlet (walkPerm S σ n mw hmw hC) hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (ω : RWalk hD RW) : RWalk hD' RW where
  cubes := ω.cubes.map fun c => (ePerm _ σ c.1, c.2)
  ne := by simpa using ω.ne
  mem := fun c hc => by
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact ⟨(walk_inD_perm S σ n mw hmw hC c0.1).2 (ω.mem c0 hc0).1, (ω.mem c0 hc0).2⟩
  chain := by
    refine (List.isChain_map _).2 (ω.chain.imp fun a b h => ?_)
    obtain ⟨x, hxa, hxb⟩ := h
    exact ⟨AverageHolo.permSite σ x, (mem_enl_perm S σ n mw hmw hC a.1 _ x).2 hxa,
      (mem_enl_perm S σ n mw hmw hC b.1 _ x).2 hxb⟩

variable {S σ n mw hmw hC}

lemma permWalk_cubes {RW : ℕ}
    {hD : GridDirichlet (WalkFamilies.walkSeq S n mw hmw hC) hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))}
    {hD' : GridDirichlet (walkPerm S σ n mw hmw hC) hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))}
    (ω : RWalk hD RW) : (permWalk S σ n mw hmw hC hD hD' ω).cubes = ω.cubes.map fun c => (ePerm _ σ c.1, c.2) :=
  rfl

/-- **The set of the permuted walk is the image of the set of the walk.** -/
lemma permWalk_X {RW : ℕ}
    {hD : GridDirichlet (WalkFamilies.walkSeq S n mw hmw hC) hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))}
    {hD' : GridDirichlet (walkPerm S σ n mw hmw hC) hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))}
    (ω : RWalk hD RW) (x : Site (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw hC))) :
    AverageHolo.permSite σ x ∈ (permWalk S σ n mw hmw hC hD hD' ω).X ↔ x ∈ ω.X := by
  constructor
  · intro h
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 h
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact mem_iUnion₂.2 ⟨c0, hc0, (mem_enl_perm S σ n mw hmw hC c0.1 _ x).1 hx⟩
  · intro h
    obtain ⟨c0, hc0, hx⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨(ePerm _ σ c0.1, c0.2), List.mem_map.2 ⟨c0, hc0, rfl⟩,
      (mem_enl_perm S σ n mw hmw hC c0.1 _ x).2 hx⟩

end PermGrid
end CoreLean
