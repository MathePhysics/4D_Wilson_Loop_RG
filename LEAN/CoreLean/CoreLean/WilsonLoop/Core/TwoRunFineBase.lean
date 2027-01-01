module

public import CoreLean.ParamLocR
public import CoreLean.WilsonLoop.Core.TwoRunFields

/-!
# The sites of run A in the lattice of run B

The lattice `T^{(0)}` of run A consists of the centres of the blocks of the finer lattice `T^{(-1)}`
of run B.  For two sequences related by a shift, `SeqDom.IsLocalShift.fineBase` maps a site of run A
to the site of run B at the same point of the torus.

## Main definitions

* `SeqDom.IsLocalShift.fineBase`: the map `y ↦ L y`.

## Main statements

* `SeqDom.IsLocalShift.ef_fineBase`: the two sites are the same point of the torus.
* `SeqDom.IsLocalShift.fineBase_add_unit`: neighbours go to neighbouring centres.
* `SeqDom.IsLocalShift.dist_fine_ef_ef`: the distance of a site of run B from a site of run A.

## References

Supplement `def:two-local-sequences`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.Lattices.SeqDom.IsLocalShift

open SequenceAverages MultiscaleAverages RelativeAverage

variable {A : SeqDom} (s : A.IsLocalShift)

/-- **The site of run B at a site of run A**: the centre `Ly` of the block of `y` (Supplement
`def:two-local-sequences`). -/
def fineBase (x : Site (SequenceAverages.N0 A)) : Site (SequenceAverages.N0 s.fine) :=
  up (hS A) A.mT (A.k + 1) 0 (x.cast (nn_succ_succ (hS A) A.mT A.k 0).symm)

@[simp]
theorem fineBase_cast (y : Site (nn (hS A) A.mT (A.k + 1) 1)) :
    s.fineBase (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) = up (hS A) A.mT (A.k + 1) 0 y := by
  rw [fineBase, Site.cast_cast, Site.cast_rfl]

/-- The two sites are the same point of the torus. -/
@[simp]
theorem ef_fineBase (x : Site (SequenceAverages.N0 A)) : s.fine.ef (s.fineBase x) = A.ef x := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
  rw [fineBase_cast, s.ef_up]

/-- The neighbour of a site of run A is the next centre. -/
theorem fineBase_add_unit (x : Site (SequenceAverages.N0 A)) (κ : Fin 4) :
    s.fineBase (x + unit _ κ) = cPlus (s.fineBase x) κ (hS A) := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
  rw [← Site.cast_add_unit, fineBase_cast, fineBase_cast]
  exact (MultiscaleAverages.cPlus_up (Nat.succ_pos _) y κ).symm

/-- The distance of a site of run B from a site of run A, in the spacing of run B. -/
theorem dist_fine_ef_ef (z : Site (SequenceAverages.N0 s.fine))
    (x : Site (SequenceAverages.N0 A)) :
    dist (s.fine.ef z) (A.ef x) = Blocks.dinf z (s.fineBase x) * a0 s.fine := by
  rw [← s.ef_fineBase, WalkFamilies.dist_ef_eq]

end CoreLean.Lattices.SeqDom.IsLocalShift
