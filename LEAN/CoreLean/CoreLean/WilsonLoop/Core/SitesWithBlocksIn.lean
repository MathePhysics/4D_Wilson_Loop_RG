module

public import CoreLean.UnitLatticeStatements
public import CoreLean.WilsonLoop.Core.IsBlockClosed

/-!
# The sites whose blocks lie in a set

The blocks of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:lattices`, `def:bonds`)
give a family of sites below any set of fine sites, in particular the enlarged cube of
`lem:unit-local-field`.

## Main definitions

* `CoreLean.MultiscaleAverages.sitesWithBlocksIn S Q l` consists of the level `l` sites whose
  blocks lie in `Q`.

## Main statements

* `CoreLean.MultiscaleAverages.blockN_subset_blockN_of_mem_regB` places the block of each
  point of `B(L y)` in that of `y`.
* `CoreLean.MultiscaleAverages.isBlockClosed_sitesWithBlocksIn` gives closure under blocks at
  every order.

## Implementation notes

The two radii in the triangle inequality add up to the radius of the coarser block since
`a_l / 2 + h a_l = a_{l+1} / 2`.

## References

* Core, `def:lattices`, `def:bonds`, `lem:unit-local-field`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.MultiscaleAverages

open Lattices SeqDom SequenceAverages RetainedGauge RetainedUnit BlockHolonomies

/-- **The sites of `T^{(l)}` whose blocks of order `l` lie in a set `Q`** of fine sites, `l ≤ k`
(Core, the bonds `c` with `B^n(c) ⊂ □̃⁹` of `lem:unit-local-field`, and their backward cones). -/
def sitesWithBlocksIn (S : SeqDom) (Q : Set (Site (SequenceAverages.N0 S))) (l : ℕ) :
    Set (Site (nn (hS S) S.mT S.k l)) :=
  {y | l ≤ S.k ∧ blockN S l y ⊆ Q}

@[simp]
theorem mem_sitesWithBlocksIn {S : SeqDom} {Q : Set (Site (SequenceAverages.N0 S))} {l : ℕ}
    {y : Site (nn (hS S) S.mT S.k l)} :
    y ∈ sitesWithBlocksIn S Q l ↔ l ≤ S.k ∧ blockN S l y ⊆ Q :=
  Iff.rfl

/-- **The blocks of the points of a block lie in the block** (Core, `def:lattices`, the blocks
`B^n(c)` of `def:bonds`): the block of
order `l` of a point of the block `B(L y)` of a point `y` of `T^{(l+1)}` lies in the block of
order `l + 1` of `y`, the points of `B(L y)` being within `h a_l` of `y` and `(h + 1/2) a_l =
a_{l+1} / 2`. -/
theorem blockN_subset_blockN_of_mem_regB (S : SeqDom) {l : ℕ} (hl : l < S.k)
    {y : Site (nn (hS S) S.mT S.k (l + 1))} {w : Site (nn (hS S) S.mT S.k l)}
    (hw : w ∈ RegB (up (hS S) S.mT S.k l y) (hS S)) : blockN S l w ⊆ blockN S (l + 1) y := by
  obtain ⟨v, hv, rfl⟩ := hw
  intro x hx
  simp only [blockN, Set.mem_ofPred_eq] at hx ⊢
  rw [levelPoint_ofs S hl.le, levelPoint_up S hl] at hx
  have ha : 0 < sp S.L S.k l := Lattices.sp_pos S.Lpos l
  have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast L_eq S
  have hsp : sp S.L S.k (l + 1) = S.L * sp S.L S.k l := by unfold sp; rw [pow_succ]; ring
  -- the offset of the point of the block from `y` is at most `h a_l`
  set d : Fin 4 → AddCircle (ellT S.L S.mT) :=
    fun ν ↦ ((((v ν : ℤ) : ℝ) * sp S.L S.k l : ℝ) : AddCircle (ellT S.L S.mT))
  have hoff : ‖d‖ ≤ hS S * sp S.L S.k l := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦
      (Lattices.norm_coe_le _).trans ?_
    have : |(v ν : ℝ)| ≤ hS S :=
      abs_le.2 ⟨by exact_mod_cast (hv ν).1, by exact_mod_cast (hv ν).2⟩
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right this ha.le
  calc _ ≤ _ := dist_triangle _ (levelPoint S (l + 1) y + _) _
    _ ≤ sp S.L S.k l / 2 + hS S * sp S.L S.k l :=
      add_le_add hx (by rw [dist_self_add_left]; exact hoff)
    _ = sp S.L S.k (l + 1) / 2 := by rw [hsp, hL]; ring

/-- **The sites whose blocks lie in a set are closed under the blocks** (`IsBlockClosed`, below
every scale). -/
theorem isBlockClosed_sitesWithBlocksIn (S : SeqDom) (Q : Set (Site (SequenceAverages.N0 S)))
    (J : ℕ) :
    IsBlockClosed J (sitesWithBlocksIn S Q) :=
  fun _ _ _ hy _ hw ↦ ⟨by have := hy.1; omega,
    (blockN_subset_blockN_of_mem_regB S (by have := hy.1; omega) hw).trans hy.2⟩

end CoreLean.MultiscaleAverages
