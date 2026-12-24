module

public import CoreLean.WalkLemmaStatements
public import CoreLean.RetainedBackgroundDirection
public import CoreLean.SFPosBlock

@[expose] public section

/-! # The data on the layers as a kind with block norms

`def:block-bounds`(iii) (core l. 2957): the block norm of data at `y ∈ 𝐁` is the largest of the norms `‖μ(c)‖` over the
bonds with `c₋ = y`. In `dataKind` the first end is `layerInitialCenter c`, the block point of the fine first end
`initialFine c`, and the restriction keeps the bonds whose fine first end lies in the set. Under `L ≤ RM` the fine
first end is a point of `𝐁` (`retained_background_start`), hence its own block point (`bc_of_detB`), so that the two
agree (`layerInitialCenter_val`) and `dataKind` has the properties of block norms (`dataKind_isBlockNorm`). An operator
on the data is the sum of its entries (`apply_eq_sum_entry`). -/

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SmallFieldBlocks

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The first end of a bond of the layers is its own block point.** -/
lemma layerInitialCenter_val (S : SeqDom) (hRM : S.L ≤ S.R * S.L ^ S.mM) (c : LBond S) :
    (layerInitialCenter c).1 = BlockFormDirichlet.LayerBump.initialFine S c :=
  SFBounds.bc_of_detB S (RetainedVariational.retained_background_start S hRM c).1

lemma dataKind_blk_bdd (S : SeqDom) (ν : LBond S → Mat) (y : Bp S) :
    BddAbove {t | ∃ c : LBond S, layerInitialCenter c = y ∧ t = ‖ν c‖} :=
  ⟨‖ν‖, by rintro t ⟨c, -, rfl⟩; exact norm_le_pi_norm ν c⟩

/-- The norm at a bond is at most the block norm at its first end. -/
lemma le_dataKind_blk (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) {y : Bp S}
    {c : LBond S} (hc : layerInitialCenter c = y) : ‖ν c‖ ≤ (dataKind (N := N) S).blk U ν y :=
  le_csSup (dataKind_blk_bdd S ν y) ⟨c, hc, rfl⟩

lemma dataKind_blk_le (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) (y : Bp S) {a : ℝ}
    (h : ∀ c, layerInitialCenter c = y → ‖ν c‖ ≤ a) (ha : 0 ≤ a) : (dataKind (N := N) S).blk U ν y ≤ a :=
  Real.sSup_le (by rintro t ⟨c, hc, rfl⟩; exact h c hc) ha

lemma dataKind_blk_nonneg (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (ν : LBond S → Mat) (y : Bp S) :
    0 ≤ (dataKind (N := N) S).blk U ν y :=
  Real.sSup_nonneg (by rintro t ⟨c, -, rfl⟩; exact norm_nonneg _)

open Classical in
/-- **The block norms of the data.** (The hypothesis `L ≤ RM` is not used; it is kept for the callers.) -/
theorem dataKind_isBlockNorm (S : SeqDom) (_hRM : S.L ≤ S.R * S.L ^ S.mM) :
    (dataKind (N := N) S).IsBlockNorm := by
  refine ⟨dataKind_blk_nonneg S, fun U a ν y => ?_, fun U => ?_⟩
  · -- `[aν]_y = |a|[ν]_y`
    have e : {t | ∃ c : LBond S, layerInitialCenter c = y ∧ t = ‖(a • ν) c‖} =
        ‖a‖ • {t | ∃ c : LBond S, layerInitialCenter c = y ∧ t = ‖ν c‖} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_smul_set, Pi.smul_apply, norm_smul, smul_eq_mul]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨‖ν c‖, ⟨c, hc, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        exact ⟨c, hc, rfl⟩
    show sSup _ = ‖a‖ * sSup _
    rw [e, Real.sSup_smul_of_nonneg (norm_nonneg a), smul_eq_mul]
  · -- `‖ν‖ ≤ Σ_y [ν]_y`
    refine ⟨1, fun ν => ?_⟩
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun y _ => dataKind_blk_nonneg S U ν y)).mpr fun c => ?_
    exact (le_dataKind_blk S U ν rfl).trans
      (Finset.single_le_sum (fun y _ => dataKind_blk_nonneg S U ν y) (Finset.mem_univ _))

open Classical in
/-- **An operator on the data is the sum of its entries**: `(𝒦f)(c) = Σ_{c'}𝒦[c, c']f(c')`. -/
lemma apply_eq_sum_entry (S : SeqDom) (K : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (f : LBond S → Mat)
    (c : LBond S) : K f c = ∑ c', entry K c c' (f c') := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  rw [map_sum, Finset.sum_apply]
  rfl

end WalkFamilies
end CoreLean

end
