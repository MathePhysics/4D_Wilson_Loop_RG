/-
The instance of the abstract walk expansion `walks_G` for `G'` of the fine model of a sequence (BALABAN_CORE.tex, the
proof of `thm:walks`): the points are those of `𝐁`, the seminorm of a form at `y` is the supremum of its norm over the
block of `y`, and the distance is `d_F`.

* `Bp`, `nrmB`, `nrmB_nonneg`, `nrmB_le`, `norm_le_of_nrmB`, `nrmB_sum_le`: the seminorms and the properties `hn`,
  `hle`, `hsup`, `hsub` of `walks_G`;
* `nrmB_le_of`: a bound on the block bounds the seminorm.
-/
module

public import CoreLean.WalkFBound
public import CoreLean.WalksG

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- The points of `𝐁`. -/
abbrev Bp : Type := {y : Site (SequenceAverages.N0 S) // y ∈ detB S.toDomSeq}

/-- **The seminorm at `y`**: the supremum of the norm over the block of `y`. -/
def nrmB (v : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) : ℝ :=
  ((Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1).sup fun x => ‖v x‖₊ : ℝ≥0)

variable {S}

lemma nrmB_nonneg (v : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) : 0 ≤ nrmB S v y := NNReal.coe_nonneg _

lemma nrmB_le (v : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) : nrmB S v y ≤ ‖v‖ := by
  have : (Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1).sup (fun x => ‖v x‖₊) ≤ ‖v‖₊ :=
    Finset.sup_le fun x _ => nnnorm_le_pi_nnnorm v x
  exact_mod_cast this

lemma nrmB_le_of {v : Site (SequenceAverages.N0 S) → Mat} {y : Bp S} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1, ‖v x‖ ≤ C) : nrmB S v y ≤ C := by
  have : (Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1).sup (fun x => ‖v x‖₊) ≤ ⟨C, hC⟩ :=
    Finset.sup_le fun x hx => by
      show (‖v x‖₊ : ℝ) ≤ C
      exact h x hx
  exact_mod_cast this

lemma norm_le_nrmB (v : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1) : ‖v x‖ ≤ nrmB S v y := by
  have : ‖v x‖₊ ≤ (Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1).sup (fun x => ‖v x‖₊) := Finset.le_sup (f := fun x => ‖v x‖₊) hx
  exact_mod_cast this

/-- `hsup` of `walks_G`: the norm is at most a common bound of the seminorms. -/
lemma norm_le_of_nrmB (v : Site (SequenceAverages.N0 S) → Mat) (C : ℝ) (hC : 0 ≤ C) (h : ∀ y, nrmB S v y ≤ C) :
    ‖v‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hC).2 fun x => ?_
  have hy : bc S.toDomSeq x ∈ detB S.toDomSeq := Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
  exact (norm_le_nrmB v ⟨_, hy⟩ (mem_blk_bc S x)).trans (h _)

/-- `hsub` of `walks_G`: the seminorm of a sum is at most the sum of the seminorms. -/
lemma nrmB_sum_le {D : Type*} (s : Finset D) (g : D → Site (SequenceAverages.N0 S) → Mat) (y : Bp S) :
    nrmB S (∑ q ∈ s, g q) y ≤ ∑ q ∈ s, nrmB S (g q) y := by
  refine nrmB_le_of (Finset.sum_nonneg fun q _ => nrmB_nonneg _ _) fun x hx => ?_
  rw [Finset.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => norm_le_nrmB (g q) y hx)

end WalkLocal
end CoreLean

end
