/-
The norms of the data and the block bounds of the averages (BALABAN_CORE.tex, the proof of the statements of `thm:walks`
on the block inverse: "the average `Q'`, from sources to data, and its transpose `Q'^*`, from data to sources, have the
block bound `(16, 0, δ)`, since `|(Q'f)(y)| ≤ 2|f|_{∞,Δ(y)}` and `|(Q'^*μ)(x)| ≤ 2|μ(y(x))|`"), on the fine model: the
data are the site functions, with the norm `[f]_y = |f(y)|` at the points `y` of `𝐁`; the transports of the blocks and
their inverses at most double the norms.

* `nrmD`; `avgW_norm_le`: `|(Q'g)(y)| ≤ 2[g]_y`; `QpStar_nrmB_le`: `[Q'^*(1_𝐁f)]_y ≤ 2|f(y)|`.
-/
module

public import CoreLean.WalkCornerSeries
public import CoreLean.WalkBlockIdentityFine

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The norm of the data at a point of `𝐁`.** -/
def nrmD (S : SeqDom) (f : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) : ℝ := ‖f y.1‖

lemma nrmD_nonneg (S : SeqDom) (f : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) : 0 ≤ nrmD S f y := norm_nonneg _

/-- **The average at a point of `𝐁`**: `|(Q'g)(y)| ≤ 2[g]_y` when the transports of the block at most double the norms. -/
lemma avgW_norm_le (S : SeqDom) (W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → GLN)
    (y : Bp S) (hW : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1, ∀ Z : Mat, ‖Ad (W y.1 x) Z‖ ≤ 2 * ‖Z‖)
    (g : Site (SequenceAverages.N0 S) → Mat) :
    ‖avgW S.toDomSeq W y.1 g‖ ≤ 2 * nrmB S g y := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hP0 := nrmB_nonneg g y
  rw [avgW_blk S.toDomSeq W y.2 g, norm_smul]
  simp only [toDomSeq_L]
  have hsum : ‖∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1, Ad (W y.1 x') (g x')‖ ≤
      ∑ _x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1, 2 * nrmB S g y :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' hx' =>
      (hW x' hx' (g x')).trans (mul_le_mul_of_nonneg_left (norm_le_nrmB g y hx') (by norm_num)))
  rw [Finset.sum_const, nsmul_eq_mul, card_Blk S y.2] at hsum
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ *
        ‖∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1, Ad (W y.1 x') (g x')‖
      ≤ ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * (2 * nrmB S g y)) := by
        gcongr
    _ = 2 * nrmB S g y := by field_simp

/-- **The transposed average on a block**: `[Q'^*(1_𝐁f)]_y ≤ 2|f(y)|` when the inverse transports of the block at most
double the norms. -/
lemma QpStar_nrmB_le (S : SeqDom) (W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → GLN)
    (y : Bp S) (hW : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1, ∀ Z : Mat, ‖Ad (W y.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (f : Site (SequenceAverages.N0 S) → Mat) :
    nrmB S (QpStar S W (extB S (RpL S f))) y ≤ 2 * nrmD S f y := by
  refine nrmB_le_of (by unfold nrmD; positivity) fun x hx => ?_
  have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  show ‖Ad (W (bc S.toDomSeq x) x)⁻¹ (extB S (RpL S f) (bc S.toDomSeq x))‖ ≤ 2 * ‖f y.1‖
  rw [hbx, extB_RpL S f y.1, if_pos y.2]
  exact hW x hx (f y.1)

end WalkLocal
end CoreLean

end
