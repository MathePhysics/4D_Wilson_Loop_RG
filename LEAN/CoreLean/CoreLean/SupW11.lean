module

public import CoreLean.SupW10
public import CoreLean.RetainedUnitPoincare

@[expose] public section

/-! # A family of walk terms from sources preceded by `Q'^*` is a family from data

BALABAN_CORE.tex, l. 9913, 9917: "they depend on the argument on the support of that of their last cube; a point of `𝐁`
whose block meets the support of `h_□` lies in `□` … `‖Q'^*μ‖_{∞,Δ(y)} ≤ 2‖μ(y)‖`, … that of `Q'^*μ` on `Δ(y)` [depending]
on `μ(y)`". The value of `Q'^*μ` at a site `x` is the inverse transport of `μ` at the centre `bc x` of its block
(`Qsd_val`); it reads the configuration near `bc x` (`Qsd_congr_at`), and is holomorphic (`Qsd_holo_at`) and covariant
(`Qsd_cov_at`) under the cone conditions at `bc x`, and its supremum on the block of `y` is at most `2‖μ(y)‖` where the
inverse transports of the block at most double the norms (`Qsd_blk_le`). For a family whose terms read their argument
at the sites whose block centres lie in `□̃⁴` of the last cube, the terms preceded by `Q'^*` form a family from data with
the constant and the numbers doubled (`family_Qsd_right`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Q'^*μ` at a site reads the configuration near the centre of its block.** -/
lemma Qsd_congr_at (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {U U' : Config N (SequenceAverages.N0 S)} (μ : Fine → Mat) {Y : Set Fine}
    (hUU : ∀ ν x, x ∈ Y → x + unit _ ν ∈ Y → U ν x = U' ν x) (x : Fine)
    (hY : ∀ z, Blocks.dinf z (bc S.toDomSeq x) ≤ S.L ^ S.toDomSeq.sc (bc S.toDomSeq x) → z ∈ Y) :
    Qsd S U μ x = Qsd S U' μ x := by
  rw [Qsd_val, Qsd_val, Wf_congr_near hnn hUU (SFBounds.bc_mem_detB S x) hY x]

/-- **`Q'^*μ` at a site is covariant** under the cone conditions at the centre of its block at `𝐔` and at `𝐔^u`. -/
lemma Qsd_cov_at (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (μ : Fine → Mat) (x : Fine)
    (hQ : SFCov.QGood1 (hS S) S.mT S.k U (S.toDomSeq.sc (bc S.toDomSeq x)) 0
      (crd S (S.toDomSeq.sc (bc S.toDomSeq x)) (S.ef (bc S.toDomSeq x))))
    (hQ' : SFCov.QGood1 (hS S) S.mT S.k (U.gauge u) (S.toDomSeq.sc (bc S.toDomSeq x)) 0
      (crd S (S.toDomSeq.sc (bc S.toDomSeq x)) (S.ef (bc S.toDomSeq x)))) :
    Qsd S (U.gauge u) (fun z => Ad (u z) (μ z)) x = Ad (u x) (Qsd S U μ x) := by
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  rw [Qsd_val, Qsd_val]
  exact Ad_Wf_inv_gauge U u (SFBounds.bc_mem_detB S x) (mem_blockOf_bcB x)
    (SFCov.QChart_of_QGood1 _ _ _ hn2 U _ _ _ hQ) (SFCov.QChart_of_QGood1 _ _ _ hn2 (U.gauge u) _ _ _ hQ') _

/-- **`w ↦ (Q'^*(𝐔_w)μ)(x)` is holomorphic** under the cone condition at the centre of the block of `x`. -/
lemma Qsd_holo_at (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (Uw : W → Config N (SequenceAverages.N0 S))
    (hU : ∀ ν z, AnalyticAt ℂ (fun w => ((Uw w ν z : GLN) : Mat)) 0) (μ : Fine → Mat) (x : Fine)
    (hQ : SFCov.QGood1 (hS S) S.mT S.k (Uw 0) (S.toDomSeq.sc (bc S.toDomSeq x)) 0
      (crd S (S.toDomSeq.sc (bc S.toDomSeq x)) (S.ef (bc S.toDomSeq x)))) :
    AnalyticAt ℂ (fun w => Qsd S (Uw w) μ x) 0 := by
  simp only [Qsd_val]
  exact Ad_inv_analyticAt (fun Z => Ad_Wf_analyticAt Uw hU hnn (SFBounds.bc_mem_detB S x) (mem_blockOf_bcB x) hQ Z) _

/-- **`‖Q'^*μ‖_{∞,Δ(y)} ≤ 2‖μ(y)‖`** where the inverse transports of the block of `y` at most double the norms. -/
lemma Qsd_blk_le (U : Config N (SequenceAverages.N0 S)) (μ : Fine → Mat) (y : Bp S)
    (hW : ∀ x (Z : Mat), ‖Ad (Wf S U y.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    (sourceKind (N := N) (S := S)).blk U (Qsd S U μ) y ≤ 2 * ‖μ y.1‖ := by
  refine supSet_le_of _ _ (by positivity) fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => ?_
  rw [Qsd_val, RetainedUnit.bc_eq_of_mem_blockC S y (Finset.mem_coe.1 hx)]
  exact hW x _

end CoreLean.WalkFamilies
