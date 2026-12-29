module

public import CoreLean.RetainedUnitForm
public import CoreLean.SFOpBridge
public import CoreLean.WalkFactor
public import CoreLean.WilsonLoop.Core.SequenceAveragesNearOne
public import CoreLean.WilsonLoop.Core.SequenceOperatorsStar

/-!
# `Q'(1)` of a sequence is onto

At the trivial configuration the transports of the averages are trivial, so that
`(Q'(1)λ)(y)` is the mean of `λ` over the block `Δ(y)` of the point `y ∈ 𝐁` (Core
`def:operators`(ii), `eq:cells`).  The blocks of distinct points of `𝐁` are the distinct fibres of
the block centre map `bc`, hence pairwise disjoint, and each is nonempty.  A function `μ` on `𝐁` is
then the image of the function `x ↦ μ(bc x)`, constant on each block.

We work in upstream's fine model of the sequence (`SeqDom.toDomSeq`, `SFOpBridge`), where `𝐁` is
`detB`, its points are those of `SequenceIndex.BPt` through `SFBounds.toBP`, and `Q'` is
`SmallFieldDecay.avgW` with the transports `SFBounds.Wf`, trivial at `𝐔 = 1`
(`RetainedUnit.Wf_oneC`).

## Main statements

* `CoreLean.SmallFieldDecay.avgW_one_of_forall_bc_eq`: with trivial transports, `avgW` of a
  function constant on the block of `y ∈ 𝐁` is that constant.
* `CoreLean.SFBounds.exists_toBP_eq`: every point of `BPt` comes from a point of `detB`.
* `CoreLean.SequenceOperators.Qpseq_one_eq_LogM`: `Q'(1)` does not depend on the group mean.
* `CoreLean.SequenceOperators.surjective_Qpseq_one`: `Q'(1)` is onto.

## References

* Core `def:operators`(ii)–(iii), `eq:cells`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Finset

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace SmallFieldDecay

open Blocks SmallFieldBlocks DiscretePoincare

variable {n : ℕ} [NeZero n] (S : DomSeq n)

/-- **With trivial transports, the average over the block of `y ∈ 𝐁` of a function constant on
the block is that constant.** -/
theorem avgW_one_of_forall_bc_eq {y : Site n} (hy : y ∈ detB S) {f : Site n → Mat} {c : Mat}
    (hf : ∀ x, bc S x = y → f x = c) : avgW S (fun _ _ ↦ 1) y f = c := by
  have hblk : ∀ o ∈ box 4 (S.L ^ S.sc y), f (phi S (S.sc y) y o) = c := by
    intro o ho
    obtain ⟨x₀, -, rfl⟩ := mem_image.1 hy
    refine hf _ (WalkLocal.bc_of_mem_blk S hy (phi_mem _ (S.sc_le _) ?_ ho))
    exact inLat_bc (S := S) x₀
  have hcard : ((box 4 (S.L ^ S.sc y)).card : ℂ) ≠ 0 := by
    have hL : 0 < S.L ^ S.sc y := pow_pos (by have := S.three_le_L; omega) _
    exact Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨fun _ ↦ 0, by simp [DiscretePoincare.box, hL]⟩)
  unfold avgW
  rw [sum_congr rfl fun o ho ↦ by rw [Ad_one, hblk o ho], sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  push_cast
  rw [inv_mul_cancel₀ hcard, one_smul]

end SmallFieldDecay

namespace SFBounds

open Lattices Blocks SmallFieldBlocks

variable (S : SeqDom)

/-- **Every point of `𝐁` comes from a point of `detB`.** -/
theorem exists_toBP_eq (b : SequenceIndex.BPt S) :
    ∃ y, ∃ hy : y ∈ detB S.toDomSeq, toBP S y hy = b := by
  classical
  have h := sum_BPt S fun b' ↦ if b' = b then (1 : ℕ) else 0
  simp only [sum_ite_eq', mem_univ, ite_true] at h
  obtain ⟨y, hyB, hne⟩ := exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
  simp only [hyB, dite_true, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne
  exact ⟨y, hyB, hne⟩

end SFBounds

namespace SequenceOperators

open MultiscaleAverages SequenceAverages Lattices

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

variable (S : SeqDom)

/-- **`Q'(1)` does not depend on the group mean**: for `log 1 = 0` it is the `Q'(1)` of upstream's
holomorphic averages. -/
theorem Qpseq_one_eq_LogM (hlog : log 1 = 0) :
    Qpseq S inN log 1 = Qpseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) 1 := by
  refine LinearMap.ext fun lam ↦ funext fun b ↦ ?_
  have hM : ∀ i, Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W : Mat ˣ ↦ LogM (W : Mat)) 1 i = 1 :=
    Mpow_one (by rw [Units.val_one, LogM_one])
  rw [Qpseq_apply, Qpseq_apply, Qpcomp_congr_Mpow (inN' := fun _ ↦ True)
    (log' := fun W : Mat ˣ ↦ LogM (W : Mat)) _ fun i _ ↦ by rw [Mpow_one hlog, hM]]

/-- **`Q'(1)` of a sequence is onto** (Core `def:operators`(iii), `eq:cells`): at `U = 1`,
`(Q'λ)(y)` is the mean of `λ` over the block of `y ∈ 𝐁`, and these blocks are the fibres of the
block centre map.  The function `x ↦ μ(bc x)` is a preimage of `μ`. -/
theorem surjective_Qpseq_one (hlog : log 1 = 0) : Function.Surjective (Qpseq S inN log 1) := by
  classical
  intro μ
  let lam : Form0 N (SequenceAverages.N0 S) := fun x ↦
    if hx : SmallFieldBlocks.bc S.toDomSeq x ∈ SmallFieldBlocks.detB S.toDomSeq then
      μ (SFBounds.toBP S _ hx) else 0
  refine ⟨lam, funext fun b ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := SFBounds.exists_toBP_eq S b
  rw [Qpseq_one_eq_LogM S hlog, SFBounds.Qpseq_toBP,
    show SFBounds.Wf S 1 = fun _ _ ↦ 1 from funext₂ (RetainedUnit.Wf_oneC S)]
  refine SmallFieldDecay.avgW_one_of_forall_bc_eq _ hy fun x hx ↦ ?_
  simp only [lam, hx, hy, dite_true]

end SequenceOperators

end CoreLean
