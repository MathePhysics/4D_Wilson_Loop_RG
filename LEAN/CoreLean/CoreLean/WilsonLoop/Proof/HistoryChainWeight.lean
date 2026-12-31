module

public import CoreLean.WilsonLoop.Proof.HistoryReduction
public import CoreLean.WilsonLoop.Core.ChainWeightSum

/-!
# Payment for continued histories from the chain weight — [WL] `eq:history-payment`

For the density after the operation, multiply the chain weight of each component by
`exp (B P)`, where `P` counts the history by descent. Each step contributes the volume of its
new cubes exactly once. The operation keeps the volume of the chosen fresh component, including
when the component is put in the second class.

## Main definitions

* `CubeSystem.historyStepExponent` is the exponent left per cube for counting the marks
  and the previous regions after paying for the new volume.
* `CubeSystem.PaysHistoryCount` requires that this remainder pays for the count on the
  steps of the run.

## Main statements

* `StepFrame.Run.stepWeight_mul_exp_historyVolume` moves the exponential into the step.
* `StepFrame.Run.isWeightSummable_chainWeight_mul_exp` bounds the sum on each region at
  every order of the run, independently of the relative factors.
* `StepFrame.Run.tsum_prod_weightedFactor_le_one_of_le` needs the comparison with the chain
  weight only at the last density. `StepFrame.Run.tsum_prod_weightedFactor_le_one` obtains it
  from `StepFrame.IsSummedSystem`.

## Implementation notes

[WL] enlarges the gain of the step to pay for the history. Here the single unit in the chain
weight suffices whenever the remaining exponent pays for the count in `IsWeightSummable.step`.
The comparison of the credited factors with the chain weight already accounts for operations.

## References

[WL] `prop:large-field-weight`, `eq:history-quantities`, `eq:history-payment`.
Core `prop:summed-factors`, `eq:summed-step`, `eq:summed-operation`.
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

namespace CubeSystem

/-- The part of Core's exponent per cube left for counting after paying for the continued
volume at the step from `j` to `j + 1` ([WL] `eq:history-payment`). -/
def historyStepExponent (C : CubeSystem) (s : StepNumbers) (e B : ℝ) (j : ℕ) : ℝ :=
  logInv (s.ĝ j) ^ e - B * ((C.L : ℝ) ^ 4 * (C.M * (C.R (j + 1) : ℝ)) ^ 4)

/-- A gain paying for the volume at all orders leaves a nonnegative exponent on every
prefix ([WL] `eq:history-payment`). -/
theorem PaysHistoryVolume.historyStepExponent_nonneg {C : CubeSystem} {s : StepNumbers}
    {e B : ℝ} {n : ℕ} (h : C.PaysHistoryVolume (fun j ↦ logInv (s.ĝ j) ^ e) B)
    (hn : n ≤ C.k) (j : ℕ) (hj : j < n) : 0 ≤ C.historyStepExponent s e B j :=
  sub_nonneg.2 (h j (hj.trans_le hn))

/-- The counting conditions of Core `prop:summed-factors` at the exponent left after
paying for the volume ([WL] `eq:history-payment`), only up to order `n`. -/
structure PaysHistoryCount (C : CubeSystem) (s : StepNumbers) (e B : ℝ) (n : ℕ) : Prop where
  /-- The volume is paid at each step. -/
  nonneg : ∀ j < n, 0 ≤ C.historyStepExponent s e B j
  /-- The remainder pays for the marks and the choice of the previous region. -/
  count : ∀ j < n, (2 : ℝ) ^ (C.L ^ 4 + 3 * C.M ^ 4) *
    Real.exp (-C.historyStepExponent s e B j) ≤ 1

end CubeSystem

@[simp] theorem TermGenealogy.historyVolume_zero {C : CubeSystem} (𝒯 : TermGenealogy C)
    (i : 𝒯.After 0) (X : Finset (C.pi 0 (𝒯.label i).ord_le).Idx) :
    𝒯.historyVolume i X = 0 := rfl

namespace StepFrame.Run

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {Φ : StepFrame C G} {n : ℕ} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers}
  {K : StepConsts G} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn)

/-! ### The new cubes and the old components -/

section Step

variable {j : ℕ} (hj : j < n) (i : (𝓡.fresh j hj).density.Index)
  (X : ((𝓡.fresh j hj).density.term i).label.largeComponents)

/-- **The growth of the continued volume**, indexed as in `stepWeight` ([WL]
`eq:history-quantities`). The sum includes each parent component in `X` once, also at a merge. -/
theorem freshHistoryVolume_eq_sum_add :
    (𝓡.genealogy.freshHistoryVolume (n := j) ⟨hj, i⟩ X.1 : ℝ) =
      (∑ Y : ((𝓡.after j hj.le).density.term ((𝓡.isStepOf j hj).parent i).1).label.largeComponents
          with (C.pi j (hj.le.trans hn)).unionSites Y.1 ⊆
            (C.pi (j + 1) (hj.trans_le hn)).unionSites X.1,
        (𝓡.genealogy.historyVolume (n := j) ⟨hj.le, ((𝓡.isStepOf j hj).parent i).1⟩ Y.1 : ℝ)) +
      (C.L : ℝ) ^ 4 * (C.M * (C.R (j + 1) : ℝ)) ^ 4 *
        #(cover (C.pi (j + 1) (hj.trans_le hn)) (C.r (j + 1) (hj.trans_le hn)) X.1) := by
  have hcount : 𝓡.genealogy.cubeCount (n := j) ⟨hj, i⟩ X.1 =
      #(cover (C.pi (j + 1) (hj.trans_le hn)) (C.r (j + 1) (hj.trans_le hn)) X.1) :=
    CubeSystem.cubeCount_eq_card_cover (hj.trans_le hn)
      (𝓡.genealogy.isUnion_component (n := j) ⟨hj, i⟩ X.1 X.2)
  rw [𝓡.genealogy.freshHistoryVolume_eq (n := j) ⟨hj, i⟩ X.2, hcount]
  push_cast
  apply congrArg (· + _)
  symm
  refine sum_bij (fun Y _ ↦ Y.1) (fun Y hY ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun Z hZ ↦ ?_) fun _ _ ↦ rfl
  · exact Label.mem_componentsIn.2 ⟨Y.2, (mem_filter.1 hY).2⟩
  · obtain ⟨hZ, hsub⟩ := Label.mem_componentsIn.1 hZ
    exact ⟨⟨Z, hZ⟩, mem_filter.2 ⟨mem_univ _, hsub⟩, rfl⟩

end Step

/-! ### Payment at a step and at the operation -/

/-- **Payment at a step** ([WL] `eq:history-payment`, Core `eq:summed-step`). For arbitrary
previous weights, the exponential of the fresh history distributes over the parents and
reduces the exponent per new cube. This also holds for zero and infinite weights. -/
theorem stepWeight_mul_exp_historyVolume (e B : ℝ) {j : ℕ} (hj : j < n)
    (W : ∀ l : (𝓡.after j hj.le).density.Index,
      ((𝓡.after j hj.le).density.term l).label.largeComponents → ℝ≥0∞)
    (i : (𝓡.fresh j hj).density.Index)
    (X : ((𝓡.fresh j hj).density.term i).label.largeComponents) :
    stepWeight (𝓡.isStepOf j hj) (logInv (Φ.s.ĝ j) ^ e) W i X *
        ENNReal.ofReal (Real.exp (B * 𝓡.genealogy.freshHistoryVolume (n := j) ⟨hj, i⟩ X.1)) =
      stepWeight (𝓡.isStepOf j hj) (C.historyStepExponent Φ.s e B j)
        (fun l Y ↦ W l Y * ENNReal.ofReal
          (Real.exp (B * 𝓡.genealogy.historyVolume (n := j) ⟨hj.le, l⟩ Y.1))) i X := by
  rw [stepWeight, stepWeight, 𝓡.freshHistoryVolume_eq_sum_add hj i X, prod_mul_distrib,
    mul_add B, mul_sum, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  rw [mul_comm (∏ _ ∈ _, ENNReal.ofReal _) _, mul_mul_mul_comm,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, CubeSystem.historyStepExponent]
  congr 3
  ring

/-- **Payment through an operation** ([WL] `eq:history-payment`, Core `eq:summed-operation`).
The chain weight uses the same fresh representative as the genealogy. Its operation multiplier
is unchanged, including on a retained component of the second class. -/
theorem chainWeight_succ_mul_exp_historyVolume (e B : ℝ) {j : ℕ} (hj : j < n) :
    (fun i X ↦ 𝓡.chainWeight e (j + 1) hj i X * ENNReal.ofReal
      (Real.exp (B * 𝓡.genealogy.historyVolume (n := j + 1) ⟨hj, i⟩ X.1))) =
    operationWeight (𝓡.isOperationOf j hj)
      (stepWeight (𝓡.isStepOf j hj) (C.historyStepExponent Φ.s e B j)
        (fun l Y ↦ 𝓡.chainWeight e j hj.le l Y * ENNReal.ofReal
          (Real.exp (B * 𝓡.genealogy.historyVolume (n := j) ⟨hj.le, l⟩ Y.1)))) := by
  funext i X
  rw [chainWeight, 𝓡.genealogy.historyVolume_succ (n := j) ⟨hj, i⟩ X.1,
    operationWeight, operationWeight, mul_assoc]
  exact congrArg (_ * ·) (𝓡.stepWeight_mul_exp_historyVolume e B hj
    (𝓡.chainWeight e j hj.le) ((𝓡.isOperationOf j hj).part i).1
    ⟨X.1, ((𝓡.isOperationOf j hj).part_spec i).2.2.mem_largeComponents X.2⟩)

/-! ### The sum over terms with a given region -/

/-- At order zero the run has no earlier components to count ([WL] `eq:history-quantities`).
This form of `TermGenealogy.historyVolume_zero` matches the pair indexing the run. -/
@[simp] theorem genealogy_historyVolume_zero (h : 0 ≤ n) (i : (𝓡.after 0 h).density.Index)
    (X : Finset (C.pi 0 (h.trans hn)).Idx) :
    𝓡.genealogy.historyVolume (n := 0) ⟨h, i⟩ X = 0 :=
  𝓡.genealogy.historyVolume_zero _ _

@[simp] theorem chainWeight_zero (e : ℝ) (h : 0 ≤ n) (i : (𝓡.after 0 h).density.Index)
    (X : ((𝓡.after 0 h).density.term i).label.largeComponents) :
    𝓡.chainWeight e 0 h i X = 1 := rfl

variable {e B : ℝ}

/-- **Summability of the chain weight with the continued history** ([WL]
`eq:history-payment`). This generalises Core's `Run.isWeightSummable_chainWeight` (the
case `B = 0`). Only the counting conditions at the reduced exponent are needed. -/
theorem isWeightSummable_chainWeight_mul_exp
    (hcount : C.PaysHistoryCount Φ.s e B n)
    (j : ℕ) (hj : j ≤ n) :
    IsWeightSummable (𝓡.after j hj) fun i X ↦ 𝓡.chainWeight e j hj i X *
      ENNReal.ofReal (Real.exp (B * 𝓡.genealogy.historyVolume (n := j) ⟨hj, i⟩ X.1)) := by
  induction j with
  | zero =>
    intro U
    have : Subsingleton (𝓡.after 0 hj).density.Index :=
      ⟨fun i i' ↦ (𝓡.after 0 hj).injective_index (funext fun q ↦
        (𝓡.index_zero i q).trans (𝓡.index_zero i' q).symm)⟩
    simp only [chainWeight_zero, genealogy_historyVolume_zero, Nat.cast_zero, mul_zero,
      Real.exp_zero, ENNReal.ofReal_one, mul_one, prod_const_one, ENNReal.tsum_const]
    exact_mod_cast (ENat.card_le_one_iff_subsingleton _).2 inferInstance
  | succ j ih =>
    rw [𝓡.chainWeight_succ_mul_exp_historyVolume e B hj]
    exact ((ih (Nat.le_of_succ_le hj)).step (𝓡.isStepOf j hj)
      (𝓡.fresh_isConstructed j hj).index_eq (hcount.nonneg j hj) (hcount.count j hj)).operation
      (𝓡.isOperationOf j hj)

variable {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData}

/-- **Payment from the last comparison** ([WL] `eq:history-payment`). It suffices to compare
the credited factors with the chain weight at the last density. Every inhabited fibre is a
region made up of whole cubes of `𝗋_n`. -/
theorem tsum_prod_weightedFactor_le_one_of_le
    (hle : ∀ i X, Φ.creditWeight op K heM₁ E₁ β' 𝔠 𝓡.last (𝓡.clocks n le_rfl) i X ≤
      𝓡.chainWeight 𝔠.e n le_rfl i X)
    (hcount : C.PaysHistoryCount Φ.s 𝔠.e B n)
    (U : Finset (Site C.size)) :
    ∑' i : {i : 𝓡.last.density.Index // (𝓡.last.density.term i).label.Z n = U},
      ∏ X ∈ (𝓡.last.density.term i.1).label.largeComponents,
        𝓡.weightedFactor heM₁ E₁ β' 𝔠 B i.1 X ≤ 1 := by
  rcases isEmpty_or_nonempty {i : 𝓡.last.density.Index //
      (𝓡.last.density.term i).label.Z n = U} with h | ⟨⟨i, hi⟩⟩
  · rw [tsum_empty]
    exact zero_le
  have hU : (C.r n hn).IsUnion U := by
    rw [← hi]
    exact (𝓡.last.density.term i).formation.confinedRelics.isUnion_r_Z_self
  rw [← hU.unionSites_inner]
  refine (tsum_le_tsum fun l ↦ ?_).trans
    (𝓡.isWeightSummable_chainWeight_mul_exp hcount n le_rfl ((C.r n hn).inner U))
  rw [← prod_coe_sort]
  refine prod_le_prod fun X _ ↦ ?_
  rw [weightedFactor, creditedFactor_of_mem heM₁ E₁ β' 𝔠 _ _ l.1 X.2]
  exact mul_le_mul' (hle l.1 X) le_rfl

/-- **The sum of the products of `V^ω` after the operation** ([WL] `prop:large-field-weight`,
`eq:history-payment`), for every length including zero. Core `prop:summed-factors` supplies
the pointwise comparison under `IsSummedSystem`. Only the post-operation half is stated
here. This gives the payment hypothesis of
`DensityExpansion.HasHistoryMajorants.of_largeComponents`. -/
theorem tsum_prod_weightedFactor_le_one
    (hΦ : Φ.IsSummedSystem op hL s₀ K heM₁ E₁ β' 𝔠)
    (hcount : C.PaysHistoryCount Φ.s 𝔠.e B n)
    (U : Finset (Site C.size)) :
    ∑' i : {i : 𝓡.last.density.Index // (𝓡.last.density.term i).label.Z n = U},
      ∏ X ∈ (𝓡.last.density.term i.1).label.largeComponents,
        𝓡.weightedFactor heM₁ E₁ β' 𝔠 B i.1 X ≤ 1 :=
  𝓡.tsum_prod_weightedFactor_le_one_of_le
    (creditWeight_le_chainWeight hΦ 𝓡 n le_rfl) hcount U

end StepFrame.Run

end CoreLean.WilsonLoop
