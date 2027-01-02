module

public import CoreLean.WilsonLoop.Core.TwoRunSequence
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.SignedShares
public import CoreLean.WilsonLoop.Proof.StoppedLayerAction

/-!
# Determining layers of matched terms — weighted sums and signed differences

## Main statements

* `StoppingTerms.Matching.isShift_toDomainSeq` identifies the domain sequences of
  matched labels as the two sequences of Supplement `def:equal-data`.
* `StoppingTerms.Matching.sum_layer_shift` transports a weighted sum of determining
  point counts from run B to run A. The weight can depend on the scale and have either sign.
* `StoppingTerms.Matching.exists_sub_sum_of_layer_bounds` distributes the total signed
  difference of two separately bounded real numbers over the layers of run A.

## Implementation notes

The centre of a cell at scale `j` of A corresponds to a centre at scale `j + 1` of B.
The extra layer of B contributes zero. Thus the weight `w (m - 1)` on B gives exactly
`w j` on A, including at `j = 0`. For the early sums through order `l` in Supplement
`prop:two-run-stopping`, one can add a constant weight to the geometric weight
`q ^ (j - l)`. The latter reads `q ^ ((j + 1) - (l + 1))` on B.

The allocation uses only the two scalar bounds. It makes no identification of
individual cell observables.

## References

* Supplement `def:equal-data`, `def:matched-terms`, `lem:matched-terms`,
  `prop:two-run-stopping`.
* Core `def:sequence`, `eq:layers`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

namespace DomainSeq.IsShift

variable {S S' : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S'.mT}
  {h : S.IsShift S'} {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'}
  (hD : D.IsShift h D')

include hD

/-- The extra layer of run B has no determining points (Supplement `def:equal-data`). -/
theorem layer_zero (h₀ : 0 ≤ S'.k) : D'.layer 0 h₀ = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  exact (mem_sdiff.1 (D'.mem_layer.1 hy)).2 (hD.Ω_one ▸ mem_univ _)

/-- The cell index at scale `j` belongs to the determining layer precisely when its
transport belongs to layer `j + 1` of run B (Supplement `def:equal-data`, Core `eq:layers`). -/
theorem cast_mem_layer_succ_iff {j : ℕ} (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k)
    {y : Site (S.cellNum j)} :
    (y.cast (h.cellNum_succ j).symm : (S'.cells (j + 1) hj').Idx) ∈ D'.layer (j + 1) hj' ↔
      (y : (S.cells j hj).Idx) ∈ D.layer j hj := by
  refine (D'.mem_layer (c := y.cast (h.cellNum_succ j).symm)).trans
    (Iff.trans ?_ (D.mem_layer (c := y)).symm)
  rw [mem_sdiff, mem_sdiff, hD.mem_Ω_succ_iff, hD.mem_Ω_succ_iff]
  erw [h.blockSite_centre_cast hj hj' y]

/-- The determining layers at a shared scale have the same cardinality
(Supplement `def:equal-data`). -/
theorem card_layer_succ {j : ℕ} (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k) :
    #(D'.layer (j + 1) hj') = #(D.layer j hj) := by
  symm
  exact card_equiv (Site.castEquiv (h.cellNum_succ j).symm)
    fun _ ↦ (hD.cast_mem_layer_succ_iff hj hj').symm

end DomainSeq.IsShift

@[deprecated Finset.exists_eq_sum_of_abs_le_sum (since := "2027-01-02")]
alias exists_eq_sum_of_abs_le_sum := Finset.exists_eq_sum_of_abs_le_sum

variable {n : ℕ}

namespace StoppingTerms.Matching

variable {W W' : ℂ} {L : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}
  (M : A.Matching B) (hC : A.cubeSystem.IsShift B.cubeSystem) (i : A.expansion.Index)

/-- A matching (Supplement `def:matched-terms`, `lem:matched-terms`) on shifted cube
systems gives the domain sequences of `def:equal-data`. The trivial extra step makes
the domain at index one of run B the whole torus. -/
theorem isShift_toDomainSeq :
    (A.label i).toDomainSeq.IsShift hC.scales (B.label (M i)).toDomainSeq := by
  constructor
  rintro (_ | j)
  · rw [DomainSeq.Ω_zero, blockPreimage_univ]
    exact Label.Ω_eq_univ_of_Z_eq_empty (M.Z_one_eq_empty i) le_rfl
  · exact (M.label_agree i).Ω_succ (j + 1) (Nat.succ_pos j)

include hC in
/-- Transport any scale weight on the determining layers of a matched term from run B
to run A (Supplement `lem:matched-terms`, `prop:two-run-stopping`). -/
theorem sum_layer_shift (w : ℕ → ℝ) :
    (∑ m : Fin (n + 2),
      (#((B.label (M i)).toDomainSeq.layer m
         ((Nat.le_of_lt_succ m.isLt).trans (B.label (M i)).ord_le)) : ℝ) * w m) =
    ∑ m : Fin (n + 1),
      (#((A.label i).toDomainSeq.layer m
         ((Nat.le_of_lt_succ m.isLt).trans (A.label i).ord_le)) : ℝ) * w (m.val + 1) := by
  have hD := M.isShift_toDomainSeq hC i
  rw [Fin.sum_univ_succ]
  erw [card_eq_zero.mpr (hD.layer_zero (Nat.zero_le _))]
  rw [Nat.cast_zero, zero_mul, zero_add]
  refine sum_congr rfl fun m _ ↦ ?_
  exact congrArg (fun c : ℕ ↦ (c : ℝ) * w (m.val + 1))
    (hD.card_layer_succ ((Nat.le_of_lt_succ m.isLt).trans (A.label i).ord_le)
      (m.isLt.trans_le (B.label (M i)).ord_le))

include hC in
/-- Distribute the total signed difference of the early sums in Supplement
`prop:two-run-stopping` over the determining layers of run A. The separate estimates
for the two real contributions are assumed here (expected from Core `thm:inductive`(iii)
with their counterterms). Each share is at most twice the common bound for that
layer in absolute value. There is no assertion about the readings at individual cells. -/
theorem exists_sub_sum_of_layer_bounds (w : ℕ → ℝ) {x y : ℝ}
    (hx : |x| ≤ ∑ m : Fin (n + 1),
      (#((A.label i).toDomainSeq.layer m
        ((Nat.le_of_lt_succ m.isLt).trans (A.label i).ord_le)) : ℝ) * w m)
    (hy : |y| ≤ ∑ m : Fin (n + 2),
      (#((B.label (M i)).toDomainSeq.layer m
        ((Nat.le_of_lt_succ m.isLt).trans (B.label (M i)).ord_le)) : ℝ) * w (m.val - 1))
    (hw : ∀ j, 0 ≤ w j) :
    ∃ u : Fin (n + 1) → ℝ, y - x = ∑ m, u m ∧ ∀ m, |u m| ≤
      2 * (#((A.label i).toDomainSeq.layer m
        ((Nat.le_of_lt_succ m.isLt).trans (A.label i).ord_le)) : ℝ) * w m := by
  rw [M.sum_layer_shift hC i (fun j ↦ w (j - 1))] at hy
  simp only [Nat.add_sub_cancel] at hy
  apply Finset.exists_eq_sum_of_abs_le_sum
  · intro m
    exact mul_nonneg (by positivity) (hw m)
  simp_rw [mul_assoc (2 : ℝ), ← mul_sum, two_mul]
  exact (abs_sub y x).trans (add_le_add hy hx)

end StoppingTerms.Matching

end CoreLean.WilsonLoop
