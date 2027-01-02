module

public import CoreLean.WilsonLoop.Proof.ComponentHistory
import CoreLean.WilsonLoop.Proof.LayerCountBounds
import CoreLean.WilsonLoop.Proof.TrivialValueBounds

/-!
# Determining layers at the stopping order

The proof of Supplement `prop:two-run-stopping` counts the determining points of a
term of run A and locates its first possible layer when the term is young.

## Main statements

* `Label.card_layer_le_pointCount_Z` bounds the size of layer `i < n` by the contribution
  of order `i + 1` to the label's history volume.
* `StoppingTerms.ComponentHistory.sum_card_layer_le_totalVolume` bounds the number of
  determining points by the size of the last torus plus the total history volume.
* `StoppingTerms.ComponentHistory.IsYoung.Ω_eq_univ` gives full domains at every order
  of the run strictly below the birth threshold.

## Implementation notes

The count includes layer zero. We separate the last layer before summing, so the argument
also covers stopping order zero. For a component retained through a relic of the second
class, the recorded birth can precede the birth visible on the label and the recorded
volume can exceed the visible volume.

## References

* Supplement `def:matched-terms`(iii), `prop:two-run-stopping`.
* [WL] `eq:history-quantities`, `eq:young-old`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {n : ℕ}

namespace Label

/-- In Supplement `prop:two-run-stopping`, each determining point of an earlier layer
lies in `Z_{i+1}`. Counting this region at order `i` gives `L⁴` times its count at
order `i + 1`. -/
theorem card_layer_le_pointCount_Z (ℓ : Label C n) {i : ℕ} (hi : i < n) :
    #(ℓ.toDomainSeq.layer i (hi.le.trans ℓ.ord_le)) ≤
      C.L ^ 4 * C.pointCount (i + 1) (ℓ.Z (i + 1)) := by
  have hj : i + 1 ≤ n := hi
  calc
    _ ≤ C.pointCount i (ℓ.Z (i + 1)) := by
      rw [Scales.pointCount_of_le (hi.le.trans ℓ.ord_le)]
      refine card_le_card fun z hz ↦ CubeGrid.mem_pointsIn.2 ?_
      have hz' := ℓ.toDomainSeq.mem_layer.1 hz
      rw [ℓ.toDomainSeq_Ω] at hz'
      exact ℓ.sdiff_subset_Z (Nat.lt_succ_self i) hz'
    _ = _ := Scales.pointCount_eq_pow_mul_of_isUnion (j := i) (D := 1) (hj.trans ℓ.ord_le)
      ((ℓ.isUnion_Z hj).of_dvd (C.cells_side_dvd_pi (hj.trans ℓ.ord_le)))

/-- The last layer costs at most the size of the last torus. The earlier layers together
cost at most the label volume of [WL] `eq:history-quantities`
(Supplement `prop:two-run-stopping`). -/
theorem sum_card_layer_le_historyVolume (ℓ : Label C n) :
    ∑ i : Fin (n + 1), #(ℓ.toDomainSeq.layer i
      ((Nat.le_of_lt_succ i.isLt).trans ℓ.ord_le)) ≤
        C.cellNum n ^ 4 + ℓ.historyVolume univ := by
  rw [Fin.sum_univ_castSucc, add_comm, ℓ.historyVolume_eq_sum_fin_succ]
  refine add_le_add ?_ (sum_le_sum fun i _ ↦ ?_)
  · have h := ℓ.toDomainSeq.layerCount_le_cellNum_pow ℓ.ord_le univ
    rw [ℓ.toDomainSeq.layerCount_eq_card_layer ℓ.ord_le (subset_univ _)] at h
    exact h
  · rw [inter_univ]
    exact ℓ.card_layer_le_pointCount_Z i.isLt

end Label

namespace StoppingTerms.ComponentHistory

variable {W : ℂ} {L : ℕ} {T : StoppingTerms W L n} (H : T.ComponentHistory)

/-- The volume visible on the label is bounded by the sum of the recorded component
volumes, including histories continued through relics ([WL] `eq:history-quantities`). -/
theorem historyVolume_le_totalVolume (k : T.expansion.Index) :
    ((T.label k).historyVolume univ : ℝ) ≤ H.totalVolume k := by
  rw [← (T.label k).historyVolume_Z, ← StoppingTerms.sum_historyVolume]
  exact sum_le_sum fun X _ ↦ Nat.cast_le.2 (H.historyVolume_le_volume k X)

/-- The bound `∑ᵢ #Γᵢ ≤ N_q⁴ + P` of Supplement `prop:two-run-stopping`, with the
side length in cells at order `n` and the total volume of the component histories.
This count holds for every term, regardless of the birth scales. -/
theorem sum_card_layer_le_totalVolume (k : T.expansion.Index) :
    (∑ i : Fin (n + 1), (#((T.label k).toDomainSeq.layer i
      ((Nat.le_of_lt_succ i.isLt).trans (T.label k).ord_le)) : ℝ)) ≤
        (T.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume k := by
  refine le_trans ?_ (add_le_add le_rfl (H.historyVolume_le_totalVolume k))
  exact_mod_cast (T.label k).sum_card_layer_le_historyVolume

/-- A term young at `b` has no large fields on its label at any earlier order of the run.
A component visible there would have been born by then, even when its history continues
through a relic (Supplement `def:matched-terms`(iii), [WL] `eq:young-old`). -/
theorem IsYoung.Z_eq_empty {H : T.ComponentHistory} {k : T.expansion.Index}
    {b i : ℕ} (hy : H.IsYoung b k) (hi : i < b) (hin : i ≤ n) :
    (T.label k).Z i = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨Y, hY, hb⟩ := (T.label k).exists_mem_largeComponents_birthScale_le hin hx
  have hbirth := (hy ⟨Y, hY⟩).trans (H.birth_le_birthScale k _)
  exact hi.not_ge (hbirth.trans hb)

/-- Full domains before the birth threshold in Supplement `prop:two-run-stopping`.
At `b = n - m` this gives `Ωᵢ = 𝕋` for `i < n - m` ([WL] `eq:young-old`). -/
theorem IsYoung.Ω_eq_univ {H : T.ComponentHistory} {k : T.expansion.Index}
    {b i : ℕ} (hy : H.IsYoung b k) (hi : i < b) (hin : i ≤ n) :
    (T.label k).Ω i = univ :=
  Label.Ω_eq_univ_of_Z_eq_empty (hy.Z_eq_empty hi hin) le_rfl

end StoppingTerms.ComponentHistory

end CoreLean.WilsonLoop
