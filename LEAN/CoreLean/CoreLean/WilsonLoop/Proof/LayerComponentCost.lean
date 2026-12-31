module

public import CoreLean.WilsonLoop.Core.StepRelativeCosts
public import CoreLean.WilsonLoop.Proof.HistoryTermMajorant
public import CoreLean.WilsonLoop.Proof.HistoryVolume
public import CoreLean.WilsonLoop.Proof.LayerCountBounds

/-!
# Charging the layers of a term to its components — [WL] `prop:large-field-weight`

In the upper bound of the proof of [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `prop:large-field-weight`, the
regular parts and the `𝐑`-part of a term of the order `n` are bounded by Core `eq:theorem-two`, a
sum over the layers `Γ_i` of the determining set of the numbers
`(1 - L^{-β'})^{-1} + ∑_{l ≤ i} ĝ_l^{-2}(E^c_l + ϱ_l)` per point. "The last layer `Γ_n` has at
most `N^4` points, and every earlier layer `Γ_i ⊂ Ω_{i+1}^c ⊂ Z_n` lies in a component": the sum
is at most a torus allowance for the last layer plus the sum over the components `X` of the
numbers `𝖤_n(X)` of Core `def:relative-factor`. This file proves this count.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.layerCount_eq_layerCellCount`: the number `N_i(S)` of Core
  `def:relative-factor` is the number `N_i(S)` of the sequence of domains of the label.
* `CoreLean.WilsonLoop.CoreTerm.layerCount_univ_le_sum_layerCount`: for `i < n` every point of `Γ_i`
  is counted at a component of `Z_n`.
* `CoreLean.WilsonLoop.CoreTerm.sum_mul_layerCount_le`: the weighted count of the layers `1, …, n`
  for any bounded nonnegative weights.
* `CoreLean.WilsonLoop.CoreTerm.sum_layerCount_le_sum_cellCost`: the bound of the upper bound of
  [WL] `prop:large-field-weight`, with the numbers `𝖤_n(X)`.

## Implementation notes

The allowance of the last layer is `A · #T^{(n)}` with `#T^{(n)} = cellNum n ^ 4`, the number `N^4`
of [WL]. The layer `Γ_0` does not occur: `𝖤_n(X)` and the sum of Core `eq:theorem-two` run over the
layers `Γ_1, …, Γ_n`.

## References

* [WL] `prop:large-field-weight`, `eq:term-majorant`; Core `def:relative-factor`, `eq:theorem-two`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

namespace CoreTerm

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} (t : CoreTerm C G n)

/-- **The number `N_i(S)` of Core `def:relative-factor` is the number `N_i(S)` of the sequence of
domains of the label** (Core `thm:inductive`(iii)). -/
theorem layerCount_eq_layerCellCount (i : ℕ) (hi : i ≤ C.k) (S : Finset (Site C.size)) :
    t.layerCount i hi S = t.label.toDomainSeq.layerCellCount hi S := by
  refine congrArg card (ext fun z ↦ ?_)
  simp [CubeGrid.mem_pointsIn, DomainSeq.mem_layer, CubeGrid.mem_meeting,
    CubeGrid.unionSites_singleton, Label.toDomainSeq_Ω]

/-- **Every point of a layer `Γ_i`, `i < n`, is counted at a component of `Z_n`** ([WL]
`prop:large-field-weight`, the upper bound: `Γ_i ⊂ Ω_{i+1}^c ⊂ Z_n`). -/
theorem layerCount_univ_le_sum_layerCount {i : ℕ} (hi : i ≤ C.k) (hin : i < n) :
    t.label.toDomainSeq.layerCount hi univ ≤
      ∑ X : t.label.largeComponents, t.layerCount i hi (t.componentSites X) := by
  set D := t.label.toDomainSeq
  calc D.layerCount hi univ = D.layerCount hi (t.label.Z n) := by
        rw [D.layerCount_eq_card_layer hi (subset_univ _),
          D.layerCount_eq_card_layer hi (t.label.sdiff_subset_Z hin)]
    _ ≤ D.layerCellCount hi (t.label.Z n) := D.layerCount_le_layerCellCount hi
    _ ≤ ∑ X ∈ t.label.largeComponents,
          D.layerCellCount hi ((C.pi n t.label.ord_le).unionSites X) := by
        rw [← t.label.biUnion_largeComponents]
        exact D.layerCellCount_biUnion_le hi _ _
    _ = ∑ X : t.label.largeComponents, t.layerCount i hi (t.componentSites X) := by
        rw [← sum_coe_sort]
        simp only [layerCount_eq_layerCellCount, D]

/-- **The weighted count of the layers `Γ_1, …, Γ_n`** ([WL] `prop:large-field-weight`, the upper
bound), for weights `w_i ≥ 0` with `w_n ≤ A`: the last layer is paid by the torus allowance
`A · #T^{(n)}`, and every earlier one by the components of `Z_n`. -/
theorem sum_mul_layerCount_le (w : ℕ → ℝ) {A : ℝ} (hw : ∀ i ≤ n, 0 ≤ w i) (hA : 0 ≤ A)
    (hwA : w n ≤ A) :
    ∑ i : Fin n, w (i + 1) * (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) univ : ℝ) ≤
      A * (C.cellNum n : ℝ) ^ 4 + ∑ X : t.label.largeComponents, ∑ i : Fin n,
        w (i + 1) * (t.layerCount (i + 1) (t.label.succ_le_k i) (t.componentSites X) : ℝ) := by
  have key : ∀ i : Fin n,
      w (i + 1) * (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) univ : ℝ) ≤
        (if (i : ℕ) + 1 = n then A * (C.cellNum n : ℝ) ^ 4 else 0) + ∑ X : t.label.largeComponents,
          w (i + 1) * (t.layerCount (i + 1) (t.label.succ_le_k i) (t.componentSites X) : ℝ) := by
    intro i
    have hwi : 0 ≤ w (i + 1) := hw _ i.2
    split_ifs with hi
    · -- the last layer: the torus allowance
      have hcount : (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) univ : ℝ) ≤
          (C.cellNum n : ℝ) ^ 4 := by
        have h := t.label.toDomainSeq.layerCount_le_cellNum_pow (t.label.succ_le_k i) univ
        exact_mod_cast h.trans_eq (congrArg (C.cellNum · ^ 4) hi)
      refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ ↦ by positivity)
      exact mul_le_mul ((congrArg w hi).trans_le hwA) hcount (Nat.cast_nonneg _) hA
    · -- the earlier layers: the components
      rw [zero_add, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hwi
      exact_mod_cast t.layerCount_univ_le_sum_layerCount _ (by omega)
  calc _ ≤ ∑ i : Fin n, ((if (i : ℕ) + 1 = n then A * (C.cellNum n : ℝ) ^ 4 else 0) +
          ∑ X : t.label.largeComponents,
            w (i + 1) * (t.layerCount (i + 1) (t.label.succ_le_k i) (t.componentSites X) : ℝ)) :=
        sum_le_sum fun i _ ↦ key i
    _ ≤ _ := by
        rw [sum_add_distrib, sum_comm]
        exact add_le_add (sum_ite_succ_eq_le (by positivity)) le_rfl

/-- **The regular sums of a term are paid by the numbers `𝖤_n(X)` of its components** ([WL]
`prop:large-field-weight`, the upper bound before `eq:term-majorant`; Core `def:relative-factor`,
`eq:theorem-two`). If the number `(1 - L^{-β'})^{-1} + ∑_{l ≤ i} ĝ_l^{-2}(E^c_l + ϱ_l)` of a point
of the layer `Γ_i` lies in `[0, A]` for `i ≤ n`, then the sum of `E₁` times these numbers over the
points of the layers `Γ_1, …, Γ_n` is at most `E₁ A #T^{(n)}`, the allowance of the last layer, plus
the sum of the numbers `𝖤_n(X)` of the components `X` of `Z_n`. -/
theorem sum_layerCount_le_sum_cellCost [NeZero N] [CompactSpace G.carrier]
    (c : DensityConstants C G) (E β A : ℝ) (ĝ : ℕ → ℝ) (hE : 0 ≤ E)
    (hA : ∀ i ≤ n, 0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β)) +
      ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ∧
      1 / (1 - (C.L : ℝ) ^ (-β)) + ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ≤ A) :
    E * (∑ i : Fin n, (1 / (1 - (C.L : ℝ) ^ (-β)) +
      ∑ l ∈ Icc 1 ((i : ℕ) + 1), (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l)) *
        (t.label.toDomainSeq.layerCount (t.label.succ_le_k i) univ : ℝ)) ≤
      E * A * (C.cellNum n : ℝ) ^ 4 +
        ∑ X : t.label.largeComponents, t.cellCost c (t.componentSites X) E β ĝ := by
  have h := t.sum_mul_layerCount_le
    (fun i ↦ 1 / (1 - (C.L : ℝ) ^ (-β)) + ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l))
    (fun i hi ↦ (hA i hi).1) ((hA 0 n.zero_le).1.trans (hA 0 n.zero_le).2) (hA n le_rfl).2
  refine (mul_le_mul_of_nonneg_left h hE).trans ?_
  rw [mul_add, mul_sum, ← mul_assoc]
  refine add_le_add le_rfl (sum_le_sum fun X _ ↦ ?_)
  -- the second sum of `𝖤_n(X)`, over the collars, is nonnegative
  rw [cellCost]
  exact le_add_of_nonneg_right (by positivity)

end CoreTerm

end CoreLean.WilsonLoop
