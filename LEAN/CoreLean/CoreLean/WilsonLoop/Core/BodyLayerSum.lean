module

public import CoreLean.WilsonLoop.Core.CellLayerSum

/-!
# The sums over the layers of the body of a component against the cost of the component

Core (`BALABAN_CORE.tex`), `prop:lumped-real`, "The terms attached to `Z`", with `def:relative-factor` and `lem:component-cost`, "The terms of the label": the bounds of the terms of the lower
scales are sums `∑_i w_i N_i` over the layers of the body of a component `X`.  The layers `i < n` of the body are those of `X`, and the layer `n` has at most `(500 M R_n)⁴` points.

* `CoreTerm.sum_layerCount_bodyDomain_le`: the sum over the layers of the body.
* `CoreTerm.sum_layerCount_bodyDomain_le_of_last`: the same for a second label of the order `n` which has only the layer `n` in the body.
* `CoreTerm.cellCost_add`: the cost is additive in the number `E₁`.
* `sum_scales_eq_sum_Icc`: the sum over the scales `j ≤ i` in the two ways of writing it.
* `CoreTerm.sum_cost_bodyDomain_le`, `CoreTerm.sum_cost_bodyDomain_le_of_last`: the sums with the weights `w_i` of `𝖤_n(X)`, for the label of the component and for the second label.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)

/-- The sum over the scales `j ≤ i` in the two ways of writing it. -/
theorem sum_scales_eq_sum_Icc (f : ℕ → ℝ) (i : Fin n) : ∑ j : Fin n with j ≤ i, f (j + 1) = ∑ l ∈ Icc 1 ((i : ℕ) + 1), f l := by
  refine sum_bij (fun j _ => (j : ℕ) + 1) (fun j hj => mem_Icc.2 ⟨Nat.succ_pos _, Nat.succ_le_succ (mem_filter.1 hj).2⟩) (fun a _ b _ h => Fin.ext (Nat.succ_injective h)) (fun l hl => ?_) fun _ _ => rfl
  obtain ⟨h1, h2⟩ := mem_Icc.1 hl
  exact ⟨⟨l - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, Fin.le_def.2 (show l - 1 ≤ i by omega)⟩, show l - 1 + 1 = l by omega⟩

namespace CoreTerm

omit [CompactSpace G.carrier] in
/-- **The sum over the layers of the body of a component** (Core `eq:old-component`, `def:treated-components`(i)). -/
theorem sum_layerCount_bodyDomain_le {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P X) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {W : ℝ} (hW : 0 ≤ W)
    (hwW : ∀ i : Fin n, (i : ℕ) + 1 = n → w i ≤ W) :
    ∑ i : Fin n, w i * (t.layerCount (i + 1) (t.label.succ_le_k i) (t.label.bodyDomain X 0) : ℝ) ≤
      ∑ i : Fin n, w i * (t.layerCount (i + 1) (t.label.succ_le_k i) ((C.pi n t.label.ord_le).unionSites X) : ℝ) + W * (500 * (C.M * C.R n)) ^ 4 := by
  have h1 : ∀ i : Fin n, w i * (t.layerCount (i + 1) (t.label.succ_le_k i) (t.label.bodyDomain X 0) : ℝ) ≤
      w i * (t.layerCount (i + 1) (t.label.succ_le_k i) ((C.pi n t.label.ord_le).unionSites X) : ℝ) + if (i : ℕ) + 1 = n then W * (500 * ((C.M : ℝ) * C.R n)) ^ 4 else 0 := fun i => by
    split_ifs with hi
    · have h2 : ∀ (m : ℕ) (hm : m ≤ C.k), m = n → t.layerCount m hm (t.label.bodyDomain X 0) ≤ (500 * (C.M * C.R n)) ^ 4 := by
        rintro _ _ rfl
        exact t.layerCount_bodyDomain_last_le hX
      refine le_add_of_nonneg_of_le (mul_nonneg (hw i) (Nat.cast_nonneg _)) (mul_le_mul (hwW i hi) ?_ (Nat.cast_nonneg _) hW)
      exact_mod_cast h2 _ (t.label.succ_le_k i) hi
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (t.layerCount_bodyDomain_le hX (by omega : (i : ℕ) + 1 < n))) (hw i)
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib]
  refine add_le_add_right ?_ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [univ_eq_empty, sum_empty]
    positivity
  · refine (sum_eq_single (⟨n - 1, by omega⟩ : Fin n) (fun i _ hi => ite_eq_right fun h => hi (Fin.ext (show (i : ℕ) = n - 1 by omega))) fun h => (h (mem_univ _)).elim).trans_le ?_
    exact (ite_eq_left (show n - 1 + 1 = n by omega)).le

omit [CompactSpace G.carrier] in
/-- **The sum over the layers of the body of a component for a label which has only the layer `n` there** (Core `lem:component-cost`, "The terms of the label": the new label). -/
theorem sum_layerCount_bodyDomain_le_of_last {P : OperationParams} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hbody : ℓ.bodyDomain X 0 ⊆ t.label.Ω n)
    {w : Fin n → ℝ} {W : ℝ} (hW : 0 ≤ W) (hwW : ∀ i : Fin n, (i : ℕ) + 1 = n → w i ≤ W) :
    ∑ i : Fin n, w i * (t.layerCount (i + 1) (t.label.succ_le_k i) (ℓ.bodyDomain X 0) : ℝ) ≤ W * (500 * (C.M * C.R n)) ^ 4 := by
  classical
  have h1 : ∀ i : Fin n, w i * (t.layerCount (i + 1) (t.label.succ_le_k i) (ℓ.bodyDomain X 0) : ℝ) ≤ if (i : ℕ) + 1 = n then W * (500 * ((C.M : ℝ) * C.R n)) ^ 4 else 0 := fun i => by
    split_ifs with hi
    · have h2 : ∀ (m : ℕ) (hm : m ≤ C.k), m = n → t.layerCount m hm (ℓ.bodyDomain X 0) ≤ (500 * (C.M * C.R n)) ^ 4 := by
        rintro _ _ rfl
        exact t.layerCount_bodyDomain_last_le hX
      refine mul_le_mul (hwW i hi) ?_ (Nat.cast_nonneg _) hW
      exact_mod_cast h2 _ (t.label.succ_le_k i) hi
    · have hin : (i : ℕ) + 2 ≤ n := by omega
      have h2 : t.layerCount (i + 1) (t.label.succ_le_k i) (ℓ.bodyDomain X 0) = 0 := by
        rw [layerCount, card_eq_zero, filter_eq_empty_iff]
        intro z hz h3
        obtain ⟨x, hx, hxY⟩ := not_disjoint_iff.1 h3
        have h4 : (C.cells (i + 1) (t.label.succ_le_k i)).IsUnion (t.label.Ω (i + 1) \ t.label.Ω (i + 1 + 1)) :=
          ((t.label.isUnion_Ω (i + 1) (by omega)).sdiff ((t.label.isUnion_Ω _ hin).of_dvd (C.pi_side_dvd_pi_of_le (Nat.le_succ ((i : ℕ) + 1)) (hin.trans t.label.ord_le)))).of_dvd (C.cells_side_dvd_pi _)
        have h5 := h4 _ (mem_pointsIn.1 hz)
        rw [cubeOf_centre] at h5
        rw [unionSites_singleton] at hx
        exact (mem_sdiff.1 (h5 hx)).2 (t.label.toDomainSeq.Ω_anti hin (hbody hxY))
      rw [h2, Nat.cast_zero, mul_zero]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [univ_eq_empty, sum_empty]
    positivity
  · refine (sum_eq_single (⟨n - 1, by omega⟩ : Fin n) (fun i _ hi => ite_eq_right fun h => hi (Fin.ext (show (i : ℕ) = n - 1 by omega))) fun h => (h (mem_univ _)).elim).trans_le ?_
    exact (ite_eq_left (show n - 1 + 1 = n by omega)).le

/-- The cost of the cells is additive in the number `E₁`. -/
theorem cellCost_add [NeZero N] (c : DensityConstants C G) (Z : Finset (Site C.size)) (E E' β' : ℝ) (ĝ : ℕ → ℝ) : t.cellCost c Z (E + E') β' ĝ = t.cellCost c Z E β' ĝ + t.cellCost c Z E' β' ĝ := by
  unfold cellCost
  ring

/-- **The sum over the layers of the body with the weights of `𝖤_n`** is at most `𝖤_n(X)`, with the number `B` in the place of `E₁`, and a multiple of `(M R_n)⁴` (Core `prop:lumped-real`,
`lem:component-cost`, `def:relative-factor`). -/
theorem sum_cost_bodyDomain_le [NeZero N] (c : DensityConstants C G) {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P X) {β' B W : ℝ} {ĝ : ℕ → ℝ} (hL : 1 < C.L)
    (hβ' : 0 < β') (hB : 0 ≤ B) (hc : ∀ l ≤ n, 0 ≤ c.Ec l + c.ϱ l) (hW : 1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 n, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ≤ W) :
    ∑ i : Fin n, B * (1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 ((i : ℕ) + 1), (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l)) * (t.layerCount (i + 1) (t.label.succ_le_k i) (t.label.bodyDomain X 0) : ℝ) ≤
      t.cellCost c ((C.pi n t.label.ord_le).unionSites X) B β' ĝ + B * W * (500 * (C.M * C.R n)) ^ 4 := by
  have hL1 : (1 : ℝ) < C.L := by exact_mod_cast hL
  have hq : 0 < 1 / (1 - (C.L : ℝ) ^ (-β')) := one_div_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1 (neg_lt_zero.2 hβ')))
  have hnn : ∀ i ≤ n, 0 ≤ ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) := fun i hi =>
    sum_nonneg fun l hl => mul_nonneg (by positivity) (hc l ((mem_Icc.1 hl).2.trans hi))
  have hW0 : 0 ≤ W := (add_nonneg hq.le (hnn n le_rfl)).trans hW
  refine (t.sum_layerCount_bodyDomain_le hX (fun i => mul_nonneg hB (add_nonneg hq.le (hnn _ i.2))) (mul_nonneg hB hW0) fun i hi => ?_).trans (add_le_add_left ?_ _)
  · rw [Nat.succ_eq_add_one, hi]
    exact mul_le_mul_of_nonneg_left hW hB
  · unfold cellCost
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (mul_nonneg hB (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)))
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _

/-- **The same sum for a label which has only the layer `n` in the body** (Core `lem:component-cost`, "The terms of the label": the new label). -/
theorem sum_cost_bodyDomain_le_of_last [NeZero N] (c : DensityConstants C G) {P : OperationParams} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hbody : ℓ.bodyDomain X 0 ⊆ t.label.Ω n)
    {β' B W : ℝ} {ĝ : ℕ → ℝ} (hB : 0 ≤ B) (hW0 : 0 ≤ W) (hW : 1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 n, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ≤ W) :
    ∑ i : Fin n, B * (1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 ((i : ℕ) + 1), (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l)) * (t.layerCount (i + 1) (t.label.succ_le_k i) (ℓ.bodyDomain X 0) : ℝ) ≤
      B * W * (500 * (C.M * C.R n)) ^ 4 :=
  t.sum_layerCount_bodyDomain_le_of_last hX hbody (mul_nonneg hB hW0) fun i hi => by
    rw [hi]
    exact mul_le_mul_of_nonneg_left hW hB

end CoreTerm

end CoreLean.WilsonLoop

end
