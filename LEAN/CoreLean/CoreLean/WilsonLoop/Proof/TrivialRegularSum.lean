module

public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Core.TrivialLabelAction
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Field.GeomSum
import CoreLean.WilsonLoop.Proof.LayerCountBounds

/-!
# The regular sums without large fields — [WL] `eq:trivial-term-lower`

## Main definitions and statements

* `TermAction.firstRegularPart` and `TermAction.secondRegularPart` keep each family with its
  counterterm; `TermAction.regularPart_eq_firstRegularPart_add_secondRegularPart`.
* `DensityCouplings.HasRegularValues.norm_firstRegularPart_le` sums Core `eq:theorem-two`
  over the scales. The only nonempty layer is the last one and the collar is empty.
* `TermAction.norm_regularPart_add_rPart_le` combines the two families and the uncollected
  terms. Its lower bound on the real part is `TermAction.regularSum_ge_of_hasRegularValues`.

The subtraction at the trivial pair and the two counterterms are already in
`TermAction.regularPart` ([WL] `eq:regular-part`). There is no further cost for the action.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N} {ℓ : Label C n}
  {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C}
  {a : ℂ} {hG : G.LieInput} {U : Config N C.size} {E β B : ℝ}

/-- The first family of [WL] `eq:regular-part`, including the subtraction at the trivial
pair and the counterterm of Core `eq:theorem-two`. -/
def TermAction.firstRegularPart (T : TermAction N C P) (D : DensityCouplings N C)
    (ℓ : Label C n) (a : ℂ) (hG : G.LieInput) (U : Config N C.size) : ℂ :=
  ∑ j : Fin n,
    ((∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
      ((D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) U z -
        (D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z)) -
      (D.β (j + 1) : ℂ) * weightedAction (T.cutoff (j + 1)) U)

/-- The second family of [WL] `eq:regular-part` (the families `𝖤^c_j` of the collected terms),
including the subtraction at the trivial pair and the counterterm `β^c_j A(φ_j, U)` of the second
clause of Core `eq:theorem-two`. -/
def TermAction.secondRegularPart (T : TermAction N C P) (D : DensityCouplings N C)
    (ℓ : Label C n) (a : ℂ) (hG : G.LieInput) (U : Config N C.size) : ℂ :=
  ∑ j : Fin n,
    ((∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
      ((D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) U z -
        (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z)) -
      (D.βc (j + 1) : ℂ) * weightedAction (T.cutoff (j + 1)) U)

/-- The regular part of [WL] `eq:regular-part` is the sum of its two families, each with its
counterterm. -/
theorem TermAction.regularPart_eq_firstRegularPart_add_secondRegularPart :
    T.regularPart D ℓ a hG U = T.firstRegularPart D ℓ a hG U + T.secondRegularPart D ℓ a hG U := by
  rw [regularPart, firstRegularPart, secondRegularPart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_add_distrib]
  push_cast
  ring

/-- On the full torus only the last layer contributes to Core `eq:theorem-two`
([WL] `prop:large-field-weight`). -/
theorem Label.NoLargeFields.layerCount_univ (h : ℓ.NoLargeFields) {i : ℕ} (hi : i ≤ n) :
    ℓ.toDomainSeq.layerCount (hi.trans ℓ.ord_le) univ =
      if i = n then C.cellNum n ^ 4 else 0 := by
  have he : ℓ.toDomainSeq.layer i (hi.trans ℓ.ord_le) =
      if i = n then univ else ∅ := by
    ext z
    rw [DomainSeq.mem_layer]
    change _ ∈ ℓ.Ω i \ ℓ.Ω (i + 1) ↔ _
    rw [h.Ω_eq_univ hi]
    rcases hi.eq_or_lt with rfl | hi
    · simp [ℓ.Ω_of_lt _ (Nat.lt_succ_self _)]
    · simp [h.Ω_eq_univ hi, hi.ne]
  have hp : (C.cells i (hi.trans ℓ.ord_le)).pointsIn univ = univ :=
    eq_univ_of_forall fun _ ↦ CubeGrid.mem_pointsIn.2 (mem_univ _)
  rw [DomainSeq.layerCount, he, hp, inter_univ]
  split
  · subst i
    rw [card_univ, CubeGrid.card_idx, Scales.cells_num]
  · exact card_empty

/-- The sum of the layer counts in Core `eq:theorem-two` on the full torus without
large fields. Only the last layer contributes, for any starting scale up to `n`. -/
theorem Label.NoLargeFields.sum_layerCount_univ (h : ℓ.NoLargeFields) {j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
      (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) univ : ℝ) =
        (C.cellNum n : ℝ) ^ 4 := by
  rw [sum_eq_single (Fin.last n)]
  · rw [h.layerCount_univ (Nat.lt_succ_iff.1 (Fin.last n).2), Fin.val_last, ite_eq_left rfl,
      Nat.cast_pow]
  · intro i _ hi
    have hin : (i : ℕ) ≠ n := fun e ↦ hi (Fin.ext e)
    rw [h.layerCount_univ (Nat.lt_succ_iff.1 i.2), ite_eq_right hin, Nat.cast_zero]
  · exact fun hn ↦ (hn (mem_filter.2 ⟨mem_univ _, hj⟩)).elim

private theorem layer_sum_eq (h : ℓ.NoLargeFields) (j : Fin n) (β : ℝ) :
    ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ (j : ℕ) + 1 ≤ i,
      ((C.L : ℝ) ^ (-(β * ((i : ℕ) - ((j : ℕ) + 1 : ℕ) : ℝ))) *
          ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) univ +
        ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
          ((C.r (j + 1) (ℓ.succ_le_k j)).enlargeSites 1 univ \ univ)) =
      ((C.L : ℝ) ^ (-β)) ^ (n - (j + 1 : ℕ)) * (C.cellNum n : ℝ) ^ 4 := by
  have hc {i : ℕ} (hi : i ≤ C.k) : ℓ.toDomainSeq.layerCellCount hi ∅ = 0 := by
    rw [DomainSeq.layerCellCount_eq_layerCount _ _ CubeGrid.isUnion_empty]
    simp [DomainSeq.layerCount, CubeGrid.pointsIn]
  have hs := sdiff_eq_empty_iff_subset.mpr
    (subset_univ ((C.r (j + 1) (ℓ.succ_le_k j)).enlargeSites 1 univ))
  simp only [hs, hc, Nat.cast_zero, add_zero]
  rw [← h.sum_layerCount_univ (j := (j : ℕ) + 1) j.isLt, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) = n
  · refine congrArg (· * _) ?_
    rw [hi, ← Real.rpow_mul_natCast (by positivity), neg_mul, Nat.cast_sub j.isLt]
  · simp only [h.layerCount_univ (Nat.lt_succ_iff.1 i.2), hi, ↓reduceIte, Nat.cast_zero, mul_zero]

/-- Core `eq:theorem-two` for the first family summed on the term without large fields.
The geometric factor is independent of the order ([WL] `prop:large-field-weight`). -/
theorem DensityCouplings.HasRegularValues.norm_firstRegularPart_le
    (hv : D.HasRegularValues ℓ a hG E β U) (h : ℓ.NoLargeFields)
    (hφ : ℓ.AreCutoffs T.cutoff) (hE : 0 ≤ E) (hβ : 0 < β) :
    ‖T.firstRegularPart D ℓ a hG U‖ ≤
      E * (1 - (C.L : ℝ) ^ (-β))⁻¹ * (C.cellNum n : ℝ) ^ 4 := by
  let q := (C.L : ℝ) ^ (-β)
  have hq : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  have hL : (1 : ℝ) < C.L := by exact_mod_cast C.one_lt_L
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (neg_neg_of_pos hβ)
  have hsum : ∑ j : Fin n, q ^ (n - (j + 1 : ℕ)) ≤ (1 - q)⁻¹ :=
    sum_pow_le_inv_one_sub_of_injOn hq hq' fun i _ j _ hij ↦ Fin.ext (by omega)
  refine (norm_sum_le _ _).trans <| le_trans (b := E * (∑ j : Fin n, q ^ (n - (j + 1 : ℕ))) *
    (C.cellNum n : ℝ) ^ 4) ?_ (by gcongr)
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  have hcut := hφ (j + 1) (ℓ.succ_le_k j) (Nat.succ_pos _) j.isLt
  have hi := h.innerΛ_eq_univ j.isLt (ℓ.succ_le_k j)
  have hr : C.IsRegionCutoff (j + 1) (ℓ.succ_le_k j) univ (T.cutoff (j + 1)) :=
    ⟨hcut.nonneg, hcut.le_one, fun x _ ↦ hcut.eq_one x (hi ▸ mem_univ _),
      fun x hx ↦ (hx (CubeGrid.subset_enlargeSites _ _ _ (mem_univ x))).elim⟩
  have hb := hv (j + 1) (ℓ.succ_le_k j) (Nat.succ_pos _) j.isLt univ _
    (.inl hi.symm) hr
  rw [layer_sum_eq h j, ← mul_assoc] at hb
  rw [hi]
  exact hb

/-- The norm bound for the regular and uncollected terms on the full torus, used in both
bounds of [WL] `prop:large-field-weight`. The first family's regular values and the bound
for the remaining terms are assumed here (expected from Core `eq:theorem-two`). -/
theorem TermAction.norm_regularPart_add_rPart_le
    (hv : D.HasRegularValues ℓ a hG E β U)
    (h : ℓ.NoLargeFields) (hφ : ℓ.AreCutoffs T.cutoff) (hE : 0 ≤ E) (hβ : 0 < β)
    (hrest : ‖T.secondRegularPart D ℓ a hG U + T.rPart ℓ a hG U‖ ≤ B * (C.cellNum n : ℝ) ^ 4) :
    ‖T.regularPart D ℓ a hG U + T.rPart ℓ a hG U‖ ≤
      (E * (1 - (C.L : ℝ) ^ (-β))⁻¹ + B) * (C.cellNum n : ℝ) ^ 4 := by
  rw [regularPart_eq_firstRegularPart_add_secondRegularPart, add_assoc, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hv.norm_firstRegularPart_le h hφ hE hβ) hrest)

/-- The lower bound on the real part of the regular and uncollected terms on the full torus
in [WL] `eq:trivial-term-lower`. -/
theorem TermAction.regularSum_ge_of_hasRegularValues (hv : D.HasRegularValues ℓ a hG E β U)
    (h : ℓ.NoLargeFields) (hφ : ℓ.AreCutoffs T.cutoff) (hE : 0 ≤ E) (hβ : 0 < β)
    (hrest : ‖T.secondRegularPart D ℓ a hG U + T.rPart ℓ a hG U‖ ≤ B * (C.cellNum n : ℝ) ^ 4) :
    -((E * (1 - (C.L : ℝ) ^ (-β))⁻¹ + B) * (C.cellNum n : ℝ) ^ 4) ≤
      (T.regularPart D ℓ a hG U + T.rPart ℓ a hG U).re :=
  neg_le.mp ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
    (norm_regularPart_add_rPart_le hv h hφ hE hβ hrest)))

end CoreLean.WilsonLoop
