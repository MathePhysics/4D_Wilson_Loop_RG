module

public import CoreLean.WilsonLoop.Core.BoundaryWeight
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.CellSumBounds
public import CoreLean.WilsonLoop.Core.OldRegionAction
public import CoreLean.WilsonLoop.Core.RegularValueCells
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

/-!
# From cell estimates and a boundary action to the regular sum

## Main definitions

* `DensityCouplings.HasBoundaryActionBound` bounds the action of every
  `CubeSystem.IsBoundaryWeight` by the counts of the layers.

## Main statements

* `CubeSystem.exists_weightedAction_eq_sum_add` separates the counterterm at the base points.
* `DensityCouplings.hasRegularValues_of_cellSum` proves Core `eq:theorem-two` from bounds
  on individual cell sums and actions supported near the boundary of the region.

## Implementation notes

The subtraction of the value at the identity uses the same `RegularFamily.cellSum` as
Core `lem:cell-energy`. The boundary action has decay exponent one on the inside and
no decay on the outside.

## References

Core `sec:regular-values`, “The counterterm by base points”, “The cells” and “The sum”.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks CubeGrid

variable {C : CubeSystem} {n j N : ℕ} {hj : j ≤ C.k} {Ω : Finset (Site C.size)}
  {φ : Site C.size → ℝ}

/-- Split off the base points of `Ω`. The remaining weight vanishes outside the enlargement
and at sites at least `a_j` from the complement (Core `eq:base-point-partition`,
`sec:regular-values`). -/
theorem CubeSystem.exists_weightedAction_eq_sum_add (hφ : C.IsRegionCutoff j hj Ω φ)
    (U : Config N C.size) :
    ∃ ψ : Site C.size → ℝ, C.IsBoundaryWeight j hj Ω ψ ∧
      weightedAction φ U =
        (∑ z ∈ (C.cells j hj).pointsIn Ω, weightedAction ((C.cells j hj).hat z) U) +
          weightedAction ψ U := by
  let c := C.cells j hj
  have hsum : ∀ x, ∑ z, c.hat z x = 1 := sum_hat (C.toScales.two_le_cellNum j)
  refine ⟨φ - ∑ z ∈ c.pointsIn Ω, c.hat z, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [Pi.sub_apply, Finset.sum_apply, abs_le]
    have hlo : 0 ≤ ∑ z ∈ c.pointsIn Ω, c.hat z x := sum_nonneg fun _ _ ↦ hat_nonneg _ _
    have hhi : ∑ z ∈ c.pointsIn Ω, c.hat z x ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ hat_nonneg _ _).trans_eq
        (hsum x)
    constructor <;> linarith [hφ.nonneg x, hφ.le_one x]
  · intro x hx
    rw [Pi.sub_apply, Finset.sum_apply, hφ.eq_zero _ hx, sub_eq_zero]
    refine (sum_eq_zero fun z hz ↦ hat_eq_zero ?_).symm
    have hd := ((C.r j hj).distGE_enlargeSites_compl 1 Ω).symm x (mem_compl.2 hx)
      _ (mem_pointsIn.1 hz)
    have hle : c.side ≤ (C.r j hj).side :=
      Nat.le_of_dvd (C.r j hj).side_pos (CubeSystem.cells_side_dvd_r hj)
    omega
  · intro x hx hd
    rw [Pi.sub_apply, Finset.sum_apply, hφ.eq_one x hx, sub_eq_zero, ← hsum x]
    exact (sum_subset (subset_univ _) fun z _ hz ↦
      hat_eq_zero (hd _ (mt mem_pointsIn.2 hz))).symm
  · rw [weightedAction_sub, weightedAction_sum, add_sub_cancel]

variable [NeZero N] {G : GaugeGroup N}

/-- Renormalising the cell sum at the identity subtracts only the values of the regular
terms (Core `sec:regular-values`, “The cells”). -/
theorem RegularFamily.cellSum_sub_cellSum_one {m : ℕ} [NeZero m] {π c : CubeGrid m}
    (E : RegularFamily N π c) (a : ℝ) (hG : G.LieInput) (β : ℝ) (Λ S : Finset (Site m))
    (U : Config N m) :
    E.cellSum a hG β Λ S U - E.cellSum a hG β Λ S 1 =
      ∑ z ∈ c.pointsIn S, (E.sumIn a hG Λ U z - E.sumIn a hG Λ 1 z -
        β * weightedAction (c.hat z) U) := by
  rw [cellSum, cellSum, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [weightedAction_trivial, mul_zero, sub_zero, sub_right_comm]

/-- **The counterterm by base points** (Core `sec:regular-values`).
For `1 ≤ j ≤ n` and every remainder weight `ψ` of a value region `Ω`,
`|β_j A(ψ,U)| ≤ B ∑_{i=j}^n (L^{-(i-j)} #(Γ_i ∩ Ω) + N_i(Ω^∼ ∖ Ω))`. -/
def DensityCouplings.HasBoundaryActionBound (D : DensityCouplings N C)
    (ℓ : Label C n) (U : Config N C.size) (B : ℝ) : Prop :=
  ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ Ω, ℓ.IsValueRegion j hj Ω →
    ∀ ψ : Site C.size → ℝ, C.IsBoundaryWeight j hj Ω ψ →
      ‖(D.β j : ℂ) * weightedAction ψ U‖ ≤
        B * ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
          (((C.L : ℝ) ^ (i.val - j))⁻¹ *
              ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω +
            ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
              ((C.r j hj).enlargeSites 1 Ω \ Ω))

/-- **The sum over the cells with the boundary action** (Core `eq:theorem-two`).
The two constants add and the collar is charged without a scale factor. -/
theorem DensityCouplings.hasRegularValues_of_cellSum {D : DensityCouplings N C} {ℓ : Label C n}
    (hs : ℓ.Separated) {a B B' β' : ℝ} {hG : G.LieInput} {U : Config N C.size}
    (hβ : β' ≤ 1) (hB : 0 ≤ B) (hB' : 0 ≤ B') (hr : D.HasBoundaryActionBound ℓ U B')
    (hc : ∀ j (hj : j ≤ C.k), 1 ≤ j → ∀ i, j ≤ i → i ≤ n →
      ∀ b ∈ (C.pi j hj).inner (layerOf ℓ.Ω n (ℓ.innerΛ j hj) i),
        ‖(D.E j hj).cellSum a hG (D.β j) (ℓ.Λ j) ((C.pi j hj).sites b) U -
          (D.E j hj).cellSum a hG (D.β j) (ℓ.Λ j) ((C.pi j hj).sites b) 1‖ ≤
          B * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ (4 + β')) :
    D.HasRegularValues ℓ a hG (B + B') β' U := by
  intro j hj hj₁ hjn Ω φ hΩ hφ
  obtain ⟨ψ, hψ, he⟩ := CubeSystem.exists_weightedAction_eq_sum_add hφ U
  rw [he, mul_add, ← sub_sub, mul_sum, ← sum_sub_distrib, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((hr j hj hj₁ hjn Ω hΩ ψ hψ).trans ?_))
  · refine (hΩ.norm_sum_pointsIn_le hs hj₁ _ (B := B) (β' := β') ?_).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ le_add_of_nonneg_right
        (Nat.cast_nonneg _)) hB)
    intro i hji hi b hb
    rw [← RegularFamily.cellSum_sub_cellSum_one]
    exact hc j hj hj₁ i hji hi b (inner_mono (layerOf_mono _ _ hΩ.subset_innerΛ i) hb)
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦
      add_le_add_left (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) _) hB'
    have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
    rw [← Nat.cast_sub (mem_filter.1 hi).2, mul_comm β', Real.rpow_neg (by positivity),
      Real.rpow_natCast_mul (by positivity), ← Real.inv_rpow (by positivity)]
    exact Real.self_le_rpow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL)) hβ

end CoreLean.WilsonLoop
