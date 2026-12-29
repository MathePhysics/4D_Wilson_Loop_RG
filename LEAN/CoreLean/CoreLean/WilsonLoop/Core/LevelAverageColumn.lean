module

public import CoreLean.WilsonLoop.Core.SeqCompFrom
public import CoreLean.WilsonLoop.Core.TowerStepSymbol

/-!
# The symbols of the averages of the levels in the norm of the supremum

The transpose of the average `Q_{i → j}(1)` from the level `i` to the level `j`, times
`L^{2(j-i)}`, is bounded in the norm of the supremum on the cells, uniformly in the levels: every
step spreads the value of a bond over the contours through the block with the weights `L⁻³`, and
each bond lies on `L` of them (`norm_columnL_phaseTwist_boxStepSymbol_le`).  The bound of the
operator norm (`norm_cellL_levelAverageSymbol_le`) is not enough for this, since the cells of `Q_j`
have `L^{4j}` points.  It is what is needed for a current `Qᵀ B` as a multiplication operator.

## Main definitions

* `ZeroCouplingSetting.levelAverageFromSymbol`: the symbol of `Q_{i → j}(1)`.

## Main statements

* `ZeroCouplingSetting.hasFibreSymbol_seqCompFrom_chainLevelStep_one`: it is the symbol.

* `ZeroCouplingSetting.norm_columnL_phaseTwist_levelAverageFromSymbol_le`: the bounds of the symbol
  of `Q_{i → j}(1)` and of its derivative on the `ℓ¹` functions.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:current-leg`, `S-sec:symbols` ("Symbols").
* Core `eq:block-average`, `prop:relative-average`(v).
-/

@[expose] public section

open Filter Finset

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "e₀" => LieSpace.realForm G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ e₀) 2

/-- The bounds of the symbol of the step `Q̃_j(1)` on the `ℓ¹` functions of the cells. -/
theorem norm_columnL_phaseTwist_levelStepSymbol_le {n j : ℕ} (hj : j ≤ n)
    (p u : EuclideanSpace ℝ (Fin 4)) :
    let S := phaseTwist
      (fun b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) ↦ boxPosition _ b.2)
      (fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦ boxPosition _ a.2)
      fun p ↦ (e₀).cellL e₀ (P.levelStepSymbol n j p)
    ‖PiLp.columnL (S p)‖ ≤ ((L : ℝ) ^ 2)⁻¹ ∧ ‖PiLp.columnL (fderiv ℝ S p u)‖ ≤
      ((L : ℝ) ^ 2)⁻¹ * (4 / ((L ^ (n + 1 - (j + 1)) : ℕ) : ℝ) * ‖u‖) := by
  have := P.neZero_pow (n + 1 - j)
  have := P.neZero_pow (n + 1 - (j + 1))
  have h := norm_columnL_phaseTwist_boxStepSymbol_le
    (V := G.lieCSubmodule G.lieInput_of_compactSpace) e₀ (P.pow_sub_eq_mul hj) p u
  rwa [P.two_mul_half_add_one] at h

/-! ### The averages between two levels -/

/-- **The symbol of the average `Q_{i → j}(1)`** from the level `i` to the level `j`: the composite
of those of the steps.  For `i = 0` it is `levelAverageSymbol`
(`levelAverageFromSymbol_zero`). -/
def levelAverageFromSymbol (n : ℕ) {i j : ℕ} (hij : i ≤ j) (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) :=
  seqCompFrom (E := fun j ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)
    (fun i ↦ P.levelStepSymbol n i p) hij

theorem levelAverageFromSymbol_zero (n j : ℕ) :
    P.levelAverageFromSymbol n (Nat.zero_le j) = P.levelAverageSymbol n j :=
  funext fun _ ↦ seqCompFrom_zero _ j

/-- The symbol as a composite of the shifted sequence of the steps. -/
private theorem levelAverageFromSymbol_add (n i k : ℕ) :
    P.levelAverageFromSymbol n (Nat.le_add_right i k) = fun p ↦
      seqComp (E := fun l ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (i + l)))) → 𝔤ᶜ)
        (fun l ↦ P.levelStepSymbol n (i + l) p) k :=
  funext fun _ ↦ seqCompFrom_add _ i k

variable {n i j : ℕ}

theorem momentumPeriodic_levelAverageFromSymbol (hij : i ≤ j) :
    MomentumPeriodic (P.levelAverageFromSymbol n hij) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [levelAverageFromSymbol_add]
  exact MomentumPeriodic.seqComp (D := fun l ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (i + l)))))
    (σ := fun l ↦ P.levelStepSymbol n (i + l)) (fun l ↦
      haveI := P.neZero_pow (n + 1 - (i + l))
      momentumPeriodic_boxStepSymbol _ _) k

open scoped LinearMap.ModuleTopology in
theorem continuous_levelAverageFromSymbol (hij : i ≤ j) :
    Continuous (P.levelAverageFromSymbol n hij) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [levelAverageFromSymbol_add]
  exact Continuous.seqComp (D := fun l ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (i + l)))))
    (σ := fun l ↦ P.levelStepSymbol n (i + l)) (fun l ↦
      haveI := P.neZero_pow (n + 1 - (i + l))
      continuous_boxStepSymbol _ _) k

open scoped TowerAction in
/-- **The fibres of the average `Q_{i → j}(1)` are `levelAverageFromSymbol`** (Supplement
`S-sec:symbols`, "Symbols"). -/
theorem hasFibreSymbol_seqCompFrom_chainLevelStep_one (hij : i ≤ j) (hj : j ≤ n + 1) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m i (hij.trans hj))
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m i))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqCompFrom (P.chainLevelStep n m 1) hij))
      (P.levelAverageFromSymbol n hij) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [levelAverageFromSymbol_add, seqCompFrom_add]
  exact HasFibreSymbol.seqComp e₀ (T := fun m l ↦ P.chainLevelStep n m 1 (i + l))
    (c := fun m l (hl : l ≤ k) ↦ P.towerBondChart n m (i + l) (by omega))
    (.of_forall fun _ l hl ↦ P.isIntertwiningMap_chainLevelStep_one (AddMonoidHom.id _)
      (by omega)) (fun l hl ↦ P.hasFibreSymbol_chainLevelStep_one n (i + l) (by omega)) k le_rfl

/-- **The bounds of the symbol of `Q_{i → j}(1)` on the `ℓ¹` functions of the cells**, on the
periodic parts of the fields: `L^{-2(j-i)}`, and `6 L^{-2(j-i)} L^{-(n+1-j)}` for the derivative.
By duality these are the bounds of the transpose in the norm of the supremum. -/
theorem norm_columnL_phaseTwist_levelAverageFromSymbol_le (hij : i ≤ j) (hj : j ≤ n + 1)
    (p u : EuclideanSpace ℝ (Fin 4)) :
    let S := phaseTwist (fun b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦ boxPosition _ b.2)
      (fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - i))) ↦ boxPosition _ a.2)
      fun p ↦ (e₀).cellL e₀ (P.levelAverageFromSymbol n hij p)
    DifferentiableAt ℝ S p ∧ ‖PiLp.columnL (S p)‖ ≤ (((L : ℝ) ^ 2)⁻¹) ^ (j - i) ∧
      ‖PiLp.columnL (fderiv ℝ S p u)‖ ≤
        (((L : ℝ) ^ 2)⁻¹) ^ (j - i) * (6 / ((L ^ (n + 1 - j) : ℕ) : ℝ) * ‖u‖) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [levelAverageFromSymbol_add, Nat.add_sub_cancel_left]
  have hs (l : ℕ) (hl : l < k) :=
    P.norm_columnL_phaseTwist_levelStepSymbol_le (n := n) (j := i + l) (by omega) p u
  have h := norm_columnL_phaseTwist_seqComp_le
    (D := fun l ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (i + l))))) e₀ (p := p) (j := k)
    (σ := fun l p ↦ P.levelStepSymbol n (i + l) p)
    (x := fun l b ↦ boxPosition (L ^ (n + 1 - (i + l))) b.2)
    (b := fun l ↦ 4 / ((L ^ (n + 1 - (i + l + 1)) : ℕ) : ℝ) * ‖u‖) u (fun l hl ↦ (hs l hl).1)
    (fun l _ ↦
      haveI := P.neZero_pow (n + 1 - (i + l))
      differentiable_phaseTwist_boxStepSymbol e₀ p) fun l hl ↦ (hs l hl).2
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  rw [← sum_mul]
  gcongr
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [sum_range_zero]
    positivity
  · have h6 := sum_four_div_pow_le P.three_le_L (n := n - i) (j := k) (by omega)
    rwa [show n - i + 1 - k = n + 1 - (i + k) by omega, sum_congr rfl fun l _ ↦ by
      rw [show n - i + 1 - (l + 1) = n + 1 - (i + l + 1) by omega]] at h6

end CoreLean.WilsonLoop.ZeroCouplingSetting
