module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.CellSumBounds
public import CoreLean.WilsonLoop.Core.LowerCells
public import CoreLean.WilsonLoop.Core.RegularValueCells
public import CoreLean.WilsonLoop.Core.WilsonTail

/-!
# The base point actions in the first two layers

## Main definitions

* `Label.HasUnitPlaquetteBound` bounds the deviation at a fine site in units of
  the layer of that site, including plaquettes which cross a layer boundary.

## Main statements

* `Label.HasUnitPlaquetteBound.norm_sum_hat_le` bounds the counterterms of a cell
  by `48 Bβ L⁵ M⁴ h^(4+β')` for the layers `j` and `j+1`.

## References

Core `sec:regular-values`, “Near scale j”, `eq:theorem-two`, `eq:base-point-partition`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Label

open Blocks CubeGrid

variable {N n j : ℕ} {G : GaugeGroup N} {C : CubeSystem} {ℓ : Label C n}
  {hj : j ≤ C.k} {U : GField G C.size}

/-- The deviation at a plaquette with base corner in layer `i ≥ 1` is at most
`(a₀/a_i)²` (Core `sec:regular-values`, “The background”, after taking `γ` small). -/
def HasUnitPlaquetteBound (ℓ : Label C n) (U : GField G C.size) : Prop :=
  ∀ x ∈ ℓ.Ω 1, ∀ μ ν : Fin 4, μ < ν →
    (plaqDev U (x, μ, ν) : ℝ) ≤ ((C.L : ℝ) ^ ℓ.toDomainSeq.toDomSeq.sc x)⁻¹ ^ 2

/-- The enlargement of a set in `Λ_j^{∼-1}` lies in `Ω_j` (Core `sec:regular-values`,
“The counterterm by base points”). -/
theorem enlargeSites_subset_Ω {X : Finset (Site C.size)} (hX : X ⊆ ℓ.innerΛ j hj) :
    (C.r j hj).enlargeSites 1 X ⊆ ℓ.Ω j :=
  ((C.r j hj).enlargeSites_mono _ hX).trans ((enlargeSites_unionSites_subset_iff.2 Subset.rfl).trans
    ((unionSites_inner_subset _).trans (ℓ.Λ_subset_Ω j)))

variable [NeZero N]

/-- A single base point in the inner region contributes at most `48`: the support
has at most `(2 L^j)⁴` sites and each costs at most `3 L^(-4j)` (Core “Near scale j”). -/
theorem HasUnitPlaquetteBound.norm_hat_le (h : ℓ.HasUnitPlaquetteBound U) (hj₁ : 1 ≤ j)
    {z : (C.cells j hj).Idx} (hz : (C.cells j hj).centre z ∈ ℓ.innerΛ j hj) :
    ‖weightedAction ((C.cells j hj).hat z) U.toConfig‖ ≤ 48 := by
  let c := C.cells j hj
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  refine (norm_plaquetteAction_le_of_plaqDev_le (fun p ↦ c.hat z p.1) U
    (univ.filter fun x ↦ c.hat z x ≠ 0) (fun _ ↦ ((C.L : ℝ) ^ j)⁻¹ ^ 2) zero_le_one ?_).trans ?_
  · intro p hp hne
    have hx : p.1 ∈ ℓ.Ω j := by
      apply enlargeSites_subset_Ω (subset_refl (ℓ.innerΛ j hj))
      by_contra hn
      have hd := ((C.r j hj).distGE_enlargeSites_compl 1 (ℓ.innerΛ j hj)).symm _
        (mem_compl.2 hn) _ hz
      rw [one_mul] at hd
      exact (dinf_lt_of_hat_ne_zero hne).not_ge
        ((Nat.le_of_dvd (C.r j hj).side_pos (CubeSystem.cells_side_dvd_r hj)).trans
          (hd.trans (Nat.sub_le _ _)))
    refine ⟨mem_filter.2 ⟨mem_univ _, hne⟩, ?_, (h _ (ℓ.toDomainSeq.Ω_anti hj₁ hx) _ _ hp).trans ?_⟩
    · rw [abs_of_nonneg (hat_nonneg _ _)]
      exact hat_le_one _ _
    · exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (ℓ.le_sc_iff.2 hx))) _
  · rw [sum_const, nsmul_eq_mul]
    have hc : (#{x | c.hat z x ≠ 0} : ℝ) ≤ (2 * (C.L : ℝ) ^ j) ^ 4 := by
      exact_mod_cast card_filter_hat_ne_zero_le z
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 3 * 1)) ?_
    field_simp
    norm_num

/-- **Counterterms in the first two layers** (Core `sec:regular-values`, “Near scale j”).
Here `h ≥ 1/L`, so `L⁵ h^(4+β') ≥ 1` for the full range of exponents. -/
theorem HasUnitPlaquetteBound.norm_sum_hat_le (h : ℓ.HasUnitPlaquetteBound U) (hj₁ : 1 ≤ j)
    {β Bβ β' : ℝ} (hβ : |β| ≤ Bβ) (hβ' : β' ≤ 1)
    {b : (C.pi j hj).Idx} (hb : b ∈ (C.pi j hj).inner (ℓ.innerΛ j hj))
    (hi : ℓ.cellLayer hj b < j + 2) :
    ‖(β : ℂ) * ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
      weightedAction ((C.cells j hj).hat z) U.toConfig‖ ≤
      48 * Bβ * (C.L : ℝ) ^ 5 * (C.M : ℝ) ^ 4 *
        ((C.L : ℝ) ^ (ℓ.cellLayer hj b - j))⁻¹ ^ (4 + β') := by
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hB := (abs_nonneg _).trans hβ
  have hh : 1 ≤ (C.L : ℝ) ^ 5 * ((C.L : ℝ) ^ (ℓ.cellLayer hj b - j))⁻¹ ^ (4 + β') := by
    rw [← div_le_iff₀' (by positivity), one_div, ← inv_pow, ← Real.rpow_natCast]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL)) (show 4 + β' ≤ ((5 : ℕ) : ℝ) by push_cast; linarith))
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
      ((pow_le_pow_right₀ hL (by omega : ℓ.cellLayer hj b - j ≤ 1)).trans_eq (pow_one _))) _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul hβ (norm_sum_le_of_le _ fun z hz ↦
    h.norm_hat_le hj₁ (mem_inner.1 hb (mem_pointsIn.1 hz))) (norm_nonneg _) hB).trans ?_
  rw [sum_const, CubeSystem.card_pointsIn_pi, nsmul_eq_mul, Nat.cast_pow]
  exact (le_mul_of_one_le_right (by positivity) hh).trans_eq (by ring)

end CoreLean.WilsonLoop.Label
