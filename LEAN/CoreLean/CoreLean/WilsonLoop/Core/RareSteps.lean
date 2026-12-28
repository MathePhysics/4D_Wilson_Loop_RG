module

public import CoreLean.WilsonLoop.Core.LastTestsSmall
public import CoreLean.WilsonLoop.Core.SmallOldExample

/-!
# Sizes of components and separation of rare steps

## Main statements

* `CubeSystem.R_succ_eq_or` gives the two choices of radius at the next order. The two
  `rSide_succ` lemmas give the corresponding physical sides of the cubes.
* `ParameterSystem.IsAdmissible.exp_lt_sub_of_rare` separates any two rare steps.
* `AdmissibleConstants.eventually_ten_le_sub_of_rare` gives a uniform gap of ten.
  Hence the construction of a small and old component applies at every active order
  on a construction torus for small last coupling.

## Implementation notes

The exponential estimate holds whenever the radius drops by more than a factor of
`L` across an interval. This form also controls the interval in the proof of
`lem:component-sizes`(iv). Only the application to small and old components needs `L ≥ 28`.

## References

Core `def:parameters`, `eq:spacings`, `def:admissible`, `def:component-sizes`,
`lem:component-sizes`(i), `def:treated-components`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ}

/-- The alternatives for the radius in Core `lem:component-sizes`(i) already follow
from `def:parameters`. -/
theorem R_succ_eq_or (hj : j + 1 ≤ C.k) :
    C.R (j + 1) = C.R j ∨ C.R j = C.L * C.R (j + 1) := by
  rcases (C.eR_succ_le j hj).eq_or_lt with he | he
  · left
    exact congrArg (C.L ^ ·) he
  · right
    exact congrArg (C.L ^ ·) (le_antisymm (C.eR_le_succ j hj) he) |>.trans (pow_succ' ..)

/-- The strict drop of Core `def:component-sizes`(i) is exactly a drop by a factor
of `L` (Core `lem:component-sizes`(i)). -/
theorem R_succ_lt_iff (hj : j + 1 ≤ C.k) :
    C.R (j + 1) < C.R j ↔ C.R j = C.L * C.R (j + 1) := by
  refine ⟨fun h ↦ (C.R_succ_eq_or hj).resolve_left h.ne, fun h ↦ ?_⟩
  rw [h]
  exact lt_mul_of_one_lt_left (pow_pos C.L_pos _) C.one_lt_L

/-- The physical side `s_j = M R_j a_j` of a cube of `𝗋_j` (Core `def:component-sizes`). -/
noncomputable def rSide (j : ℕ) : ℝ := (C.M : ℝ) * C.R j * C.spacing j

/-- At an ordinary step the side grows by a factor of `L` (Core `lem:component-sizes`(i)). -/
theorem rSide_succ_of_R_eq (h : C.R (j + 1) = C.R j) :
    C.rSide (j + 1) = C.L * C.rSide j := by
  rw [rSide, rSide, h, C.spacing_succ]
  ring

/-- At a rare step the side stays the same (Core `lem:component-sizes`(i)). -/
theorem rSide_succ_of_R_eq_mul (h : C.R j = C.L * C.R (j + 1)) :
    C.rSide (j + 1) = C.rSide j := by
  rw [rSide, rSide, h, Nat.cast_mul, C.spacing_succ]
  ring

end CubeSystem

/-- The coefficient of `ℓ_j` in the separation estimate of Core `lem:component-sizes`(i)
is positive for every blocking factor larger than one. -/
theorem AdmissibleConstants.one_sub_rpow_neg_inv_pos (a : AdmissibleConstants) {L : ℕ}
    (hL : 1 < L) : 0 < 1 - (L : ℝ) ^ (-a.r⁻¹) :=
  sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hL)
    (neg_neg_of_pos (inv_pos.2 (two_pos.trans_le a.two_le_r))))

namespace ParameterSystem.IsAdmissible

variable {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ} (h : S.IsAdmissible a ĝ)
  {i j : ℕ}

include h

/-- Across a drop by more than a factor of `L`, the logarithm falls below
`L^{-1/r} ℓ_i` if `ℓ_i > 0` (Core, proof of `lem:component-sizes`(i)). -/
private theorem log_ref_lt_of_mul_R_lt (hij : i < j) (hj : j ≤ S.k)
    (hR : S.L * S.R j < S.R i) (hx : 0 < Real.log (ĝ i ^ (-2 : ℤ))) :
    Real.log (ĝ j ^ (-2 : ℤ)) < (S.L : ℝ) ^ (-a.r⁻¹) * Real.log (ĝ i ^ (-2 : ℤ)) := by
  have hr : 0 < a.r := two_pos.trans_le a.two_le_r
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  rw [Real.rpow_neg hL.le, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  by_contra! hle
  have hpow : Real.log (ĝ i ^ (-2 : ℤ)) ^ a.r ≤ (S.L : ℝ) ^ (S.eR j + 1) := by
    refine (Real.rpow_le_rpow hx.le hle hr.le).trans ?_
    have hy : 0 ≤ Real.log (ĝ j ^ (-2 : ℤ)) := by
      exact nonneg_of_mul_nonneg_left (hx.le.trans hle) (by positivity)
    rw [Real.mul_rpow hy (by positivity), Real.rpow_inv_rpow hL.le hr.ne', pow_succ]
    exact mul_le_mul_of_nonneg_right (by simpa [CubeSystem.R] using h.log_rpow_le_R hj) hL.le
  have hle' := h.R_le_pow (hij.le.trans hj) hpow
  rw [pow_succ'] at hle'
  exact hR.not_ge (by exact_mod_cast hle')

/-- **Separation across a drop by more than a factor of `L`** (Core
`lem:component-sizes`(i)). If `ℓ_i ≤ 0`, the exponential is already less than one. -/
theorem exp_lt_sub_of_mul_R_lt (hij : i < j) (hj : j ≤ S.k) (hR : S.L * S.R j < S.R i) :
    Real.exp ((1 - (S.L : ℝ) ^ (-a.r⁻¹)) * Real.log (ĝ i ^ (-2 : ℤ)) - 1) <
      ((j - i : ℕ) : ℝ) := by
  have hd : (1 : ℝ) ≤ (j - i : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hij
  have hd' := one_pos.trans_le hd
  rw [← Real.lt_log_iff_exp_lt hd']
  rcases le_or_gt (Real.log (ĝ i ^ (-2 : ℤ))) 0 with hx | hx
  · have hc := a.one_sub_rpow_neg_inv_pos S.one_lt_L
    linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hx, Real.log_nonneg hd]
  have hy := h.log_ref_lt_of_mul_R_lt hij hj hR hx
  have hlog := h.log_ref_le_add hij hj
  rw [Real.log_mul two_ne_zero hd'.ne'] at hlog
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Two rare steps are exponentially far apart** (Core `lem:component-sizes`(i)),
for every admissible system, without a smallness assumption on the last coupling. -/
theorem exp_lt_sub_of_rare (hij : i < j) (hj : j + 1 ≤ S.k)
    (hiR : S.R i = S.L * S.R (i + 1)) (hjR : S.R j = S.L * S.R (j + 1)) :
    Real.exp ((1 - (S.L : ℝ) ^ (-a.r⁻¹)) * Real.log (ĝ i ^ (-2 : ℤ)) - 1) <
      ((j + 1 - i : ℕ) : ℝ) := by
  apply h.exp_lt_sub_of_mul_R_lt (by omega) hj
  rw [← hjR]
  exact (S.toCubeSystem.R_anti hij (by omega)).trans_lt
    ((S.toCubeSystem.R_succ_lt_iff (by omega)).2 hiR)

end ParameterSystem.IsAdmissible

namespace AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- **The gap between two rare steps is at least ten** for small last coupling,
uniformly over admissible systems (Core `lem:component-sizes`(i)). -/
theorem eventually_ten_le_sub_of_rare (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ ⦃i j : ℕ⦄, i < j → j + 1 ≤ S.k →
        S.R i = S.L * S.R (i + 1) → S.R j = S.L * S.R (j + 1) → 10 ≤ j - i := by
  have hc := a.one_sub_rpow_neg_inv_pos hL
  filter_upwards [a.eventually_forall_log_ref (eventually_ge_atTop
    (10 / (1 - (L : ℝ) ^ (-a.r⁻¹))))] with γ hγ S ĝ h hg hSL i j hij hj hiR hjR
  subst hSL
  have hx := (div_le_iff₀' hc).1 (hγ h hg i (by omega))
  have hgap := h.exp_lt_sub_of_rare hij hj hiR hjR
  have h10 : (10 : ℝ) < (j + 1 - i : ℕ) := by
    refine lt_of_le_of_lt (hx.trans ?_) hgap
    simpa using Real.add_one_le_exp
      ((1 - (S.L : ℝ) ^ (-a.r⁻¹)) * Real.log (ĝ i ^ (-2 : ℤ)) - 1)
  have : 10 < j + 1 - i := by exact_mod_cast h10
  omega

/-- Two consecutive steps cannot both be rare on any interval of orders at small
last coupling (Core `lem:component-sizes`(i)). -/
theorem eventually_noConsecutiveRareFrom (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ h n, n ≤ S.k → S.toCubeSystem.NoConsecutiveRareFrom h n := by
  filter_upwards [a.eventually_ten_le_sub_of_rare hL] with γ hγ S ĝ h hg hSL _ n hn i _ hi
  rcases S.toCubeSystem.R_succ_eq_or (j := i) (by omega) with he | hr
  · exact Or.inl he
  refine Or.inr ((S.toCubeSystem.R_succ_eq_or (by omega)).resolve_right fun hr' ↦ ?_)
  have := hγ h hg hSL (Nat.lt_succ_self i) (by omega) hr hr'
  omega

/-- The example of Core `def:treated-components` on a construction torus at every active
order, with the condition on rare steps supplied by `lem:component-sizes`(i). -/
theorem eventually_exists_isSmallOld_of_isConstructionTorus (hL : 28 ≤ L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.toCubeSystem.IsConstructionTorus →
      ∀ n ≤ S.k, ∀ P : OperationParams, P.IsActive S.toCubeSystem n →
        ∃ ℓ : Label S.toCubeSystem n, ∃ X, ℓ.IsSmallOld P X ∧ ℓ.Separated ∧
          ℓ.smallOldComponents P = {X} ∧ ℓ.largeComponents = {X} ∧ Nonempty ℓ.Formation := by
  filter_upwards [a.eventually_noConsecutiveRareFrom (by omega : 1 < L)]
    with γ hγ S ĝ h hg hSL hT n hn P ha
  exact Label.exists_isSmallOld_of_isConstructionTorus hn ha (hSL.symm ▸ hL) hT
    (hγ h hg hSL _ n hn)

end AdmissibleConstants

end CoreLean.WilsonLoop
