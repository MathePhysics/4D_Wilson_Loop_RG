module

public import CoreLean.AA3d
public import CoreLean.SA2f

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA4a: one Hölder quotient in the unit `a_j`

The step "The second entry" (core l. 20631): a quotient `a_j²(d/a_j)^{−β}‖Ad_{U(γ)}f(x') − f(x)‖` (in the lattice units,
`d ≤ L^j`) at a site `x` with the unit `a(x) = a₀L^s`, `s ≥ j − 1`, is at most `2L³γ₀` if the quotients at `x` in its own
unit (exponent `β_d ≥ β`, distances `≤ L^s`) are at most `γ₀` and `a_j²‖f‖ ≤ L²γ₀` at both sites. Three cases: `s ≥ j`
(`holder_unit_change`); `s = j − 1` and `d ≤ L^s` (the same, with the factor `L^β ≤ L` and the unit `a_j ≤ La(x)`); and
`s = j − 1`, `d > L^s`, where `(d/L^j)^{−β} ≤ L` and the difference is at most the sum of the two values, the transport
being an isometry.
* `holder_quotient_aj`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

/-- **One Hölder quotient in the unit `a_j`** (see the module documentation), in the numbers: `σ = a₀L^j`, `sx = a₀L^s`,
`D` the norm of the difference, `Dx, Dx'` the norms of the values. -/
theorem holder_quotient_aj {L a0 d β βd γ₀ D Dx Dx' : ℝ} {j s : ℕ} (hL1 : 1 ≤ L) (ha0 : 0 < a0) (hd : 0 < d)
    (hdj : d ≤ L ^ j) (hsj : j ≤ s + 1) (hβ0 : 0 ≤ β) (hββ : β ≤ βd) (hβd1 : βd ≤ 1) (hγ₀ : 0 ≤ γ₀)
    (hD0 : 0 ≤ D) (hDle : D ≤ Dx + Dx')
    (hx : (a0 * L ^ j) ^ 2 * Dx ≤ L ^ 2 * γ₀) (hx' : (a0 * L ^ j) ^ 2 * Dx' ≤ L ^ 2 * γ₀)
    (hhol : d ≤ L ^ s → (a0 * L ^ s) ^ 2 * ((d / L ^ s) ^ (-βd) * D) ≤ γ₀) :
    (a0 * L ^ j) ^ 2 * ((d / L ^ j) ^ (-β) * D) ≤ 2 * L ^ 3 * γ₀ := by
  have hL0 : 0 < L := by linarith
  have hLs : 0 < L ^ s := pow_pos hL0 s
  have hLj : 0 < L ^ j := pow_pos hL0 j
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
  have hγL : γ₀ ≤ 2 * L ^ 3 * γ₀ := by nlinarith
  rcases le_or_gt j s with hjs | hsj'
  · -- `s ≥ j`
    have hLL : L ^ j ≤ L ^ s := pow_le_pow_right₀ hL1 hjs
    have hdL : d ≤ L ^ s := hdj.trans hLL
    have h := holder_unit_change hd hdj hLL hβ0 hββ (by positivity) (mul_le_mul_of_nonneg_left hLL ha0.le) hD0
      (hhol hdL)
    exact h.trans hγL
  -- `s = j − 1`
  have hjs : j = s + 1 := by omega
  subst hjs
  have hLsucc : L ^ (s + 1) = L * L ^ s := by rw [pow_succ]; ring
  rcases le_or_gt d (L ^ s) with hdL | hdL
  · -- `d ≤ L^s`
    have h := holder_unit_change hd hdL le_rfl hβ0 hββ (le_of_lt (mul_pos ha0 hLs)) le_rfl hD0 (hhol hdL)
    -- `(d/L^{s+1})^{−β} = L^β(d/L^s)^{−β} ≤ L(d/L^s)^{−β}`
    have e : d / L ^ (s + 1) = (d / L ^ s) * L⁻¹ := by rw [hLsucc]; field_simp
    have hf : (d / L ^ (s + 1)) ^ (-β) ≤ L * (d / L ^ s) ^ (-β) := by
      rw [e, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hL0.le, Real.rpow_neg hL0.le,
        inv_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc L ^ β ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (hββ.trans hβd1)
        _ = L := Real.rpow_one L
    calc (a0 * L ^ (s + 1)) ^ 2 * ((d / L ^ (s + 1)) ^ (-β) * D)
        ≤ (a0 * L ^ (s + 1)) ^ 2 * ((L * (d / L ^ s) ^ (-β)) * D) := by gcongr
      _ = L ^ 3 * ((a0 * L ^ s) ^ 2 * ((d / L ^ s) ^ (-β) * D)) := by rw [hLsucc]; ring
      _ ≤ L ^ 3 * γ₀ := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 2 * L ^ 3 * γ₀ := by nlinarith
  · -- `L^s < d ≤ L^{s+1}`
    have hq : L⁻¹ ≤ d / L ^ (s + 1) := by
      rw [hLsucc, le_div_iff₀ (by positivity)]
      calc L⁻¹ * (L * L ^ s) = L ^ s := by field_simp
        _ ≤ d := hdL.le
    have hq1 : d / L ^ (s + 1) ≤ 1 := (div_le_one (by positivity)).2 hdj
    have hf : (d / L ^ (s + 1)) ^ (-β) ≤ L := by
      rw [Real.rpow_neg (by positivity)]
      have h1 : (L⁻¹) ^ β ≤ (d / L ^ (s + 1)) ^ β := Real.rpow_le_rpow (by positivity) hq hβ0
      have h2 : (L⁻¹) ^ β = (L ^ β)⁻¹ := Real.inv_rpow hL0.le β
      have h3 : L ^ β ≤ L := by
        calc L ^ β ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (hββ.trans hβd1)
          _ = L := Real.rpow_one L
      have h4 : 0 < (L ^ β)⁻¹ := by positivity
      rw [h2] at h1
      calc ((d / L ^ (s + 1)) ^ β)⁻¹ ≤ ((L ^ β)⁻¹)⁻¹ := inv_anti₀ h4 h1
        _ = L ^ β := inv_inv _
        _ ≤ L := h3
    calc (a0 * L ^ (s + 1)) ^ 2 * ((d / L ^ (s + 1)) ^ (-β) * D)
        ≤ (a0 * L ^ (s + 1)) ^ 2 * (L * (Dx + Dx')) := by
          gcongr
      _ = L * ((a0 * L ^ (s + 1)) ^ 2 * Dx + (a0 * L ^ (s + 1)) ^ 2 * Dx') := by ring
      _ ≤ L * (L ^ 2 * γ₀ + L ^ 2 * γ₀) := by gcongr
      _ = 2 * L ^ 3 * γ₀ := by ring

end WalkFamilies
end CoreLean

end
