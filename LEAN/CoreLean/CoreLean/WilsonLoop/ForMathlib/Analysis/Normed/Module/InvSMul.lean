module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

/-!
# The difference of two quotients

For `Z_A, Z_B ≠ 0` in a field and `N_A, N_B` in a module over it,
`(Z_A + Z_B)(N_B / Z_B - N_A / Z_A) = 2(N_B - N_A) - (N_A / Z_A + N_B / Z_B)(Z_B - Z_A)`
(`add_smul_inv_smul_sub_inv_smul`).  For positive real `Z_X` and `‖N_X‖ ≤ C Z_X` it bounds the
difference of the quotients by the differences of the numerators and of the denominators, relative
to `Z_A + Z_B` (`norm_inv_smul_sub_inv_smul_le`, `norm_inv_smul_sub_inv_smul_le_of_le`).  This is
the physical quotient of [WL] §11.2 (proof of `thm:cauchy`), where `Z_X` are the masses and `N_X`
the numerators of two runs.

For a change of numerator and denominator in a single run, `inv_add_smul_add_sub_inv_smul`
expresses the change of the quotient in terms of the original quotient and the new denominator.

Mathlib candidates, for `Mathlib/Analysis/Normed/Module/Basic.lean` (the identities, for
`Mathlib/Algebra/Module/Basic.lean`).
-/

@[expose] public section

section Identity

/-- Changing `N, Z` by `ΔN, ΔZ` changes the quotient by `(ΔN - ΔZ • (N / Z)) / (Z + ΔZ)`.
In [WL] `prop:stopping-shells` the increments come from exchanging tests. For the removal
step of `lem:old-component` (`eq:removal`) and `cor:unmatched-old` they are the negatives
of the discarded numerator and mass. -/
theorem inv_add_smul_add_sub_inv_smul {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] {z dz : 𝕜} (hz : z ≠ 0) (hz' : z + dz ≠ 0) (n dn : E) :
    (z + dz)⁻¹ • (n + dn) - z⁻¹ • n = (z + dz)⁻¹ • (dn - dz • z⁻¹ • n) := by
  rw [eq_inv_smul_iff₀ hz', smul_sub, smul_inv_smul₀ hz', add_smul, smul_inv_smul₀ hz,
    add_sub_add_left_eq_sub]

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- **The identity of the physical quotient**:
`(Z_A + Z_B)(N_B / Z_B - N_A / Z_A) = 2(N_B - N_A) - (N_A / Z_A + N_B / Z_B)(Z_B - Z_A)`. -/
theorem add_smul_inv_smul_sub_inv_smul {zA zB : 𝕜} (hA : zA ≠ 0) (hB : zB ≠ 0) (nA nB : E) :
    (zA + zB) • (zB⁻¹ • nB - zA⁻¹ • nA) =
      (2 : 𝕜) • (nB - nA) - (zB - zA) • (zA⁻¹ • nA + zB⁻¹ • nB) := by
  match_scalars <;> field_simp <;> ring

end Identity

section Quotient

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {zA zB C ε : ℝ} {nA nB : E}

/-- A quotient `N / Z` with `|N| ≤ C Z` and `Z > 0` is at most `C`. -/
theorem norm_inv_smul_le_of_norm_le_mul {z : ℝ} {n : E} (hz : 0 < z) (h : ‖n‖ ≤ C * z) :
    ‖z⁻¹ • n‖ ≤ C := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hz.le, inv_mul_le_iff₀ hz, mul_comm]
  exact h

/-- **The difference of two quotients**: if `Z_A, Z_B > 0` and `|N_X| ≤ C Z_X`, then
`|N_B / Z_B - N_A / Z_A| ≤ 2 (|N_B - N_A| + C |Z_B - Z_A|) / (Z_A + Z_B)`. -/
theorem norm_inv_smul_sub_inv_smul_le (hA : 0 < zA) (hB : 0 < zB) (hnA : ‖nA‖ ≤ C * zA)
    (hnB : ‖nB‖ ≤ C * zB) :
    ‖zB⁻¹ • nB - zA⁻¹ • nA‖ ≤ 2 * (‖nB - nA‖ + C * |zB - zA|) / (zA + zB) := by
  have hpos : 0 < zA + zB := add_pos hA hB
  rw [le_div_iff₀ hpos, mul_comm, ← Real.norm_of_nonneg hpos.le, ← norm_smul,
    add_smul_inv_smul_sub_inv_smul hA.ne' hB.ne']
  have hq : ‖zA⁻¹ • nA + zB⁻¹ • nB‖ ≤ 2 * C := by
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (norm_inv_smul_le_of_norm_le_mul hA hnA)
      (norm_inv_smul_le_of_norm_le_mul hB hnB))
  calc ‖(2 : ℝ) • (nB - nA) - (zB - zA) • (zA⁻¹ • nA + zB⁻¹ • nB)‖
      ≤ ‖(2 : ℝ) • (nB - nA)‖ + ‖(zB - zA) • (zA⁻¹ • nA + zB⁻¹ • nB)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖nB - nA‖ + |zB - zA| * (2 * C) := by
      rw [norm_smul, norm_smul, Real.norm_two, Real.norm_eq_abs]
      gcongr
    _ = 2 * (‖nB - nA‖ + C * |zB - zA|) := by ring

/-- **The difference of two quotients under a relative bound of the differences**: if
`Z_A, Z_B > 0`, `|N_X| ≤ C Z_X` and `|Z_B - Z_A| + |N_B - N_A| ≤ ε (Z_A + Z_B)`, then
`|N_B / Z_B - N_A / Z_A| ≤ 2 max(1, C) ε`. -/
theorem norm_inv_smul_sub_inv_smul_le_of_le (hA : 0 < zA) (hB : 0 < zB) (hnA : ‖nA‖ ≤ C * zA)
    (hnB : ‖nB‖ ≤ C * zB) (h : |zB - zA| + ‖nB - nA‖ ≤ ε * (zA + zB)) :
    ‖zB⁻¹ • nB - zA⁻¹ • nA‖ ≤ 2 * max 1 C * ε := by
  have hpos : 0 < zA + zB := add_pos hA hB
  refine (norm_inv_smul_sub_inv_smul_le hA hB hnA hnB).trans ?_
  rw [div_le_iff₀ hpos]
  have hM : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  calc 2 * (‖nB - nA‖ + C * |zB - zA|)
      ≤ 2 * (max 1 C * ‖nB - nA‖ + max 1 C * |zB - zA|) := by
        gcongr
        · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
        · exact le_max_right _ _
    _ = 2 * (max 1 C * (|zB - zA| + ‖nB - nA‖)) := by ring
    _ ≤ 2 * (max 1 C * (ε * (zA + zB))) := by gcongr
    _ = 2 * max 1 C * ε * (zA + zB) := by ring

end Quotient
