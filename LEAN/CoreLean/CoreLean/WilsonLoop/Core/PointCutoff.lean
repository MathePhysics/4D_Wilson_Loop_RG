module

public import CoreLean.CubicNorms
public import CoreLean.LocalCutoff
public import CoreLean.WilsonLoop.Lattice

/-!
# The cut-off function of the cube about a site

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:twist-interpolation`: the
function `χ_y(x) = ∏_μ h(3 |x_μ - y_μ| / a_m)` with `h(t) = (1 - t)² (1 + 2t)` on `[0, 1]` and
`h = 0` on `[1, ∞)`.  It is one at `y`, it vanishes outside the cube `|x - y|_∞ ≤ a_m / 3`, its
first and second differences are at most `9/2` and `54` in the unit `a_m`, and next to a site at
which it vanishes it is at most `27 (a₀ / a_m)²`.

Lengths are in units of the fine spacing, and `ℓ` stands for `a_m / a₀ = L^m`.

## Main definitions

* `CoreLean.WilsonLoop.pointCutoff ℓ y x`: the function `χ_y(x)` on the torus.

## Main statements

* `CoreLean.LocalLaplacian.chiR_zero_eq`: the factor is Core's `h(3 |t|)`.
* `pointCutoff_self`, `pointCutoff_nonneg`, `pointCutoff_le_one`, `pointCutoff_eq_zero`.
* `abs_pointCutoff_add_unit_sub_le`: the first differences are at most `(9/2) / ℓ`.
* `abs_pointCutoff_second_diff_le`: the second differences, in two directions which may agree, are
  at most `54 / ℓ²`.
* `pointCutoff_le_of_dinf_le_one`: the bound `27 / ℓ²` next to a site at which it vanishes.

## Implementation notes

The factor is upstream's cut-off `CoreLean.LocalLaplacian.chiR r` at `r = 0`, and the function on
`ℤ⁴` is `CoreLean.LocalLaplacian.chiL`.  Upstream states the bounds of the differences for `r > 0`;
they pass to `r = 0`, as the functions are continuous in `r`.  The cut-off `siteCutoff` of
`Core/SiteCutoff.lean`, a twofold mean over cubes, has worse constants for `ℓ` of the order ten, for
which the side of the cubes of the mean is one.

## References

* Core, `lem:twist-interpolation`.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace CoreLean

/-! ### The profile -/

namespace InteriorSchauder

/-- **The smooth step on `[0, 1]`** is `σ(u) = 3u² - 2u³`. -/
theorem sig_eq_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : sig u = 3 * u ^ 2 - 2 * u ^ 3 := by
  have hd (x : ℝ) : HasDerivAt (fun t ↦ sig t - (3 * t ^ 2 - 2 * t ^ 3))
      (qs x - (6 * x - 6 * x ^ 2)) x := by
    refine ((hasDerivAt_sig x).sub (((hasDerivAt_pow 2 x).const_mul 3).sub
      ((hasDerivAt_pow 3 x).const_mul 2))).congr_deriv ?_
    push_cast
    ring
  have h := constant_of_has_deriv_right_zero (a := 0) (b := 1)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x hx ↦ (((hd x).congr_deriv (by
      simp only [qs, clamp01]
      rw [min_eq_left hx.2.le, max_eq_right hx.1]
      ring))).hasDerivWithinAt) u hu
  simp only [sig_eq_zero le_rfl] at h
  linarith

end InteriorSchauder

namespace LocalLaplacian

open InteriorSchauder

/-- The cut-off `χ₁` with `r = 0` is `h(3 |t|)`, `h(s) = (1 - s)² (1 + 2s)`, for `|t| ≤ 1/3` (Core,
the proof of `lem:twist-interpolation`). -/
theorem chiR_zero_eq {t : ℝ} (ht : |t| ≤ 1 / 3) :
    chiR 0 t = (1 - 3 * |t|) ^ 2 * (1 + 2 * (3 * |t|)) := by
  rw [chiR, fr, sub_zero, sig_eq_of_mem_Icc ⟨by positivity, by linarith⟩]
  ring

/-- Next to the end of its support the cut-off is quadratically small: `χ₁(t) ≤ 27 s²` for
`|t| ≥ 1/3 - s`, `s ≥ 0`. -/
theorem chiR_zero_le_sq {s t : ℝ} (h : 1 / 3 - s ≤ |t|) : chiR 0 t ≤ 27 * s ^ 2 := by
  rcases le_total (1 / 3) |t| with ht | ht
  · rw [chiR_eq_zero (by linarith)]
    positivity
  · rw [chiR_zero_eq ht]
    have h1 : 0 ≤ 1 - 3 * |t| := by linarith
    have h2 : (1 - 3 * |t|) ^ 2 ≤ (3 * s) ^ 2 := pow_le_pow_left₀ h1 (by linarith) 2
    nlinarith [abs_nonneg t, mul_nonneg (sq_nonneg (1 - 3 * |t|)) h1]

/-- The cut-off on `ℤ⁴` is continuous in the radius `r`. -/
theorem continuous_chiL_radius (ε : ℝ) (n₀ n : Fin 4 → ℤ) :
    Continuous fun r ↦ chiL ε r n₀ n := by
  have hs : Continuous sig := continuous_iff_continuousAt.2 fun u ↦ (hasDerivAt_sig u).continuousAt
  unfold chiL chiR fr
  fun_prop

/-- The first differences of the cut-off with `r = 0` (`abs_dfw_chiL` for `r > 0`). -/
theorem abs_dfw_chiL_zero {ε : ℝ} (hε : 0 < ε) (n₀ n : Fin 4 → ℤ) (μ : Fin 4) :
    |dfw ε μ (chiL ε 0 n₀) n| ≤ 9 / 2 := by
  have hc : Continuous fun r ↦ |dfw ε μ (chiL ε r n₀) n| :=
    (((continuous_chiL_radius ε n₀ _).sub (continuous_chiL_radius ε n₀ _)).const_smul ε⁻¹).abs
  exact le_of_tendsto (hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun r (hr : r ∈ Set.Ioi (0 : ℝ)) ↦ abs_dfw_chiL hε hr n μ)

/-- The first differences of the cut-off with `r = 0` are Lipschitz continuous (`dfw_chiL_lip` for
`r > 0`). -/
theorem dfw_chiL_zero_lip {ε : ℝ} (hε : 0 < ε) (n₀ n n' : Fin 4 → ℤ) (μ : Fin 4) :
    |dfw ε μ (chiL ε 0 n₀) n - dfw ε μ (chiL ε 0 n₀) n'| ≤ 54 * (ε * l1 (n - n')) := by
  have hd (z : Fin 4 → ℤ) : Continuous fun r ↦ dfw ε μ (chiL ε r n₀) z :=
    ((continuous_chiL_radius ε n₀ _).sub (continuous_chiL_radius ε n₀ _)).const_smul ε⁻¹
  exact le_of_tendsto (((hd n).sub (hd n')).abs.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun r (hr : r ∈ Set.Ioi (0 : ℝ)) ↦ dfw_chiL_lip hε hr n n' μ)

end LocalLaplacian

/-! ### The cut-off on the torus -/

namespace WilsonLoop

open Blocks LocalLaplacian

variable {n : ℕ} [NeZero n] {ℓ : ℕ}

/-- **The cut-off function of the cube about the site `y`** (Core, the proof of
`lem:twist-interpolation`): `χ_y(x) = ∏_μ h(3 |x_μ - y_μ| / ℓ)` with the distance of the torus,
where `h(t) = (1 - t)² (1 + 2t)` on `[0, 1]` and `h = 0` on `[1, ∞)`
(`LocalLaplacian.chiR_zero_eq`).  For `ℓ = 0`, which does not occur, the quotients are zero and the
function is one everywhere. -/
def pointCutoff (ℓ : ℕ) (y x : Site n) : ℝ := ∏ μ, chiR 0 ((cd (x μ - y μ) : ℝ) / ℓ)

omit [NeZero n] in
theorem pointCutoff_nonneg (ℓ : ℕ) (y x : Site n) : 0 ≤ pointCutoff ℓ y x :=
  prod_nonneg fun _ _ ↦ chiR_nonneg _ _

omit [NeZero n] in
theorem pointCutoff_le_one (ℓ : ℕ) (y x : Site n) : pointCutoff ℓ y x ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ chiR_nonneg _ _) fun _ _ ↦ chiR_le_one _ _

omit [NeZero n] in
theorem abs_pointCutoff_le_one (ℓ : ℕ) (y x : Site n) : |pointCutoff ℓ y x| ≤ 1 :=
  (abs_of_nonneg (pointCutoff_nonneg ℓ y x)).trans_le (pointCutoff_le_one ℓ y x)

@[simp]
theorem pointCutoff_self (ℓ : ℕ) (y : Site n) : pointCutoff ℓ y y = 1 :=
  prod_eq_one fun μ _ ↦ chiR_eq_one (by simp [cd_zero])

omit [NeZero n] in
/-- The cut-off is bounded by each of its factors. -/
theorem pointCutoff_le_factor (ℓ : ℕ) (y x : Site n) (μ : Fin 4) :
    pointCutoff ℓ y x ≤ chiR 0 ((cd (x μ - y μ) : ℝ) / ℓ) := by
  rw [pointCutoff, ← mul_prod_erase _ _ (mem_univ μ)]
  exact mul_le_of_le_one_right (chiR_nonneg _ _)
    (prod_le_one₀ (fun _ _ ↦ chiR_nonneg _ _) fun _ _ ↦ chiR_le_one _ _)

/-- **The cut-off is small next to a site outside the cube**: `χ_y(x) ≤ 27 / ℓ²` if a site at the
distance at most one from `x` has the distance at least `ℓ / 3` from `y`. -/
theorem pointCutoff_le_of_dinf_le_one (hℓ : 0 < ℓ) {y x w : Site n} (hw : ℓ ≤ 3 * dinf w y)
    (hx : dinf x w ≤ 1) : pointCutoff ℓ y x ≤ 27 * ((ℓ : ℝ)⁻¹) ^ 2 := by
  obtain ⟨μ, -, hμ⟩ := exists_mem_eq_sup univ univ_nonempty fun ν ↦ cd (w ν - y ν)
  change dinf w y = cd (w μ - y μ) at hμ
  refine (pointCutoff_le_factor ℓ y x μ).trans (chiR_zero_le_sq ?_)
  have h1 := (cd_le_dinf w x μ).trans ((dinf_comm w x).le.trans hx)
  have h2 := cd_sub_le (w μ) (x μ) (y μ)
  have h3 : (ℓ : ℝ) ≤ 3 * (cd (x μ - y μ) + 1) := by exact_mod_cast (by omega)
  have h4 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [abs_of_nonneg (by positivity), sub_le_iff_le_add, inv_eq_one_div, ← add_div,
    div_le_div_iff₀ (by norm_num) h4]
  linarith

omit [NeZero n] in
/-- The cut-off vanishes at the sites with `|x - y|_∞ ≥ ℓ / 3`. -/
theorem pointCutoff_eq_zero (hℓ : 0 < ℓ) {y x : Site n} (hx : ℓ ≤ 3 * dinf x y) :
    pointCutoff ℓ y x = 0 := by
  obtain ⟨μ, -, hμ⟩ := exists_mem_eq_sup univ univ_nonempty fun ν ↦ cd (x ν - y ν)
  change dinf x y = cd (x μ - y μ) at hμ
  refine prod_eq_zero (mem_univ μ) (chiR_eq_zero ?_)
  rw [hμ] at hx
  have h3 : (ℓ : ℝ) ≤ 3 * cd (x μ - y μ) := by exact_mod_cast hx
  have h4 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [abs_of_nonneg (by positivity), zero_add, div_le_div_iff₀ (by norm_num) h4]
  linarith

/-- The profile of the cut-off on the circle, read at an integer which is not too close to a nonzero
multiple of the length `n` of the circle. -/
theorem chiR_cd_intCast (hℓ : 0 < ℓ) (hn : 4 * ℓ ≤ n) {t : ℤ} (ht : 3 * t.natAbs + ℓ ≤ 3 * n) :
    chiR 0 ((cd (t : ZMod n) : ℝ) / ℓ) = chiR 0 ((ℓ : ℝ)⁻¹ * t) := by
  have h4 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have e : |(ℓ : ℝ)⁻¹ * t| = (t.natAbs : ℝ) / ℓ := by
    rw [abs_mul, abs_of_nonneg (by positivity), Nat.cast_natAbs, Int.cast_abs, div_eq_inv_mul]
  by_cases h : 2 * t.natAbs ≤ n - 1
  · rw [cd_intCast_eq h, chiR, chiR, e, abs_of_nonneg (by positivity)]
  · have hcd : ℓ ≤ 3 * cd (t : ZMod n) := by
      by_contra hc
      obtain ⟨c, hc'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((t : ZMod n).valMinAbs) t n).1
        (ZMod.coe_valMinAbs _)
      unfold cd at hc
      have h0 : c = 0 := by
        by_contra h0
        have h1 : n ≤ ((n : ℤ) * c).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 h0)
        rw [← hc'] at h1
        omega
      rw [h0] at hc'
      omega
    rw [chiR_eq_zero, chiR_eq_zero]
    · rw [e, zero_add, div_le_div_iff₀ (by norm_num) h4]
      exact_mod_cast (by omega : 1 * ℓ ≤ t.natAbs * 3)
    · rw [abs_of_nonneg (by positivity), zero_add, div_le_div_iff₀ (by norm_num) h4]
      exact_mod_cast (by omega : 1 * ℓ ≤ cd (t : ZMod n) * 3)

/-- **The cut-off read on the covering space** `ℤ⁴`: at a site `x = y + t` it is upstream's cut-off
`LocalLaplacian.chiL` of `t`, with the spacing `1 / ℓ`. -/
theorem pointCutoff_eq_chiL (hℓ : 0 < ℓ) (hn : 4 * ℓ ≤ n) {y x : Site n} {t : Fin 4 → ℤ}
    (hx : ∀ μ, x μ - y μ = (t μ : ZMod n)) (ht : ∀ μ, 3 * (t μ).natAbs + ℓ ≤ 3 * n) :
    pointCutoff ℓ y x = chiL (ℓ : ℝ)⁻¹ 0 0 t :=
  prod_congr rfl fun μ _ ↦ by
    rw [hx, chiR_cd_intCast hℓ hn (ht μ), tc, Pi.zero_apply, sub_zero]

/-- The cut-off at `x`, at two neighbours and at the corner opposite to `x`, read on the covering
space at one lift of `x`. -/
theorem exists_pointCutoff_eq_chiL (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n) (y x : Site n) :
    ∃ t : Fin 4 → ℤ, pointCutoff ℓ y x = chiL (ℓ : ℝ)⁻¹ 0 0 t ∧
      (∀ μ, pointCutoff ℓ y (x + unit n μ) = chiL (ℓ : ℝ)⁻¹ 0 0 (t + e4 μ)) ∧
      ∀ μ ν, pointCutoff ℓ y (x + unit n μ + unit n ν) =
        chiL (ℓ : ℝ)⁻¹ 0 0 (t + e4 μ + e4 ν) := by
  have hℓ' : 0 < ℓ := by omega
  set t : Fin 4 → ℤ := fun κ ↦ (x κ - y κ).valMinAbs with ht
  have h0 (κ : Fin 4) : (t κ).natAbs ≤ n / 2 := ZMod.natAbs_valMinAbs_le _
  have hu (μ κ : Fin 4) : (unit n μ κ : ZMod n) = ((e4 μ κ : ℤ) : ZMod n) := by
    by_cases h : κ = μ
    · subst h; simp [unit]
    · simp [unit, h]
  have he (μ κ : Fin 4) : (e4 μ κ).natAbs ≤ 1 := by
    by_cases h : κ = μ
    · subst h; simp
    · simp [h]
  refine ⟨t, pointCutoff_eq_chiL hℓ' hn (fun κ ↦ (ZMod.coe_valMinAbs _).symm)
    fun κ ↦ ?_, fun μ ↦ pointCutoff_eq_chiL hℓ' hn (fun κ ↦ ?_) fun κ ↦ ?_,
    fun μ ν ↦ pointCutoff_eq_chiL hℓ' hn (fun κ ↦ ?_) fun κ ↦ ?_⟩
  · have := h0 κ
    omega
  · simp only [Pi.add_apply, Int.cast_add, ht, ZMod.coe_valMinAbs, hu]
    ring
  · have := h0 κ
    have := he μ κ
    simp only [Pi.add_apply]
    omega
  · simp only [Pi.add_apply, Int.cast_add, ht, ZMod.coe_valMinAbs, hu]
    ring
  · have := h0 κ
    have := he μ κ
    have := he ν κ
    simp only [Pi.add_apply]
    omega

/-- **The first differences of the cut-off** are at most `9/2` in the unit `ℓ`. -/
theorem abs_pointCutoff_add_unit_sub_le (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n) (y x : Site n) (μ : Fin 4) :
    |pointCutoff ℓ y (x + unit n μ) - pointCutoff ℓ y x| ≤ 9 / 2 * (ℓ : ℝ)⁻¹ := by
  obtain ⟨t, h0, h1, -⟩ := exists_pointCutoff_eq_chiL hℓ hn y x
  have hε : (0 : ℝ) < (ℓ : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < ℓ))
  have h := abs_dfw_chiL_zero hε 0 t μ
  rw [dfw, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_le_iff₀ hε] at h
  rw [h0, h1]
  linarith

/-- **The second differences of the cut-off**, in two directions which may agree, are at most `54`
in the unit `ℓ`. -/
theorem abs_pointCutoff_second_diff_le (hℓ : 2 ≤ ℓ) (hn : 4 * ℓ ≤ n) (y x : Site n)
    (μ ν : Fin 4) :
    |pointCutoff ℓ y (x + unit n μ + unit n ν) - pointCutoff ℓ y (x + unit n μ) -
      (pointCutoff ℓ y (x + unit n ν) - pointCutoff ℓ y x)| ≤ 54 * ((ℓ : ℝ)⁻¹) ^ 2 := by
  obtain ⟨t, h0, h1, h2⟩ := exists_pointCutoff_eq_chiL hℓ hn y x
  have hε : (0 : ℝ) < (ℓ : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < ℓ))
  have h := dfw_chiL_zero_lip hε 0 (t + e4 μ) t ν
  have hl : l1 (t + e4 μ - t) = 1 := by
    rw [add_sub_cancel_left, l1, sum_eq_single μ (fun κ _ hκ ↦ by simp [hκ]) (by simp)]
    simp
  rw [hl, mul_one, dfw, dfw, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hε), inv_mul_le_iff₀ hε] at h
  rw [h0, h1, h1, h2]
  linarith

end WilsonLoop

end CoreLean
