module

public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.CutStationaryTest
public import CoreLean.WilsonLoop.Core.SiteCutoff
public import CoreLean.WilsonLoop.Core.TwistBounds

/-!
# The two cut-offs near the old region

Core `prop:third-pair`, `eq:third-zone-field` and `prop:membership-chain`. The inner cut-off
joins forms and the outer one changes the gauge. The variable `p` is the half-width of
each transition in units of `a_h`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths WalkLocal

variable {S : Scales} {h : ℕ}

/-- Bounds on the separate differences, with their dependence on the width. -/
structure ZoneCutoff (S : Scales) (h r p : ℕ) (W : Finset (Site S.size))
    (χ : Site S.size → ℝ) : Prop extends IsUnitCutoff S h (p : ℝ)⁻¹ χ where
  eq_one : ∀ x ∈ siteNbhd W r, χ x = 1
  eq_zero : ∀ x ∉ siteNbhd W (r + 2 * (p * S.L ^ h)), χ x = 0
  second : ∀ x μ ν, ((S.L : ℝ) ^ h) ^ 2 *
    |(χ (x + unit _ μ + unit _ ν) - χ (x + unit _ μ)) - (χ (x + unit _ ν) - χ x)| ≤
      2 * ((p : ℝ)⁻¹) ^ 2

/-- The cut-off of the logarithm is one throughout a neighbourhood of the support of the
cut-off of the forms. For the zone of the core take `r = (5 M_c + 4) L^h` and choose
`4 p L^h + b ≤ (M_c - 8) L^h`. -/
theorem exists_zoneCutoffs (S : Scales) (h r b : ℕ) {p : ℕ} (hp : 2 ≤ p)
    (W : Finset (Site S.size)) :
    ∃ θ χ, ZoneCutoff S h r p W θ ∧ ZoneCutoff S h (r + 2 * (p * S.L ^ h) + b) p W χ ∧
      ∀ x, θ x ≠ 0 → ∀ y ∈ siteNbhd {x} b, χ y = 1 := by
  have hm : p * S.L ^ h ≠ 0 := (Nat.mul_pos (by omega) (pow_pos S.L_pos h)).ne'
  have hL : (0 : ℝ) < (S.L : ℝ) ^ h := pow_pos (by exact_mod_cast S.L_pos) _
  have he : (S.L : ℝ) ^ h * ((p * S.L ^ h : ℕ) : ℝ)⁻¹ = (p : ℝ)⁻¹ := by
    push_cast
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hL.ne', mul_one]
  have h₂ : 2 * ((p : ℝ)⁻¹) ^ 2 ≤ (p : ℝ)⁻¹ := by
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      (by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast hp)
  have cut (k : ℕ) : ZoneCutoff S h k p W (siteCutoff W k (p * S.L ^ h)) := by
    have second (x : Site S.size) (μ ν : Fin 4) :=
      (mul_le_mul_of_nonneg_left (abs_siteCutoff_second_diff_le (A := W) (r := k) hm x μ ν)
        (sq_nonneg ((S.L : ℝ) ^ h))).trans_eq
          (show _ = 2 * ((p : ℝ)⁻¹) ^ 2 by rw [mul_left_comm, ← mul_pow, he])
    exact ⟨⟨siteCutoff_mem_Icc hm, fun x μ ↦
      (mul_le_mul_of_nonneg_left (abs_siteCutoff_add_sub_le hm x μ) hL.le).trans_eq he,
      fun x μ ν ↦ (second x μ ν).trans h₂⟩, fun _ hx ↦ siteCutoff_eq_one hm hx,
      fun _ hx ↦ siteCutoff_eq_zero hm hx, second⟩
  refine ⟨_, _, cut r, cut _, fun x hx y hy ↦ siteCutoff_eq_one hm ?_⟩
  have hx' : x ∈ siteNbhd W (r + 2 * (p * S.L ^ h)) :=
    Classical.byContradiction fun he' ↦ hx ((cut r).eq_zero x he')
  exact siteNbhd_siteNbhd_subset _ _ _ (siteNbhd_mono (Finset.singleton_subset_iff.2 hx') le_rfl hy)

private def zoneStep {n : ℕ} (a : ℝ) (χ : Site n → ℝ) (ν : Fin 4) (x : Site n) : ℝ :=
  a⁻¹ * (χ (x + unit n ν) - χ x)

private theorem zoneDfw {n N : ℕ} (a : ℝ) (U : Config N n) (χ : Site n → ℝ)
    (l : Form0 N n) (μ ν : Fin 4) (x : Site n) :
    Dfw (a : ℂ) U μ (D0 (a : ℂ) U (hmul χ l) ν) x =
      (χ (x + unit _ μ + unit _ ν) : ℂ) • Dfw (a : ℂ) U μ (D0 (a : ℂ) U l ν) x +
      (zoneStep a χ μ (x + unit _ ν) : ℂ) • D0 (a : ℂ) U l ν x +
      (zoneStep a χ ν (x + unit _ μ) : ℂ) • D0 (a : ℂ) U l μ x +
      (zoneStep a (zoneStep a χ ν) μ x : ℂ) • l x := by
  simp only [D0, Dfw, hmul, zoneStep, add_right_comm x (unit n ν) (unit n μ), Ad_smul, Ad_sub,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub]
  module

/-- The product rule in the unit of the transition (`eq:third-zone-field`). -/
theorem HasTwistBoundsOn.zoneProduct {N : ℕ} {U : Config N S.size} {X : Finset (Site S.size)}
    {c₀ c κ : ℝ} {l : Form0 N S.size} {χ : Site S.size → ℝ}
    (H : HasTwistBoundsOn (S.spacing 0) (S.spacing h) U X X c₀ c l)
    (Hχ : IsUnitCutoff S h κ χ) (hc : 0 ≤ c) :
    HasTwistBoundsOn (S.spacing 0) (S.spacing h) U X X c₀
      (c + 2 * κ * c + κ * c₀) (hmul χ l) := by
  have ha := S.spacing_pos 0
  have hs := S.spacing_pos h
  have hk := Hχ.nonneg
  have hχ (y : Site S.size) : ‖(χ y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Hχ.mem_Icc y).1]
    exact (Hχ.mem_Icc y).2
  have he : S.spacing h * (S.spacing 0)⁻¹ = (S.L : ℝ) ^ h := by
    rw [← div_eq_mul_inv, S.spacing_div_spacing, Nat.cast_zero, sub_zero, zpow_natCast]
  have hd (x : Site S.size) (ν : Fin 4) :
      S.spacing h * ‖(zoneStep (S.spacing 0) χ ν x : ℂ)‖ ≤ κ := by
    rw [Complex.norm_real, Real.norm_eq_abs, zoneStep, abs_mul, abs_inv, abs_of_pos ha,
      ← mul_assoc, he]
    exact Hχ.diff_le x ν
  have hd₂ (x : Site S.size) (μ ν : Fin 4) :
      S.spacing h ^ 2 * ‖(zoneStep (S.spacing 0) (zoneStep (S.spacing 0) χ ν) μ x : ℂ)‖ ≤ κ := by
    rw [Complex.norm_real, Real.norm_eq_abs, zoneStep, zoneStep, zoneStep, ← mul_sub,
      ← mul_assoc, ← sq, abs_mul, abs_pow, abs_inv, abs_of_pos ha, ← mul_assoc, ← mul_pow, he]
    exact Hχ.second_diff_le x μ ν
  refine ⟨fun x hx ↦ ?_, fun ⟨ν,x⟩ hb hx ↦ ?_, fun x hx μ ν hp ↦ ?_⟩
  · rw [hmul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x)).trans (H.norm_le x hx)
  · change S.spacing h * ‖Dfw _ _ _ _ x‖ ≤ _
    rw [Dfw_hmul_apply, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs.le).trans ?_
    rw [mul_add, norm_smul, norm_smul, ← mul_assoc (S.spacing h) ‖((_ * _ : ℝ) : ℂ)‖]
    refine add_le_add ?_ (mul_le_mul (hd x ν) (H.norm_le x hx) (norm_nonneg _) hk)
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ _)) hs.le).trans
      ((H.mul_norm_D0_le (ν,x) hb hx).trans (le_add_of_nonneg_right (by positivity)))
  · obtain ⟨h₀,hμ,hν,-⟩ := plaqCorners_subset_iff.1 hp
    have cross (i j : Fin 4) (hi : x + unit _ i ∈ X) :
        S.spacing h ^ 2 * ‖(zoneStep (S.spacing 0) χ j (x + unit _ i) : ℂ) •
          D0 (S.spacing 0 : ℂ) U l i x‖ ≤ κ * c := by
      rw [norm_smul, sq, mul_mul_mul_comm]
      exact mul_le_mul (hd _ _) (H.mul_norm_D0_le (i,x) (mem_bondsIn.2 ⟨h₀,hi⟩) hx)
        (by positivity) hk
    rw [zoneDfw, show c + 2 * κ * c + κ * c₀ = c + κ * c + κ * c + κ * c₀ by ring]
    have add {A B : Matrix (Fin N) (Fin N) ℂ} {p q : ℝ}
        (hA : S.spacing h ^ 2 * ‖A‖ ≤ p) (hB : S.spacing h ^ 2 * ‖B‖ ≤ q) :
        S.spacing h ^ 2 * ‖A + B‖ ≤ p + q :=
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans
        (by rw [mul_add]; exact add_le_add hA hB)
    refine add (add (add ?_ (cross ν μ hν)) (cross μ ν hμ)) ?_
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hχ _))
        (sq_nonneg _)).trans (H.mul_norm_grad_le x hx μ ν hp)
    · rw [norm_smul, ← mul_assoc]
      exact mul_le_mul (hd₂ x μ ν) (H.norm_le x hx) (norm_nonneg _) hk

end CoreLean.WilsonLoop
