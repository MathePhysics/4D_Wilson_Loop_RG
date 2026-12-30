module

public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.CutoffCoordinates
public import CoreLean.WilsonLoop.Core.ResponseDecay
public import CoreLean.RetainedUnitForm
public import CoreLean.SA2i

/-!
# The affine field with a cut-off

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The data of the affine field": the field `L̃ = χ L^F̂`, with a function `χ` which is one near the cell and vanishes near the seam of the torus. The field `L̃` is at most `C a n f`, its differences are at most `C a f`, and those of the second order at most `C a f/n`.

* `cutoffAffineField`: the field, and `cutoffAffineField_eq`, that it is the affine field near the cell.
* `exists_cutoffAffineField_bounds`: the three bounds.
* `xNormF_le_of_differences`, `norm_hessLin_oneC_le_of_differences`: the norm on a set and the divergence of the curvature from the bounds of the differences.
-/

@[expose] public section

open Set Real
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete RetainedUnit RetainedSmallField RetainedGauge RetainedVariational LatticePaths Transports Polarisation
open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The cut-off function -/

/-- The cut-off function on `ℝ⁴`: it is one if all coordinates are at most `5/16` and zero if one is at least `3/8`. -/
def cutoffFun (s : Fin 4 → ℝ) : ℝ := ∏ i, smoothStep (-(3 / 8)) (-(5 / 16)) (s i) * smoothStep (-(3 / 8)) (-(5 / 16)) (-s i)

theorem contDiff_cutoffFun : ContDiff ℝ 2 cutoffFun := by
  have h : ContDiff ℝ 2 (smoothStep (-(3 / 8)) (-(5 / 16))) := contDiff_smoothStep (n := 2) _ _
  have hi : ∀ i : Fin 4, ContDiff ℝ 2 fun s : Fin 4 → ℝ ↦ s i := fun i ↦ by fun_prop
  exact contDiff_prod fun i _ ↦ (h.comp (hi i)).mul (h.comp (hi i).neg)

theorem cutoffFun_eq_zero {s : Fin 4 → ℝ} (h : ∃ i, 3 / 8 ≤ |s i|) : cutoffFun s = 0 := by
  obtain ⟨i, hi⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases le_abs'.1 hi with h1 | h1
  · rw [smoothStep_eq_zero_of_le (by norm_num) h1, zero_mul]
  · rw [smoothStep_eq_zero_of_le (t := -s i) (by norm_num) (neg_le_neg h1), mul_zero]

theorem cutoffFun_eq_one {s : Fin 4 → ℝ} (h : ∀ i, |s i| ≤ 5 / 16) : cutoffFun s = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have h1 := abs_le.1 (h i)
  rw [smoothStep_eq_one_of_le (by norm_num) h1.1, smoothStep_eq_one_of_le (by norm_num) (neg_le_neg h1.2), mul_one]

/-! ### The field -/

section Field

variable {n : ℕ} [NeZero n]

/-- The representative in `(-n/2, n/2]` of a sum with an integer, if there is no jump. -/
theorem valMinAbs_add_intCast (z : ZMod n) (m : ℤ) (h : 2 * |z.valMinAbs + m| < n) : (z + (m : ZMod n)).valMinAbs = z.valMinAbs + m := by
  have h1 := abs_lt.1 (show |z.valMinAbs + m| < (n : ℤ) from by have := abs_nonneg (z.valMinAbs + m); omega)
  refine (ZMod.valMinAbs_spec _ _).2 ⟨by push_cast; rfl, ?_, ?_⟩
  · have := neg_abs_le (z.valMinAbs + m)
    omega
  · have := le_abs_self (z.valMinAbs + m)
    omega

/-- **The affine field with the cut-off**, `L̃ = χ L^F̂`. -/
def cutoffAffineField (a : ℝ) (x₀ : Site n) (F : Fin 4 → Fin 4 → Mat) : Form1 N n := fun ν x ↦ (cutoffFun (relCoord x) : ℂ) • constCurvatureForm a x₀ F ν x

omit [NeZero N] in
/-- Near the origin the field is the affine field. -/
theorem cutoffAffineField_eq (a : ℝ) (x₀ : Site n) (F : Fin 4 → Fin 4 → Mat) (ν : Fin 4) {x : Site n} (h : ∀ i, |relCoord x i| ≤ 5 / 16) : cutoffAffineField a x₀ F ν x = constCurvatureForm a x₀ F ν x := by
  rw [cutoffAffineField, cutoffFun_eq_one h, Complex.ofReal_one, one_smul]

theorem cutoffAffineField_mem_lie (hG : G.LieInput) (a : ℝ) (x₀ : Site n) {F : Fin 4 → Fin 4 → Mat} (hF : ∀ κ ν, F κ ν ∈ G.lie) (ν : Fin 4) (x : Site n) : cutoffAffineField a x₀ F ν x ∈ G.lie := by
  exact G.smul_mem_lie (constCurvatureForm_mem_lie hG hF ν x) _

/-- A coordinate which is at most `7/16` of the side, less one of a site which is at most `1/16`, has no jump. -/
theorem valMinAbs_sub_of_le {x x₀ : Site n} {i : Fin 4} (hx : |relCoord x i| < 7 / 16) (hx₀ : |relCoord x₀ i| ≤ 1 / 16) : (x i - x₀ i).valMinAbs = (x i).valMinAbs - (x₀ i).valMinAbs := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : (x i - x₀ i) = x i + ((-(x₀ i).valMinAbs : ℤ) : ZMod n) := by
    push_cast
    exact sub_eq_add_neg _ _
  rw [h1, valMinAbs_add_intCast, sub_eq_add_neg]
  simp only [relCoord, abs_div, abs_of_pos hn] at hx hx₀
  rw [div_lt_iff₀ hn] at hx
  rw [div_le_iff₀ hn] at hx₀
  have h2 : |((x i).valMinAbs : ℝ) + -((x₀ i).valMinAbs : ℝ)| ≤ |((x i).valMinAbs : ℝ)| + |((x₀ i).valMinAbs : ℝ)| := (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have h3 : 2 * |((x i).valMinAbs : ℝ) + -((x₀ i).valMinAbs : ℝ)| < n := by linarith only [h2, hx, hx₀]
  exact_mod_cast h3

omit [NeZero N] in
/-- The field as a sum of smooth functions of the coordinates in units of the side. -/
theorem cutoffAffineField_apply (a : ℝ) {x₀ : Site n} (hx₀ : ∀ i, |relCoord x₀ i| ≤ 1 / 16) (F : Fin 4 → Fin 4 → Mat) (ν : Fin 4) (x : Site n) :
    cutoffAffineField a x₀ F ν x = ∑ κ, ((a * n / 2 * (cutoffFun (relCoord x) * relCoord x κ - relCoord x₀ κ * cutoffFun (relCoord x)) : ℝ) : ℂ) • F κ ν := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [cutoffAffineField, constCurvatureForm_apply, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  by_cases h : ∃ i, 3 / 8 ≤ |relCoord x i|
  · rw [cutoffFun_eq_zero h]
    simp
  · push Not at h
    rw [valMinAbs_sub_of_le ((h κ).trans (by norm_num)) (hx₀ κ)]
    simp only [relCoord]
    push_cast
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

omit [NeZero N] in
/-- **The bounds of the affine field with the cut-off** (Core, the proof of `lem:cell-energy`, "The data of the affine field"). -/
theorem exists_cutoffAffineField_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 16 ≤ n → ∀ {a : ℝ}, 0 < a → ∀ {x₀ : Site n}, (∀ i, |relCoord x₀ i| ≤ 1 / 16) → ∀ {F : Fin 4 → Fin 4 → Mat} {f : ℝ}, (∀ κ ν, ‖F κ ν‖ ≤ f) →
    (∀ ν x, ‖cutoffAffineField a x₀ F ν x‖ ≤ C * (a * n * f)) ∧ (∀ ν x μ, ‖cutoffAffineField a x₀ F ν (x + unit n μ) - cutoffAffineField a x₀ F ν x‖ ≤ C * (a * f)) ∧
      ∀ ν x μ ρ, ‖cutoffAffineField a x₀ F ν (x + unit n μ + unit n ρ) - cutoffAffineField a x₀ F ν (x + unit n μ) - cutoffAffineField a x₀ F ν (x + unit n ρ) + cutoffAffineField a x₀ F ν x‖ ≤ C * (a * f / n) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_diff_bounds contDiff_cutoffFun fun s ↦ cutoffFun_eq_zero
  have hκ : ∀ κ : Fin 4, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 16 ≤ n → (∀ x : Site n, |cutoffFun (relCoord x) * relCoord x κ| ≤ C) ∧
      (∀ (x : Site n) μ, |cutoffFun (relCoord (x + unit n μ)) * relCoord (x + unit n μ) κ - cutoffFun (relCoord x) * relCoord x κ| ≤ C / n) ∧
      ∀ (x : Site n) μ ν, |cutoffFun (relCoord (x + unit n μ + unit n ν)) * relCoord (x + unit n μ + unit n ν) κ - cutoffFun (relCoord (x + unit n μ)) * relCoord (x + unit n μ) κ - cutoffFun (relCoord (x + unit n ν)) * relCoord (x + unit n ν) κ + cutoffFun (relCoord x) * relCoord x κ| ≤ C / n ^ 2 := fun κ ↦
    exists_diff_bounds (g := fun s ↦ cutoffFun s * s κ) (contDiff_cutoffFun.mul (by fun_prop)) fun s hs ↦ by rw [cutoffFun_eq_zero hs, zero_mul]
  choose C₁ hC₁ h₁ using hκ
  obtain ⟨D, hD⟩ : ∃ D, D = C₀ + ∑ κ, C₁ κ := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    exact add_pos hC₀ (Finset.sum_pos (fun κ _ ↦ hC₁ κ) Finset.univ_nonempty)
  have hDκ : ∀ κ, C₁ κ + C₀ ≤ D := fun κ ↦ by
    rw [hD, add_comm]
    exact add_le_add le_rfl (Finset.single_le_sum (fun κ _ ↦ (hC₁ κ).le) (Finset.mem_univ κ))
  refine ⟨2 * D, by positivity, fun n _ hn a ha x₀ hx₀ F f hF ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  -- a sum over the four directions with coefficients of the size `D e`
  have hsum : ∀ (ν : Fin 4) (c d : Fin 4 → ℝ) (e : ℝ), 0 ≤ e → (∀ κ, |c κ| ≤ C₁ κ * e) → (∀ κ, |d κ| ≤ C₀ * e) → ‖∑ κ, ((a * n / 2 * (c κ - relCoord x₀ κ * d κ) : ℝ) : ℂ) • F κ ν‖ ≤ 2 * D * (a * n * e * f) := fun ν c d e he hc hd ↦ by
    refine (norm_sum_le_of_le (n := fun _ ↦ a * n / 2 * (D * e) * f) _ fun κ _ ↦ ?_).trans_eq ?_
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * n / 2)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hF κ ν) (norm_nonneg _) (by positivity)
      have h1 : |relCoord x₀ κ * d κ| ≤ C₀ * e := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) ((hx₀ κ).trans (by norm_num))).trans (hd κ)
      calc |c κ - relCoord x₀ κ * d κ| ≤ |c κ| + |relCoord x₀ κ * d κ| := abs_sub _ _
        _ ≤ C₁ κ * e + C₀ * e := add_le_add (hc κ) h1
        _ = (C₁ κ + C₀) * e := by ring
        _ ≤ D * e := mul_le_mul_of_nonneg_right (hDκ κ) he
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  refine ⟨fun ν x ↦ ?_, fun ν x μ ↦ ?_, fun ν x μ ρ ↦ ?_⟩
  · rw [cutoffAffineField_apply a hx₀]
    refine (hsum ν (fun κ ↦ cutoffFun (relCoord x) * relCoord x κ) (fun _ ↦ cutoffFun (relCoord x)) 1 zero_le_one (fun κ ↦ ?_) fun κ ↦ ?_).trans_eq (by ring)
    · rw [mul_one]; exact (h₁ κ n hn).1 x
    · rw [mul_one]; exact (h₀ n hn).1 x
  · rw [cutoffAffineField_apply a hx₀, cutoffAffineField_apply a hx₀, ← Finset.sum_sub_distrib]
    have h := hsum ν (fun κ ↦ cutoffFun (relCoord (x + unit n μ)) * relCoord (x + unit n μ) κ - cutoffFun (relCoord x) * relCoord x κ) (fun _ ↦ cutoffFun (relCoord (x + unit n μ)) - cutoffFun (relCoord x)) (1 / n) (by positivity)
      (fun κ ↦ ((h₁ κ n hn).2.1 x μ).trans_eq (by ring)) fun κ ↦ ((h₀ n hn).2.1 x μ).trans_eq (by ring)
    refine (le_of_eq (congrArg _ (Finset.sum_congr rfl fun κ _ ↦ ?_))).trans (h.trans_eq (by field_simp))
    rw [← sub_smul]
    congr 1
    push_cast
    ring
  · simp only [cutoffAffineField_apply a hx₀]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have h := hsum ν (fun κ ↦ cutoffFun (relCoord (x + unit n μ + unit n ρ)) * relCoord (x + unit n μ + unit n ρ) κ - cutoffFun (relCoord (x + unit n μ)) * relCoord (x + unit n μ) κ - cutoffFun (relCoord (x + unit n ρ)) * relCoord (x + unit n ρ) κ + cutoffFun (relCoord x) * relCoord x κ)
      (fun _ ↦ cutoffFun (relCoord (x + unit n μ + unit n ρ)) - cutoffFun (relCoord (x + unit n μ)) - cutoffFun (relCoord (x + unit n ρ)) + cutoffFun (relCoord x)) (1 / n ^ 2) (by positivity)
      (fun κ ↦ ((h₁ κ n hn).2.2 x μ ρ).trans_eq (by ring)) fun κ ↦ ((h₀ n hn).2.2 x μ ρ).trans_eq (by ring)
    refine (le_of_eq (congrArg _ (Finset.sum_congr rfl fun κ _ ↦ ?_))).trans (h.trans_eq (by field_simp))
    rw [← sub_smul, ← sub_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-! ### The norm on a set and the divergence of the curvature -/

omit [NeZero n] in
/-- A function on the sites whose differences are at most `K` changes by at most `K` times the length along a path. -/
theorem norm_sub_le_of_isPath {E : Type*} [SeminormedAddCommGroup E] {g : Site n → E} {K : ℝ} (hg : ∀ x μ, ‖g (x + unit n μ) - g x‖ ≤ K) :
    ∀ (γ : List (Bond n)) (x : Site n), IsPath x γ → ‖g (pend x γ) - g x‖ ≤ γ.length * K
  | [], x, _ => by simp [pend]
  | b :: γ, x, h => by
    obtain ⟨rfl, h2⟩ := h
    have h3 := norm_sub_le_of_isPath hg γ b.plus h2
    have h4 : ‖g b.plus - g b.site‖ ≤ K := by
      rw [Bond.plus]
      split_ifs with hb
      · exact hg _ _
      · have h5 := hg (b.site - unit n b.dir) b.dir
        rwa [sub_add_cancel, norm_sub_rev] at h5
    calc ‖g (pend b.plus γ) - g b.site‖ ≤ ‖g (pend b.plus γ) - g b.plus‖ + ‖g b.plus - g b.site‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ γ.length * K + K := add_le_add h3 h4
      _ = ((b :: γ).length : ℝ) * K := by rw [List.length_cons]; push_cast; ring

/-- **The divergence of the curvature from the differences of the second order.** -/
theorem norm_hessLin_oneC_le_of_differences (hG : G.LieInput) {a : ℂ} (ha : a ≠ 0) {A : Form1 N n} {m : ℝ} (h : ∀ ν x μ ρ, ‖A ν (x + unit n μ + unit n ρ) - A ν (x + unit n μ) - A ν (x + unit n ρ) + A ν x‖ ≤ m) (μ : Fin 4) (x : Site n) :
    ‖hessLin a hG ha RelativeAverage.oneC A μ x‖ ≤ 8 * ‖a‖⁻¹ ^ 2 * m := by
  have hm : 0 ≤ m := (norm_nonneg _).trans (h 0 0 0 0)
  rw [hessLin_oneC hG ha, Ds2]
  refine (norm_sum_le_of_le (n := fun _ ↦ 2 * ‖a‖⁻¹ ^ 2 * m) _ fun ν _ ↦ ?_).trans_eq ?_
  · split_ifs with hν
    · have e : Dbw a RelativeAverage.oneC ν (D1 a RelativeAverage.oneC A ν μ) x =
          (a⁻¹ * a⁻¹) • (A ν (x - unit n ν + unit n ν + unit n μ) - A ν (x - unit n ν + unit n ν) - A ν (x - unit n ν + unit n μ) + A ν (x - unit n ν)) -
            (a⁻¹ * a⁻¹) • (A μ (x - unit n ν + unit n ν + unit n ν) - A μ (x - unit n ν + unit n ν) - A μ (x - unit n ν + unit n ν) + A μ (x - unit n ν)) := by
        have hval : (RelativeAverage.oneC : Config N n).val ⟨x, ν, false⟩ = 1 := by simp [Config.val, RelativeAverage.oneC]
        rw [Dbw, hval, Ad_one, D1_oneC, D1_oneC, sub_add_cancel]
        module
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans_eq (by ring : ‖a‖⁻¹ ^ 2 * m + ‖a‖⁻¹ ^ 2 * m = _))
      all_goals
        rw [norm_smul, norm_mul, norm_inv, ← sq]
        exact mul_le_mul_of_nonneg_left (h _ _ _ _) (by positivity)
    · rw [norm_zero]
      positivity
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- The divergence of the curvature vanishes where the curvature is constant. -/
theorem hessLin_oneC_eq_zero (hG : G.LieInput) {a : ℂ} (ha : a ≠ 0) {A : Form1 N n} {μ : Fin 4} {x : Site n} (h : ∀ ν, D1 a RelativeAverage.oneC A ν μ (x - unit n ν) = D1 a RelativeAverage.oneC A ν μ x) :
    hessLin a hG ha RelativeAverage.oneC A μ x = 0 := by
  rw [hessLin_oneC hG ha, Ds2]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  split_ifs with hν
  · have hval : (RelativeAverage.oneC : Config N n).val ⟨x, ν, false⟩ = 1 := by simp [Config.val, RelativeAverage.oneC]
    rw [Dbw, hval, Ad_one, h, sub_self, smul_zero]
  · rfl

end Field

/-- **The norm of a field on a set from the bounds of its differences.** -/
theorem xNormF_le_of_differences {S : SeqDom} (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {A : Form1 N (SequenceAverages.N0 S)} {m₀ m₁ m₂ K : ℝ} (h₀ : ∀ ν x, ‖A ν x‖ ≤ m₀) (h₁ : ∀ ν x μ, ‖A ν (x + unit _ μ) - A ν x‖ ≤ m₁)
    (h₂ : ∀ ν x μ ρ, ‖A ν (x + unit _ μ + unit _ ρ) - A ν (x + unit _ μ) - A ν (x + unit _ ρ) + A ν x‖ ≤ m₂)
    (hK₀ : sp S.L S.k j * m₀ ≤ K) (hK₁ : sp S.L S.k j ^ 2 * ((a0 S)⁻¹ * m₁) ≤ K) (hK₂ : sp S.L S.k j ^ 2 * ((S.L : ℝ) ^ j * ((a0 S)⁻¹ * m₂)) ≤ K) : xNormF S X j β A ≤ K := by
  have hsp0 : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have ha : 0 < a0 S := a0_pos S
  have hna : ‖(aC S)⁻¹‖ = (a0 S)⁻¹ := by rw [norm_inv, WalkFamilies.norm_aC]
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (h₀ 0 0)
  have hm₁ : 0 ≤ m₁ := (norm_nonneg _).trans (h₁ 0 0 0)
  have hm₂ : 0 ≤ m₂ := (norm_nonneg _).trans (h₂ 0 0 0 0)
  have hK : 0 ≤ K := (mul_nonneg hsp0.le hm₀).trans hK₀
  have hD : ∀ (q : Fin 4 × Fin 4) x, Transports.gradU (aC S) (fun _ _ ↦ 1) A q x = (aC S)⁻¹ • (A q.2 (x + unit _ q.1) - A q.2 x) := fun q x ↦ by
    rw [Transports.gradU, Dfw, Ad_one]
  refine max_le (max_le ?_ ?_) ?_
  · rw [← le_div_iff₀' hsp0]
    refine (supOn_le_iff (by positivity)).2 fun q _ ↦ ?_
    rw [le_div_iff₀' hsp0]
    exact (mul_le_mul_of_nonneg_left (h₀ _ _) hsp0.le).trans hK₀
  · rw [← le_div_iff₀' (pow_pos hsp0 2)]
    refine (supOn_le_iff (by positivity)).2 fun q _ ↦ ?_
    rw [le_div_iff₀' (pow_pos hsp0 2), hD, norm_smul, hna]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₁ _ _ _) (by positivity)) (by positivity)).trans hK₁
  rw [← le_div_iff₀' (pow_pos hsp0 2)]
  refine (holderNormOn_le_iff (by positivity)).2 fun q x x' γ _ hne hd hγ ↦ ?_
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have hd0 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast d1_pos hne
  have ht : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := div_pos hd0 hL
  have ht1 : (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j ≤ 1 := (div_le_one hL).2 (by exact_mod_cast hd)
  have hhol : Ad (Config.hol (fun _ _ ↦ 1 : Config N (SequenceAverages.N0 S)) γ) (Transports.gradU (aC S) (fun _ _ ↦ 1) A q x') = Transports.gradU (aC S) (fun _ _ ↦ 1) A q x' := by
    rw [show Config.hol (fun _ _ ↦ 1 : Config N (SequenceAverages.N0 S)) γ = 1 from RelativeAverage.hol_oneC γ, Ad_one]
  have h4 : ‖Transports.gradU (aC S) (fun _ _ ↦ 1) A q x' - Transports.gradU (aC S) (fun _ _ ↦ 1) A q x‖ ≤ Blocks.d1 x x' * ((a0 S)⁻¹ * m₂) := by
    obtain ⟨h5, h6, h7⟩ := hγ
    have h8 := norm_sub_le_of_isPath (g := Transports.gradU (aC S) (fun _ _ ↦ 1) A q) (K := (a0 S)⁻¹ * m₂) (fun y ρ ↦ ?_) γ x h5
    · rwa [h6, h7] at h8
    · rw [hD, hD, ← smul_sub, norm_smul, hna]
      refine mul_le_mul_of_nonneg_left ((le_of_eq (congrArg _ ?_)).trans (h₂ q.2 y q.1 ρ)) (by positivity)
      rw [add_right_comm y (unit _ q.1) (unit _ ρ)]
      abel
  rw [hhol, le_div_iff₀' (pow_pos hsp0 2)]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hK₂
  calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Transports.gradU (aC S) (fun _ _ ↦ 1) A q x' - Transports.gradU (aC S) (fun _ _ ↦ 1) A q x‖
      ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-1 : ℝ) * (Blocks.d1 x x' * ((a0 S)⁻¹ * m₂)) := mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith only [hβ1])) h4 (norm_nonneg _) (Real.rpow_nonneg ht.le _)
    _ = (S.L : ℝ) ^ j * ((a0 S)⁻¹ * m₂) := by
      rw [Real.rpow_neg_one]
      field_simp

end CoreLean.WilsonLoop

end
