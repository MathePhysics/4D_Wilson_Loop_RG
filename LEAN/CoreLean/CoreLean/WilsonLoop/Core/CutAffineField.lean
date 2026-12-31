module

public import CoreLean.PartitionTorus
public import CoreLean.PolTorusWard
public import CoreLean.WilsonLoop.Core.BondCurvature
public import CoreLean.WilsonLoop.Core.BondDivergence
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.LevelAverage
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.SecondDifference

/-!
# The affine field of a cell, cut off

The step "The data of the affine field" of the proof of Core `lem:cell-energy`
(`Continuum Limit Drafts/BALABAN_CORE.tex`) takes the field `L^F` of constant curvature near a cell
and multiplies it by a cutoff `χ` which is `1` near the centre `c` and `0` in the outer half of the
torus.  This file constructs `χL^F` on a torus of side `n` in the units of the lattice, with values
in a normed space, and gives what the proof uses of it: the size, the differences, the current
`∂^*∂(χL^F)`, which is small and vanishes near `c`, and the averages, which are affine near `c`.

## Main definitions

* `cutAffineField`: the field `χL^F`.
* `affineField`: the field `L^F`.

## Main statements

* `cutAffineField_apply_of_le`, `cutAffineField_eq_affineField`: near `c`
  it is the field `L^F`, `constCurvatureForm`.
* `smul_map_affineField`, `affineField_add_unit`: the field `L^F` and its differences.
* `norm_cutAffineField_le`, `exists_norm_cutAffineField_sub_le`: its size and its differences.
* `exists_norm_bondDivergence_bondCurvature_cutAffineField_le`: the current is at most `C |F| / n`,
  and `0` near `c`.
* `levelAverage_cutAffineField_add`: the averages are affine near `c`, with the slope `½ L^p F`.
* `norm_levelAverage_le`: the averages of a field are at most its size.

## Implementation notes

* The cutoff is the product of the profiles of `lem:partition-of-unity` in the four coordinates
  about `c`, equal to `1` for `|x - c|_∞ ≤ n/8` and to `0` for `|x - c|_∞ ≥ n/4`; the Core has the
  cubes of the sides `n/4` and `n/3`.  The proof only uses that both are fractions of the torus.
* The differences are taken on `ℤ⁴`, where the affine form has no seam, and read on the torus by the
  representatives of the coordinates.

## References

* Core `lem:cell-energy`, the proof, "The data of the affine field" and "The fine field".
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Finset PartitionUnity LatticePaths
open Polarisation (nc nc_add_single two_nc_mem)

/-! ### The cutoff on `ℝ⁴` -/

private theorem phi_eq_phi_one_smul (s : ℝ) (y : Fin 4 → ℝ) : phi s 0 y = phi 1 0 (s⁻¹ • y) := by
  simp [phi, div_eq_inv_mul]

private theorem exists_abs_phi_sub_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s →
    (∀ y a, |phi s 0 (y + a) - phi s 0 y| ≤ K / s * ‖a‖) ∧
      ∀ y a b, |phi s 0 (y + a + b) - phi s 0 (y + a) - phi s 0 (y + b) + phi s 0 y| ≤
        K / s ^ 2 * ‖a‖ * ‖b‖ := by
  have hf : ContDiff ℝ 2 (phi 1 0) := contDiff_prod fun i _ ↦ by
    have h : ContDiff ℝ 2 fun y : Fin 4 → ℝ ↦ (y i - (0 : Fin 4 → ℝ) i) / 1 := by fun_prop
    exact (contDiff_prof 2).comp h
  have hs : HasCompactSupport (phi 1 0) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 4 → ℝ) 1) fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, not_forall] at hy
    obtain ⟨i, hi⟩ := hy
    refine prod_eq_zero (mem_univ i) (prof_eq_zero ?_)
    simp only [Pi.zero_apply, sub_zero, div_one]
    linarith [not_le.1 hi, Real.norm_eq_abs (y i)]
  obtain ⟨K₁, hK₁⟩ := hf.lipschitzWith_of_hasCompactSupport hs two_ne_zero
  obtain ⟨K₂, hK₂, h₂⟩ := hf.exists_norm_secondDiff_le_of_hasCompactSupport hs
  refine ⟨K₁ + K₂, by positivity, fun s hs ↦ ⟨fun y a ↦ ?_, fun y a b ↦ ?_⟩⟩
  · have h := hK₁.norm_sub_le (s⁻¹ • (y + a)) (s⁻¹ • y)
    rw [← smul_sub, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hs.le] at h
    rw [phi_eq_phi_one_smul, phi_eq_phi_one_smul s y]
    refine h.trans ?_
    rw [← mul_assoc, ← div_eq_mul_inv]
    gcongr
    linarith
  · have h := h₂ (s⁻¹ • y) (s⁻¹ • a) (s⁻¹ • b)
    simp only [← smul_add, ← phi_eq_phi_one_smul, norm_smul, norm_inv,
      Real.norm_of_nonneg hs.le] at h
    refine h.trans ?_
    rw [show K₂ * (s⁻¹ * ‖a‖) * (s⁻¹ * ‖b‖) = K₂ / s ^ 2 * ‖a‖ * ‖b‖ by field_simp]
    gcongr
    linarith [K₁.coe_nonneg]

private theorem phi_mem_Icc (s : ℝ) (y : Fin 4 → ℝ) : phi s 0 y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun _ _ ↦ prof_nonneg _,
    Finset.prod_le_one₀ (fun _ _ ↦ prof_nonneg _) fun _ _ ↦ prof_le_one _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The affine field on `ℤ⁴`, cut off -/

/-- The affine form `½ ∑_κ (m + o)_κ F_κ` on `ℤ⁴`. -/
private def affineZ (o : Fin 4 → ℤ) (v : Fin 4 → E) (m : Fin 4 → ℤ) : E :=
  (2 : ℝ)⁻¹ • ∑ κ, ((m κ + o κ : ℤ) : ℝ) • v κ

private theorem affineZ_add (o : Fin 4 → ℤ) (v : Fin 4 → E) (m w : Fin 4 → ℤ) :
    affineZ o v (m + w) = affineZ o v m + (2 : ℝ)⁻¹ • ∑ κ, (w κ : ℝ) • v κ := by
  rw [affineZ, affineZ, ← smul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun κ _ ↦ ?_
  rw [← add_smul]
  congr 1
  push_cast [Pi.add_apply]
  ring

private theorem affineZ_add_single (o : Fin 4 → ℤ) (v : Fin 4 → E) (m : Fin 4 → ℤ) (μ : Fin 4) :
    affineZ o v (m + Pi.single μ 1) = affineZ o v m + (2 : ℝ)⁻¹ • v μ := by
  rw [affineZ_add, sum_eq_single μ (fun κ _ hκ ↦ by simp [hκ]) (by simp)]
  simp

private theorem norm_affineZ_le {o : Fin 4 → ℤ} {v : Fin 4 → E} {m : Fin 4 → ℤ} {f R : ℝ}
    (hv : ∀ κ, ‖v κ‖ ≤ f) (hm : ∀ κ, |((m κ + o κ : ℤ) : ℝ)| ≤ R) :
    ‖affineZ o v m‖ ≤ 2 * R * f := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (hm 0)
  have h : ‖∑ κ, ((m κ + o κ : ℤ) : ℝ) • v κ‖ ≤ ∑ _κ : Fin 4, R * f :=
    norm_sum_le_of_le _ fun κ _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hm κ) (hv κ) (norm_nonneg _) hR
  rw [affineZ, norm_smul, norm_inv, Real.norm_two]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith

/-- The affine form on `ℤ⁴` times the cutoff of the side `s`. -/
private def cutZ (s : ℝ) (o : Fin 4 → ℤ) (v : Fin 4 → E) (m : Fin 4 → ℤ) : E :=
  phi s 0 (fun i ↦ (m i : ℝ)) • affineZ o v m

private theorem cutZ_eq {s : ℝ} (hs : 0 < s) {o : Fin 4 → ℤ} {v : Fin 4 → E} {m : Fin 4 → ℤ}
    (hm : ∀ i, 3 * |(m i : ℝ)| ≤ s) : cutZ s o v m = affineZ o v m := by
  have h : phi s 0 (fun i ↦ (m i : ℝ)) = 1 := prod_eq_one fun i _ ↦ prof_eq_one <| by
    rw [Pi.zero_apply, sub_zero, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith [hm i]
  rw [cutZ, h, one_smul]

private theorem phi_eq_zero {s : ℝ} (hs : 0 < s) {m : Fin 4 → ℤ} {i : Fin 4}
    (hm : 2 * s ≤ 3 * |(m i : ℝ)|) : phi s 0 (fun i ↦ (m i : ℝ)) = 0 :=
  prod_eq_zero (mem_univ i) <| prof_eq_zero <| by
    rw [Pi.zero_apply, sub_zero, abs_div, abs_of_pos hs, le_div_iff₀ hs]
    linarith

private theorem cutZ_eq_zero {s : ℝ} (hs : 0 < s) (o : Fin 4 → ℤ) (v : Fin 4 → E)
    {m : Fin 4 → ℤ} {i : Fin 4} (hm : 2 * s ≤ 3 * |(m i : ℝ)|) : cutZ s o v m = 0 := by
  rw [cutZ, phi_eq_zero hs hm, zero_smul]

private theorem cast_add_single (m : Fin 4 → ℤ) (μ : Fin 4) :
    (fun i ↦ (((m + Pi.single μ 1 : Fin 4 → ℤ) i : ℤ) : ℝ)) =
      (fun i ↦ (m i : ℝ)) + Pi.single μ (1 : ℝ) := by
  funext i
  by_cases h : i = μ
  · subst h; simp
  · simp [h]

private theorem abs_add_single_sub_le (m : Fin 4 → ℤ) (μ i : Fin 4) :
    |((m + Pi.single μ 1 : Fin 4 → ℤ) i : ℝ) - m i| ≤ 1 := by
  by_cases h : i = μ
  · subst h; simp
  · simp [h]

/-- The differences and the second differences of the cut affine form on `ℤ⁴`. -/
private theorem exists_norm_cutZ_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℝ), 16 ≤ n →
    ∀ (o : Fin 4 → ℤ) (v : Fin 4 → E) (f : ℝ), (∀ κ, |(o κ : ℝ)| ≤ n / 8) → (∀ κ, ‖v κ‖ ≤ f) →
      (∀ m μ, ‖cutZ (3 * n / 8) o v (m + Pi.single μ 1) - cutZ (3 * n / 8) o v m‖ ≤ C * f) ∧
      ∀ m μ ν, ‖cutZ (3 * n / 8) o v (m + Pi.single μ 1 + Pi.single ν 1) -
        cutZ (3 * n / 8) o v (m + Pi.single μ 1) - cutZ (3 * n / 8) o v (m + Pi.single ν 1) +
          cutZ (3 * n / 8) o v m‖ ≤ C * f / n := by
  obtain ⟨K, hK, H⟩ := exists_abs_phi_sub_le
  refine ⟨10 * K + 1, by positivity, fun n hn o v f ho hv ↦ ?_⟩
  have hs : 0 < 3 * n / 8 := by positivity
  have hf : 0 ≤ f := (norm_nonneg _).trans (hv 0)
  obtain ⟨h₁, h₂⟩ := H _ hs
  have h1 (μ : Fin 4) : ‖(Pi.single μ (1 : ℝ) : Fin 4 → ℝ)‖ = 1 := by
    rw [Pi.norm_single, norm_one]
  set φ : (Fin 4 → ℤ) → ℝ := fun m ↦ phi (3 * n / 8) 0 fun i ↦ (m i : ℝ) with hφ
  have hv' (μ) : ‖(2 : ℝ)⁻¹ • v μ‖ ≤ f / 2 := by
    rw [norm_smul, norm_inv, Real.norm_two]
    linarith [hv μ]
  -- the affine form where one of the values of the cutoff is not zero
  have hV {m : Fin 4 → ℤ} (hm : ∀ i, |(m i : ℝ)| ≤ n / 4 + 2) : ‖affineZ o v m‖ ≤ n * f := by
    refine (norm_affineZ_le (R := n / 2) hv fun κ ↦ ?_).trans_eq (by ring)
    push_cast
    linarith [abs_add_le (m κ : ℝ) (o κ), hm κ, ho κ]
  have hd (m μ) : |φ (m + Pi.single μ 1) - φ m| ≤ K / (3 * n / 8) := by
    simp only [hφ, cast_add_single]
    simpa [h1] using h₁ (fun i ↦ (m i : ℝ)) (Pi.single μ 1)
  refine ⟨fun m μ ↦ ?_, fun m μ ν ↦ ?_⟩
  · by_cases hm : ∀ i, |(m i : ℝ)| ≤ n / 4 + 2
    · have e : cutZ (3 * n / 8) o v (m + Pi.single μ 1) - cutZ (3 * n / 8) o v m =
          (φ (m + Pi.single μ 1) - φ m) • affineZ o v m +
            φ (m + Pi.single μ 1) • (2 : ℝ)⁻¹ • v μ := by
        rw [cutZ, cutZ, affineZ_add_single]
        module
      rw [e]
      have hφ1 : ‖φ (m + Pi.single μ 1)‖ ≤ 1 := by
        obtain ⟨h₀, h₁⟩ := phi_mem_Icc (3 * n / 8) fun i ↦ ((m + Pi.single μ 1 : Fin 4 → ℤ) i : ℝ)
        rw [Real.norm_of_nonneg h₀]
        exact h₁
      calc _ ≤ K / (3 * n / 8) * (n * f) + 1 * (f / 2) := by
            refine norm_add_le_of_le ?_ ?_
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (hd m μ) (hV hm) (norm_nonneg _) (by positivity)
            · rw [norm_smul]
              exact mul_le_mul hφ1 (hv' μ) (norm_nonneg _) zero_le_one
        _ = 8 / 3 * K * f + f / 2 := by field_simp
        _ ≤ _ := by nlinarith [mul_nonneg hK hf]
    · obtain ⟨i, hi⟩ := not_forall.1 hm
      have h := abs_sub_abs_le_abs_sub (m i : ℝ) ((m + Pi.single μ 1 : Fin 4 → ℤ) i)
      rw [abs_sub_comm] at h
      have h' := abs_add_single_sub_le m μ i
      rw [cutZ_eq_zero hs o v (i := i) (by linarith), cutZ_eq_zero hs o v (i := i) (by linarith),
        sub_zero, norm_zero]
      positivity
  · by_cases hm : ∀ i, |(m i : ℝ)| ≤ n / 4 + 2
    · have e : cutZ (3 * n / 8) o v (m + Pi.single μ 1 + Pi.single ν 1) -
          cutZ (3 * n / 8) o v (m + Pi.single μ 1) - cutZ (3 * n / 8) o v (m + Pi.single ν 1) +
            cutZ (3 * n / 8) o v m =
          (φ (m + Pi.single μ 1 + Pi.single ν 1) - φ (m + Pi.single μ 1) -
            φ (m + Pi.single ν 1) + φ m) • affineZ o v m +
          (φ (m + Pi.single μ 1 + Pi.single ν 1) - φ (m + Pi.single μ 1)) • (2 : ℝ)⁻¹ • v μ +
          (φ (m + Pi.single ν 1 + Pi.single μ 1) - φ (m + Pi.single ν 1)) • (2 : ℝ)⁻¹ • v ν := by
        rw [add_right_comm m (Pi.single ν 1)]
        simp only [cutZ, affineZ_add_single]
        module
      rw [e]
      have h₂' : |φ (m + Pi.single μ 1 + Pi.single ν 1) - φ (m + Pi.single μ 1) -
          φ (m + Pi.single ν 1) + φ m| ≤ K / (3 * n / 8) ^ 2 := by
        simp only [hφ, cast_add_single]
        simpa [h1] using h₂ (fun i ↦ (m i : ℝ)) (Pi.single μ 1) (Pi.single ν 1)
      have h₃ (m' : Fin 4 → ℤ) (μ ν) :
          ‖(φ (m' + Pi.single μ 1) - φ m') • (2 : ℝ)⁻¹ • v ν‖ ≤ K / (3 * n / 8) * (f / 2) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hd m' μ) (hv' ν) (norm_nonneg _) (by positivity)
      calc _ ≤ K / (3 * n / 8) ^ 2 * (n * f) + K / (3 * n / 8) * (f / 2) +
              K / (3 * n / 8) * (f / 2) := by
            refine norm_add_le_of_le (norm_add_le_of_le ?_ (h₃ _ _ _)) (h₃ _ _ _)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul h₂' (hV hm) (norm_nonneg _) (by positivity)
        _ = 88 / 9 * K * f / n := by field_simp; ring
        _ ≤ _ := by
          gcongr
          linarith
    · obtain ⟨i, hi⟩ := not_forall.1 hm
      have key (m' : Fin 4 → ℤ) (μ) :
          |(m' i : ℝ)| ≤ |((m' + Pi.single μ 1 : Fin 4 → ℤ) i : ℝ)| + 1 := by
        have h := abs_sub_abs_le_abs_sub (m' i : ℝ) ((m' + Pi.single μ 1 : Fin 4 → ℤ) i)
        rw [abs_sub_comm] at h
        linarith [abs_add_single_sub_le m' μ i]
      have k₁ := key m μ
      have k₂ := key m ν
      have k₃ := key (m + Pi.single μ 1) ν
      rw [cutZ_eq_zero hs o v (i := i) (by linarith), cutZ_eq_zero hs o v (i := i) (by linarith),
        cutZ_eq_zero hs o v (i := i) (by linarith), cutZ_eq_zero hs o v (i := i) (by linarith)]
      simp only [sub_zero, add_zero, norm_zero]
      positivity

/-! ### The cut affine field on the torus -/

variable {n : ℕ} [NeZero n]

omit [NormedSpace ℝ E] in
/-- A function on `ℤ⁴` which vanishes near the seam of the torus is read there without a jump. -/
private theorem comp_nc_add_single (hn : Even n) {g : (Fin 4 → ℤ) → E}
    (hg : ∀ m i, (n : ℤ) ≤ 2 * |m i| + 2 → g m = 0) (x : Site n) (μ : Fin 4) :
    g (nc (x + Pi.single μ 1)) = g (nc x + Pi.single μ 1) := by
  by_cases h : nc x μ * 2 = n
  · have h₁ : (n : ℤ) ≤ 2 * |nc (x + Pi.single μ 1) μ| + 2 := by
      have h₂ := Blocks.cd_add_le ((x + Pi.single μ 1 : Site n) μ) (-1)
      have h₃ := Blocks.cd_intCast_le (N := n) (-1)
      have h₄ : (x + Pi.single μ 1 : Site n) μ + -1 = x μ := by simp
      have h₅ : ((-1 : ℤ) : ZMod n) = -1 := by push_cast; rfl
      rw [h₄] at h₂
      rw [h₅] at h₃
      simp only [Blocks.cd] at h₂ h₃
      simp only [nc, Int.abs_eq_natAbs] at h ⊢
      omega
    have h₂ : (n : ℤ) ≤ 2 * |(nc x + Pi.single μ 1 : Fin 4 → ℤ) μ| + 2 := by
      have : 0 ≤ nc x μ := by omega
      rw [Pi.add_apply, Pi.single_eq_same, abs_of_nonneg (by omega)]
      omega
    rw [hg _ μ h₁, hg _ μ h₂]
  · rw [nc_add_single hn x μ h]

omit [NormedSpace ℝ E] in
private theorem comp_nc_add_single_add_single (hn : Even n) (hn₁ : 16 ≤ n)
    {g : (Fin 4 → ℤ) → E} (hg : ∀ m i, (n : ℤ) ≤ 4 * |m i| → g m = 0) (x : Site n) (μ ν : Fin 4) :
    g (nc (x + Pi.single μ 1 + Pi.single ν 1)) = g (nc x + Pi.single μ 1 + Pi.single ν 1) := by
  let g' : (Fin 4 → ℤ) → E := fun m ↦ g (m + Pi.single ν 1)
  have h : ∀ m i, (n : ℤ) ≤ 2 * |m i| + 2 → g' m = 0 := fun m i h ↦ hg _ i <| by
    have h₁ : |(m + Pi.single ν 1 : Fin 4 → ℤ) i - m i| ≤ 1 := by
      exact_mod_cast abs_add_single_sub_le m ν i
    rw [Int.abs_eq_natAbs] at h h₁ ⊢
    omega
  exact (comp_nc_add_single hn (fun m i h ↦ hg m i (by omega)) _ ν).trans
    (comp_nc_add_single (g := g') hn h x μ)

/-- **The affine field of constant curvature about a site, cut off** (Core `lem:cell-energy`, the
proof, "The data of the affine field"), in the units of the lattice: with the coordinates
`m = nc (x - c)` about the site `c`, the field `χ(x) ½ ∑_κ (m + o)_κ F_{κμ}`, where the cutoff `χ`
is `1` for `|m|_∞ ≤ n/8` and `0` for `|m|_∞ ≥ n/4`.  With `o = nc (c - x₀)` it is `χ L^F` for the
affine field about `x₀`. -/
def cutAffineField (c : Site n) (o : Fin 4 → ℤ) (F : Fin 4 → Fin 4 → E) (b : Fin 4 × Site n) : E :=
  phi (3 * n / 8) 0 (fun i ↦ (nc (b.2 - c) i : ℝ)) •
    (2 : ℝ)⁻¹ • ∑ κ, ((nc (b.2 - c) κ + o κ : ℤ) : ℝ) • F κ b.1

variable {c : Site n} {o : Fin 4 → ℤ} {F : Fin 4 → Fin 4 → E}

omit [NeZero n] in
private theorem cutAffineField_eq_cutZ (μ : Fin 4) (x : Site n) :
    cutAffineField c o F (μ, x) = cutZ (3 * n / 8) o (F · μ) (nc (x - c)) :=
  rfl

/-- Near `c` the cut field is the affine field. -/
theorem cutAffineField_apply_of_le {μ : Fin 4} {x : Site n} (hx : ∀ i, 8 * |nc (x - c) i| ≤ n) :
    cutAffineField c o F (μ, x) =
      (2 : ℝ)⁻¹ • ∑ κ, ((nc (x - c) κ + o κ : ℤ) : ℝ) • F κ μ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  refine cutZ_eq (by positivity) fun i ↦ ?_
  have h : (8 : ℝ) * |(nc (x - c) i : ℝ)| ≤ n := by exact_mod_cast hx i
  linarith

/-- The cut field at the site with the offset `m` from `c`. -/
theorem cutAffineField_ofs {μ : Fin 4} {m : Fin 4 → ℤ} (hm : ∀ i, 8 * |m i| ≤ n) :
    cutAffineField c o F (μ, ofs c m) = (2 : ℝ)⁻¹ • ∑ κ, ((m κ + o κ : ℤ) : ℝ) • F κ μ := by
  have hn := NeZero.pos n
  have h : nc (ofs c m - c) = m := by
    funext i
    simp only [nc, ofs, add_sub_cancel_left]
    have := hm i
    rw [Int.abs_eq_natAbs] at this
    exact Blocks.valMinAbs_intCast (by omega) (by omega)
  rw [cutAffineField_apply_of_le (by rwa [h]), h]

/-- The cut field is at most `n |F|`. -/
theorem norm_cutAffineField_le {f : ℝ} (ho : ∀ κ, 8 * |o κ| ≤ n) (hF : ∀ κ μ, ‖F κ μ‖ ≤ f)
    (b : Fin 4 × Site n) : ‖cutAffineField c o F b‖ ≤ n * f := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  obtain ⟨μ, x⟩ := b
  rw [cutAffineField_eq_cutZ]
  by_cases h : ∀ i, 4 * |(nc (x - c) i : ℝ)| < n
  · obtain ⟨h₀, h₁⟩ := phi_mem_Icc (3 * n / 8) fun i ↦ (nc (x - c) i : ℝ)
    rw [cutZ, norm_smul, Real.norm_of_nonneg h₀]
    refine (mul_le_of_le_one_left (norm_nonneg _) h₁).trans ?_
    refine (norm_affineZ_le (R := n / 2) (hF · μ) fun κ ↦ ?_).trans_eq (by ring)
    have h₂ : (8 : ℝ) * |(o κ : ℝ)| ≤ n := by exact_mod_cast ho κ
    push_cast
    linarith [abs_add_le (nc (x - c) κ : ℝ) (o κ), h κ]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [cutZ_eq_zero (by positivity) _ _ (i := i) (by linarith), norm_zero]
    positivity

variable (E) in
/-- **The differences of the cut affine field**: the first differences are at most `C |F|`, the
second differences at most `C |F| / n`, and the second differences vanish near `c`, where the field
is affine. -/
theorem exists_norm_cutAffineField_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n], Even n →
    16 ≤ n → ∀ (c : Site n) (o : Fin 4 → ℤ) (F : Fin 4 → Fin 4 → E) (f : ℝ),
      (∀ κ, 8 * |o κ| ≤ n) → (∀ κ μ, ‖F κ μ‖ ≤ f) → ∀ (κ μ ν : Fin 4) (x : Site n),
        ‖cutAffineField c o F (κ, x + unit n μ) - cutAffineField c o F (κ, x)‖ ≤ C * f ∧
        ‖cutAffineField c o F (κ, x + unit n μ + unit n ν) -
          cutAffineField c o F (κ, x + unit n μ) - cutAffineField c o F (κ, x + unit n ν) +
            cutAffineField c o F (κ, x)‖ ≤ C * f / n ∧
        ((∀ i, 8 * |nc (x - c) i| + 16 ≤ n) →
          cutAffineField c o F (κ, x + unit n μ + unit n ν) -
            cutAffineField c o F (κ, x + unit n μ) - cutAffineField c o F (κ, x + unit n ν) +
              cutAffineField c o F (κ, x) = 0) := by
  obtain ⟨C, hC, H⟩ := exists_norm_cutZ_sub_le (E := E)
  refine ⟨C, hC, fun n _ hn hn₁ c o F f ho hF κ μ ν x ↦ ?_⟩
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hs : 0 < 3 * (n : ℝ) / 8 := by positivity
  obtain ⟨h₁, h₂⟩ := H n hn' o (F · κ) f (fun i ↦ by
    have h : (8 : ℝ) * |(o i : ℝ)| ≤ n := by exact_mod_cast ho i
    linarith) (hF · κ)
  set g := cutZ (3 * n / 8) o (F · κ) with hg
  -- the function on `ℤ⁴` and its translates vanish near the seam
  have hg₀ (m : Fin 4 → ℤ) (i) (h : (n : ℤ) ≤ 4 * |m i|) : g m = 0 := by
    have h' : (n : ℝ) ≤ 4 * |(m i : ℝ)| := by exact_mod_cast h
    exact cutZ_eq_zero hs _ _ (i := i) (by linarith)
  have hn₂ : (16 : ℤ) ≤ n := by exact_mod_cast hn₁
  have e₁ (y : Site n) (μ) : g (nc (y + Pi.single μ 1)) = g (nc y + Pi.single μ 1) :=
    comp_nc_add_single hn (fun m i h ↦ hg₀ m i (by omega)) y μ
  have e₂ (y : Site n) : g (nc (y + Pi.single μ 1 + Pi.single ν 1)) =
      g (nc y + Pi.single μ 1 + Pi.single ν 1) :=
    comp_nc_add_single_add_single hn hn₁ hg₀ y μ ν
  have hx (y e : Site n) : y + e - c = y - c + e := add_sub_right_comm y e c
  have a₀ : cutAffineField c o F (κ, x) = g (nc (x - c)) := rfl
  have a₁ (μ) : cutAffineField c o F (κ, x + unit n μ) = g (nc (x - c) + Pi.single μ 1) := by
    rw [cutAffineField_eq_cutZ, hx]
    exact e₁ _ _
  have a₂ : cutAffineField c o F (κ, x + unit n μ + unit n ν) =
      g (nc (x - c) + Pi.single μ 1 + Pi.single ν 1) := by
    rw [cutAffineField_eq_cutZ, hx, hx]
    exact e₂ _
  rw [a₂, a₁, a₁, a₀]
  refine ⟨h₁ _ _, h₂ _ _ _, fun h ↦ ?_⟩
  have hz (m : Fin 4 → ℤ) (hm : ∀ i, |m i - nc (x - c) i| ≤ 2) : g m = affineZ o (F · κ) m := by
    refine cutZ_eq hs fun i ↦ ?_
    have h₃ : 8 * |m i| ≤ n := by
      have := abs_sub_abs_le_abs_sub (m i) (nc (x - c) i)
      have := h i
      have := hm i
      omega
    have h₄ : (8 : ℝ) * |(m i : ℝ)| ≤ n := by exact_mod_cast h₃
    linarith
  have h₁ (μ i : Fin 4) : (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i = 0 ∨
      (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i = 1 := by
    by_cases h : i = μ
    · subst h; simp
    · simp [h]
  rw [hz _ fun i ↦ ?_, hz _ fun i ↦ ?_, hz _ fun i ↦ ?_, hz _ fun i ↦ ?_]
  · simp only [affineZ_add_single]
    abel
  · simp
  · rw [Pi.add_apply, add_sub_cancel_left, abs_le]
    rcases h₁ ν i with h | h <;> rw [h] <;> omega
  · rw [Pi.add_apply, add_sub_cancel_left, abs_le]
    rcases h₁ μ i with h | h <;> rw [h] <;> omega
  · rw [Pi.add_apply, Pi.add_apply, add_assoc, add_sub_cancel_left, abs_le]
    rcases h₁ ν i with h | h <;> rcases h₁ μ i with h' | h' <;> rw [h, h'] <;> omega

variable (E) in
/-- **The current of the cut affine field**: `∂^*∂(χL^F)` is at most `C |F| / n` and vanishes near
`c`, since the curvature of `L^F` is constant (Core `lem:cell-energy`, the proof, "The fine
field"). -/
theorem exists_norm_bondDivergence_bondCurvature_cutAffineField_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) [NeZero n], Even n → 16 ≤ n →
      ∀ (c : Site n) (o : Fin 4 → ℤ) (F : Fin 4 → Fin 4 → E) (f : ℝ),
        (∀ κ, 8 * |o κ| ≤ n) → (∀ κ μ, ‖F κ μ‖ ≤ f) → ∀ (μ : Fin 4) (x : Site n),
          ‖bondDivergence E (fun b ↦ bondCurvature (cutAffineField c o F) b.1 μ b.2) x‖ ≤
            C * f / n ∧
          ((∀ i, 8 * |nc (x - c) i| + 24 ≤ n) →
            bondDivergence E (fun b ↦ bondCurvature (cutAffineField c o F) b.1 μ b.2) x = 0) := by
  obtain ⟨C, hC, H⟩ := exists_norm_cutAffineField_sub_le E
  refine ⟨8 * C, by positivity, fun n _ hn hn₁ c o F f ho hF μ x ↦ ?_⟩
  have h := H n hn hn₁ c o F f ho hF
  set A := cutAffineField c o F
  let D (κ μ ν : Fin 4) (y : Site n) : E :=
    A (κ, y + unit n μ + unit n ν) - A (κ, y + unit n μ) - A (κ, y + unit n ν) + A (κ, y)
  have e : bondDivergence E (fun b ↦ bondCurvature A b.1 μ b.2) x =
      ∑ ν, (D ν ν μ (x - unit n ν) - D μ ν ν (x - unit n ν)) := by
    rw [bondDivergence_apply]
    refine sum_congr rfl fun ν _ ↦ ?_
    simp only [bondCurvature_apply, D, unit, sub_add_cancel]
    abel
  rw [e]
  refine ⟨?_, fun hx ↦ Finset.sum_eq_zero fun ν _ ↦ ?_⟩
  · refine (norm_sum_le_of_le _ (n := fun _ ↦ 2 * (C * f / n)) fun ν _ ↦ ?_).trans_eq ?_
    · exact (norm_sub_le_of_le (h _ _ _ _).2.1 (h _ _ _ _).2.1).trans_eq (two_mul _).symm
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
  · have h' (i) : 8 * |nc (x - unit n ν - c) i| + 16 ≤ n := by
      have h₁ := Blocks.cd_add_le ((x - c) i) (-(unit n ν i))
      have h₂ : Blocks.cd (-(unit n ν i)) ≤ 1 := by
        rw [Blocks.cd_neg]
        by_cases hi : i = ν
        · subst hi
          simpa [unit] using Blocks.cd_intCast_le (N := n) 1
        · simp [unit, hi, Blocks.cd_zero]
      have h₃ : (x - unit n ν - c) i = (x - c) i + -(unit n ν i) := by
        simp only [Pi.sub_apply]
        ring
      have h₄ := hx i
      rw [← h₃] at h₁
      simp only [Blocks.cd] at h₁ h₂
      simp only [nc, Int.abs_eq_natAbs] at h₄ ⊢
      omega
    have h₁ : D ν ν μ (x - unit n ν) = 0 := (h _ _ _ _).2.2 h'
    have h₂ : D μ ν ν (x - unit n ν) = 0 := (h _ _ _ _).2.2 h'
    rw [h₁, h₂, sub_zero]

/-! ### The averages of the cut affine field -/

variable {S : Scales} {p : ℕ}

/-- The average of the cut affine field near its centre, as a sum over the block. -/
private theorem levelAverage_cutAffineField_ofs (hp : p ≤ S.mT + S.k) (hN : 48 ≤ S.cellNum p)
    {q : Site (S.cellNum p)} {w : Fin 4 → ℤ} (hw : ∀ i, 16 * |w i| ≤ S.cellNum p) (μ : Fin 4)
    (o : Fin 4 → ℤ) (F : Fin 4 → Fin 4 → E) :
    S.levelAverage E p hp (cutAffineField (S.levelEmbedding p hp q) o F) (μ, ofs q w) =
      ((((2 * Blocks.half S.L p + 1 : ℕ) : ℝ) ^ 5)⁻¹ : ℝ) •
        ∑ x : BlockPaths.Pts (Blocks.half S.L p), ∑ t ∈ range (2 * Blocks.half S.L p + 1),
          (affineZ o (F · μ) (BlockPaths.offP _ x + Pi.single μ (t : ℤ)) +
            (2 : ℝ)⁻¹ • ∑ κ, (((S.L ^ p : ℕ) : ℝ) * w κ) • F κ μ) := by
  have hk := Blocks.two_half_add_one S.odd_L p
  set r := Blocks.half S.L p
  have hn : S.size = (2 * r + 1) * S.cellNum p := by rw [hk, S.L_pow_mul_cellNum hp]
  rw [Scales.levelAverage_apply, blockLineAverage_apply]
  congr 1
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t ht ↦ ?_
  have ht' : (t : ℤ) < 2 * r + 1 := by exact_mod_cast mem_range.1 ht
  have e : ofs (S.levelEmbedding p hp (ofs q w)) (BlockPaths.offP r x) + t • unit S.size μ =
      ofs (S.levelEmbedding p hp q)
        (BlockPaths.offP r x + Pi.single μ (t : ℤ) + ((2 * r + 1 : ℕ) : ℤ) • w) := by
    rw [S.isScaling_levelEmbedding hp q w, ← natCast_zsmul, ← ofs_add_single]
    funext i
    simp only [ofs, Pi.add_apply]
    push_cast
    ring
  rw [e, cutAffineField_ofs fun i ↦ ?_]
  · refine (affineZ_add o (F · μ) _ _).trans ?_
    congr 3
    funext κ
    rw [← hk]
    congr 1
    simp
  · have h₁ : |(BlockPaths.offP r x + Pi.single μ (t : ℤ) +
        ((2 * r + 1 : ℕ) : ℤ) • w : Fin 4 → ℤ) i| ≤
        3 * r + (2 * r + 1 : ℕ) * |w i| := by
      have h₂ : ((x i : ℕ) : ℤ) < 2 * r + 1 := by exact_mod_cast (x i).isLt
      have h₃ : |(BlockPaths.offP r x + Pi.single μ (t : ℤ) : Fin 4 → ℤ) i| ≤ 3 * r := by
        rw [abs_le, Pi.add_apply]
        by_cases hi : i = μ
        · subst hi
          simp only [BlockPaths.offP, Pi.single_eq_same]
          omega
        · simp only [BlockPaths.offP, Pi.single_eq_of_ne hi]
          omega
      refine (abs_add_le _ _).trans (add_le_add h₃ ?_)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    have h₂ : ((2 * r + 1 : ℕ) : ℤ) * (16 * |w i|) ≤ (2 * r + 1 : ℕ) * S.cellNum p :=
      mul_le_mul_of_nonneg_left (hw i) (by positivity)
    have h₃ : ((2 * r + 1 : ℕ) : ℤ) * 48 ≤ (2 * r + 1 : ℕ) * S.cellNum p :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (by positivity)
    refine (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans ?_
    rw [hn]
    push_cast at h₂ h₃ ⊢
    linarith

/-- **The averages of the cut affine field are affine near its centre** (Core `lem:cell-energy`, the
proof, "The data of the affine field"): with the slopes `½ L^p F_{κμ}` in the position of the
bond. -/
theorem levelAverage_cutAffineField_add (hp : p ≤ S.mT + S.k) (hN : 48 ≤ S.cellNum p)
    (q : Site (S.cellNum p)) (o : Fin 4 → ℤ) (F : Fin 4 → Fin 4 → E) (μ : Fin 4)
    {x : Site (S.cellNum p)} (hx : ∀ i, 16 * |nc x i| ≤ S.cellNum p) :
    S.levelAverage E p hp (cutAffineField (S.levelEmbedding p hp q) o F) (μ, x + q) =
      S.levelAverage E p hp (cutAffineField (S.levelEmbedding p hp q) o F) (μ, q) +
        ∑ κ, (nc x κ : ℝ) • ((2 : ℝ)⁻¹ * (S.L : ℝ) ^ p) • F κ μ := by
  have e : x + q = ofs q (nc x) := by
    rw [add_comm, ofs, Polarisation.nc_cast]
  have h₀ := levelAverage_cutAffineField_ofs hp hN (q := q) (w := 0) (by simp) μ o F
  rw [ofs_zero] at h₀
  rw [e, levelAverage_cutAffineField_ofs hp hN hx, h₀]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_range,
    Pi.zero_apply, Int.cast_zero, mul_zero, zero_smul, smul_zero, add_zero, smul_add]
  congr 1
  have hk : ((2 * Blocks.half S.L p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, smul_sum]
  refine sum_congr rfl fun κ _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **The averages of a field are at most its size.** -/
theorem norm_levelAverage_le (hp : p ≤ S.mT + S.k) {A : Fin 4 × Site S.size → E} {M : ℝ}
    (hA : ∀ b, ‖A b‖ ≤ M) (b : Fin 4 × Site (S.cellNum p)) :
    ‖S.levelAverage E p hp A b‖ ≤ M := by
  rw [Scales.levelAverage_apply, blockLineAverage_apply, norm_smul, norm_inv, norm_pow,
    Real.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le_of_le _ fun x _ ↦ norm_sum_le_of_le _ fun t _ ↦ hA _).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ### The affine field of the cell -/

section AffineField

variable {n : ℕ}

/-- **The affine field of constant curvature about `x₀`** in the units of the lattice (Core
`lem:cell-energy`): `½ ∑_κ nc(x - x₀)_κ F_{κμ}`, with the representatives of the coordinates in
`(-n/2, n/2]`. In physical units it is `constCurvatureForm` (`smul_map_affineField`). -/
def affineField (x₀ : Site n) (F : Fin 4 → Fin 4 → E) (b : Fin 4 × Site n) : E :=
  (2 : ℝ)⁻¹ • ∑ κ, (nc (b.2 - x₀) κ : ℝ) • F κ b.1

/-- `a φ(affineField)` is the field `L^F` of `lem:cell-energy` for the curvature `φ ∘ F`. -/
theorem smul_map_affineField {N : ℕ} (φ : E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) (a : ℝ) (x₀ : Site n)
    (F : Fin 4 → Fin 4 → E) (μ : Fin 4) (x : Site n) :
    (a : ℂ) • φ (affineField x₀ F (μ, x)) =
      constCurvatureForm a x₀ (fun κ ν ↦ φ (F κ ν)) μ x := by
  rw [affineField, constCurvatureForm_apply, map_smul, map_sum, smul_sum, smul_sum, smul_sum]
  refine sum_congr rfl fun κ _ ↦ ?_
  rw [map_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [nc, Pi.sub_apply]
  push_cast
  ring

variable [NeZero n] {x₀ c x : Site n} {F : Fin 4 → Fin 4 → E} {f : ℝ}

/-- The affine field is at most `n |F|`. -/
theorem norm_affineField_le (hF : ∀ κ μ, ‖F κ μ‖ ≤ f) (b : Fin 4 × Site n) :
    ‖affineField x₀ F b‖ ≤ n * f := by
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have h (κ : Fin 4) : ‖(nc (b.2 - x₀) κ : ℝ) • F κ b.1‖ ≤ n / 2 * f := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ?_ (hF _ _) (norm_nonneg _) (by positivity)
    have h := Blocks.cd_le_half ((b.2 - x₀) κ)
    have h' : ((Blocks.cd ((b.2 - x₀) κ) : ℕ) : ℝ) ≤ n / 2 :=
      (Nat.cast_le.2 h).trans Nat.cast_div_le
    rwa [Blocks.cd, Nat.cast_natAbs, Int.cast_abs] at h'
  rw [affineField, norm_smul, norm_inv, Real.norm_two]
  have := norm_sum_le_of_le univ fun κ _ ↦ h κ
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at this
  linarith

/-- The differences of the affine field away from the seam. -/
theorem affineField_add_unit (μ ν : Fin 4) (hx : ∀ i, 2 * |nc (x - x₀) i| + 2 ≤ n) :
    affineField x₀ F (μ, x + unit n ν) - affineField x₀ F (μ, x) = (2 : ℝ)⁻¹ • F ν μ := by
  have h (κ) : nc (x + unit n ν - x₀) κ = nc (x - x₀) κ + (Pi.single ν 1 : Fin 4 → ℤ) κ := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_⟩
    · by_cases h : κ = ν
      · subst h; simp [unit, nc]; ring
      · simp [unit, nc, h]
    · have h₁ := hx κ
      have h₂ : (Pi.single ν 1 : Fin 4 → ℤ) κ = 0 ∨ (Pi.single ν 1 : Fin 4 → ℤ) κ = 1 := by
        by_cases h : κ = ν
        · subst h; simp
        · simp [h]
      rw [Int.abs_eq_natAbs] at h₁
      constructor <;> omega
  rw [affineField, affineField, ← smul_sub, ← sum_sub_distrib]
  congr 1
  rw [sum_eq_single ν]
  · rw [h, ← sub_smul]; simp
  · intro κ _ hκ; rw [h, ← sub_smul]; simp [hκ]
  · simp

/-- Near `c` the cut field about `c` is the affine field about `x₀`. -/
theorem cutAffineField_eq_affineField (hc : ∀ i, 8 * |nc (c - x₀) i| ≤ n) (μ : Fin 4)
    (hx : ∀ i, 8 * |nc (x - c) i| ≤ n) :
    cutAffineField c (nc (c - x₀)) F (μ, x) = affineField x₀ F (μ, x) := by
  have h (κ) : nc (x - c) κ + nc (c - x₀) κ = nc (x - x₀) κ := by
    refine ((ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_⟩).symm
    · push_cast [nc, ZMod.coe_valMinAbs]
      simp
    · have := hx κ
      have := hc κ
      have := NeZero.pos n
      rw [Int.abs_eq_natAbs] at *
      constructor <;> omega
  rw [cutAffineField_apply_of_le hx, affineField]
  simp only [h]

end AffineField

end CoreLean.WilsonLoop
