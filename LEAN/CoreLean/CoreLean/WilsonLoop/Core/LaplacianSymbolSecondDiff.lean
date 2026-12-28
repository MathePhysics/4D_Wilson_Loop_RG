module

public import CoreLean.WilsonLoop.Core.MomentumDist
public import CoreLean.WilsonLoop.Core.MomentumSymbolsAPI
public import CoreLean.WilsonLoop.Core.SecondDiffClass
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CubicLattice
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The symbol of the lattice Laplacian in the calculus of second differences

The symbol `s(p) = Σ_μ 4 sin²(p_μ/2) = Σ_μ |e^{ip_μ} - 1|²` of the Laplacian of the unit lattice is
upstream's `MomentumSymbols.Del0`.  The proof of `lem:infrared` of the Balaban supplement uses
`s(p) = |p|² + O(|p|⁴)`, in the form that `r_s(ℓ + ξ) ∈ DC(4)` for the defect
`r_s(p) = |p|² - s(p)`, and a lower bound `s(p) ≥ c |p|²` on a cube larger than the Brillouin
zone; together they give `h_s(ℓ + ξ) ∈ DC(0)` for the defect `h_s(p) = 1/s(p) - 1/|p|²` of the
propagator.

## Main definitions

* `invDel0Defect p`: `h_s(p) = 1/s(p) - 1/|p|²`.

## Main statements

* `norm_sq_sub_Del0_ofLp`: `r_s(p) = Σ_μ chordDefect p_μ`, from `MomentumSymbols.sum_sq_sub_Del0`
  (the basic API of `Del0` is in `Core/MomentumSymbolsAPI.lean`); `contDiff_Del0_ofLp`.
* `Del0_ofLp_add_of_mem_cubicLattice`, `Del0_ofLp_pos`: `s` is periodic modulo `2πℤ⁴` and
  positive off `2πℤ⁴`.
* `Del0_ofLp_le_norm_sq`: `s(p) ≤ |p|²` for every `p`.
* `norm_sq_div_pi_sq_le_Del0_ofLp`: `|p|²/π² ≤ s(p)` when all `|p_μ| ≤ 4π/3` (the source has
  `(36/25π²) |p|²` for `|p_μ| ≤ 5π/4`; in the Brillouin zone `MomentumSymbols.Del0_bounds` gives
  `4/π²`).
* `Del0_ofLp_mem_Icc_momentumDist_sq`, `inv_Del0_ofLp_le`: `(4/π²) d(p)² ≤ s(p) ≤ d(p)²` with `d`
  the distance to `2πℤ⁴`, so that `s(p)⁻¹ ≤ (π²/4) d(p)⁻²`;
  `norm_exp_I_mul_sub_one_le_momentumDist`: `|e^{ip_μ} - 1| ≤ d(p)`.
* `abs_norm_sq_sub_Del0_ofLp_le`: `|r_s(p)| ≤ |p|⁴/12`.
* `secondDiffClassWith_norm_sq_sub_Del0_add`: `r_s(ℓ + ξ) ∈ DC(4)` on `|ξ| ≤ |ℓ|/2`.
* `secondDiffClass_Del0_add`: `s(ℓ + ξ) ∈ DC(2)` on the inner regions.
* `norm_sq_div_le_Del0_add`: `|ℓ|²/(4π²) ≤ s(ℓ + ξ)` on the inner region of radius `8π/9`.
* `secondDiffClass_invDel0Defect_add`: `h_s(ℓ + ξ) ∈ DC(0)` on the inner regions of radius at
  most `8π/9` (the source uses the radius `π/2`).

## References

* Balaban supplement, Section "The Polarisation of the Bare Lattice" (`s(ℓ)`), and the proof of
  `lem:infrared`, "A calculus of second differences".
-/

@[expose] public section

open Set EuclideanSpace
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open CoreLean.MomentumSymbols

/-- The defect `r_s(p) = |p|² - s(p)` of the symbol of the lattice Laplacian, by coordinates:
`r_s(p) = Σ_μ chordDefect p_μ`. -/
theorem norm_sq_sub_Del0_ofLp (p : EuclideanSpace ℝ (Fin 4)) :
    ‖p‖ ^ 2 - Del0 p.ofLp = ∑ μ, Real.chordDefect (p μ) := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_sq_sub_Del0]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **`s` is periodic modulo `2πℤ⁴`**: `s(p + ℓ) = s(p)` for `ℓ ∈ 2πℤ⁴`. -/
theorem Del0_ofLp_add_of_mem_cubicLattice (p : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ cubicLattice (Fin 4) π) :
    Del0 (p + ℓ).ofLp = Del0 p.ofLp := by
  rw [Del0_eq_sum_cos, Del0_eq_sum_cos]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  obtain ⟨n, hn⟩ := mem_cubicLattice.1 hℓ μ
  change 2 - 2 * Real.cos (p μ + ℓ μ) = _
  rw [← hn, Real.cos_add_int_mul_two_pi]

/-- **`s(p) > 0` off the lattice `2πℤ⁴`**: `s(p) = Σ_μ (2 - 2 cos p_μ)` vanishes only where all
`p_μ ∈ 2πℤ`. -/
theorem Del0_ofLp_pos {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < momentumDist p) :
    0 < Del0 p.ofLp := by
  refine (Del0_nonneg _).lt_of_ne fun h ↦ momentumDist_pos_iff.1 hp (mem_cubicLattice.2 fun μ ↦ ?_)
  rw [Del0_eq_sum_cos, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦ by
    linarith [Real.cos_le_one (p μ)]] at h
  obtain ⟨n, hn⟩ := Real.cos_eq_one_iff (p μ) |>.1 (by linarith [h μ (Finset.mem_univ μ)])
  exact ⟨n, hn⟩

/-- **`s(p) ≤ |p|²`** for every `p`. -/
theorem Del0_ofLp_le_norm_sq (p : EuclideanSpace ℝ (Fin 4)) : Del0 p.ofLp ≤ ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Del0]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (Real.norm_exp_I_mul_ofReal_sub_one_le) 2

/-- **A lower bound of the symbol of the lattice Laplacian beyond the Brillouin zone**
(Balaban supplement, proof of `lem:infrared`: "`s(p) ≥ (36/25π²) |p|²` when all
`|p_μ| ≤ 5π/4`"): `|p|²/π² ≤ s(p)` when all `|p_μ| ≤ 4π/3`. -/
theorem norm_sq_div_pi_sq_le_Del0_ofLp {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ cube (Fin 4) (4 * π / 3)) : ‖p‖ ^ 2 / π ^ 2 ≤ Del0 p.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, Del0, Finset.sum_div]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact Real.sq_div_pi_sq_le_norm_exp_I_mul_ofReal_sub_one_sq (hp μ)

/-- **The symbol of the lattice Laplacian is comparable to the square of the distance to the
lattice** (Supplement `S-prop:bare-polarisation`, Step 2: "`s ≥ (4/π²) a²`"):
`(4/π²) d(p)² ≤ s(p) ≤ d(p)²`, from `MomentumSymbols.Del0_bounds` at the translate of `p` in the
Brillouin zone (`exists_add_mem_cube_momentumDist_eq`), `s` being periodic. -/
theorem Del0_ofLp_mem_Icc_momentumDist_sq (p : EuclideanSpace ℝ (Fin 4)) :
    Del0 p.ofLp ∈ Icc (4 / π ^ 2 * momentumDist p ^ 2) (momentumDist p ^ 2) := by
  obtain ⟨g, hg, hgp, hd⟩ := exists_add_mem_cube_momentumDist_eq p
  have h := Del0_bounds (p := (g + p).ofLp) hgp
  rw [show Del0 (g + p).ofLp = Del0 p.ofLp by
    rw [add_comm g, Del0_ofLp_add_of_mem_cubicLattice p hg]] at h
  rw [hd, EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs, mem_Icc] using h

/-- **`s(p) ≥ (4/π²) d(p)²`** (Supplement `S-prop:bare-polarisation`, Step 2). -/
theorem four_div_pi_sq_mul_momentumDist_sq_le_Del0_ofLp (p : EuclideanSpace ℝ (Fin 4)) :
    4 / π ^ 2 * momentumDist p ^ 2 ≤ Del0 p.ofLp :=
  (Del0_ofLp_mem_Icc_momentumDist_sq p).1

/-- **`s(p) ≤ d(p)²`**. -/
theorem Del0_ofLp_le_momentumDist_sq (p : EuclideanSpace ℝ (Fin 4)) :
    Del0 p.ofLp ≤ momentumDist p ^ 2 :=
  (Del0_ofLp_mem_Icc_momentumDist_sq p).2

/-- **The propagator of the lattice Laplacian is singular of degree `2`**:
`s(p)⁻¹ ≤ (π²/4) d(p)⁻²` (`four_div_pi_sq_mul_momentumDist_sq_le_Del0_ofLp`). -/
theorem inv_Del0_ofLp_le (p : EuclideanSpace ℝ (Fin 4)) :
    (Del0 p.ofLp)⁻¹ ≤ π ^ 2 / 4 * (momentumDist p ^ 2)⁻¹ := by
  rcases (momentumDist_nonneg p).eq_or_lt with h | h
  · have hs : Del0 p.ofLp = 0 := le_antisymm
      (by simpa [← h] using Del0_ofLp_le_momentumDist_sq p) (Del0_nonneg _)
    simp [hs, ← h]
  have hd : 0 < 4 / π ^ 2 * momentumDist p ^ 2 := by positivity
  calc (Del0 p.ofLp)⁻¹ ≤ (4 / π ^ 2 * momentumDist p ^ 2)⁻¹ :=
        inv_anti₀ hd (four_div_pi_sq_mul_momentumDist_sq_le_Del0_ofLp p)
    _ = π ^ 2 / 4 * (momentumDist p ^ 2)⁻¹ := by rw [mul_inv, inv_div]

/-- **Each component of the symbol of the forward difference is at most the distance to the
lattice**: `|e^{ip_μ} - 1| ≤ d(p)`, as `|e^{ip_μ} - 1|² ≤ s(p) ≤ d(p)²`
(`Del0_ofLp_le_momentumDist_sq`). -/
theorem norm_exp_I_mul_sub_one_le_momentumDist (p : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    ‖Complex.exp (Complex.I * p μ) - 1‖ ≤ momentumDist p := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (momentumDist_nonneg p) two_ne_zero).1 ?_
  refine le_trans ?_ (Del0_ofLp_le_momentumDist_sq p)
  exact Finset.single_le_sum (f := fun ν ↦ ‖Complex.exp (Complex.I * p ν) - 1‖ ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ μ)

/-- **The defect of the symbol of the lattice Laplacian is of order four**:
`|r_s(p)| = ||p|² - s(p)| ≤ |p|⁴/12`. -/
theorem abs_norm_sq_sub_Del0_ofLp_le (p : EuclideanSpace ℝ (Fin 4)) :
    |‖p‖ ^ 2 - Del0 p.ofLp| ≤ ‖p‖ ^ 4 / 12 := by
  rw [norm_sq_sub_Del0_ofLp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun μ _ ↦ Real.abs_chordDefect_le (p μ)).trans ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (EuclideanSpace.sum_pow_four_le p) (by norm_num)

/-- **`r_s(ℓ + ξ) ∈ DC(4)`** on `|ξ| ≤ |ℓ|/2`, for the defect `r_s(p) = |p|² - s(p)` of the
symbol of the lattice Laplacian (Balaban supplement, proof of `lem:infrared`, "A calculus of
second differences"), with the constant `14`. -/
theorem secondDiffClassWith_norm_sq_sub_Del0_add :
    SecondDiffClassWith 14 4
      {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) | ‖p.2‖ ≤ ‖p.1‖ / 2}
      fun ℓ ξ ↦ ‖ℓ + ξ‖ ^ 2 - Del0 (ℓ + ξ).ofLp := by
  refine ⟨fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_, fun ℓ ξ h ↦ ?_⟩ <;>
    simp only [Set.mem_ofPred_eq] at h <;>
    have hξ := norm_nonneg ξ <;>
    have hℓ := norm_nonneg ℓ <;>
    have hcξ (μ : Fin 4) : |ξ μ| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ μ <;>
    have hcℓ (μ : Fin 4) : |ℓ μ| ≤ ‖ℓ‖ := PiLp.norm_apply_le ℓ μ
  · have hs : ‖ℓ + ξ‖ ≤ 3 / 2 * ‖ℓ‖ := (norm_add_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs, zpow_ofNat]
    refine (abs_norm_sq_sub_Del0_ofLp_le _).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _) hs 4
    nlinarith [pow_nonneg hℓ 4]
  · rw [Real.norm_eq_abs, add_zero, norm_sq_sub_Del0_ofLp, norm_sq_sub_Del0_ofLp,
      ← Finset.sum_sub_distrib, show (4 : ℤ) - 1 = 3 by norm_num, zpow_ofNat]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (μ : Fin 4) : |Real.chordDefect ((ℓ + ξ) μ) - Real.chordDefect (ℓ μ)| ≤
        27 / 8 * (‖ξ‖ * ‖ℓ‖ ^ 3) := by
      rw [PiLp.add_apply]
      refine (Real.abs_chordDefect_add_sub_le _ _).trans ?_
      have h₁ : |ℓ μ| + |ξ μ| ≤ 3 / 2 * ‖ℓ‖ := by linarith [hcξ μ, hcℓ μ]
      have h₂ := pow_le_pow_left₀ (by positivity) h₁ 3
      calc |ξ μ| * (|ℓ μ| + |ξ μ|) ^ 3 ≤ ‖ξ‖ * (3 / 2 * ‖ℓ‖) ^ 3 :=
            mul_le_mul (hcξ μ) h₂ (by positivity) hξ
        _ = _ := by ring
    refine (Finset.sum_le_sum fun μ _ ↦ hterm μ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 0 ≤ ‖ξ‖ * ‖ℓ‖ ^ 3 := by positivity
    push_cast
    linarith
  · rw [Real.norm_eq_abs, secondCentralDiff_apply, zero_add, zero_sub, add_zero, two_nsmul,
      ← sub_eq_add_neg, show (4 : ℤ) - 2 = 2 by norm_num, zpow_ofNat]
    simp only [norm_sq_sub_Del0_ofLp]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (μ : Fin 4) : |Real.chordDefect ((ℓ + ξ) μ) + Real.chordDefect ((ℓ - ξ) μ) -
        (Real.chordDefect (ℓ μ) + Real.chordDefect (ℓ μ))| ≤ 25 / 24 * (‖ξ‖ ^ 2 * ‖ℓ‖ ^ 2) := by
      rw [PiLp.add_apply, PiLp.sub_apply, ← two_mul]
      refine (Real.abs_chordDefect_add_add_sub_le _ _).trans ?_
      have h₁ : ξ μ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcξ μ) 2
      have h₂ : ℓ μ ^ 2 ≤ ‖ℓ‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcℓ μ) 2
      have h₃ : ‖ξ‖ ^ 2 ≤ ‖ℓ‖ ^ 2 / 4 := by nlinarith
      have h₄ : ξ μ ^ 4 ≤ ‖ξ‖ ^ 2 * (‖ℓ‖ ^ 2 / 4) := by
        calc ξ μ ^ 4 = ξ μ ^ 2 * ξ μ ^ 2 := by ring
          _ ≤ ‖ξ‖ ^ 2 * (‖ℓ‖ ^ 2 / 4) := mul_le_mul h₁ (h₁.trans h₃) (sq_nonneg _) (sq_nonneg _)
      have h₅ : ℓ μ ^ 2 * ξ μ ^ 2 ≤ ‖ℓ‖ ^ 2 * ‖ξ‖ ^ 2 :=
        mul_le_mul h₂ h₁ (sq_nonneg _) (sq_nonneg _)
      linarith
    refine (Finset.sum_le_sum fun μ _ ↦ hterm μ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 0 ≤ ‖ξ‖ ^ 2 * ‖ℓ‖ ^ 2 := by positivity
    push_cast
    linarith

/-- `p ↦ s(p)` is smooth on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_Del0_ofLp {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : EuclideanSpace ℝ (Fin 4) ↦ Del0 p.ofLp :=
  contDiff_Del0.comp (PiLp.contDiff_ofLp (p := 2))

/-- **`s(ℓ + ξ) ∈ DC(2)`** on the inner region `{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` (Balaban
supplement, proof of `lem:infrared`, "A calculus of second differences"):
`s(ℓ + ξ) = |ℓ + ξ|² - r_s(ℓ + ξ)` with `|ℓ + ξ|² ∈ DC(2)` and `r_s(ℓ + ξ) ∈ DC(4) ⊂ DC(2)`. -/
theorem secondDiffClass_Del0_add (R : ℝ) :
    SecondDiffClass 2
      {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2}
      fun ℓ ξ ↦ Del0 (ℓ + ξ).ofLp := by
  have hS := isSecondDiffRegion_inner (E := EuclideanSpace ℝ (Fin 4))
    (X := EuclideanSpace ℝ (Fin 4)) R
  have hsub : {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
      0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2} ⊆ {p | ‖p.2‖ ≤ ‖p.1‖ / 2} :=
    fun _ h ↦ h.2.2
  have hr := (secondDiffClassWith_norm_sq_sub_Del0_add.mono hsub).secondDiffClass
    |>.of_le_of_norm_le hS (show (2 : ℤ) ≤ 4 by norm_num) fun _ _ h ↦ h.2.1
  exact ((secondDiffClassWith_norm_add_sq.mono hsub).secondDiffClass.sub hr).congr hS
    fun _ _ _ ↦ sub_sub_cancel _ _

/-- **A lower bound of `s(ℓ + ξ)`** on the inner region `{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` with
`R ≤ 8π/9`: `|ℓ|² / (4π²) ≤ s(ℓ + ξ)`, since `ℓ + ξ` lies in the cube `|p_μ| ≤ 4π/3`
(`norm_sq_div_pi_sq_le_Del0_ofLp`) and `|ℓ + ξ| ≥ |ℓ|/2`. -/
theorem norm_sq_div_le_Del0_add {R : ℝ} (hR : R ≤ 8 * π / 9)
    {ℓ ξ : EuclideanSpace ℝ (Fin 4)} (h : 0 < ‖ℓ‖ ∧ ‖ℓ‖ ≤ R ∧ ‖ξ‖ ≤ ‖ℓ‖ / 2) :
    ‖ℓ‖ ^ 2 / (4 * π ^ 2) ≤ Del0 (ℓ + ξ).ofLp := by
  have hu : ‖ℓ + ξ‖ ≤ 3 / 2 * ‖ℓ‖ := (norm_add_le _ _).trans (by linarith)
  have hl : ‖ℓ‖ / 2 ≤ ‖ℓ + ξ‖ := by
    have := norm_sub_le (ℓ + ξ) ξ
    rw [add_sub_cancel_right] at this
    linarith
  have hc : ℓ + ξ ∈ cube (Fin 4) (4 * π / 3) := fun μ ↦
    (PiLp.norm_apply_le (ℓ + ξ) μ).trans (by linarith)
  refine le_trans ?_ (norm_sq_div_pi_sq_le_Del0_ofLp hc)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity) hl 2, Real.pi_pos, sq_nonneg π]

/-- **The defect of the inverse symbol** `h_s(p) = 1/s(p) - 1/|p|²` of the Laplacian of the unit
lattice (Balaban supplement, proof of `lem:infrared`), so that `1/s = 1/|·|² + h_s`. -/
def invDel0Defect (p : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (Del0 p.ofLp)⁻¹ - (‖p‖ ^ 2)⁻¹

/-- `1/s = 1/|·|² + h_s`. -/
theorem inv_Del0_eq (p : EuclideanSpace ℝ (Fin 4)) :
    (Del0 p.ofLp)⁻¹ = (‖p‖ ^ 2)⁻¹ + invDel0Defect p := by
  rw [invDel0Defect, add_sub_cancel]

/-- **`h_s(ℓ + ξ) ∈ DC(0)`** for `h_s(p) = 1/s(p) - 1/|p|²` (Balaban supplement, proof of
`lem:infrared`, "A calculus of second differences"), on the inner region
`{0 < |ℓ| ≤ R, |ξ| ≤ |ℓ|/2}` with `R ≤ 8π/9`: `h_s(p) = r_s(p) / (s(p) |p|²)` with
`r_s(ℓ + ξ) ∈ DC(4)`, and `s(ℓ + ξ)`, `|ℓ + ξ|²` in `DC(2)` and bounded below by multiples of
`|ℓ|²`, so that their reciprocals are in `DC(-2)`.  The source states it with `R = π/2`. -/
theorem secondDiffClass_invDel0Defect_add {R : ℝ} (hR : R ≤ 8 * π / 9) :
    SecondDiffClass 0
      {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
        0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2}
      fun ℓ ξ ↦ invDel0Defect (ℓ + ξ) := by
  have hS := isSecondDiffRegion_inner (E := EuclideanSpace ℝ (Fin 4))
    (X := EuclideanSpace ℝ (Fin 4)) R
  have hsub : {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
      0 < ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ ‖p.1‖ / 2} ⊆ {p | ‖p.2‖ ≤ ‖p.1‖ / 2} :=
    fun _ h ↦ h.2.2
  have hl {ℓ ξ : EuclideanSpace ℝ (Fin 4)} (h : ‖ξ‖ ≤ ‖ℓ‖ / 2) : ‖ℓ‖ / 2 ≤ ‖ℓ + ξ‖ := by
    have := norm_sub_le (ℓ + ξ) ξ
    rw [add_sub_cancel_right] at this
    linarith
  -- `1/s(ℓ + ξ) ∈ DC(-2)`
  obtain ⟨Cs, hs⟩ := secondDiffClass_Del0_add R
  have hsinv := SecondDiffClassWith.inv hS hs (c := 1 / (4 * π ^ 2)) (by positivity)
    fun ℓ ξ h ↦ by
      rw [Real.norm_of_nonneg (Del0_nonneg _), zpow_ofNat, one_div_mul_eq_div]
      exact norm_sq_div_le_Del0_add hR h
  have h := (secondDiffClassWith_norm_sq_sub_Del0_add.mono hsub).secondDiffClass.mul hS
    (hsinv.secondDiffClass.mul hS (secondDiffClassWith_inv_norm_add_sq hS hsub).secondDiffClass)
  rw [show (4 : ℤ) + (-2 + -2) = 0 by norm_num] at h
  refine h.congr hS fun ℓ ξ h ↦ ?_
  have hp : 0 < ‖ℓ + ξ‖ := (half_pos h.1).trans_le (hl h.2.2)
  have hℓ := h.1
  have hs₀ : 0 < Del0 (ℓ + ξ).ofLp := (by positivity : 0 < ‖ℓ‖ ^ 2 / (4 * π ^ 2)).trans_le
    (norm_sq_div_le_Del0_add hR h)
  rw [invDel0Defect]
  field_simp

end CoreLean.WilsonLoop
