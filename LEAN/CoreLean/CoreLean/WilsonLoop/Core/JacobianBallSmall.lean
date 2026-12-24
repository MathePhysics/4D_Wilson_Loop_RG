module

public import CoreLean.WilsonLoop.Core.JacobianCubesBox
public import CoreLean.WilsonLoop.Core.SmallOn

@[expose] public section

/-!
# The pairs of the space of `X_c` are small on the ball about `c_-`

The proof of `lem:pair-terms`(i) (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) applies
`lem:unit-local-field` to a representative `e^{i a₀ A'} U` of a pair of the space of `X_c` at the
scale `n + 1`, on the cube `□̃⁹` of the walks about `c_-`, at the scale `n`.  This needs the
configuration to be small on `□̃⁹` (`def:walk-cubes`(iv)), which the Core derives as in the proof
of `lem:space-admissible` ("The units", "The real part", "The complex part"):

* the real part: the condition (i) of `def:pair-space` on the box `□'` about `c` gives a gauge
  `U^v = e^{i a₀ A}` with `a_{n+1} ‖A‖, a_{n+1}² ‖∇_{id} A‖ ≤ 2 M B_r α₀`
  (`IsPairSpaceConfigRep.hasGaugeOn_jacobianBox`), carried to the torus by the covering map
  (`HasGaugeOn.descend`); in the unit `a_n = a_{n+1}/L` (`Scales.pow_mul_spacing_zero`),
  `a_n ‖A‖ + a_n² ‖∇A‖ ≤ (L⁻¹ + L⁻²) 2 M B_r α₀ ≤ 4 M B_r α₀ / L`;
* the complex part: the condition (ii) gives `a_{n+1} ‖A'‖, a_{n+1}² ‖∇_U A'‖ ≤ α₁`, so
  `a_n ‖A'‖ + a_n² ‖∇_U A'‖ ≤ 2 α₁ / L`.

This file proves it on the ball of radius `M a_n` about `c_-`, which contains `□̃⁹` for `L ≥ 10`
(`CubeSystem.dinf_le_of_mem_localFieldCube`), the form being `a₀ A'` restricted to the bonds of
`X_c`.

## Main statements

* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.isSmallOn_jacobianBall`: a representative satisfying
  the conditions of `def:pair-space` on the configuration for a set containing `X_c` is small on
  the ball of radius `M a_n` about `c_-` with the numbers `(4 M B_r α₀ / L, 2 α₁ / L)` at the scale
  `L^n`.

## References

* Core, `lem:pair-terms`(i), `lem:space-admissible`, `def:pair-space`, `def:walk-cubes`(iv),
  `eq:cube-setting`.
-/

open scoped Matrix.Norms.L2Operator

open Complex

namespace CoreLean

namespace WilsonLoop

open Blocks

/-! ### The pairs of the space of `X_c` on the ball about `c_-` -/

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `t / L + t / L² ≤ 2 t / L` for `t ≥ 0`, `L ≥ 1`. -/
private theorem div_add_div_sq_le {t L : ℝ} (ht : 0 ≤ t) (hL : 1 ≤ L) :
    t / L + t / L ^ 2 ≤ 2 * t / L := by
  have h : t / L ^ 2 ≤ t / L := div_le_div_of_nonneg_left ht (by linarith) (by nlinarith)
  linarith [show 2 * t / L = t / L + t / L by ring]

/-- `‖a • B‖ = a ‖B‖` for the real spacing `a = a₀ > 0`, as a complex scalar. -/
private theorem norm_spacing_smul (C : CubeSystem) (B : Mat) :
    ‖(C.spacing 0 : ℂ) • B‖ = C.spacing 0 * ‖B‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le]

/-- **The pairs of the space of `X_c` are small on the ball of radius `M a_n` about `c_-`** (Core,
the proof of `lem:pair-terms`(i), as in the proof of `lem:space-admissible`): for a
representative `e^{i a₀ A'} U` satisfying the conditions of `def:pair-space` on the configuration
for a set `X ⊇ X_c` at the scale `n + 1` (`IsPairSpaceConfigRep`), the
configuration `U` and the form `a₀ A'` restricted to the bonds of `X_c` are small on the fine
sites within `M L^n` of `c_-` with the numbers `(4 M B_r α₀ / L, 2 α₁ / L)` at the scale `L^n`
(`def:walk-cubes`(iv)). -/
theorem IsPairSpaceConfigRep.isSmallOn_jacobianBall {hn : n + 1 ≤ C.k}
    {c : Fin 4 × Site (C.cellNum (n + 1))} {X : Finset (Site C.size)} {Br α₀ α₁ : ℝ}
    {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size}
    (hq : IsPairSpaceConfigRep C G Br (n + 1) α₀ α₁ q U A') (hBr : 0 ≤ Br) (h₀ : 0 ≤ α₀)
    (h₁ : 0 ≤ α₁)
    (hX : (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) ⊆ X) :
    IsSmallOn G ((C.L : ℝ) ^ n) {x | dinf x ((C.cells (n + 1) hn).centre c.2) ≤ C.M * C.L ^ n}
      (U.extend 1).toConfig
      (Form1.restrictOn (· ∈ (C.pi (n + 1) hn).unionSites
        ((C.levelGrid n hn).jacobianCubes C.L C.M c)) ((C.spacing 0 : ℂ) • A'))
      (4 * C.M * Br * α₀ / C.L) (2 * α₁ / C.L) := by
  have hQ (x) (hx : x ∈ {x | dinf x ((C.cells (n + 1) hn).centre c.2) ≤ C.M * C.L ^ n}) :
      x ∈ (C.pi (n + 1) hn).unionSites ((C.levelGrid n hn).jacobianCubes C.L C.M c) :=
    CubeSystem.mem_unionSites_jacobianCubes_of_dinf_le hn c hx
  have hQX (x) (hx : x ∈ {x | dinf x ((C.cells (n + 1) hn).centre c.2) ≤ C.M * C.L ^ n}) :
      x ∈ X :=
    hX (hQ x hx)
  -- the ball is shorter than half the torus, so the lift carries its bonds to bonds
  have hsize : 2 * (C.M * C.L ^ n) + 2 ≤ C.size := by
    have he := C.le_of_le_k hn le_rfl
    have h3 := C.three_le_L
    have h1 : 1 ≤ C.M * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    have h2 : C.M * C.L ^ n * C.L ≤ C.L ^ (C.mT + C.k) := by
      rw [CubeSystem.M, ← pow_add, ← pow_succ]
      exact Nat.pow_le_pow_right C.L_pos (by omega)
    unfold Scales.size
    nlinarith
  -- the real part: the gauge on the box about `c`, carried to the ball
  obtain ⟨v, A, hv, hA, hg, hd⟩ := (hq.hasGaugeOn_jacobianBox hBr h₀ hX).descend
    (Q := {x | dinf x ((C.cells (n + 1) hn).centre c.2) ≤ C.M * C.L ^ n})
    (fun x _ ↦ ofs_zero_liftNear _ x) (fun x hx ↦ CubeSystem.liftNear_mem_jacobianBox hx)
    (fun x hx μ _ ↦ liftNear_add_unit _ x <| by
      have := (cd_le_dinf x ((C.cells (n + 1) hn).centre c.2) μ).trans hx
      omega)
  -- the complex part: the restricted form is `a₀ A'` at the bonds of the ball
  have hA'' (μ x) (hx : x ∈ {x | dinf x ((C.cells (n + 1) hn).centre c.2) ≤ C.M * C.L ^ n})
      (hx' : x + unit _ μ ∈ {x | dinf x ((C.cells (n + 1) hn).centre c.2) ≤ C.M * C.L ^ n}) :
      Form1.restrictOn (· ∈ (C.pi (n + 1) hn).unionSites
        ((C.levelGrid n hn).jacobianCubes C.L C.M c)) ((C.spacing 0 : ℂ) • A') μ x =
        (C.spacing 0 : ℂ) • A' μ x :=
    Form1.restrictOn_apply_of_mem _ ⟨hQ x hx, hQ _ hx'⟩
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  refine IsSmallOn.of_bounds (A := fun μ x ↦ (C.spacing 0 : ℂ) • A μ x) (v := v)
    (r₀ := 2 * C.M * Br * α₀ / C.L) (r₀' := 2 * C.M * Br * α₀ / (C.L : ℝ) ^ 2)
    (r₁ := α₁ / C.L) (r₁' := α₁ / (C.L : ℝ) ^ 2) hv
    (fun μ x ↦ G.smul_mem_lie (hA μ x) (C.spacing 0)) (fun μ x ↦ ?_)
    (fun μ x hx hx' ↦ by rw [(hg μ x hx hx').1, smul_smul])
    (fun μ x hx hx' ↦ ⟨?_, ?_⟩) (fun μ ν x h₀ h₁ h₂ h₃ ↦ ⟨?_, ?_⟩) (by positivity)
    (by positivity) ?_ ?_
  · -- `a₀ A'` has its values in `𝔤^c` at the bonds of `X_c`, and the restriction is `0` elsewhere
    rw [Form1.restrictOn_apply]
    by_cases hb : (μ, x) ∈ Form1.bondsIn (· ∈ (C.pi (n + 1) hn).unionSites
      ((C.levelGrid n hn).jacobianCubes C.L C.M c))
    · rw [Set.indicator_of_mem hb]
      exact GaugeGroup.ofReal_smul_mem_lieC
        (hq.form_mem _ (mem_bondsIn.2 ⟨hX hb.1, hX hb.2⟩)) (C.spacing 0)
    · rw [Set.indicator_of_notMem hb]
      exact G.lie_subset_lieC G.zero_mem_lie
  · -- `L^n ‖a₀ A‖ = a_{n+1} ‖A‖ / L ≤ 2 M B_r α₀ / L`
    rw [norm_spacing_smul, ← mul_assoc, C.pow_mul_spacing_zero, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hg μ x hx hx').2 hL0.le
  · -- `L^n ‖a₀ A'‖ = a_{n+1} ‖A'‖ / L ≤ α₁ / L`
    rw [hA'' μ x hx hx', norm_spacing_smul, ← mul_assoc, C.pow_mul_spacing_zero,
      div_mul_eq_mul_div]
    have hb : C.spacing (n + 1) * ‖A' μ x‖ ≤ α₁ :=
      hq.form_le (μ, x) (mem_bondsIn.2 ⟨hQX x hx, hQX _ hx'⟩)
    exact div_le_div_of_nonneg_right hb hL0.le
  · -- `L^{2n} ‖a₀ ∂A‖ = a_{n+1}² ‖a₀⁻¹ ∂A‖ / L²`
    have ha : (C.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast (C.spacing_pos 0).ne'
    have he : (C.spacing 0 : ℂ) • A ν (x + unit _ μ) - (C.spacing 0 : ℂ) • A ν x =
        ((C.spacing 0 ^ 2 : ℝ) : ℂ) •
          ((C.spacing 0 : ℂ)⁻¹ • (A ν (x + unit _ μ) - A ν x)) := by
      rw [smul_smul, ← smul_sub]
      congr 1
      push_cast
      field_simp
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← mul_assoc, ← mul_pow, C.pow_mul_spacing_zero, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hd μ ν x h₀ h₁ h₂ h₃) (by positivity)
  · -- `L^{2n} ‖∇_U (a₀ A')‖ = a_{n+1}² ‖D_{U,μ} A'_ν‖ / L²`
    rw [hA'' ν _ h₂ h₃, hA'' ν x h₀ h₁]
    have hP : plaqCorners x μ ν ⊆ X := by
      intro z hz
      simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [hQX _ h₀, hQX _ h₂, hQX _ h₁, hQX _ h₃]
    have ha : (C.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast (C.spacing_pos 0).ne'
    have he : Ad ((U.extend 1).toConfig μ x) ((C.spacing 0 : ℂ) • A' ν (x + unit _ μ)) -
        (C.spacing 0 : ℂ) • A' ν x =
        ((C.spacing 0 ^ 2 : ℝ) : ℂ) • Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) x := by
      rw [Dfw, smul_smul, Ad, Ad, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      congr 1
      push_cast
      field_simp
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← mul_assoc, ← mul_pow, C.pow_mul_spacing_zero, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hq.grad_le x μ ν hP) (by positivity)
  · -- `(L⁻¹ + L⁻²) 2 M B_r α₀ ≤ 4 M B_r α₀ / L`
    rw [show 4 * (C.M : ℝ) * Br * α₀ = 2 * (2 * C.M * Br * α₀) by ring]
    exact div_add_div_sq_le (by positivity) (by exact_mod_cast C.L_pos)
  · exact div_add_div_sq_le h₁ (by exact_mod_cast C.L_pos)

end WilsonLoop

end CoreLean
