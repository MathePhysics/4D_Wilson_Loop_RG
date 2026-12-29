module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.SmoothStep
public import CoreLean.WilsonLoop.Core.StepTests
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Matrix.TracePower
public import CoreLean.WilsonLoop.GaugeGroup.LieProduct

/-!
# The change of variables near the boundary of the new region — `def:boundary-field`(iv)

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:boundary-change`) replaces the
field `V^{(n)}` near the set `S_{n+1}` by the field `V^{(n)}_𝖸` of a minimiser determined by the
fields outside `Λ_{n+1}`, and absorbs the difference `𝐇^{(n)}` (`def:boundary-field`(ii),
`Core/BoundaryField.lean`) by a change of the variables `A'(b)` of the bonds `b ∈ 𝖲`
(`def:boundary-field`(iv), `eq:boundary-change`):

* `φ₁` is a `C^∞` function on `[0, ∞)` with values in `[0, 1]`, `0` on `[0, 4/3]` and `1` on
  `[5/3, ∞)`, "fixed once and for all";
* `p` is the smallest even integer with `N^{1/p} ≤ 11/10`, and `ρ(X) = (Tr X^p)^{1/p}`, so that
  `‖X‖ ≤ ρ(X) ≤ (11/10)‖X‖` and `ρ` is `C^∞` away from `0`;
* `ω_b(A') = φ₁(g_n ρ(A')/ϑ_n)` for `b ∈ 𝖲 ∩ 𝖳`, `ω_b = 1` on the other bonds of `𝖲`;
* `ψ_b(A') = (1/(i g_n)) log(e^{i g_n A'} e^{-i ω_b(A') 𝐇^{(n)}(b)})`;
* `Ψ_{n+1}` acts as `ψ_b` on the variable of each bond `b ∈ 𝖲` and as the identity on the others.

The local test of the deviation of `def:boundary-field`(v) is in `Core/LocalDeviationTest.lean`,
and the boundary field of a label with values in `𝔤` (`Label.stepBoundaryFieldLie`) in
`Core/LabelBoundaryField.lean`.

## Main definitions

* `CoreLean.WilsonLoop.boundaryCutoff`: `φ₁`, the smooth step `Real.smoothStep (4/3) (5/3)`.
* `CoreLean.WilsonLoop.boundaryExponent N`: `p`; `CoreLean.WilsonLoop.boundaryRho`: `ρ` on `𝔤`.
* `CoreLean.WilsonLoop.boundaryWeight`: `ω_b`; `CoreLean.WilsonLoop.boundaryShift`: `ψ_b`, for a
  weight `w` and a value `H` of the boundary field.
* `CoreLean.WilsonLoop.boundaryBondMap`: `ψ_b` at the bonds of `𝖲`, the identity at the others;
  `CoreLean.WilsonLoop.boundaryChange`: `Ψ_{n+1}`, their product `Pi.map`, for sets `𝖲`, `𝖳`
  and a field `H` on any set of bonds.
* `CoreLean.WilsonLoop.Scales.stepBoundaryChange`: `Ψ_{n+1}` on the fluctuation fields of a step,
  functions on a set of bonds of the unit lattice of `T^{(n+1)}` (for the step, `𝖻^*(Ω_{n+1})`).

## Main statements

* `boundaryCutoff_nonneg`, `boundaryCutoff_le_one`, `boundaryCutoff_eq_zero_of_le`,
  `boundaryCutoff_eq_one_of_le`, `contDiff_boundaryCutoff`: the properties of `φ₁`.
* `norm_val_le_boundaryRho`, `boundaryRho_le`, `contDiffAt_boundaryRho`: the properties of `ρ`.
* `boundaryWeight_nonneg`, `boundaryWeight_le_one`, `boundaryWeight_eq_zero`: `0 ≤ ω_b ≤ 1`, and
  `ω_b(A') = 0` for `b ∈ 𝖳` and `g_n ρ(A') ≤ (4/3)ϑ_n`.
* `boundaryShift_zero_weight`, `boundaryChange_apply_of_notMem`,
  `boundaryChange_apply_of_mul_boundaryRho_le`: `ψ_b(A') = A'` where `ω_b(A') = 0`
  (`Ψ(X, 0) = X`), so that `Ψ_{n+1}` moves no variable outside `𝖲`, nor at the bonds of `𝖲 ∩ 𝖳`
  below the threshold.
* `expChart_smul_boundaryShift`: `e^{i g ψ_b(A')} = e^{i g A'} e^{-i ω 𝐇}`;
  `norm_val_boundaryShift_sub_le`: `g ‖ψ_b(A') - A'‖ ≤ (1 + 256 g ‖A'‖) ‖𝐇(b)‖`.
* `boundaryChange_apply_expChart_eq_or`: the two cases of the move of a bond of `𝖲`, read through
  the exponential (the proof of `prop:boundary-change`(iii)).
* `boundaryChange_apply_eq_or`: the dichotomy of `prop:boundary-change`(iii) at the bonds of `𝖳`;
  `fluctPassProduct_stepBoundaryChange`, `fluctFailProduct_stepBoundaryChange`,
  `CubeSystem.regionIndicator_stepBoundaryChange`: hence the characteristic functions of the
  fluctuation and the region `Λ_{n+1}` are the same at `A = Ψ_{n+1}(A')` and at `A'`.
* `measurable_boundaryChange`, `Scales.measurable_stepBoundaryChange`: `Ψ_{n+1}` is a Borel
  function of the boundary field and the variable.

## Implementation notes

* **The logarithm.**  `ψ_b(A') = g⁻¹ Ψ(g A', -ω_b(A') 𝐇(b))` with the function `Ψ` of
  `lem:product` on `𝔤` (`GaugeGroup.LieSpace.psi`), as in the Core's proof of
  `prop:boundary-change`(ii); `Ψ(X, Y)` is `(1/i) log(e^{iX} e^{iY})` with the logarithm series,
  projected onto `𝔤`.  It is the Core's `ψ_b` where `g ‖A'‖ + ω ‖𝐇(b)‖ < 1/10` (`val_psi`; for a
  compact group on `g ‖A'‖ + ω ‖𝐇(b)‖ < log 2`, `val_psi_of_lt_log_two`), which contains the set
  `g ‖A'‖ < 1/64`, `‖𝐇(b)‖ ≤ 1/768` of the proof of `prop:boundary-change`(ii); elsewhere it is
  junk.  The norms are the operator norms of the matrices.
* **The boundary field** is an argument: a function `H` on the bonds with values in `𝔤`.  For a
  label it is `Label.stepBoundaryFieldLie` (`Core/LabelBoundaryField.lean`).
* **The bonds.**  `Ψ_{n+1}` is defined on the functions on any set `β` of bonds, with sets
  `𝖲, 𝖳 ⊆ β` (`boundaryChange`).  On the fluctuation fields of a step, functions on a set `T` of
  bonds of the unit lattice of `T^{(n+1)}`, the sets `𝖲` and `𝖳` and the field `H` are given on
  the bonds of `T^{(n)}` (`Scales.stepBoundaryChange`, through `Scales.bondOfUnitBond`); the tests
  read the field through `Scales.fluctOnBonds`.  For the step, `𝖳` is `CubeSystem.fluctTestBonds`
  and `𝖲` is `Label.stepBoundaryBonds` of the new label.
* **The dichotomy** (`boundaryChange_apply_eq_or`) asks `g ‖A'(b)‖ ≤ 1/64` (the set `𝒜'` of
  `prop:boundary-change`), `‖𝐇(b)‖ ≤ η` with `24 η ≤ ϑ` and `η ≤ 1/32`.  The Core's proof has
  `‖𝐇(b)‖ ≤ h ≤ ϑ_n/C₁₃` with `C₁₃ ≥ 2 C_Ψ` and `h ≤ 1/768`; upstream's
  `CoreLean.BoundaryChangeArith.h_small` derives `h ≤ ϑ_n/C₁₃` and `h ≤ ϑ_n/12 ≤ 1/768` from the
  hypotheses of the proposition, and `BoundaryChangeArith.dpsi_bound` the bound of the derivative
  for (ii); these give the hypotheses here.  With upstream's constant `C_Ψ = 256` of
  `eq:product-lipschitz` (`CoreLean.psi_lipschitz`; the Core has `C_Ψ = 64`) the move is
  `g ‖A - A'‖ ≤ 5h` instead of `2h`, and `24 h ≤ ϑ` gives `g ‖A‖ ≥ (40/33 - 5/24) ϑ > ϑ` as the
  Core's `(40/33 - 1/6) ϑ > ϑ`.

## The next steps

`prop:boundary-change` and `eq:boundary-change-identity` for a step are in
`Core/BoundaryChangeProp.lean`, and the domains `𝒜`, `𝒜'` of (ii) in
`Core/BoundaryChangeDomain.lean`.  This file gives their elementary parts: the bound (i) on
`𝐇^{(n)}` enters the dichotomy as `η`.  For (ii), the smoothness of `ψ_b` rests on
`contDiff_boundaryCutoff`, `contDiffAt_boundaryRho` and the analyticity of `Ψ`
(`CoreLean.analyticOnNhd_psi`); its derivative and its inverse come from upstream's
`CoreLean.RetainedUnit.hasFDerivAt_psiL2` and `CoreLean.RetainedUnit.psi_neg_psi` through
`GaugeGroup.LieSpace.equivLieSub_psi`, and the Jacobian of `Ψ_{n+1}` is the product over the bonds
of those of `boundaryBondMap`.  (iii) is `boundaryChange_apply_eq_or` and its corollaries for the
tests of the fluctuation and the region, and, for the tests of the deviation,
`expChart_smul_boundaryShift` at `ω = 1` and the bounds of `lem:old-tests`(iii) at `ω < 1`.

## References

* Core, `def:boundary-field`(iv), `eq:boundary-change`, `prop:boundary-change` and its proof,
  `def:step-regions`(v), (vi), `lem:region-cascade`(iv), `lem:product`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The cut-off `φ₁` -/

/-- **The cut-off `φ₁`** (Core, `def:boundary-field`(iv)): a `C^∞` function with values in
`[0, 1]` which vanishes on `(-∞, 4/3]` and equals one on `[5/3, ∞)`.  The Core fixes some such
function "once and for all"; this is the smooth step `Real.smoothStep (4/3) (5/3)`, that is,
`t ↦ smoothTransition(3t - 4)`. -/
def boundaryCutoff : ℝ → ℝ := Real.smoothStep (4 / 3) (5 / 3)

theorem boundaryCutoff_nonneg (t : ℝ) : 0 ≤ boundaryCutoff t := Real.smoothStep_nonneg _ _ _

theorem boundaryCutoff_le_one (t : ℝ) : boundaryCutoff t ≤ 1 := Real.smoothStep_le_one _ _ _

/-- `φ₁(t) = 0` exactly for `t ≤ 4/3`. -/
theorem boundaryCutoff_eq_zero_iff {t : ℝ} : boundaryCutoff t = 0 ↔ t ≤ 4 / 3 :=
  Real.smoothStep_eq_zero_iff (by norm_num)

/-- `φ₁` vanishes on `[0, 4/3]`. -/
theorem boundaryCutoff_eq_zero_of_le {t : ℝ} (ht : t ≤ 4 / 3) : boundaryCutoff t = 0 :=
  boundaryCutoff_eq_zero_iff.2 ht

/-- `φ₁` equals one on `[5/3, ∞)`. -/
theorem boundaryCutoff_eq_one_of_le {t : ℝ} (ht : 5 / 3 ≤ t) : boundaryCutoff t = 1 :=
  Real.smoothStep_eq_one_of_le (by norm_num) ht

/-- `φ₁` is `C^∞`. -/
theorem contDiff_boundaryCutoff {k : ℕ∞} : ContDiff ℝ k boundaryCutoff :=
  Real.contDiff_smoothStep _ _

theorem continuous_boundaryCutoff : Continuous boundaryCutoff :=
  Real.continuous_smoothStep _ _

/-! ### The exponent `p` and the function `ρ` -/

/-- There is an even `p ≠ 0` with `N^{1/p} ≤ 11/10`: `p = 10N + 2`, by Bernoulli's inequality
`(11/10)^p ≥ 1 + p/10 ≥ N`. -/
theorem exists_boundaryExponent (N : ℕ) :
    ∃ p : ℕ, Even p ∧ p ≠ 0 ∧ (N : ℝ) ^ (1 / p : ℝ) ≤ 11 / 10 := by
  refine ⟨2 * (5 * N + 1), even_two_mul _, by omega, ?_⟩
  set p := 2 * (5 * N + 1) with hpN
  have hp : (0 : ℝ) < p := by positivity
  have hb : (N : ℝ) ≤ (11 / 10) ^ p :=
    calc (N : ℝ) ≤ 1 + (p : ℝ) * (1 / 10) := by
          rw [hpN]
          push_cast
          linarith
      _ ≤ (1 + 1 / 10) ^ p := one_add_mul_le_pow (by norm_num) p
      _ = (11 / 10) ^ p := by norm_num
  calc (N : ℝ) ^ (1 / p : ℝ) ≤ ((11 / 10 : ℝ) ^ p) ^ (1 / p : ℝ) :=
        Real.rpow_le_rpow (by positivity) hb (by positivity)
    _ = 11 / 10 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp.ne',
          Real.rpow_one]

open scoped Classical in
/-- **The exponent `p` of `ρ`** (Core, `def:boundary-field`(iv)): the smallest even integer
`p > 0` with `N^{1/p} ≤ 11/10`. -/
def boundaryExponent (N : ℕ) : ℕ := Nat.find (exists_boundaryExponent N)

theorem even_boundaryExponent (N : ℕ) : Even (boundaryExponent N) :=
  (Nat.find_spec (exists_boundaryExponent N)).1

theorem boundaryExponent_ne_zero (N : ℕ) : boundaryExponent N ≠ 0 :=
  (Nat.find_spec (exists_boundaryExponent N)).2.1

theorem rpow_boundaryExponent_le (N : ℕ) :
    (N : ℝ) ^ (1 / boundaryExponent N : ℝ) ≤ 11 / 10 :=
  (Nat.find_spec (exists_boundaryExponent N)).2.2

/-- `p` is the smallest such exponent. -/
theorem boundaryExponent_le {N p : ℕ} (hp : Even p) (hp0 : p ≠ 0)
    (h : (N : ℝ) ^ (1 / p : ℝ) ≤ 11 / 10) : boundaryExponent N ≤ p :=
  Nat.find_min' (exists_boundaryExponent N) ⟨hp, hp0, h⟩

variable {G : GaugeGroup N} {hG : G.LieInput}

variable (hG) in
/-- **The function `ρ(X) = (Tr X^p)^{1/p}`** on `𝔤` (Core, `def:boundary-field`(iv)), with the
unnormalised trace and the exponent `p = boundaryExponent N`: the Schatten `p`-norm of the
Hermitian matrix `X`, equivalent to its operator norm (`norm_val_le_boundaryRho`,
`boundaryRho_le`) and `C^∞` away from `0` (`contDiffAt_boundaryRho`). -/
def boundaryRho (X : LieSpace hG) : ℝ :=
  ((val X ^ boundaryExponent N).trace.re) ^ (1 / boundaryExponent N : ℝ)

/-- **`‖X‖ ≤ ρ(X)`** (operator norm). -/
theorem norm_val_le_boundaryRho (X : LieSpace hG) : ‖val X‖ ≤ boundaryRho hG X :=
  (LieSpace.isHermitian_val X).l2_opNorm_le_re_trace_pow_rpow (even_boundaryExponent N)
    (boundaryExponent_ne_zero N)

/-- **`ρ(X) ≤ (11/10)‖X‖`** (operator norm). -/
theorem boundaryRho_le (X : LieSpace hG) : boundaryRho hG X ≤ 11 / 10 * ‖val X‖ := by
  refine ((LieSpace.isHermitian_val X).re_trace_pow_rpow_le (even_boundaryExponent N)
    (boundaryExponent_ne_zero N)).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (rpow_boundaryExponent_le N) (norm_nonneg _)

theorem boundaryRho_nonneg (X : LieSpace hG) : 0 ≤ boundaryRho hG X :=
  (norm_nonneg _).trans (norm_val_le_boundaryRho X)

/-- **`ρ` is `C^∞` away from `0`.** -/
theorem contDiffAt_boundaryRho {X : LieSpace hG} (hX : X ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (boundaryRho hG) X := by
  have hpos : 0 < ((val X) ^ boundaryExponent N).trace.re := by
    have h0 : 0 < ‖val X‖ := norm_pos_iff.2 fun h ↦ hX (val_injective (by rw [h, map_zero]))
    exact (pow_pos h0 _).trans_le ((LieSpace.isHermitian_val X).l2_opNorm_pow_le_re_trace_pow
      (even_boundaryExponent N) (boundaryExponent_ne_zero N))
  exact (Matrix.contDiffAt_re_trace_pow_rpow _ hpos).comp X (valL (hG := hG)).contDiff.contDiffAt

theorem continuous_boundaryRho : Continuous (boundaryRho hG) := by
  unfold boundaryRho
  refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by positivity)
  exact Complex.continuous_re.comp (continuous_val.pow _).matrix_trace

/-! ### The weights `ω_b`, the maps `ψ_b` and `Ψ_{n+1}` -/

variable {β : Type*}

open scoped Classical in
/-- **The weight `ω_b(A')`** (Core, `def:boundary-field`(iv)): `φ₁(g ρ(A')/ϑ)` at a bond `b` of
the set `𝖳` of the tests of the fluctuation, and `1` at the other bonds. -/
def boundaryWeight (g ϑ : ℝ) (Tb : Set β) (b : β) (X : LieSpace hG) : ℝ :=
  if b ∈ Tb then boundaryCutoff (g * boundaryRho hG X / ϑ) else 1

theorem boundaryWeight_of_mem {g ϑ : ℝ} {Tb : Set β} {b : β} (hb : b ∈ Tb) (X : LieSpace hG) :
    boundaryWeight g ϑ Tb b X = boundaryCutoff (g * boundaryRho hG X / ϑ) := by
  simp [boundaryWeight, hb]

theorem boundaryWeight_of_notMem {g ϑ : ℝ} {Tb : Set β} {b : β} (hb : b ∉ Tb) (X : LieSpace hG) :
    boundaryWeight g ϑ Tb b X = 1 := by
  simp [boundaryWeight, hb]

theorem boundaryWeight_nonneg (g ϑ : ℝ) (Tb : Set β) (b : β) (X : LieSpace hG) :
    0 ≤ boundaryWeight g ϑ Tb b X := by
  unfold boundaryWeight
  split_ifs
  exacts [boundaryCutoff_nonneg _, zero_le_one]

theorem boundaryWeight_le_one (g ϑ : ℝ) (Tb : Set β) (b : β) (X : LieSpace hG) :
    boundaryWeight g ϑ Tb b X ≤ 1 := by
  unfold boundaryWeight
  split_ifs
  exacts [boundaryCutoff_le_one _, le_rfl]

/-- **`ω_b(A') = 0` below the threshold** (Core, the proof of `prop:boundary-change`(iii)): at a
bond of `𝖳` with `g ρ(A') ≤ (4/3)ϑ`. -/
theorem boundaryWeight_eq_zero {g ϑ : ℝ} (hϑ : 0 < ϑ) {Tb : Set β} {b : β} (hb : b ∈ Tb)
    {X : LieSpace hG} (hX : g * boundaryRho hG X ≤ 4 / 3 * ϑ) : boundaryWeight g ϑ Tb b X = 0 := by
  rw [boundaryWeight_of_mem hb, boundaryCutoff_eq_zero_iff, div_le_iff₀ hϑ]
  exact hX

/-- **A positive weight means a large field** (Core, the proof of `prop:boundary-change`(iii)):
at a bond of `𝖳`, `ω_b(A') > 0` gives `g ρ(A') > (4/3)ϑ`. -/
theorem lt_mul_boundaryRho_of_boundaryWeight_ne_zero {g ϑ : ℝ} (hϑ : 0 < ϑ) {Tb : Set β} {b : β}
    (hb : b ∈ Tb) {X : LieSpace hG} (h : boundaryWeight g ϑ Tb b X ≠ 0) :
    4 / 3 * ϑ < g * boundaryRho hG X :=
  not_le.1 fun h' ↦ h (boundaryWeight_eq_zero hϑ hb h')

theorem continuous_boundaryWeight (g ϑ : ℝ) (Tb : Set β) (b : β) :
    Continuous (boundaryWeight (hG := hG) g ϑ Tb b) := by
  unfold boundaryWeight
  split_ifs
  · exact continuous_boundaryCutoff.comp ((continuous_const.mul continuous_boundaryRho).div_const _)
  · exact continuous_const

/-- The weight of a bond for the preimage of `𝖳` under a map of the bonds is the weight of its
image. -/
@[simp]
theorem boundaryWeight_preimage {γ : Type*} (f : γ → β) (g ϑ : ℝ) (Tb : Set β) (c : γ)
    (X : LieSpace hG) : boundaryWeight g ϑ (f ⁻¹' Tb) c X = boundaryWeight g ϑ Tb (f c) X := by
  by_cases h : f c ∈ Tb
  · rw [boundaryWeight_of_mem (show c ∈ f ⁻¹' Tb from h), boundaryWeight_of_mem h]
  · rw [boundaryWeight_of_notMem (show c ∉ f ⁻¹' Tb from h), boundaryWeight_of_notMem h]

variable (hG) in
/-- **The map `ψ_b`** (Core, `eq:boundary-change`) at a weight `w = ω_b(A')` and a value
`H = 𝐇^{(n)}(b)` of the boundary field: `ψ(A') = (1/(i g)) log(e^{i g A'} e^{-i w H})`, written
`g⁻¹ Ψ(g A', -w H)` with the function `Ψ` of `lem:product` on `𝔤` (`LieSpace.psi`), as in the
Core's proof of `prop:boundary-change`(ii).  It is junk where `g ‖A'‖ + w ‖H‖ ≥ 1/10`. -/
def boundaryShift (g w : ℝ) (H X : LieSpace hG) : LieSpace hG :=
  g⁻¹ • LieSpace.psi hG (g • X) (-(w • H))

/-- **No move at the weight `0`**: `ψ(A') = A'` if `w = 0`, for `g ≠ 0` and `|g| ‖A'‖ < 1/4`
(`Ψ(X, 0) = X`). -/
theorem boundaryShift_zero_weight {g : ℝ} (hg : g ≠ 0) (H : LieSpace hG) {X : LieSpace hG}
    (hX : |g| * ‖val X‖ < 1 / 4) : boundaryShift hG g 0 H X = X := by
  rw [boundaryShift, zero_smul, neg_zero, LieSpace.psi_zero_right (by rwa [map_smul, norm_smul,
    Real.norm_eq_abs]), smul_smul, inv_mul_cancel₀ hg, one_smul]

/-- **The defining identity of `ψ`**: `e^{i g ψ(A')} = e^{i g A'} e^{-i w H}` for
`|g| ‖A'‖ + |w| ‖H‖ < 1/10` and `g ≠ 0`. -/
theorem expChart_smul_boundaryShift {g w : ℝ} (hg : g ≠ 0) {H X : LieSpace hG}
    (h : |g| * ‖val X‖ + |w| * ‖val H‖ < 1 / 10) :
    expChart (g • boundaryShift hG g w H X) = expChart (g • X) * (expChart (w • H))⁻¹ := by
  rw [boundaryShift, smul_smul, mul_inv_cancel₀ hg, one_smul, expChart_psi, expChart_neg]
  simpa [norm_smul] using h

/-- **The size of the move** (Core, the proof of `prop:boundary-change`(iii), by
`eq:product-lipschitz`): `g ‖ψ(A') - A'‖ ≤ (1 + 256 g ‖A'‖) ‖H‖` for `g > 0`, `0 ≤ w ≤ 1`,
`g ‖A'‖ ≤ 1/32` and `‖H‖ ≤ 1/32`. -/
theorem norm_val_boundaryShift_sub_le {g w : ℝ} (hg : 0 < g) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    {H X : LieSpace hG} (hX : g * ‖val X‖ ≤ 1 / 32) (hH : ‖val H‖ ≤ 1 / 32) :
    g * ‖val (boundaryShift hG g w H X) - val X‖ ≤ (1 + 256 * (g * ‖val X‖)) * ‖val H‖ := by
  have hgX : ‖val (g • X)‖ = g * ‖val X‖ := by
    rw [LinearMap.map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hg]
  have hwH : ‖val (-(w • H))‖ = w * ‖val H‖ := by
    rw [map_neg, norm_neg, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw₀]
  have hwH' : w * ‖val H‖ ≤ ‖val H‖ := mul_le_of_le_one_left (norm_nonneg _) hw₁
  have h := norm_val_psi_sub_le (hG := hG) (X := g • X) (Y := -(w • H)) (by rw [hgX]; exact hX)
    (by rw [hwH]; exact hwH'.trans hH)
  rw [hgX, hwH] at h
  have e : g * ‖val (boundaryShift hG g w H X) - val X‖ =
      ‖val (LieSpace.psi hG (g • X) (-(w • H))) - val (g • X)‖ := by
    rw [boundaryShift, map_smul, map_smul (val (hG := hG)) g X, ← norm_smul_of_nonneg hg.le,
      smul_sub, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  rw [e]
  refine h.trans (mul_le_mul_of_nonneg_left hwH' (by positivity))

variable (hG) in
/-- `ψ` is a Borel function of the weight, the value of the boundary field and the variable. -/
theorem measurable_boundaryShift (g : ℝ) :
    Measurable fun p : ℝ × LieSpace hG × LieSpace hG ↦ boundaryShift hG g p.1 p.2.1 p.2.2 := by
  have h := (measurable_psi hG).comp (f := fun p : ℝ × LieSpace hG × LieSpace hG ↦
    (g • p.2.2, -(p.1 • p.2.1))) (by fun_prop)
  exact h.const_smul g⁻¹

open scoped Classical in
/-- **The map of the variable of a bond under `Ψ_{n+1}`** (Core, `def:boundary-field`(iv)):
`ψ_b = boundaryShift g (ω_b(A')) (H b)` at a bond `b ∈ 𝖲`, for the weight `ω_b` of the set `𝖳`
(`boundaryWeight`), and the identity at the other bonds. -/
def boundaryBondMap (g ϑ : ℝ) (Sb Tb : Set β) (H : β → LieSpace hG) (b : β) (X : LieSpace hG) :
    LieSpace hG :=
  if b ∈ Sb then boundaryShift hG g (boundaryWeight g ϑ Tb b X) (H b) X else X

/-- **The change of variables `Ψ_{n+1}`** (Core, `def:boundary-field`(iv)): the map of the
functions `A'` on a set `β` of bonds with values in `𝔤` which acts as `ψ_b` on the variable of
each bond `b ∈ 𝖲` and as the identity on the others (`boundaryBondMap`), for the weights `ω_b`
of the set `𝖳`, the coupling `g = g_n`, the threshold `ϑ = ϑ_n` and the boundary field
`H = 𝐇^{(n)}`.  It is the product `Pi.map` of the maps of the bonds, so that its Jacobian is the
product of theirs. -/
def boundaryChange (g ϑ : ℝ) (Sb Tb : Set β) (H : β → LieSpace hG) :
    (β → LieSpace hG) → β → LieSpace hG :=
  Pi.map (boundaryBondMap g ϑ Sb Tb H)

variable {g ϑ : ℝ} {Sb Tb : Set β} {H A : β → LieSpace hG} {b : β}

@[simp]
theorem boundaryChange_apply :
    boundaryChange g ϑ Sb Tb H A b = boundaryBondMap g ϑ Sb Tb H b (A b) :=
  rfl

theorem boundaryBondMap_of_mem (hb : b ∈ Sb) (X : LieSpace hG) :
    boundaryBondMap g ϑ Sb Tb H b X = boundaryShift hG g (boundaryWeight g ϑ Tb b X) (H b) X := by
  simp [boundaryBondMap, hb]

theorem boundaryBondMap_of_notMem (hb : b ∉ Sb) (X : LieSpace hG) :
    boundaryBondMap g ϑ Sb Tb H b X = X := by
  simp [boundaryBondMap, hb]

theorem boundaryChange_apply_of_mem (hb : b ∈ Sb) :
    boundaryChange g ϑ Sb Tb H A b =
      boundaryShift hG g (boundaryWeight g ϑ Tb b (A b)) (H b) (A b) :=
  boundaryBondMap_of_mem hb _

/-- **`Ψ_{n+1}` is the identity outside `𝖲`.** -/
theorem boundaryChange_apply_of_notMem (hb : b ∉ Sb) : boundaryChange g ϑ Sb Tb H A b = A b :=
  boundaryBondMap_of_notMem hb _

/-- **`Ψ_{n+1}` moves no variable of weight `0`**: `A(b) = A'(b)` where `ω_b(A'(b)) = 0`, for
`g ≠ 0` and `|g| ‖A'(b)‖ < 1/4`. -/
theorem boundaryChange_apply_of_weight_eq_zero (hg : g ≠ 0) (hA : |g| * ‖val (A b)‖ < 1 / 4)
    (hw : boundaryWeight g ϑ Tb b (A b) = 0) : boundaryChange g ϑ Sb Tb H A b = A b := by
  by_cases hb : b ∈ Sb
  · rw [boundaryChange_apply_of_mem hb, hw, boundaryShift_zero_weight hg _ hA]
  · exact boundaryChange_apply_of_notMem hb

/-- **`Ψ_{n+1}` moves no variable of `𝖳` below the threshold** (Core, the proof of
`prop:boundary-change`(iii)): `A(b) = A'(b)` at a bond `b ∈ 𝖳` with `g ρ(A'(b)) ≤ (4/3)ϑ`, for
`g > 0`, `ϑ > 0` and `g ‖A'(b)‖ < 1/4`. -/
theorem boundaryChange_apply_of_mul_boundaryRho_le (hg : 0 < g) (hϑ : 0 < ϑ) (hb : b ∈ Tb)
    (hA : g * ‖val (A b)‖ < 1 / 4) (hρ : g * boundaryRho hG (A b) ≤ 4 / 3 * ϑ) :
    boundaryChange g ϑ Sb Tb H A b = A b :=
  boundaryChange_apply_of_weight_eq_zero hg.ne' (by rwa [abs_of_pos hg])
    (boundaryWeight_eq_zero hϑ hb hρ)

/-- **The dichotomy of `prop:boundary-change`(iii)**: at a bond `b ∈ 𝖳` with `g ‖A'(b)‖ ≤ 1/64`,
if the boundary field is small, `‖H(b)‖ ≤ η` with `24 η ≤ ϑ` and `η ≤ 1/32`, then at
`A = Ψ_{n+1}(A')` either `A(b) = A'(b)` or both `g ‖A(b)‖` and `g ‖A'(b)‖` are at least `ϑ`.
The Core's proof has `‖𝐇^{(n)}(b)‖ ≤ h ≤ ϑ_n/C₁₃` with `C₁₃ ≥ 2C_Ψ ≥ 24` and `h ≤ 1/768`, by
`prop:boundary-change`(i) and the hypotheses of the proposition (see the implementation notes on
the constant `C_Ψ`). -/
theorem boundaryChange_apply_eq_or (hg : 0 < g) (hϑ : 0 < ϑ) (hb : b ∈ Tb)
    (hA : g * ‖val (A b)‖ ≤ 1 / 64) {η : ℝ} (hH : ‖val (H b)‖ ≤ η) (hη : 24 * η ≤ ϑ)
    (hη' : η ≤ 1 / 32) :
    boundaryChange g ϑ Sb Tb H A b = A b ∨
      ϑ ≤ g * ‖val (boundaryChange g ϑ Sb Tb H A b)‖ ∧ ϑ ≤ g * ‖val (A b)‖ := by
  by_cases hbS : b ∈ Sb
  swap
  · exact Or.inl (boundaryChange_apply_of_notMem hbS)
  by_cases hw : boundaryWeight g ϑ Tb b (A b) = 0
  · exact Or.inl (boundaryChange_apply_of_weight_eq_zero hg.ne' (by rw [abs_of_pos hg]; linarith)
      hw)
  right
  -- `g ρ(A') > (4/3)ϑ`, so `g ‖A'‖ > (40/33)ϑ`
  have hρ := lt_mul_boundaryRho_of_boundaryWeight_ne_zero hϑ hb hw
  have hρle := boundaryRho_le (A b)
  have hA' : 40 / 33 * ϑ < g * ‖val (A b)‖ := by nlinarith
  -- the move is at most `5η`
  have hmove := norm_val_boundaryShift_sub_le (hG := hG) (H := H b) (X := A b) hg
    (boundaryWeight_nonneg g ϑ Tb b (A b)) (boundaryWeight_le_one g ϑ Tb b (A b)) (by linarith)
    (hH.trans hη')
  rw [← boundaryChange_apply_of_mem (A := A) (ϑ := ϑ) hbS] at hmove
  have hmove' : g * ‖val (boundaryChange g ϑ Sb Tb H A b) - val (A b)‖ ≤ 5 * η := by
    refine hmove.trans ?_
    have := norm_nonneg (val (H b))
    nlinarith
  have htri := norm_sub_norm_le (val (A b)) (val (boundaryChange g ϑ Sb Tb H A b))
  rw [norm_sub_rev] at htri
  constructor <;> nlinarith

/-- **The two cases of the move of a bond of `𝖲`** (Core, the proof of
`prop:boundary-change`(iii)): at a bond `b ∈ 𝖲` with `g ‖A'(b)‖ ≤ 1/64`, if
`‖H(b)‖ ≤ η ≤ 1/32`, then at `A = Ψ_{n+1}(A')` either the weight `ω_b(A'(b))` is `1` and
`e^{i g A(b)} = e^{i g A'(b)} e^{-i H(b)}` (`expChart_smul_boundaryShift`), or `b ∈ 𝖳`,
`g ‖A'(b)‖ < (5/3) ϑ` and `g ‖A(b) - A'(b)‖ ≤ 5 η` (`norm_val_boundaryShift_sub_le`). -/
theorem boundaryChange_apply_expChart_eq_or (hg : 0 < g) (hϑ : 0 < ϑ) (hbS : b ∈ Sb)
    (hA : g * ‖val (A b)‖ ≤ 1 / 64) {η : ℝ} (hH : ‖val (H b)‖ ≤ η) (hη : η ≤ 1 / 32) :
    expChart (g • boundaryChange g ϑ Sb Tb H A b) = expChart (g • A b) * (expChart (H b))⁻¹ ∨
      b ∈ Tb ∧ g * ‖val (A b)‖ < 5 / 3 * ϑ ∧
        g * ‖val (boundaryChange g ϑ Sb Tb H A b) - val (A b)‖ ≤ 5 * η := by
  have hH0 := norm_nonneg (val (H b))
  by_cases hw : boundaryWeight g ϑ Tb b (A b) = 1
  · left
    rw [boundaryChange_apply_of_mem hbS, hw, expChart_smul_boundaryShift hg.ne'
      (by rw [abs_of_pos hg, abs_one]; linarith), one_smul]
  right
  have hT : b ∈ Tb := by
    by_contra hT
    exact hw (boundaryWeight_of_notMem hT _)
  have hρ : g * boundaryRho hG (A b) < 5 / 3 * ϑ := by
    by_contra hρ
    refine hw ?_
    rw [boundaryWeight_of_mem hT]
    exact boundaryCutoff_eq_one_of_le ((le_div_iff₀ hϑ).2 (not_lt.1 hρ))
  refine ⟨hT, (mul_le_mul_of_nonneg_left (norm_val_le_boundaryRho _) hg.le).trans_lt hρ, ?_⟩
  have hmove := norm_val_boundaryShift_sub_le (hG := hG) (H := H b) (X := A b) hg
    (boundaryWeight_nonneg g ϑ Tb b (A b)) (boundaryWeight_le_one g ϑ Tb b (A b)) (by linarith)
    (hH.trans hη)
  rw [← boundaryChange_apply_of_mem (A := A) (ϑ := ϑ) hbS] at hmove
  refine hmove.trans ?_
  have := mul_nonneg hg.le (norm_nonneg (val (A b)))
  nlinarith

/-- **`Ψ_{n+1}` is a Borel function of the boundary field and the variable.** -/
theorem measurable_boundaryChange (g ϑ : ℝ) (Sb Tb : Set β) :
    Measurable fun p : (β → LieSpace hG) × (β → LieSpace hG) ↦
      boundaryChange g ϑ Sb Tb p.1 p.2 := by
  classical
  refine measurable_pi_iff.2 fun b ↦ ?_
  simp only [boundaryChange_apply]
  unfold boundaryBondMap
  split_ifs
  · have hw : Measurable fun p : (β → LieSpace hG) × (β → LieSpace hG) ↦
        boundaryWeight g ϑ Tb b (p.2 b) :=
      (continuous_boundaryWeight g ϑ Tb b).measurable.comp (measurable_pi_apply b |>.comp
        measurable_snd)
    -- elaborated without the expected type: unifying the composition with it unfolds `ψ`
    have h := (measurable_boundaryShift hG g).comp (hw.prodMk (((measurable_pi_apply b).comp
      measurable_fst).prodMk ((measurable_pi_apply b).comp measurable_snd)))
    exact h
  · exact (measurable_pi_apply b).comp measurable_snd

/-! ### The change of variables of a step and the tests of the fluctuation -/

namespace Scales

variable (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k)
  (T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1))))

/-- **The change of variables `Ψ_{n+1}` of a step** (Core, `def:boundary-field`(iv)) on the
fluctuation fields `A'`, functions on a set `T` of bonds of the unit lattice of `T^{(n+1)}` (for
the step, `𝖻^*(Ω_{n+1})`, `Scales.unitStarBonds`), for the sets `𝖲`, `𝖳` and the boundary field
`H` given on the bonds of `T^{(n)}`: `boundaryChange` along the bond of `T^{(n)}` of each bond of
`T` (`Scales.unitBond`). -/
def stepBoundaryChange (g ϑ : ℝ) (Sb Tb : Set (Fin 4 × Site (S.cellNum n)))
    (H : Fin 4 × Site (S.cellNum n) → LieSpace hG) (A : T → LieSpace hG) : T → LieSpace hG :=
  boundaryChange g ϑ (S.bondOfUnitBond n hn T ⁻¹' Sb) (S.bondOfUnitBond n hn T ⁻¹' Tb)
    (fun t ↦ H (S.bondOfUnitBond n hn T t)) A

variable {S n hn T}

/-- **`Ψ_{n+1}` read on the bonds of `T^{(n)}`**: at a bond of `T`, the field `Ψ_{n+1}(A')` read on
the bonds of `T^{(n)}` is `boundaryChange` of the field `A'` read there. -/
theorem fluctOnBonds_stepBoundaryChange {g ϑ : ℝ} {Sb Tb : Set (Fin 4 × Site (S.cellNum n))}
    {H : Fin 4 × Site (S.cellNum n) → LieSpace hG} (A : T → LieSpace hG)
    {b : Fin 4 × Site (S.cellNum n)} (hb : S.unitBond n hn b ∈ T) :
    S.fluctOnBonds n hn T (S.stepBoundaryChange n hn T g ϑ Sb Tb H A) b =
      boundaryChange g ϑ Sb Tb H (S.fluctOnBonds n hn T A) b := by
  have key := bondOfUnitBond_mk hb
  rw [fluctOnBonds_of_mem _ hb, stepBoundaryChange]
  by_cases hbS : b ∈ Sb
  · rw [boundaryChange_apply_of_mem hbS,
      boundaryChange_apply_of_mem (b := (⟨_, hb⟩ : T)) (by rwa [Set.mem_preimage, key]),
      boundaryWeight_preimage, key, fluctOnBonds_of_mem _ hb]
  · rw [boundaryChange_apply_of_notMem hbS,
      boundaryChange_apply_of_notMem (b := (⟨_, hb⟩ : T)) (by rwa [Set.mem_preimage, key]),
      fluctOnBonds_of_mem _ hb]

/-- **The dichotomy of `prop:boundary-change`(iii) for the magnitudes of a step**: at a bond `b`
of `𝖳`, the magnitudes `g ‖A(b)‖` of `A = Ψ_{n+1}(A')` and of `A'`, read on the bonds of
`T^{(n)}`, are equal or both at least `ϑ`, if `g ‖A'‖ ≤ 1/64` and `‖H‖ ≤ η` on `𝖲` with
`24 η ≤ ϑ`, `η ≤ 1/32` (`boundaryChange_apply_eq_or`). -/
theorem fluctMagnitude_stepBoundaryChange_eq_or {g ϑ : ℝ} (hg : 0 < g) (hϑ : 0 < ϑ)
    {Sb Tb : Set (Fin 4 × Site (S.cellNum n))} {H : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    {A : T → LieSpace hG} (hA : ∀ t, g * ‖val (A t)‖ ≤ 1 / 64) {η : ℝ}
    (hH : ∀ b ∈ Sb, ‖val (H b)‖ ≤ η) (hη : 24 * η ≤ ϑ) (hη' : η ≤ 1 / 32)
    {b : Fin 4 × Site (S.cellNum n)} (hb : b ∈ Tb) :
    fluctMagnitude g (S.fluctOnBonds n hn T (S.stepBoundaryChange n hn T g ϑ Sb Tb H A)) b =
        fluctMagnitude g (S.fluctOnBonds n hn T A) b ∨
      ENNReal.ofReal ϑ ≤
          fluctMagnitude g (S.fluctOnBonds n hn T (S.stepBoundaryChange n hn T g ϑ Sb Tb H A)) b ∧
        ENNReal.ofReal ϑ ≤ fluctMagnitude g (S.fluctOnBonds n hn T A) b := by
  by_cases hbT : S.unitBond n hn b ∈ T
  swap
  · left
    simp [fluctMagnitude, fluctOnBonds_of_notMem _ hbT]
  unfold fluctMagnitude
  rw [fluctOnBonds_stepBoundaryChange A hbT]
  by_cases hbS : b ∈ Sb
  swap
  · left
    rw [boundaryChange_apply_of_notMem hbS]
  have hA' : g * ‖val (S.fluctOnBonds n hn T A b)‖ ≤ 1 / 64 := by
    rw [fluctOnBonds_of_mem _ hbT]
    exact hA _
  rcases boundaryChange_apply_eq_or (Sb := Sb) hg hϑ hb hA' (hH b hbS) hη hη' with e | ⟨h₁, h₂⟩
  · left
    rw [e]
  · exact Or.inr ⟨ENNReal.ofReal_le_ofReal h₁, ENNReal.ofReal_le_ofReal h₂⟩

/-- **`Ψ_{n+1}` of a step is a Borel function of the boundary field and the variable.** -/
theorem measurable_stepBoundaryChange (g ϑ : ℝ) (Sb Tb : Set (Fin 4 × Site (S.cellNum n))) :
    Measurable fun p : (Fin 4 × Site (S.cellNum n) → LieSpace hG) × (T → LieSpace hG) ↦
      S.stepBoundaryChange n hn T g ϑ Sb Tb p.1 p.2 := by
  have h := (measurable_boundaryChange (hG := hG) g ϑ (S.bondOfUnitBond n hn T ⁻¹' Sb)
    (S.bondOfUnitBond n hn T ⁻¹' Tb)).comp
    (f := fun p : (Fin 4 × Site (S.cellNum n) → LieSpace hG) × (T → LieSpace hG) ↦
      ((fun t : T ↦ p.1 (S.bondOfUnitBond n hn T t)), p.2))
    ((measurable_pi_iff.2 fun t ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
      measurable_snd)
  exact h

end Scales

section StepTests

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {Ω : Finset (C.r (ord + 1) hk).Idx}
  {T : Finset (Fin 4 × Site (C.L * C.cellNum (ord + 1)))} {g ϑ : ℝ}
  {Sb : Set (Fin 4 × Site (C.cellNum ord))} {H : Fin 4 × Site (C.cellNum ord) → LieSpace hG}
  {A : T → LieSpace hG} {η : ℝ} {t : ℝ≥0∞}

/-- The dichotomy at every bond of `𝖳`, at the threshold `t ≤ ϑ`. -/
theorem fluctMagnitude_stepBoundaryChange_eq_or_of_mem_fluctTestBonds (hg : 0 < g) (hϑ : 0 < ϑ)
    (hA : ∀ u, g * ‖val (A u)‖ ≤ 1 / 64) (hH : ∀ b ∈ Sb, ‖val (H b)‖ ≤ η) (hη : 24 * η ≤ ϑ)
    (hη' : η ≤ 1 / 32) (ht : t ≤ ENNReal.ofReal ϑ) :
    ∀ b ∈ C.fluctTestBonds hk Ω,
      fluctMagnitude g (C.fluctOnBonds ord hk T
          (C.stepBoundaryChange ord hk T g ϑ Sb ↑(C.fluctTestBonds hk Ω) H A)) b =
        fluctMagnitude g (C.fluctOnBonds ord hk T A) b ∨
      t ≤ fluctMagnitude g (C.fluctOnBonds ord hk T
          (C.stepBoundaryChange ord hk T g ϑ Sb ↑(C.fluctTestBonds hk Ω) H A)) b ∧
        t ≤ fluctMagnitude g (C.fluctOnBonds ord hk T A) b := fun _ hb ↦
  (Scales.fluctMagnitude_stepBoundaryChange_eq_or hg hϑ hA hH hη hη'
    (Finset.mem_coe.2 hb)).imp_right fun h ↦ ⟨ht.trans h.1, ht.trans h.2⟩

/-- **The characteristic functions `χ^{(n)}` of the fluctuation are the same at `A = Ψ_{n+1}(A')`
and at `A'`** (Core, `prop:boundary-change`(iii)), for a set `X` of cubes of `Ω^{∼-1}_{n+1}`, the
set `𝖳` of the tests of the fluctuation (`CubeSystem.fluctTestBonds`), and a threshold `t ≤ ϑ`,
under the hypotheses of `boundaryChange_apply_eq_or`. -/
theorem fluctPassProduct_stepBoundaryChange (hg : 0 < g) (hϑ : 0 < ϑ)
    (hA : ∀ u, g * ‖val (A u)‖ ≤ 1 / 64) (hH : ∀ b ∈ Sb, ‖val (H b)‖ ≤ η) (hη : 24 * η ≤ ϑ)
    (hη' : η ≤ 1 / 32) (ht : t ≤ ENNReal.ofReal ϑ) {X : Finset (C.s (ord + 1) hk).Idx}
    (hX : X ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 Ω)) :
    fluctPassProduct hk t (fluctMagnitude g (C.fluctOnBonds ord hk T
        (C.stepBoundaryChange ord hk T g ϑ Sb ↑(C.fluctTestBonds hk Ω) H A))) X =
      fluctPassProduct hk t (fluctMagnitude g (C.fluctOnBonds ord hk T A)) X :=
  CubeSystem.fluctPassProduct_eq_of_forall hX
    (fluctMagnitude_stepBoundaryChange_eq_or_of_mem_fluctTestBonds hg hϑ hA hH hη hη' ht)

/-- **The characteristic functions `χ^{(n)c}` of the fluctuation are the same at
`A = Ψ_{n+1}(A')` and at `A'`** (Core, `prop:boundary-change`(iii)). -/
theorem fluctFailProduct_stepBoundaryChange (hg : 0 < g) (hϑ : 0 < ϑ)
    (hA : ∀ u, g * ‖val (A u)‖ ≤ 1 / 64) (hH : ∀ b ∈ Sb, ‖val (H b)‖ ≤ η) (hη : 24 * η ≤ ϑ)
    (hη' : η ≤ 1 / 32) (ht : t ≤ ENNReal.ofReal ϑ) {X : Finset (C.s (ord + 1) hk).Idx}
    (hX : X ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 Ω)) :
    fluctFailProduct hk t (fluctMagnitude g (C.fluctOnBonds ord hk T
        (C.stepBoundaryChange ord hk T g ϑ Sb ↑(C.fluctTestBonds hk Ω) H A))) X =
      fluctFailProduct hk t (fluctMagnitude g (C.fluctOnBonds ord hk T A)) X :=
  CubeSystem.fluctFailProduct_eq_of_forall hX
    (fluctMagnitude_stepBoundaryChange_eq_or_of_mem_fluctTestBonds hg hϑ hA hH hη hη' ht)

/-- **The region `Λ_{n+1}` formed with `A = Ψ_{n+1}(A')` is the region formed with `A'`** (Core,
`prop:boundary-change`(iii), by `lem:region-cascade`(iv)), at the threshold `t = ϑ_n/K_m ≤ ϑ_n`
of the second test. -/
theorem CubeSystem.regionIndicator_stepBoundaryChange (hg : 0 < g) (hϑ : 0 < ϑ)
    (hA : ∀ u, g * ‖val (A u)‖ ≤ 1 / 64) (hH : ∀ b ∈ Sb, ‖val (H b)‖ ≤ η) (hη : 24 * η ≤ ϑ)
    (hη' : η ≤ 1 / 32) (ht : t ≤ ENNReal.ofReal ϑ) (R : Finset (C.s (ord + 1) hk).Idx)
    (Λ : Finset (C.r (ord + 1) hk).Idx) :
    C.regionIndicator hk Ω R t Λ (fluctMagnitude g (C.fluctOnBonds ord hk T
        (C.stepBoundaryChange ord hk T g ϑ Sb ↑(C.fluctTestBonds hk Ω) H A))) =
      C.regionIndicator hk Ω R t Λ (fluctMagnitude g (C.fluctOnBonds ord hk T A)) :=
  CubeSystem.regionIndicator_eq_of_forall R Λ
    (fluctMagnitude_stepBoundaryChange_eq_or_of_mem_fluctTestBonds hg hϑ hA hH hη hη' ht)

end StepTests

end WilsonLoop

end CoreLean
