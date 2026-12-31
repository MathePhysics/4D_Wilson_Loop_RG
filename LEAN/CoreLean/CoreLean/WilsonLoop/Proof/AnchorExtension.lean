module

public import CoreLean.WilsonLoop.Core.ScaleTransformInterpolation
public import CoreLean.WilsonLoop.Core.TwistedForm

/-!
# A gauge transformation with given values at the sites of a coarse lattice

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `lem:anchor-extension`: for a
set `𝒜` of sites of the lattice of a scale, about each of which the gauge field `U` has a small
gauge `u_y`, and a function `c` on `𝒜` with small values in `𝔤^c`, there is a complex gauge
transformation `v_c` with the values `e^{ic(y)}` at the points of `𝒜`, which varies slowly, so that
the transform of a slowly varying `e^{iα}U` is `e^{iα'}U` with `α' - α` of the size of `c`.

[WL] forms the product over `y` of the transformations `u_y⁻¹ exp(i φ_y c̃_y) u_y`, with cut-offs
`φ_y` whose supports overlap.  With cut-offs supported in the disjoint balls `pointBall ℓ y` the
product is the exponential of the form `λ_c` of Core `lem:twist-interpolation`
(`twistInterpolation`), and this is the definition here: `v_c = e^{iλ_c}`.  The bounds of `λ_c` and
of its covariant differences are those of the Core, and (ii) is the general estimate of
`CoreLean.WilsonLoop.Core.TwistedForm`.

## Main definitions

* `anchorExtension ℓ 𝒜 u c`: the gauge transformation `v_c`, for the unit `ℓ`.

## Main statements

* `lem:anchor-extension`(i): `anchorExtension_apply_self` (the values on `𝒜`),
  `anchorExtension_eq_one` (the support), `anchorExtension_congr`, `anchorExtension_zero` and
  `analyticOnNhd_anchorExtension` (the dependence on `c`), `norm_LogM_anchorExtension_le` (the size;
  the bound is `ε`, where [WL] has `2^{d+1} ε`), `anchorExtension_mem_complexified` and
  `anchorExtension_mem_carrier` (the values).
* `lem:anchor-extension`(ii): `gauge_anchorExtension`, `norm_anchorForm_sub_le`,
  `norm_Dfw_anchorForm_sub_le`, `anchorForm_mem_lieC`, for the form `twistedForm a U λ_c A'`;
  together `exists_form_gauge_anchorExtension`, and at a scale
  `Scales.exists_form_gauge_anchorExtension`.

## Implementation notes

* The torus, the unit `ℓ ≥ 3` and the spacing `a` are arbitrary, with `4ℓ` at most the side of the
  torus, and `𝒜` is any set of sites with distances at least `ℓ`.  [WL] has `ℓ = L^m`, `m ≥ 1`, and
  `a = 1`, `α = A'`; the fields of a scale are read as `α = a₀ A'`.
* The gauge at `y` is needed only on `pointBall ℓ y`, the sites within `ℓ/3` of `y`; the cube `□_y`
  of [WL] consists of the sites within `ℓ`.
* The norms are operator norms, as in the Core.  [WL] states (ii) for the norm `|·|`, where
  `|X| ≤ ‖X‖ ≤ √N |X|`.  Its bounds `|α| ≤ ℓ⁻¹`, `|δ_e α| ≤ ℓ⁻²` give the hypotheses here only for a
  unit `ℓ'` with `ℓ' √N ≤ ℓ`, so that nothing follows if the integer part of `ℓ / √N` is less than
  `3`.  The fields to which [WL] applies the lemma are small with the coupling:
  `‖α‖ ≤ √N |α| ≤ L^{-m}`, and similarly for the differences, and the theorem applies with the unit
  `ℓ = L^m` itself.
* The covariant differences are those of the forward directions, at every bond.  A backward
  difference is a forward one at the translated bond, up to the sign and the adjoint action of `G`.

## References

* [WL] `lem:anchor-extension`, `eq:anchor-gauge`, `eq:anchor-step`, `eq:covariant-difference`.
* Core `lem:twist-interpolation`, `lem:membership-twist`.
-/

@[expose] public section

open Complex Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The transformation -/

/-- **The gauge transformation `v_c` with the values `e^{ic(y)}` at the points `y ∈ 𝒜`** ([WL]
`lem:anchor-extension`): `v_c = e^{iλ_c}` with the form `λ_c` of Core `lem:twist-interpolation`,
`λ_c(x) = χ_y(x) Ad_{u_y(x)⁻¹u_y(y)} c(y)` near `y`. -/
def anchorExtension (ℓ : ℕ) (𝒜 : Finset (Site n)) (u : Site n → Site n → G.carrier)
    (c : Site n → Mat) (x : Site n) : GLN :=
  expU (I • twistInterpolation ℓ 𝒜 u c x)

variable {ℓ : ℕ} {𝒜 : Finset (Site n)} {u : Site n → Site n → G.carrier}
  {c : Site n → Matrix (Fin N) (Fin N) ℂ} {x y : Site n} {ε : ℝ}

/-- The balls of two different points of `𝒜` are disjoint, for every unit `ℓ > 0`. -/
theorem eq_of_mem_pointBall_of_mem_pointBall (hℓ : 0 < ℓ)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y') {y' : Site n} (hy : y ∈ 𝒜) (hy' : y' ∈ 𝒜)
    (hx : x ∈ pointBall ℓ y) (hx' : x ∈ pointBall ℓ y') : y' = y := by
  by_contra hne
  have h1 := h𝒜 y hy y' hy' (Ne.symm hne)
  have h2 := dinf_triangle y x y'
  have h3 := dinf_comm y x
  rw [mem_pointBall] at hx hx'
  omega

/-- `‖λ_c(x)‖ ≤ ε` if `‖c‖ ≤ ε` on `𝒜`, for every unit `ℓ > 0`; `norm_twistInterpolation_le` is for
`ℓ ≥ 7`. -/
theorem norm_twistInterpolation_le_of_forall (hℓ : 0 < ℓ)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y') (hε : 0 ≤ ε) (hc : ∀ y ∈ 𝒜, ‖c y‖ ≤ ε)
    (x : Site n) : ‖twistInterpolation ℓ 𝒜 u c x‖ ≤ ε := by
  by_cases h : ∃ y ∈ 𝒜, x ∈ pointBall ℓ y
  · obtain ⟨y, hy, hxy⟩ := h
    rw [twistInterpolation_eq_pointTwist hℓ c hy fun y' hy' hx' ↦
      eq_of_mem_pointBall_of_mem_pointBall hℓ h𝒜 hy hy' hxy hx', norm_pointTwist]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pointCutoff_le_one _ _ _)).trans (hc y hy)
  · push Not at h
    rwa [twistInterpolation_eq_zero hℓ c h, norm_zero]

omit [NeZero n] in
/-- `λ_c` has its values in each real subspace `S` which is stable under the adjoint action of `G`
and contains the numbers `c(y)`, `y ∈ 𝒜`. -/
theorem twistInterpolation_mem_of_forall {S : Submodule ℝ Mat}
    (hS : ∀ g ∈ G.carrier, ∀ Z ∈ S, Ad g Z ∈ S) (hc : ∀ y ∈ 𝒜, c y ∈ S) (x : Site n) :
    twistInterpolation ℓ 𝒜 u c x ∈ S := by
  rw [twistInterpolation_apply]
  exact S.sum_mem fun y hy ↦ S.smul_mem (pointCutoff ℓ y x)
    (hS _ (G.carrier.mul_mem (G.carrier.inv_mem (u y x).2) (u y y).2) _ (hc y hy))

omit [NeZero n] in
/-- `λ_c` has its values in `𝔤^c` if `c` has, for every unit. -/
theorem twistInterpolation_mem_lieC_of_forall (hG : G.LieInput) (hc : ∀ y ∈ 𝒜, c y ∈ G.lieC)
    (x : Site n) : twistInterpolation ℓ 𝒜 u c x ∈ G.lieC :=
  twistInterpolation_mem_of_forall (S := (GaugeGroup.lieCSubmodule hG).restrictScalars ℝ)
    (fun _ hg _ ↦ GaugeGroup.Ad_mem_lieC_of_mem hg) hc x

omit [NeZero n] in
/-- `λ_c` has its values in `𝔤` if `c` has, for every unit. -/
theorem twistInterpolation_mem_lie_of_forall (hG : G.LieInput) (hc : ∀ y ∈ 𝒜, c y ∈ G.lie)
    (x : Site n) : twistInterpolation ℓ 𝒜 u c x ∈ G.lie :=
  twistInterpolation_mem_of_forall (S := GaugeGroup.lieSubmodule hG)
    (fun _ hg _ ↦ GaugeGroup.Ad_mem_lie hg) hc x

/-- **`v_c(y) = e^{ic(y)}` for `y ∈ 𝒜`** ([WL] `lem:anchor-extension`(i)). -/
theorem anchorExtension_apply_self (hℓ : 0 < ℓ)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y') (hy : y ∈ 𝒜) :
    anchorExtension ℓ 𝒜 u c y = expU (I • c y) := by
  have hyy : y ∈ pointBall ℓ y := by simp [dinf_self]
  rw [anchorExtension, twistInterpolation_eq_pointTwist hℓ c hy fun y' hy' hx' ↦
    eq_of_mem_pointBall_of_mem_pointBall hℓ h𝒜 hy hy' hyy hx', pointTwist_self]

/-- **`v_c(x) = 1` unless `x` lies in one of the balls** ([WL] `lem:anchor-extension`(i)), hence
unless `x` lies in the interior of one of the cubes `□_y`. -/
theorem anchorExtension_eq_one (hℓ : 0 < ℓ) (hx : ∀ y ∈ 𝒜, x ∉ pointBall ℓ y) :
    anchorExtension ℓ 𝒜 u c x = 1 := by
  rw [anchorExtension, twistInterpolation_eq_zero hℓ c hx, smul_zero, expU_zero]

/-- **`v_c(x)` depends only on the values `c(y)` with `x` in the ball of `y`** ([WL]
`lem:anchor-extension`(i)). -/
theorem anchorExtension_congr (hℓ : 0 < ℓ) {c' : Site n → Mat}
    (h : ∀ y ∈ 𝒜, x ∈ pointBall ℓ y → c y = c' y) :
    anchorExtension ℓ 𝒜 u c x = anchorExtension ℓ 𝒜 u c' x := by
  rw [anchorExtension, anchorExtension, twistInterpolation_apply, twistInterpolation_apply]
  congr 2
  refine sum_congr rfl fun y hy ↦ ?_
  by_cases hx : x ∈ pointBall ℓ y
  · rw [h y hy hx]
  · rw [pointTwist_eq_zero hℓ _ _ hx, pointTwist_eq_zero hℓ _ _ hx]

omit [NeZero n] in
/-- `v_c = 1` for `c = 0`; with `anchorExtension_congr`, `v_c(x) = 1` if the values `c(y)` with `x`
in the ball of `y` vanish. -/
@[simp]
theorem anchorExtension_zero (ℓ : ℕ) (𝒜 : Finset (Site n)) (u : Site n → Site n → G.carrier)
    (x : Site n) : anchorExtension ℓ 𝒜 u 0 x = 1 := by
  rw [anchorExtension, map_zero, Pi.zero_apply, smul_zero, expU_zero]

/-- **`v_c(x)` is a holomorphic function of `c`** ([WL] `lem:anchor-extension`(i)). -/
theorem analyticOnNhd_anchorExtension (ℓ : ℕ) (𝒜 : Finset (Site n))
    (u : Site n → Site n → G.carrier) (x : Site n) :
    AnalyticOnNhd ℂ (fun c : Site n → Mat ↦ (anchorExtension ℓ 𝒜 u c x : Mat)) Set.univ := by
  intro c _
  have h : AnalyticAt ℂ (fun c : Site n → Mat ↦ twistInterpolation ℓ 𝒜 u c x) c :=
    (((LinearMap.proj x).comp (twistInterpolation ℓ 𝒜 u)).toContinuousLinearMap).analyticAt c
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
    (f := fun c : Site n → Mat ↦ I • twistInterpolation ℓ 𝒜 u c x) (h.fun_const_smul (c := I))

/-- **`|log v_c(x)| ≤ ε`** ([WL] `lem:anchor-extension`(i), where the bound is `2^{d+1} ε`). -/
theorem norm_LogM_anchorExtension_le (hℓ : 0 < ℓ)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y') (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hc : ∀ y ∈ 𝒜, ‖c y‖ ≤ ε) (x : Site n) :
    ‖LogM (anchorExtension ℓ 𝒜 u c x : Mat)‖ ≤ ε := by
  have h := norm_twistInterpolation_le_of_forall (u := u) hℓ h𝒜 hε hc x
  rw [anchorExtension, expU_val, LogM_exp (by
    rw [CoreLean.norm_I_smul]
    linarith [five_eighths_lt_log_two]), CoreLean.norm_I_smul]
  exact h

omit [NeZero n] in
/-- **`v_c` has its values in the complexified group** ([WL] `lem:anchor-extension`). -/
theorem anchorExtension_mem_complexified (hG : G.LieInput) (hc : ∀ y ∈ 𝒜, c y ∈ G.lieC)
    (x : Site n) : anchorExtension ℓ 𝒜 u c x ∈ G.complexified :=
  Subgroup.subset_closure ⟨_, twistInterpolation_mem_lieC_of_forall hG hc x, rfl⟩

omit [NeZero n] in
/-- **`v_c` is `G`-valued if `c` has its values in `𝔤`** ([WL] `lem:anchor-extension`(i)). -/
theorem anchorExtension_mem_carrier (hG : G.LieInput) (hc : ∀ y ∈ 𝒜, c y ∈ G.lie) (x : Site n) :
    anchorExtension ℓ 𝒜 u c x ∈ G.carrier := by
  simpa [anchorExtension] using (twistInterpolation_mem_lie_of_forall (u := u) hG hc x).2 1

/-! ### The transform of a slowly varying field -/

section Form

variable {a : ℝ} {U : Config N n} {A' : Form1 N n} {μ ν : Fin 4}

/-- **`(e^{iα}U)^{v_c} = e^{iα'}U`** ([WL] `lem:anchor-extension`(ii)), at a bond, with
`α = aA'`, `α' = a · twistedForm a U λ_c A'`. -/
theorem gauge_anchorExtension (ha : 0 < a) (hℓ : 3 ≤ ℓ)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y') (hU : U μ x ∈ G.carrier) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 256) (hc : ∀ y ∈ 𝒜, ‖c y‖ ≤ ε) (hA : ℓ * a * ‖A' μ x‖ ≤ 1) :
    (expMul (a : ℂ) A' U).gauge (anchorExtension ℓ 𝒜 u c) μ x =
      expMul (a : ℂ) (twistedForm a U (twistInterpolation ℓ 𝒜 u c) A') U μ x := by
  have h (z : Site n) := (norm_twistInterpolation_le_of_forall (u := u) (by omega) h𝒜 hε hc z).trans
    hε'
  refine gauge_expMul_eq_expMul_twistedForm ha hU (h _) (h _) ?_
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  nlinarith [mul_nonneg ha.le (norm_nonneg (A' μ x))]

/-- `α'` has its values in `𝔤^c` if `α` and `c` have. -/
theorem anchorForm_mem_lieC (hG : G.LieInput) (ha : 0 < a) (hℓ : 3 ≤ ℓ)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y') (hU : U μ x ∈ G.carrier) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 2 ^ 13) (hc : ∀ y ∈ 𝒜, ‖c y‖ ≤ ε) (hcC : ∀ y ∈ 𝒜, c y ∈ G.lieC)
    (hAC : A' μ x ∈ G.lieC) (hA : ℓ * a * ‖A' μ x‖ ≤ 1) :
    twistedForm a U (twistInterpolation ℓ 𝒜 u c) A' μ x ∈ G.lieC := by
  have h (z : Site n) := (norm_twistInterpolation_le_of_forall (u := u) (by omega) h𝒜 hε hc z).trans
    hε'
  refine twistedForm_mem_lieC hG ha hU (twistInterpolation_mem_lieC_of_forall hG hcC) hAC (h _)
    (h _) ?_
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  nlinarith [mul_nonneg ha.le (norm_nonneg (A' μ x))]

/-- **The first bound of [WL] `lem:anchor-extension`(ii)**, at a bond:
`|α'(b) - α(b)| ≤ 2¹⁴ ε ℓ⁻¹`. -/
theorem norm_anchorForm_sub_le (ha : 0 < a) (hℓ : 3 ≤ ℓ) (hn : 4 * ℓ ≤ n)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y')
    (hu : ∀ y ∈ 𝒜, IsSmallGaugeOn G a U (pointBall ℓ y) (ℓ * a) 1 (u y))
    (hU : U μ x ∈ G.carrier) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256) (hc : ∀ y ∈ 𝒜, ‖c y‖ ≤ ε)
    (hA : ℓ * a * ‖A' μ x‖ ≤ 1) :
    ℓ * a * ‖twistedForm a U (twistInterpolation ℓ 𝒜 u c) A' μ x - A' μ x‖ ≤ 2 ^ 14 * ε := by
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hlam (z : Site n) := norm_twistInterpolation_le_of_forall (u := u) (by omega) h𝒜 hε hc z
  rcases lt_or_ge ℓ 64 with h64 | h64
  · -- a small unit: the bound by the size of `c`
    have h := norm_twistedForm_sub_le_mul (A' := A') ha hU hε' (hlam _) (hlam _)
      (by nlinarith [mul_nonneg ha.le (norm_nonneg (A' μ x))])
    have h64' : (ℓ : ℝ) ≤ 64 := by exact_mod_cast h64.le
    calc _ = ℓ * (a * ‖twistedForm a U (twistInterpolation ℓ 𝒜 u c) A' μ x - A' μ x‖) := by ring
      _ ≤ 64 * (144 * ε) := by gcongr
      _ ≤ 2 ^ 14 * ε := by linarith
  · have h64' : (64 : ℝ) ≤ ℓ := by exact_mod_cast h64
    have hℓ0 : (0 : ℝ) < ℓ := by linarith
    have hD := norm_D0_twistInterpolation_le ha (by omega) hn h𝒜 hu hU hε fun y hy _ ↦ hc y hy
    have h := norm_twistedForm_sub_le (lam := twistInterpolation ℓ 𝒜 u c) (A' := A') (U := U)
      (μ := μ) (x := x) (q := 32 / ℓ) ha
      ((div_le_div_iff₀ hℓ0 two_pos).2 (by linarith)) hε' (hlam _)
      (by
        rw [Ad_sub_eq_smul_Dfw ha.ne', norm_smul, norm_real, Real.norm_of_nonneg ha.le,
          div_mul_eq_mul_div, le_div_iff₀ hℓ0]
        rw [D0] at hD
        linarith)
      (by rw [div_right_comm, div_self (by norm_num), le_div_iff₀ hℓ0]; linarith)
    calc _ = ℓ * (a * ‖twistedForm a U (twistInterpolation ℓ 𝒜 u c) A' μ x - A' μ x‖) := by ring
      _ ≤ ℓ * (12 * (32 / ℓ * ε)) := by gcongr
      _ = 384 * ε := by field_simp; ring
      _ ≤ 2 ^ 14 * ε := by linarith

/-- **The second bound of [WL] `lem:anchor-extension`(ii)**, at two neighbouring bonds:
`|(δ_e(α' - α))(b)| ≤ 2²¹ ε ℓ⁻²`. -/
theorem norm_Dfw_anchorForm_sub_le (ha : 0 < a) (hℓ : 3 ≤ ℓ) (hn : 4 * ℓ ≤ n)
    (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y')
    (hu : ∀ y ∈ 𝒜, IsSmallGaugeOn G a U (pointBall ℓ y) (ℓ * a) 1 (u y))
    (hU : ∀ μ x, U μ x ∈ G.carrier) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256) (hc : ∀ y ∈ 𝒜, ‖c y‖ ≤ ε)
    (hA : ℓ * a * ‖A' ν x‖ ≤ 1) (hA₂ : ℓ * a * ‖A' ν (x + unit n μ)‖ ≤ 1)
    (hAA : (ℓ * a) ^ 2 * ‖Dfw (a : ℂ) U μ (A' ν) x‖ ≤ 1) :
    (ℓ * a) ^ 2 * ‖Dfw (a : ℂ) U μ
      (fun z ↦ twistedForm a U (twistInterpolation ℓ 𝒜 u c) A' ν z - A' ν z) x‖ ≤ 2 ^ 21 * ε := by
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hlam (z : Site n) := norm_twistInterpolation_le_of_forall (u := u) (by omega) h𝒜 hε hc z
  rcases lt_or_ge ℓ 64 with h64 | h64
  · -- a small unit: the bound of the two terms of the difference by the size of `c`
    have h64' : (ℓ : ℝ) ≤ 64 := by exact_mod_cast h64.le
    have h (z : Site n) (hz : ℓ * a * ‖A' ν z‖ ≤ 1) := norm_twistedForm_sub_le_mul (A' := A') ha
      (hU ν z) hε' (hlam _) (hlam _) (by nlinarith [mul_nonneg ha.le (norm_nonneg (A' ν z))])
    set f : Form0 N n := fun z ↦ twistedForm a U (twistInterpolation ℓ 𝒜 u c) A' ν z - A' ν z
    have h1 : a * ‖Dfw (a : ℂ) U μ f x‖ ≤ ‖f (x + unit n μ)‖ + ‖f x‖ := by
      have h2 := norm_sub_le (Ad (U μ x) (f (x + unit n μ))) (f x)
      rwa [Ad_sub_eq_smul_Dfw ha.ne', norm_smul, norm_real, Real.norm_of_nonneg ha.le,
        GaugeGroup.opNorm_Ad (hU μ x)] at h2
    calc _ = ℓ ^ 2 * (a * (a * ‖Dfw (a : ℂ) U μ f x‖)) := by ring
      _ ≤ 64 ^ 2 * (a * (‖f (x + unit n μ)‖ + ‖f x‖)) := by gcongr
      _ = 64 ^ 2 * (a * ‖f (x + unit n μ)‖ + a * ‖f x‖) := by ring
      _ ≤ 64 ^ 2 * (144 * ε + 144 * ε) :=
        mul_le_mul_of_nonneg_left (add_le_add (h _ hA₂) (h _ hA)) (by norm_num)
      _ ≤ 2 ^ 21 * ε := by linarith
  · have h64' : (64 : ℝ) ≤ ℓ := by exact_mod_cast h64
    have hℓ0 : (0 : ℝ) < ℓ := by linarith
    have ns (Z : Mat) : ‖(a : ℂ) • Z‖ = a * ‖Z‖ := by
      rw [norm_smul, norm_real, Real.norm_of_nonneg ha.le]
    -- the first and the second differences of `λ_c`, in the unit of the lattice
    have hD (κ : Fin 4) (z : Site n) : ‖Ad (U κ z) (twistInterpolation ℓ 𝒜 u c (z + unit n κ)) -
        twistInterpolation ℓ 𝒜 u c z‖ ≤ 32 / ℓ * ε := by
      have h := norm_D0_twistInterpolation_le ha (by omega) hn h𝒜 hu (hU κ z) hε
        fun y hy _ ↦ hc y hy
      rw [Ad_sub_eq_smul_Dfw ha.ne', ns, div_mul_eq_mul_div, le_div_iff₀ hℓ0]
      rw [D0] at h
      linarith
    have hDD := norm_Dfw_D0_twistInterpolation_le (x := x) (μ := μ) (ν := ν) ha (by omega) hn h𝒜 hu
      (fun b _ ↦ hU b.1 b.2) hε fun y hy _ ↦ hc y hy
    have hq : (32 / ℓ : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hℓ0 two_pos).2 (by linarith)
    have hq1 : (32 / ℓ / 32 : ℝ) = 1 / ℓ := by rw [div_right_comm, div_self (by norm_num)]
    have h := norm_Dfw_twistedForm_sub_le (lam := twistInterpolation ℓ 𝒜 u c) (A' := A')
      (ν := ν) ha (hU μ x) hq hε' (hlam _) (hlam _) (hD μ x) (hD ν x) (hD ν _)
      (by
        rw [Ad_sub_eq_smul_Dfw ha.ne', Ad_sub_eq_smul_Dfw ha.ne', Ad_smul, ← smul_sub]
        change ‖(a : ℂ) • (Ad (U μ x) (D0 (a : ℂ) U (twistInterpolation ℓ 𝒜 u c) ν (x + unit n μ)) -
          D0 (a : ℂ) U (twistInterpolation ℓ 𝒜 u c) ν x)‖ ≤ _
        rw [Ad_sub_eq_smul_Dfw ha.ne', ns, ns, div_pow, div_mul_eq_mul_div,
          le_div_iff₀ (by positivity)]
        linarith)
      (by rw [hq1, le_div_iff₀ hℓ0]; linarith) (by rw [hq1, le_div_iff₀ hℓ0]; linarith)
      (by
        rw [div_pow, div_div, le_div_iff₀ (by positivity)]
        linarith)
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)] at h
    linarith

/-- **[WL] `lem:anchor-extension`(ii)**: let `𝒜` be a set of sites with distances at least `ℓ ≥ 3`,
near each of which the `G`-valued configuration `U` has a small gauge (`eq:anchor-gauge`), and let
`‖c(y)‖ ≤ ε ≤ 2⁻¹³` for `y ∈ 𝒜`, `c(y) ∈ 𝔤^c`.  For every field `α = aA'` with values in `𝔤^c`,
`‖α(b)‖ ≤ ℓ⁻¹` and `‖(δ_e α)(b)‖ ≤ ℓ⁻²`, the transform `(e^{iα}U)^{v_c}` is `e^{iα'}U` with
`‖α'(b) - α(b)‖ ≤ 2²¹ ε ℓ⁻¹` and `‖(δ_e(α' - α))(b)‖ ≤ 2²¹ ε ℓ⁻²`. -/
theorem exists_form_gauge_anchorExtension (hG : G.LieInput) (ha : 0 < a) (hℓ : 3 ≤ ℓ)
    (hn : 4 * ℓ ≤ n) (h𝒜 : ∀ y ∈ 𝒜, ∀ y' ∈ 𝒜, y ≠ y' → ℓ ≤ dinf y y')
    (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hu : ∀ y ∈ 𝒜, IsSmallGaugeOn G a U (pointBall ℓ y) (ℓ * a) 1 (u y)) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 2 ^ 13) (hc : ∀ y ∈ 𝒜, ‖c y‖ ≤ ε) (hcC : ∀ y ∈ 𝒜, c y ∈ G.lieC)
    (hAC : ∀ μ x, A' μ x ∈ G.lieC) (hA : ∀ μ x, ℓ * a * ‖A' μ x‖ ≤ 1)
    (hAA : ∀ μ ν x, (ℓ * a) ^ 2 * ‖Dfw (a : ℂ) U μ (A' ν) x‖ ≤ 1) :
    ∃ A'' : Form1 N n, (∀ μ x, A'' μ x ∈ G.lieC) ∧
      (expMul (a : ℂ) A' U).gauge (anchorExtension ℓ 𝒜 u c) = expMul (a : ℂ) A'' U ∧
      (∀ μ x, ℓ * a * ‖A'' μ x - A' μ x‖ ≤ 2 ^ 21 * ε) ∧
      ∀ μ ν x, (ℓ * a) ^ 2 * ‖Dfw (a : ℂ) U μ (fun z ↦ A'' ν z - A' ν z) x‖ ≤ 2 ^ 21 * ε := by
  have hε₂ : ε ≤ 1 / 256 := hε'.trans (by norm_num)
  exact ⟨twistedForm a U (twistInterpolation ℓ 𝒜 u c) A',
    fun μ x ↦ anchorForm_mem_lieC hG ha hℓ h𝒜 (hU μ x) hε hε' hc hcC (hAC μ x) (hA μ x),
    funext₂ fun μ x ↦ gauge_anchorExtension ha hℓ h𝒜 (hU μ x) hε hε₂ hc (hA μ x),
    fun μ x ↦ (norm_anchorForm_sub_le ha hℓ hn h𝒜 hu (hU μ x) hε hε₂ hc (hA μ x)).trans
      (by linarith),
    fun μ ν x ↦ norm_Dfw_anchorForm_sub_le ha hℓ hn h𝒜 hu hU hε hε₂ hc (hA ν x) (hA ν _)
      (hAA μ ν x)⟩

end Form

/-! ### The points of a scale -/

/-- **[WL] `lem:anchor-extension`(ii) at a scale `m ≥ 1`**, for a set `𝒜` of points of the lattice
of the scale `m` and `v_c = anchorExtension (L^m) 𝒜 u c`: for a form `A'` with `a_m‖A'‖ ≤ 1` and
`a_m²‖∇_U A'‖ ≤ 1` the transform of `e^{ia₀A'}U` by `v_c` is `e^{ia₀A''}U`, and the numbers of
`A'' - A'` at the scale `m` are at most `2²¹ ε`. -/
theorem Scales.exists_form_gauge_anchorExtension (hG : G.LieInput) {S : Scales} {m : ℕ}
    (hm₁ : 1 ≤ m) (hm : m ≤ S.k) {𝒜 : Finset (Site S.size)}
    (h𝒜 : ∀ y ∈ 𝒜, y ∈ Set.range (S.cells m hm).centre) {U : Config N S.size}
    (hU : ∀ μ x, U μ x ∈ G.carrier) {u : Site S.size → Site S.size → G.carrier}
    (hu : ∀ y ∈ 𝒜,
      IsSmallGaugeOn G (S.spacing 0) U (pointBall (S.L ^ m) y) (S.spacing m) 1 (u y))
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2 ^ 13) {c : Site S.size → Mat}
    (hc : ∀ y ∈ 𝒜, ‖c y‖ ≤ ε) (hcC : ∀ y ∈ 𝒜, c y ∈ G.lieC) {A' : Form1 N S.size}
    (hAC : ∀ μ x, A' μ x ∈ G.lieC) (hA : IsFieldOfSizeOn S U univ univ m 1 A') :
    ∃ A'' : Form1 N S.size, (∀ μ x, A'' μ x ∈ G.lieC) ∧
      (expMul (S.spacing 0 : ℂ) A' U).gauge (anchorExtension (S.L ^ m) 𝒜 u c) =
        expMul (S.spacing 0 : ℂ) A'' U ∧
      IsFieldOfSizeOn S U univ univ m (2 ^ 21 * ε) (A'' - A') := by
  have hsp : S.spacing m = ((S.L ^ m : ℕ) : ℝ) * S.spacing 0 := by
    rw [S.spacing_eq_pow_mul m, Nat.cast_pow]
  have h3 : 3 ≤ S.L ^ m := S.three_le_L.trans (Nat.le_self_pow (by omega) _)
  rw [hsp] at hu
  obtain ⟨A'', h1, h2, h4, h5⟩ := WilsonLoop.exists_form_gauge_anchorExtension hG (S.spacing_pos 0)
    h3 (S.four_mul_pow_lt_size hm).le (S.pow_le_dinf_of_subset_range_centre hm h𝒜) hU hu hε hε' hc
    hcC hAC (fun μ x ↦ hsp ▸ hA.A_le (μ, x) (by simp [bondsIn]) (mem_univ x))
    (fun μ ν x ↦ hsp ▸ hA.grad_le x (mem_univ x) μ ν (subset_univ _))
  refine ⟨A'', h1, h2, fun b _ _ ↦ ?_, fun x _ μ ν _ ↦ ?_⟩
  · rw [hsp]
    exact h4 b.1 b.2
  · rw [hsp]
    exact h5 μ ν x

end CoreLean.WilsonLoop
