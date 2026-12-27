module

public import CoreLean.WilsonLoop.Proof.Depth
public import CoreLean.WilsonLoop.Proof.Parameters

/-!
# The constants of the construction

[WL] fixes the constants of its construction in stages (Appendix A).  Section 3 uses the constant
`β₀`, the bounds `b_* ≤ b^*`, the exponents `m`, `r` and the bound `p^*` on the exponents, and a
bound `γ` on the couplings which satisfies the conditions `eq:gamma-conditions`.  Section 4 adds
the decrease `A = 2 c ln L` of the inverse square of the coupling per step, with
`b_* = A / 2` and `b^* = 3 A / 2` (`eq:tube-class-constants`), the bound `δ' ≤ A / 5` of
`prop:coefficients`(i), and the constant `C_W` of `thm:one-loop-window` (`eq:flow-gamma`).
The bound `γ_♯` on the coupling of the stopping scale (Section 11.6) is not among these constants:
[WL] derives it from them and `Λ_*` (`sec:cauchy-proof`); `toParameters` takes it as an argument.

The five structures separate the choices before and after `γ`. The numbers of the flow
(`FlowConstants`) and the exponents of the cubes and depth (`CubeExponents`, `DepthExponents`)
are fixed first. `ConstructionConstants` adds `γ` and the bounds used by the flow to the flow
constants and cube exponents. Its `toTubeClass` computes the two window bounds from `A`.
`DepthConstants` adds the depth exponents and the condition `eq:gamma-depth`.

From `ConstructionConstants` come the `Parameters` of the statement of
Theorem 1.5, and, for every coupling `ḡ ∈ (0, γ₀]` with `γ₀ = γ' = (γ⁻² + C_W)^{-1/2}`, the
tube of the target ([WL] `thm:coupling-flow`).  The lemmas of [WL] Section 3 which the files
`StoppingIndex`, `TubeCubes`, and `Depth` prove under hypotheses on `ḡ` hold for these constants
and every such `ḡ` without further hypotheses.

## Main definitions

* `CubeExponents`, `DepthExponents` and `FlowConstants` group the numbers fixed before `γ`.
  The flow and depth results allow `r = 1`. The full construction adds `r ≥ 2` and the remaining
  exponents in `ConstructionExponents` ([WL] `app:constants`, stage 0).
* `FlowConstants.IsSmallCoupling` and `DepthExponents.GammaDepth` give the conditions on `γ`
  used both here and in `PreCouplingConstants.IsSmallCoupling` in `Proof/ConstructionSystem.lean`.
* `CoreLean.WilsonLoop.ConstructionConstants`: the constants and their conditions.
* `CoreLean.WilsonLoop.ConstructionConstants.γ₀`: the bound `γ' = (γ⁻² + C_W)^{-1/2}` on `ḡ`.
* `CoreLean.WilsonLoop.ConstructionConstants.stoppingData`,
  `CoreLean.WilsonLoop.ConstructionConstants.toParameters`: the numbers on which the stopping
  index and the statement depend.
* `CoreLean.WilsonLoop.ConstructionConstants.tube`: the tube of a coupling `ḡ ∈ (0, γ₀]`.
* `CoreLean.WilsonLoop.DepthConstants`: the constants of the construction with the exponents
  `p₀`, `q₁` of `ν_L = p₀ + q₁ + 7 r + 1` and the two conditions of [WL] `lem:depth`
  (`p^* ≥ ν_L` and `eq:gamma-depth`).
* `CoreLean.WilsonLoop.DepthConstants.depth`: the depth `N_k` ([WL] `def:depth`(iii)).

## Main results

* `CoreLean.WilsonLoop.ConstructionConstants.upper_eq`: the number `u` of the stopping data is
  the upper end of the window of the tube.
* `CoreLean.WilsonLoop.ConstructionConstants.step_le`: the fourth condition of
  [WL] `eq:gamma-conditions` at `ḡ` and `b'`.
* `CoreLean.WilsonLoop.ConstructionConstants.cubeExp_succ_le`,
  `CoreLean.WilsonLoop.ConstructionConstants.cubeSize_add_le`,
  `CoreLean.WilsonLoop.ConstructionConstants.cubeSize_add_le_succ_mul_rpow`:
  [WL] `lem:tube-cubes`(ii) and (iii).
* `CoreLean.WilsonLoop.ConstructionConstants.sq_mul_cubeSize_stoppingIndex_add_le`: the last
  chain of [WL] `eq:lengths-at-step`.
* `CoreLean.WilsonLoop.ConstructionConstants.two_le_depthZero`,
  `CoreLean.WilsonLoop.ConstructionConstants.depthZero_mono`,
  `CoreLean.WilsonLoop.ConstructionConstants.pow_depthZero_succ_le`: [WL] `lem:depth`(i) and the
  bound `eq:depth-n-zero-bound`.
* `CoreLean.WilsonLoop.DepthConstants.depth_mono`,
  `CoreLean.WilsonLoop.DepthConstants.zpow_neg_depth_le`,
  `CoreLean.WilsonLoop.DepthConstants.pow_depth_le`: [WL] `lem:depth`(i) and (ii) for the depth
  `N_k = max (N₀(k) + 1, N'_k)`.
* `CoreLean.WilsonLoop.DepthConstants.zpow_neg_depth_le_of_isHistory`,
  `CoreLean.WilsonLoop.DepthConstants.pow_depth_le_of_isHistory`,
  `CoreLean.WilsonLoop.DepthConstants.depth_le_cubeSize`: [WL] `lem:depth`(iii),
  `eq:depth-bounds`.

## Implementation notes

* The condition `bUpp_mul_sq_le_inv`, `b^* γ² ≤ 1 / L`, is not among the conditions of [WL].
  It holds for all sufficiently small `γ`, as the conditions of `eq:gamma-conditions` do, and
  `cubeSize_add_le_succ_mul_rpow` uses it in the place of the fifth of them, and so do the
  bounds on the depth which rest on it (`pow_depth_le` and `pow_depth_le_of_isHistory`).  The
  fifth condition of `eq:gamma-conditions` is a field of `FlowConstants.IsSmallCoupling`.
* The conditions which [WL] adds for `lem:depth`, `p^* ≥ ν_L` and `eq:gamma-depth`, are
  fields of the extension `DepthConstants`, not of `ConstructionConstants`.
* The number `A` is a field with `A > 0`; its value `A = 2 c ln L`
  with the one-loop coefficient `c` is imposed in the extension `FlowData`, which enters the
  statement of the construction.
* [WL] derives `N_k ≤ R_k` from `eq:gamma-depth` at `λ = log g_k⁻²` for a history; it is
  proved here at `λ = log ĝ_k⁻²`, which needs no history (`DepthConstants.depth_le_cubeSize`).
* For the constants of a tube class, the hypotheses of the lemmas on the histories of a tube in
  `CoreLean.WilsonLoop.Tube.IsHistory` are the fields `bUpp_mul_sq_le` and `pstar_div_le`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- The constant and exponents in [WL] `eq:gamma-conditions`. -/
structure CubeExponents where
  /-- The constant `β₀` of the inequalities between the couplings. -/
  β₀ : ℝ
  /-- The exponent `r` of the cube sizes. -/
  r : ℕ
  /-- The bound `p^*` on the exponents `r`, `p₀`, `p₁`, `q₀`, `q₁` of the construction
  ([WL] `eq:gamma-conditions`). -/
  pstar : ℝ
  β₀_pos : 0 < β₀
  /-- `β₀ ≤ √2 - 1`. -/
  β₀_le : β₀ ≤ √2 - 1

/-- The constants of the flow and stopping rule fixed before `γ` ([WL] `app:constants`).
We fix a bound `δ'` for the function of `γ` in `prop:coefficients`(i), as explained in
`Proof/ParameterConstantsExist.lean`. -/
structure FlowConstants (L : ℕ) where
  /-- The exponent of the block size `M = L^m`. -/
  m : ℕ
  /-- The decrease `A = 2 c ln L` of the inverse square of the coupling per step at zero
  coupling ([WL] `thm:coupling-flow`, `thm:one-loop-window`).  The lemmas of this file use only
  `A > 0`; the value `A = 2 c ln L` is the field `FlowData.A_eq`. -/
  A : ℝ
  /-- The bound `δ'` of [WL] `prop:coefficients`(i). -/
  δ : ℝ
  /-- The constant `C_W` of [WL] `thm:one-loop-window`. -/
  CW : ℝ
  /-- The blocking factor is at least `3` ([WL] `lem:depth`). Stage 1 of `app:constants`
  gives `L ≥ L₀(Λ_*) ≥ 2^52` by `eq:blocking-factor-condition`. -/
  three_le_L : 3 ≤ L
  A_pos : 0 < A
  /-- `δ' ≥ 0`. -/
  δ_nonneg : 0 ≤ δ
  /-- `δ' ≤ (2/5) c ln L` ([WL] `eq:flow-gamma`). -/
  δ_le : δ ≤ A / 5
  /-- `C_W ≥ 0`. -/
  CW_nonneg : 0 ≤ CW

namespace FlowConstants

variable {L : ℕ} (C : FlowConstants L)

include C in
/-- The blocking factor is larger than one, as a real number. -/
theorem one_lt_cast_L : (1 : ℝ) < L := by
  exact_mod_cast (show 1 < L by have := C.three_le_L; omega)

/-- `b_* = c ln L = A / 2` ([WL] `eq:tube-class-constants`). -/
def bLow : ℝ := C.A / 2

theorem bLow_eq : C.bLow = C.A / 2 := rfl

theorem bLow_pos : 0 < C.bLow := half_pos C.A_pos

/-- `b^* = 3 c ln L = 3 A / 2` ([WL] `eq:tube-class-constants`). -/
def bUpp : ℝ := 3 * C.A / 2

theorem bUpp_eq : C.bUpp = 3 * C.A / 2 := rfl

/-- `b^* > 0`. -/
theorem bUpp_pos : 0 < C.bUpp := by
  have := C.A_pos
  unfold bUpp
  positivity

/-- The conditions on `γ` before imposing the depth bound ([WL] `eq:gamma-conditions`,
`eq:flow-gamma` and the additional bound `b^* γ² ≤ 1 / L` in the implementation notes). -/
structure IsSmallCoupling (E : CubeExponents) (γ : ℝ) : Prop where
  γ_pos : 0 < γ
  /-- `γ⁻² ≥ (4 / β₀ - 1) C_W`: the second condition of [WL] `eq:flow-gamma`. -/
  CW_le : (4 / E.β₀ - 1) * C.CW ≤ γ ^ (-2 : ℤ)
  /-- `b^* γ² ≤ β₀ / 2`: the first condition of [WL] `eq:gamma-conditions`. -/
  bUpp_mul_sq_le : C.bUpp * γ ^ 2 ≤ E.β₀ / 2
  /-- `log γ⁻² ≥ p^* / β₀`: the second condition of [WL] `eq:gamma-conditions`. -/
  pstar_div_le : E.pstar / E.β₀ ≤ Real.log (γ ^ (-2 : ℤ))
  /-- `(1 + log (3/2) / log γ⁻²)^{p^*} ≤ 2`: the third condition of
  [WL] `eq:gamma-conditions`. -/
  one_add_log_div_rpow_le : (1 + Real.log (3 / 2) / Real.log (γ ^ (-2 : ℤ))) ^ E.pstar ≤ 2
  /-- `(1 + b^* γ² / log γ⁻²)^r < L`: the fourth condition of [WL] `eq:gamma-conditions`. -/
  one_add_div_log_pow_lt : (1 + C.bUpp * γ ^ 2 / Real.log (γ ^ (-2 : ℤ))) ^ E.r < (L : ℝ)
  /-- `(1 + log (1 + b^*) / log γ⁻²)^r ≤ 1 + 1 / L`: the fifth condition of
  [WL] `eq:gamma-conditions`. -/
  one_add_log_div_pow_le :
    (1 + Real.log (1 + C.bUpp) / Real.log (γ ^ (-2 : ℤ))) ^ E.r ≤ 1 + 1 / (L : ℝ)
  /-- `b^* γ² ≤ 1 / L`. This condition is not in [WL]. -/
  bUpp_mul_sq_le_inv : C.bUpp * γ ^ 2 ≤ 1 / (L : ℝ)

end FlowConstants

/-- The flow constants and cube exponents with the hypotheses of [WL] `thm:coupling-flow`
and `lem:tube-cubes`. The tube class is obtained by `ConstructionConstants.toTubeClass`
using `eq:tube-class-constants`. -/
structure ConstructionConstants (L : ℕ) extends FlowConstants L, CubeExponents where
  /-- `r ≥ 1`. -/
  one_le_r : 1 ≤ r
  /-- `p^* ≥ 1` ([WL] `eq:gamma-conditions`). -/
  one_le_pstar : 1 ≤ pstar
  /-- `r ≤ p^*` ([WL] `eq:gamma-conditions`). -/
  r_le_pstar : (r : ℝ) ≤ pstar
  /-- The upper bound on couplings ([WL] `def:tube`). -/
  γ : ℝ
  /-- The smallness conditions used by the flow and cube estimates. -/
  flowBounds : toFlowConstants.IsSmallCoupling toCubeExponents γ

/-- The upper end of any tube window is at least `γ⁻²` ([WL] `eq:tube-class`). -/
theorem Tube.gamma_zpow_le_upper {𝔠 : TubeClass} (T : Tube 𝔠) (n : ℕ) :
    𝔠.γ ^ (-2 : ℤ) ≤ T.upper n :=
  (T.gamma_le_lower n).trans (T.lower_le_upper n)

namespace ConstructionConstants

variable {L : ℕ} (C : ConstructionConstants L)

/-- The class of tubes for this flow ([WL] `def:tube`, `eq:tube-class-constants`). -/
abbrev toTubeClass : TubeClass where
  β₀ := C.β₀
  bLow := C.bLow
  bUpp := C.bUpp
  γ := C.γ
  β₀_pos := C.β₀_pos
  β₀_le := C.β₀_le
  bLow_pos := C.bLow_pos
  γ_pos := C.flowBounds.γ_pos

/-! ### The numbers of the coupling flow -/

/-- The constant `b = 2 c ln L - δ'` of the lower end of the window
([WL] `thm:coupling-flow`). -/
def b : ℝ := C.A - C.δ

/-- The constant `b' = 2 c ln L + δ'` of the upper end of the window
([WL] `thm:coupling-flow`). -/
def b' : ℝ := C.A + C.δ

/-- `b_* ≤ b` ([WL] proof of `thm:coupling-flow`). -/
theorem bLow_le_b : C.bLow ≤ C.b := by
  rw [C.bLow_eq, b]
  linarith [C.δ_le, C.A_pos]

/-- `b' ≤ b^*` ([WL] proof of `thm:coupling-flow`). -/
theorem b'_le_bUpp : C.b' ≤ C.bUpp := by
  rw [C.bUpp_eq, b']
  linarith [C.δ_le, C.A_pos]

theorem b_pos : 0 < C.b := C.bLow_pos.trans_le C.bLow_le_b

theorem b_le_b' : C.b ≤ C.b' := by
  unfold b b'
  linarith [C.δ_nonneg]

theorem b'_pos : 0 < C.b' := C.b_pos.trans_le C.b_le_b'

/-! ### The bound `γ` -/

/-- `p^* ≤ β₀ log γ⁻²`. -/
theorem pstar_le_mul_log : C.pstar ≤ C.β₀ * Real.log (C.γ ^ (-2 : ℤ)) := by
  have := (div_le_iff₀ C.β₀_pos).1 C.flowBounds.pstar_div_le
  linarith

/-- `log γ⁻² ≥ 2` ([WL] proof of `lem:tube-couplings`). -/
theorem two_le_log_gamma : 2 ≤ Real.log (C.γ ^ (-2 : ℤ)) := by
  have h1 := C.pstar_le_mul_log
  have h2 := C.toTubeClass.β₀_lt_half
  have h3 := C.one_le_pstar
  by_contra hcon
  nlinarith [C.β₀_pos]

/-- `γ < 1`. -/
theorem γ_lt_one : C.γ < 1 := by
  by_contra hcon
  have h1 : C.γ ^ (-2 : ℤ) ≤ 1 := by
    simpa using zpow_le_zpow_left_of_nonpos₀ (n := -2) (by norm_num) one_pos (not_lt.1 hcon)
  have h2 := Real.log_nonpos (zpow_pos C.flowBounds.γ_pos _).le h1
  linarith [C.two_le_log_gamma]

/-- `b^* L ≤ γ⁻²`: the condition `b^* γ² ≤ 1 / L`. -/
theorem bUpp_mul_le_gamma_zpow : C.bUpp * L ≤ C.γ ^ (-2 : ℤ) := by
  have hL : (0 : ℝ) < L := by
    have := C.three_le_L
    positivity
  rw [zpow_neg_two_eq_inv_sq, ← one_div, le_div_iff₀ (pow_pos C.flowBounds.γ_pos 2)]
  have := (le_div_iff₀ hL).1 C.flowBounds.bUpp_mul_sq_le_inv
  linarith

/-- The bound `γ₀ = γ' = (γ⁻² + C_W)^{-1/2}` on the coupling `ḡ` ([WL] proof of
`thm:coupling-flow`). -/
def γ₀ : ℝ := (√(C.γ ^ (-2 : ℤ) + C.CW))⁻¹

theorem gamma_zpow_add_pos : 0 < C.γ ^ (-2 : ℤ) + C.CW :=
  add_pos_of_pos_of_nonneg (zpow_pos C.flowBounds.γ_pos _) C.CW_nonneg

theorem γ₀_pos : 0 < C.γ₀ := inv_pos.2 (Real.sqrt_pos.2 C.gamma_zpow_add_pos)

/-- `γ₀⁻² = γ⁻² + C_W`. -/
theorem γ₀_zpow : C.γ₀ ^ (-2 : ℤ) = C.γ ^ (-2 : ℤ) + C.CW :=
  inv_sqrt_zpow_neg_two C.gamma_zpow_add_pos.le

/-- `γ₀ ≤ γ`. -/
theorem γ₀_le_gamma : C.γ₀ ≤ C.γ := by
  have h : (√(C.γ ^ (-2 : ℤ)))⁻¹ = C.γ := inv_sqrt_zpow_neg_two_self C.flowBounds.γ_pos.le
  rw [← h]
  exact inv_anti₀ (Real.sqrt_pos.2 (zpow_pos C.flowBounds.γ_pos _))
    (Real.sqrt_le_sqrt (by linarith [C.CW_nonneg]))

theorem γ₀_le_one : C.γ₀ ≤ 1 := C.γ₀_le_gamma.trans C.γ_lt_one.le

/-! ### The numbers of the statement -/

/-- The numbers on which the cube sizes and the stopping index depend. -/
def stoppingData : StoppingData L where
  m := C.m
  r := C.r
  b' := C.b'
  CW := C.CW
  two_le_L := le_trans (by norm_num) C.three_le_L
  b'_nonneg := C.b'_pos.le
  CW_nonneg := C.CW_nonneg

/-- The constants of the construction which enter the statement of [WL] Theorem 1.5, with a bound
`γ_♯` on the coupling of the stopping scale, which [WL] chooses after the constants
(`sec:cauchy-proof`). -/
def toParameters (γs : StoppingCouplingBound) : Parameters L where
  toStoppingData := C.stoppingData
  γ₀ := C.γ₀
  b := C.b
  γsharp := γs
  γ₀_pos := C.γ₀_pos
  γ₀_le_one := C.γ₀_le_one
  b_pos := C.b_pos
  b_le := C.b_le_b'
  γsharp_pos _ := γs.pos
  γsharp_anti _ _ := γs.anti

@[simp]
theorem toParameters_stoppingCouplingBound (γs : StoppingCouplingBound) :
    (C.toParameters γs).stoppingCouplingBound = γs :=
  rfl

/-- **A smaller bound `γ_♯` gives a larger level threshold** ([WL] `eq:level-threshold`): for
`c ≥ 0` the threshold `q_♯(c, ḡ)` is antitone in the bound `γ_♯`.  So the levels `q ≥ q_♯(c, ḡ)` of
a bound are levels of every larger bound. -/
theorem antitone_qsharp_toParameters {c : ℝ} (hc : 0 ≤ c) (gbar : ℝ) :
    Antitone fun γs : StoppingCouplingBound ↦ (C.toParameters γs).constants.qsharp c gbar :=
  fun γs _ h ↦ levelThreshold_le_levelThreshold (C.toParameters γs).b_pos gbar (γs.pos hc) (h c)

/-- **The constants of the window are those of the one-loop rate** when the decrease per step at
zero coupling is `A = 2 c₁ ln L`: `b = A - δ' = 2 c₁ ln L - δ'` and `b' = A + δ' = 2 c₁ ln L + δ'`,
with `0 ≤ δ' ≤ A / 5 = (2/5) c₁ ln L` ([WL] `thm:coupling-flow`, `eq:flow-gamma`,
`eq:tube-class-constants`). -/
theorem hasOneLoopRate_constants {c₁ : ℝ} (hA : C.A = 2 * c₁ * Real.log L)
    (γs : StoppingCouplingBound) : (C.toParameters γs).constants.HasOneLoopRate c₁ L := by
  refine ⟨C.δ, C.δ_nonneg, ?_, ?_, ?_⟩
  · have := C.δ_le
    rw [hA] at this
    linarith
  · change C.A - C.δ = _
    rw [hA]
  · change C.A + C.δ = _
    rw [hA]

/-- The three bounds on the upper end `u` used in [WL] `lem:tube-cubes`, for any tube:
`r ≤ β₀ log u`, `b' L ≤ u` and the cube size is at least `L`. They follow from
`eq:gamma-conditions` as soon as `γ⁻² ≤ u`. -/
theorem bounds_of_gamma_le_upper (T : Tube C.toTubeClass) {n : ℕ}
    (hu : C.γ ^ (-2 : ℤ) ≤ T.upper n) :
    (C.r : ℝ) ≤ C.β₀ * Real.log (T.upper n) ∧ T.b' * L ≤ T.upper n ∧
      1 ≤ (T.toStoppingData C.m C.r C.stoppingData.two_le_L).cubeExp T.gbar n := by
  have hlog := Real.log_le_log (zpow_pos C.flowBounds.γ_pos _) hu
  exact ⟨C.r_le_pstar.trans (C.pstar_le_mul_log.trans
      (mul_le_mul_of_nonneg_left hlog C.β₀_pos.le)),
    (mul_le_mul_of_nonneg_right T.b'_le_bUpp (Nat.cast_nonneg L)).trans
      (C.bUpp_mul_le_gamma_zpow.trans hu),
    StoppingData.one_le_cubeExp_of_one_lt_log C.one_le_r
      (one_lt_two.trans_le (C.two_le_log_gamma.trans hlog))⟩

/-! ### The tube of a target -/

section Target

variable {C} {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ C.γ₀)
include hg hle

/-- `ḡ⁻² ≥ γ⁻² + C_W` for `ḡ ≤ γ₀` ([WL] proof of `thm:coupling-flow`). -/
theorem gamma_zpow_add_le : C.γ ^ (-2 : ℤ) + C.CW ≤ gbar ^ (-2 : ℤ) := by
  rw [← C.γ₀_zpow]
  exact zpow_le_zpow_left_of_nonpos₀ (n := -2) (by norm_num) hg hle

omit hg in
theorem le_gamma : gbar ≤ C.γ := hle.trans C.γ₀_le_gamma

omit hg in
theorem lt_one : gbar < 1 := (le_gamma hle).trans_lt C.γ_lt_one

/-- The tube of the coupling `ḡ ∈ (0, γ₀]`, with the constants `b`, `b'`, and `C_W` of the
construction: "the target `(K, ḡ)` stands for the tube of `def:tube` with these `b`, `b'`, and
`C_W`" ([WL] `thm:coupling-flow` and its proof). -/
def tube : Tube C.toTubeClass :=
  Tube.ofFlow C.toTubeClass C.A C.δ C.CW gbar hg C.δ_nonneg C.δ_le C.bLow_le_b C.b'_le_bUpp
    C.CW_nonneg C.flowBounds.CW_le (gamma_zpow_add_le hg hle)

@[simp]
theorem tube_gbar : (tube hg hle).gbar = gbar := rfl

@[simp]
theorem tube_b : (tube hg hle).b = C.b := rfl

@[simp]
theorem tube_b' : (tube hg hle).b' = C.b' := rfl

@[simp]
theorem tube_CW : (tube hg hle).CW = C.CW := rfl

/-- The numbers of the tube of a target on which the stopping index depends are those of the
construction. -/
theorem tube_toStoppingData :
    (tube hg hle).toStoppingData C.m C.r C.stoppingData.two_le_L = C.stoppingData :=
  rfl

/-- The number `u = ḡ⁻² + b' n + C_W` of the stopping data is the upper end of the window of
the tube of the target. -/
theorem upper_eq (n : ℕ) : C.stoppingData.upper gbar n = (tube hg hle).upper n :=
  rfl

/-- `γ⁻² ≤ u`. -/
theorem gamma_zpow_le_upper (n : ℕ) : C.γ ^ (-2 : ℤ) ≤ C.stoppingData.upper gbar n :=
  (tube hg hle).gamma_zpow_le_upper n

/-- `log γ⁻² ≤ log ĝ⁻²` ([WL] proof of `lem:tube-couplings`). -/
theorem log_gamma_le_log_upper (n : ℕ) :
    Real.log (C.γ ^ (-2 : ℤ)) ≤ Real.log (C.stoppingData.upper gbar n) :=
  Real.log_le_log (zpow_pos C.flowBounds.γ_pos _) (gamma_zpow_le_upper hg hle n)

/-- `log ĝ⁻² ≥ 2`. -/
theorem two_le_log_upper (n : ℕ) : 2 ≤ Real.log (C.stoppingData.upper gbar n) :=
  C.two_le_log_gamma.trans (log_gamma_le_log_upper hg hle n)

/-- `r / log ĝ⁻² ≤ β₀` ([WL] `lem:tube-cubes`). -/
theorem r_le_mul_log_upper (n : ℕ) :
    (C.stoppingData.r : ℝ) ≤ C.β₀ * Real.log (C.stoppingData.upper gbar n) :=
  (C.bounds_of_gamma_le_upper (tube hg hle) (gamma_zpow_le_upper hg hle n)).1

/-- `b' ĝ² ≤ 1 / L`, from the condition `b^* γ² ≤ 1 / L`. -/
theorem b'_mul_le_upper (n : ℕ) : C.stoppingData.b' * L ≤ C.stoppingData.upper gbar n :=
  (C.bounds_of_gamma_le_upper (tube hg hle) (gamma_zpow_le_upper hg hle n)).2.1

/-- The fourth condition of [WL] `eq:gamma-conditions` at the coupling `ḡ ≤ γ` and the constant
`b' ≤ b^*`. -/
theorem step_le :
    (1 + C.stoppingData.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ^ C.stoppingData.r ≤
      (L : ℝ) :=
  StoppingData.step_of_le hg (le_gamma hle) C.γ_lt_one C.b'_le_bUpp
    C.flowBounds.one_add_div_log_pow_lt

/-! ### The cube sizes ([WL] `lem:tube-cubes`) -/

/-- The cube sizes are at least `L`: `(log ĝ⁻²)^r > 1` ([WL] `lem:tube-cubes`). -/
theorem one_le_cubeExp (n : ℕ) : 1 ≤ C.stoppingData.cubeExp gbar n :=
  (C.bounds_of_gamma_le_upper (tube hg hle) (gamma_zpow_le_upper hg hle n)).2.2

/-- **[WL] `lem:tube-cubes`(ii)**: `R^{[n+1]} ∈ {R^{[n]}, L R^{[n]}}`, the upper bound. -/
theorem cubeExp_succ_le (n : ℕ) :
    C.stoppingData.cubeExp gbar (n + 1) ≤ C.stoppingData.cubeExp gbar n + 1 :=
  StoppingData.cubeExp_succ_le hg (lt_one hle) (step_le hg hle) n

/-- `R^{[n+d]} ≤ L^d R^{[n]}`, in terms of the exponents ([WL] `lem:tube-cubes`(ii)). -/
theorem cubeExp_add_le (n d : ℕ) :
    C.stoppingData.cubeExp gbar (n + d) ≤ C.stoppingData.cubeExp gbar n + d :=
  StoppingData.cubeExp_add_le hg (lt_one hle) (step_le hg hle) n d

/-- **[WL] `lem:tube-cubes`(iii)**, the first inequality of `eq:tube-two-nine`:
`R_m ≤ L (1 + ĝ_n² b' (n - m))^{β₀} R_n`, with `s = n - m`. -/
theorem cubeSize_add_le (a s : ℕ) :
    (C.stoppingData.cubeSize gbar (a + s) : ℝ) ≤
      L * (1 + C.stoppingData.b' * s / C.stoppingData.upper gbar a) ^ C.β₀ *
        C.stoppingData.cubeSize gbar a :=
  StoppingData.cubeSize_add_le hg (lt_one hle).le a s
    (by linarith [two_le_log_upper hg hle a]) (r_le_mul_log_upper hg hle a)

/-- **[WL] `lem:tube-cubes`(iii)**, the second inequality of `eq:tube-two-nine`:
`R_m ≤ (L + 1) (n - m)^{β₀} R_n` for `m < n`, with `s = n - m`.  The proof uses the condition
`b^* γ² ≤ 1 / L` in the place of the fifth condition of [WL] `eq:gamma-conditions`. -/
theorem cubeSize_add_le_succ_mul_rpow (a : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (C.stoppingData.cubeSize gbar (a + s) : ℝ) ≤
      (L + 1) * (s : ℝ) ^ C.β₀ * C.stoppingData.cubeSize gbar a :=
  StoppingData.cubeSize_add_le_succ_mul_rpow hg (lt_one hle).le C.β₀_pos.le
    C.toTubeClass.β₀_le_one a hs
    (by linarith [two_le_log_upper hg hle a]) (r_le_mul_log_upper hg hle a)
    (b'_mul_le_upper hg hle a)

/-! ### The stopping index ([WL] `lem:stopping-index`) -/

/-- **[WL] `eq:lengths-at-step`, the last chain, second part**: `a_k ≥ L² M R_k`. -/
theorem sq_mul_cubeSize_stoppingIndex_add_le (q d : ℕ) :
    L ^ 2 * L ^ C.stoppingData.m *
        C.stoppingData.cubeSize gbar (C.stoppingData.stoppingIndex gbar q + d) ≤
      L ^ (C.stoppingData.stoppingIndex gbar q - q) * L ^ d :=
  StoppingData.sq_mul_cubeSize_stoppingIndex_add_le hg (lt_one hle) (step_le hg hle) q d

/-! ### The depth ([WL] `lem:depth`) -/

/-- **[WL] `lem:depth`(i)**: `N₀ ≥ 2`. -/
theorem two_le_depthZero (n : ℕ) : 2 ≤ C.stoppingData.depthZero gbar n :=
  StoppingData.two_le_depthZero hg (lt_one hle).le (one_le_cubeExp hg hle) n

/-- **[WL] `lem:depth`(i)**: `N₀(k)` is nonincreasing in `k`, that is, nondecreasing in the
number `n = K - k` of steps below the unit scale. -/
theorem depthZero_mono {n n' : ℕ} (hnn' : n ≤ n') :
    C.stoppingData.depthZero gbar n ≤ C.stoppingData.depthZero gbar n' :=
  StoppingData.depthZero_mono hg (lt_one hle) (step_le hg hle) hnn'

/-- **[WL] `lem:depth`(ii)**, the bound on `N₀` (`eq:depth-n-zero-bound`):
`L^{N₀ + 1} ≤ 4 L² (L + 1)² R_k²`.  The proof uses the condition `b^* γ² ≤ 1 / L` in the place
of the fifth condition of [WL] `eq:gamma-conditions`. -/
theorem pow_depthZero_succ_le (n : ℕ) :
    (L : ℝ) ^ (C.stoppingData.depthZero gbar n + 1) ≤
      4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * (C.stoppingData.cubeSize gbar n : ℝ) ^ 2 :=
  StoppingData.pow_depthZero_succ_le hg (lt_one hle).le C.three_le_L C.β₀_pos.le
    C.toTubeClass.β₀_le_one (one_le_cubeExp hg hle) n (by linarith [two_le_log_upper hg hle n])
    (r_le_mul_log_upper hg hle n) (b'_mul_le_upper hg hle n)

end Target

end ConstructionConstants

/-! ### The depth ([WL] `def:depth`, `lem:depth`) -/

/-- The exponents in [WL] `def:depth`, with the bound on `ν_L` of `lem:depth`. -/
structure DepthExponents extends CubeExponents where
  /-- The exponent `p₀` of the plaquette threshold ([WL] `def:tube-parameters`(ii)). -/
  p₀ : ℝ
  /-- The exponent `q₁` of the radius `α₁` ([WL] `def:tube-parameters`(iv)). -/
  q₁ : ℝ
  p₀_nonneg : 0 ≤ p₀
  q₁_nonneg : 0 ≤ q₁
  /-- `p^* ≥ ν_L` ([WL], the hypothesis of `lem:depth`). -/
  nu_le_pstar : p₀ + q₁ + 7 * r + 1 ≤ pstar

/-- The condition [WL] `eq:gamma-depth` at every `λ ≥ log γ⁻²`. -/
def DepthExponents.GammaDepth (E : DepthExponents) (L : ℕ) (γ : ℝ) : Prop :=
  ∀ l : ℝ, Real.log (γ ^ (-2 : ℤ)) ≤ l →
    Real.logb L (16 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2) +
      (E.p₀ + E.q₁ + 7 * E.r + 1) * Real.logb L l ≤ l ^ E.r

/-- The constants of the construction together with the exponents `p₀` of the plaquette
threshold and `q₁` of the radius `α₁`, which enter the exponent `ν_L = p₀ + q₁ + 7 r + 1` of the
depth, and the two conditions which [WL] adds for `lem:depth`: `p^* ≥ ν_L`, and the condition
`eq:gamma-depth` on `γ`. -/
structure DepthConstants (L : ℕ) extends ConstructionConstants L, DepthExponents where
  /-- The depth bound of [WL] `eq:gamma-depth` for every `λ ≥ log γ⁻²` (`lem:depth`). -/
  gamma_depth : toDepthExponents.GammaDepth L γ

namespace DepthConstants

variable {L : ℕ} (C : DepthConstants L)

/-- The exponent `ν_L = p₀ + q₁ + 7 r + 1` of the depth ([WL] `def:depth`). -/
def ν : ℝ := C.p₀ + C.q₁ + 7 * C.r + 1

/-- The constant `C_dep = 16 L⁴ (L + 1)²` of [WL] `eq:depth-bounds`. -/
def Cdep (L : ℕ) : ℝ := 16 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2

/-- The depth `N_k` of the `R`-operation at the scale `n = K - k` steps below the unit scale, for
the coupling `ḡ` of the target ([WL] `def:depth`(iii)). -/
def depth (gbar : ℝ) (n : ℕ) : ℕ := C.stoppingData.depth gbar C.ν n

/-- `ν_L ≥ 2 r`. -/
theorem two_mul_r_le_ν : 2 * (C.stoppingData.r : ℝ) ≤ C.ν := by
  have := C.p₀_nonneg
  have := C.q₁_nonneg
  have : (0 : ℝ) ≤ C.r := Nat.cast_nonneg _
  change 2 * (C.r : ℝ) ≤ C.ν
  unfold ν
  linarith

theorem ν_nonneg : 0 ≤ C.ν := le_trans (by positivity) C.two_mul_r_le_ν

theorem ν_le_pstar : C.ν ≤ C.pstar := C.nu_le_pstar

/-- `p₀ ≤ p^*`: the exponent of the thresholds `ε_j` is at most the bound on the exponents. -/
theorem p₀_le_pstar : C.p₀ ≤ C.pstar := by
  have := C.nu_le_pstar
  have := C.q₁_nonneg
  have : (0 : ℝ) ≤ C.r := Nat.cast_nonneg _
  linarith

section Target

variable {C} {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ C.γ₀)
include hg hle

/-- **[WL] `lem:depth`(i)**: the depth `N_k` is nonincreasing in `k`, that is, nondecreasing
in the number `n = K - k` of steps below the unit scale. -/
theorem depth_mono {n n' : ℕ} (hnn' : n ≤ n') : C.depth gbar n ≤ C.depth gbar n' :=
  StoppingData.depth_mono hg (ConstructionConstants.lt_one hle)
    (ConstructionConstants.step_le hg hle) C.ν_nonneg hnn'

/-- **[WL] `lem:depth`(i)**: `N'_k` is nonincreasing in `k`. -/
theorem depthPrime_mono {n n' : ℕ} (hnn' : n ≤ n') :
    C.stoppingData.depthPrime gbar C.ν n ≤ C.stoppingData.depthPrime gbar C.ν n' :=
  StoppingData.depthPrime_mono hg (ConstructionConstants.lt_one hle).le C.ν_nonneg hnn'

/-- **[WL] `lem:depth`(ii)**, the first inequality: `L^{-N_k} ≤ (log ĝ_k⁻²)^{-ν_L}`. -/
theorem zpow_neg_depth_le (n : ℕ) :
    (L : ℝ) ^ (-(C.depth gbar n : ℤ)) ≤ Real.log (C.stoppingData.upper gbar n) ^ (-C.ν) :=
  StoppingData.zpow_neg_depth_le n
    (by linarith [ConstructionConstants.two_le_log_upper hg hle n])

/-- **[WL] `lem:depth`(ii)**, the second inequality:
`L^{N_k} ≤ 4 L⁴ (L + 1)² (log ĝ_k⁻²)^{ν_L}`.  The proof uses the condition `b^* γ² ≤ 1 / L` in
the place of the fifth condition of [WL] `eq:gamma-conditions`. -/
theorem pow_depth_le (n : ℕ) :
    (L : ℝ) ^ C.depth gbar n ≤
      4 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 * Real.log (C.stoppingData.upper gbar n) ^ C.ν :=
  StoppingData.pow_depth_le hg (ConstructionConstants.lt_one hle).le C.three_le_L C.β₀_pos.le
    C.toTubeClass.β₀_le_one (ConstructionConstants.one_le_cubeExp hg hle) C.two_mul_r_le_ν n
    (by linarith [ConstructionConstants.two_le_log_upper hg hle n])
    (ConstructionConstants.r_le_mul_log_upper hg hle n)
    (ConstructionConstants.b'_mul_le_upper hg hle n)

/-- **[WL] `lem:depth`(iii)**, the third bound of `eq:depth-bounds`: `N_k ≤ R_k`. -/
theorem depth_le_cubeSize (n : ℕ) : C.depth gbar n ≤ C.stoppingData.cubeSize gbar n :=
  StoppingData.depth_le_cubeSize hg (ConstructionConstants.lt_one hle).le C.three_le_L
    C.β₀_pos.le C.toTubeClass.β₀_le_one (ConstructionConstants.one_le_cubeExp hg hle)
    C.two_mul_r_le_ν n
    (by linarith [ConstructionConstants.two_le_log_upper hg hle n])
    (ConstructionConstants.r_le_mul_log_upper hg hle n)
    (ConstructionConstants.b'_mul_le_upper hg hle n)
    (C.gamma_depth _ (ConstructionConstants.log_gamma_le_log_upper hg hle n))

variable {K k k' : ℕ} {x : ℕ → ℝ} (h : (ConstructionConstants.tube hg hle).IsHistory K k' x)
  (hk : k ≤ k')
include h hk

/-- `log g_k⁻² ≤ log ĝ_k⁻²` for a history ([WL] `eq:tube-coupling-ratio`). -/
theorem log_le_log_upper_of_isHistory :
    Real.log (x k) ≤ Real.log (C.stoppingData.upper gbar (K - k)) :=
  Tube.log_le_log_upper (h.lower_le k hk) (h.le_upper k hk)

/-- `(log ĝ_k⁻²)^{ν_L} ≤ 2 (log g_k⁻²)^{ν_L}` for a history: the third condition of
[WL] `eq:gamma-conditions` with `ν_L ≤ p^*` ([WL], the proof of `lem:depth`(iii)). -/
theorem rpow_log_upper_le_of_isHistory :
    Real.log (C.stoppingData.upper gbar (K - k)) ^ C.ν ≤ 2 * Real.log (x k) ^ C.ν := by
  set T := ConstructionConstants.tube hg hle
  set l0 := Real.log (C.γ ^ (-2 : ℤ))
  set a := Real.log (x k)
  set c := Real.log (3 / 2) / l0
  have hl0 : 2 ≤ l0 := C.two_le_log_gamma
  have ha : l0 ≤ a := h.log_gamma_le hk
  have hc : 0 ≤ c := div_nonneg (Real.log_nonneg (by norm_num)) (by linarith)
  have hρ : 0 < T.ratio := zero_lt_one.trans_le T.one_le_ratio
  -- `log ĝ⁻² ≤ log g⁻² + log ρ ≤ (1 + c) log g⁻²`
  have h1 : Real.log (C.stoppingData.upper gbar (K - k)) ≤ a * (1 + c) := by
    have h2 := Tube.log_upper_le_log_add (h.lower_le k hk)
    have h3 : Real.log T.ratio ≤ Real.log (3 / 2) := Real.log_le_log hρ T.ratio_le
    have h4 : Real.log (3 / 2) ≤ a * c := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      rw [mul_comm a]
      exact mul_le_mul_of_nonneg_left ha (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2))
    change Real.log (T.upper (K - k)) ≤ a * (1 + c)
    linarith
  have hlog0 : 0 ≤ Real.log (C.stoppingData.upper gbar (K - k)) :=
    Real.log_nonneg (StoppingData.one_le_upper hg (ConstructionConstants.lt_one hle).le _)
  have h5 : (1 + c) ^ C.ν ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) C.ν_le_pstar).trans
      C.flowBounds.one_add_log_div_rpow_le
  calc Real.log (C.stoppingData.upper gbar (K - k)) ^ C.ν ≤ (a * (1 + c)) ^ C.ν :=
        Real.rpow_le_rpow hlog0 h1 C.ν_nonneg
    _ = a ^ C.ν * (1 + c) ^ C.ν := Real.mul_rpow (by linarith) (by linarith)
    _ ≤ a ^ C.ν * 2 := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg (by linarith) _)
    _ = 2 * a ^ C.ν := mul_comm _ _

/-- **[WL] `lem:depth`(iii)**, the first bound of `eq:depth-bounds`: for a history
`(x_0, …, x_{k'})` of the tube of the target and `k ≤ k'`, `L^{-N_k} ≤ (log g_k⁻²)^{-ν_L}`,
with `g_k⁻² = x_k` and the scale `k` at `K - k` steps below the unit scale. -/
theorem zpow_neg_depth_le_of_isHistory :
    (L : ℝ) ^ (-(C.depth gbar (K - k) : ℤ)) ≤ Real.log (x k) ^ (-C.ν) := by
  have ha : 0 < Real.log (x k) := by
    linarith [h.log_gamma_le hk, C.two_le_log_gamma]
  rw [zpow_neg, zpow_natCast, Real.rpow_neg ha.le]
  refine inv_anti₀ (Real.rpow_pos_of_pos ha _) ?_
  exact (Real.rpow_le_rpow ha.le (log_le_log_upper_of_isHistory hg hle h hk) C.ν_nonneg).trans
    (StoppingData.rpow_log_le_pow_depth C.ν (K - k))

/-- **[WL] `lem:depth`(iii)**, the second bound of `eq:depth-bounds`: for a history
`(x_0, …, x_{k'})` of the tube of the target and `k ≤ k'`,
`L^{N_k} ≤ C_dep (log g_k⁻²)^{ν_L}` with `C_dep = 16 L⁴ (L + 1)²`.  The proof uses the
condition `b^* γ² ≤ 1 / L` in the place of the fifth condition of [WL] `eq:gamma-conditions`. -/
theorem pow_depth_le_of_isHistory :
    (L : ℝ) ^ C.depth gbar (K - k) ≤ Cdep L * Real.log (x k) ^ C.ν := by
  have h1 := pow_depth_le hg hle (C := C) (K - k)
  have h2 := rpow_log_upper_le_of_isHistory hg hle h hk
  have hC : (0 : ℝ) ≤ 4 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 := by positivity
  calc (L : ℝ) ^ C.depth gbar (K - k)
      ≤ 4 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 *
          Real.log (C.stoppingData.upper gbar (K - k)) ^ C.ν := h1
    _ ≤ 4 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 * (2 * Real.log (x k) ^ C.ν) :=
        mul_le_mul_of_nonneg_left h2 hC
    _ ≤ Cdep L * Real.log (x k) ^ C.ν := by
        have : 0 ≤ Real.log (x k) ^ C.ν :=
          Real.rpow_nonneg (by linarith [h.log_gamma_le hk, C.two_le_log_gamma]) _
        unfold Cdep
        nlinarith

end Target

end DepthConstants

end WilsonLoop

end CoreLean
