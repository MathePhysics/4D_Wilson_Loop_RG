module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.ZPowAsymptotics
public import CoreLean.WilsonLoop.Proof.ConstructionSystem

/-!
# The constants of the construction exist — [WL] `app:constants`, `eq:gamma-conditions`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `app:constants`) fixes the
constants of its construction in seven stages, the bound `γ` on the couplings last, "small in
terms of everything before it". In `Proof/ConstructionSystem.lean`, `PreCouplingConstants`
collects the choices before `γ` and `PreCouplingConstants.IsSmallCoupling` gives the bounds on
`γ` that `ParameterConstants` inherits from the flow and depth constants. This file
proves that the conditions of `eq:gamma-conditions`, `eq:gamma-depth` and `eq:flow-gamma` on
`γ` hold for all sufficiently small `γ > 0`. Further conditions on `γ` which hold for all small
`γ` can be met together with them by `Filter.Eventually.and`.

Together with `TubeSetting.ofTube` and `TubeSetting.exists_isHistory` ([WL] `def:tube`), this
gives tube settings with histories for every cutoff and order on sufficiently large tori.

## Main definitions

* `ConstructionExponents.IsStageZero` gives the additional inequalities of [WL] at stage 0.
  `IsStageZero.q₀_pos`: the exponent `q₀` is then positive.
* `ConstructionExponents.wl` is a choice of exponents satisfying them (`wl_conditions`).
* `PreCouplingConstants.witness` gives constants for every odd `L ≥ 3`.
* `PreCouplingConstants.toParameterConstants` adds a choice of `γ` satisfying the bounds.

## Main statements

* `PreCouplingConstants.eventually_isSmallCoupling`: the conditions on `γ` hold for all small
  `γ > 0` ([WL], after `eq:gamma-conditions` and after `eq:gamma-depth`).
* `PreCouplingConstants.eventually_exists_toParameterConstants`: a property which the constants
  have for all small `γ` is a property of constants which exist for all small `γ`.
* `PreCouplingConstants.nonempty`: there are such constants for every odd `L ≥ 3`.
* `ParameterConstants.exists_tubeSetting_isHistory`: there are tube settings with a history for
  every cutoff `K` and every order `k ≤ K`.

## Implementation notes

* All constants before `γ` are fields, and the construction prescribes each of them at its stage of
  [WL] `app:constants` (next item).  Only the exponents, which nothing earlier constrains, have a
  named choice (`ConstructionExponents.wl`).
* **The stages of [WL] `app:constants`**, and what holds the constants of each stage.  A choice of
  the constants of the stages 0, 2, 3 and 6 which meets all the prescriptions together is
  `ZeroCouplingSetting.eventually_exists_fitsStepConstants`, and the run data for all small `γ`
  after it are `PreCouplingConstants.eventually_exists_isWLRun` (`Proof/RunFamily.lean`), whose
  arguments have the names of the last column.

  | Stage | Constants | Lean |
  | --- | --- | --- |
  | 0 | `β₀` and the exponents | `C.toConstructionExponents` |
  | 0 | `β = 3/80`, `κ_s = β/30` | `wlCascadeBeta`, `C.κs` |
  | 1 | `L` | the parameter `L` |
  | 2 | `r_G`, the numbers of `thm:minimiser` | the setting `P : ZeroCouplingSetting G L` |
  | 2 | `A = 2 c ln L` | `C.A` |
  | 2 | `M_c`, the numbers of the Core on a step | `eMc`, `Q : StepConstants` |
  | 2 | `B₈`, `a_∘`, `c₁₀`, `c_h`, `C₃₄`, `C₃₅` of Core `prop:history-regular`(ii) | `Hc` |
  | 2 | `K_m` | `RunNumbers.Km` |
  | 3 | `κ`, the radii of the collection | `RunNumbers.κ`, `RunNumbers.collection` |
  | 3 | the ratio `C^α_1 / C^α_0` | `C.Cα₁ / C.Cα₀` |
  | 3 | `M₂`, `M` | `C.eM₂`, `C.m = P.e` |
  | 4 | the constants of the terms | `T : TermConstants` |
  | 5 | `a_⋆ ≤ a_∘` | the argument `aStar`, after the bound `aCirc` |
  | 6 | `C_W`, `δ'` | `C.CW`, `C.δ` |
  | 6 | `A₁ / A₀`, `A₀`, `C^α_0` | the other fields of `C` |
  | 6 | `γ_♯`, after the constants and `Λ_*` | `StoppingCouplingBound`, in `ExistsWLConstruction` |
  | 6 | `γ`, last | `C.IsSmallCoupling γ` |

  The numbers `s = c₉ M^{-10}` and `M₀` are computed from `M` and the numbers of the box
  (`MinimiserConstants.BoxConstants`).  The numbers `Hc` of `prop:history-regular`(ii) are chosen
  in `ExistsWLConstruction`, with `M_c` and `O` and before `γ_♯`.
* The bounds `b_* = A / 2` and `b^* = 3 A / 2` ([WL] `eq:tube-class-constants`) are functions of
  `A`, and the conditions `1 ≤ p^*` and `r ≤ p^*` required by the flow follow from `ν_L ≤ p^*`.
* [WL] calls `p^*` a bound on all the exponents.  As in `ParameterConstants`, `q₀ ≤ p^*` is not
  asked; the bounds on `p₀`, `p₁`, `q₁` follow from `ν_L ≤ p^*` and `p₁ < p₀`.
* The bound `δ'` is here a constant fixed before `γ`, with `0 ≤ δ' ≤ A / 5` (the first condition of
  `eq:flow-gamma`), while in [WL] `prop:coefficients`(i) it is the function
  `C_Λ (γ p₀(γ) + γ^{κ₀ - 4})` of `γ`.  Since that function tends to zero with `γ`, a user takes
  `δ' > 0`, for example `A / 5`, and meets the bound of `prop:coefficients`(i) by a further
  smallness of `γ`.
* `C_W` is chosen before `γ` ([WL] `app:constants`, stage 6: "First the constant `C_W` …").
* The structure does not carry the conditions of [WL] and of the Core on these constants which
  `ParameterConstants` does not have (lower bounds on `M`, `A₀`, `C^α_0`, and `A₁ / A₀` small).

## References

* [WL] `def:tube`, `eq:gamma-conditions`, `def:tube-parameters`, `eq:gamma-depth`,
  `eq:flow-gamma`, `eq:tube-class-constants`, `prop:coefficients`, `app:constants`, and the proof
  of `thm:main` (`γ_♯`).
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The exponents -/

namespace ConstructionExponents

/-- The additional inequalities on the exponents at stage 0 of [WL] `app:constants`.
The conditions `r ≥ 2`, `p₁ < p₀` and the bounds on `β₀` and `ν_L` are already fields.
The comparison of `3` with `L / 4` belongs to stage 1. -/
structure IsStageZero (E : ConstructionExponents) : Prop where
  /-- `4r + 1 < 2p₁ - 14r` (Core `sec:constants`, `prop:large-field-factors`). -/
  four_mul_r_add_one_lt : 4 * (E.r : ℝ) + 1 < 2 * E.p₁ - 14 * E.r
  /-- `p₀ + 3r < q₀` (Core `sec:constants`, the condition for `prop:membership-background`). -/
  p₀_add_three_mul_r_lt : E.p₀ + 3 * E.r < E.q₀
  /-- `25r + 5/2 < q₀` leaves room for the flux exponent `p_λ` ([WL] `sec:flux-moments`). -/
  flux_bound_lt_q₀ : 25 * (E.r : ℝ) + 5 / 2 < E.q₀
  /-- `q₀ ≤ q₁` (Core `eq:chain-exponents`). -/
  q₀_le_q₁ : E.q₀ ≤ E.q₁
  /-- `q₁ < q₀ + r` (Core `eq:chain-exponents`). -/
  q₁_lt_q₀_add_r : E.q₁ < E.q₀ + E.r
  /-- `(1 + β₀)^8 ≤ 3` bounds the ratio in the contraction ([WL] `sec:contraction`). -/
  one_add_β₀_pow_le : (1 + E.β₀) ^ 8 ≤ 3

/-- **The exponent `q₀` of the threshold `α_{0,·}` is positive** at stage 0: `q₀ > p₀ + 3r ≥ 0`
([WL] `app:constants`, `p₀ + 3r < q₀`). -/
theorem IsStageZero.q₀_pos {E : ConstructionExponents} (h : E.IsStageZero) : 0 < E.q₀ := by
  have := E.p₀_nonneg
  have : (0 : ℝ) ≤ E.r := Nat.cast_nonneg _
  linarith [h.p₀_add_three_mul_r_lt]

/-- **The exponent `p₀` of the thresholds exceeds `37/2`** at stage 0 ([WL] `app:constants`:
`p₀ > p₁ > 37/2`): `2 p₁ > 18 r + 1 ≥ 37` by `4r + 1 < 2p₁ - 14r` and `r ≥ 2`, and `p₁ < p₀`. -/
theorem IsStageZero.thirtySeven_div_two_lt_p₀ {E : ConstructionExponents} (h : E.IsStageZero) :
    37 / 2 < E.p₀ := by
  have : (2 : ℝ) ≤ E.r := by exact_mod_cast E.two_le_r
  linarith [h.four_mul_r_add_one_lt, E.p₁_lt_p₀]

/-- **A choice of the exponents of [WL]** (`app:constants`, stage 0): `β₀ = 1/7` and `r = 2` as
there, and `p₁ = 19`, `p₀ = 20`, `q₀ = q₁ = 53`, which satisfy the inequalities which [WL] asks of
them (`wl_conditions`), with `p^* = ν_L`. -/
def wl : ConstructionExponents where
  β₀ := 1 / 7
  r := 2
  p₀ := 20
  p₁ := 19
  q₀ := 53
  q₁ := 53
  pstar := 20 + 53 + 7 * 2 + 1
  β₀_pos := by norm_num
  β₀_le := by
    have : (8 / 7 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  two_le_r := le_rfl
  p₀_nonneg := by norm_num
  q₁_nonneg := by norm_num
  p₁_lt_p₀ := by norm_num
  nu_le_pstar := by norm_num

/-- The exponents `wl` satisfy the inequalities of [WL] `app:constants`, stage 0. -/
theorem wl_conditions : wl.IsStageZero := by
  constructor <;> norm_num [wl]

end ConstructionExponents

/-! ### The constants before the coupling -/

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L)

/-- **The conditions on `γ` hold for all small `γ > 0`** ([WL], after `eq:gamma-conditions`: "Each
of them holds for all sufficiently small `γ`, once `β₀`, `b^*`, `p^*`, `r`, and `L` are fixed", and
after `eq:gamma-depth`).  In all of them `γ² → 0` and `log γ⁻² → ∞`, and `eq:gamma-depth` compares
a logarithm with a power. -/
theorem eventually_isSmallCoupling : ∀ᶠ γ in 𝓝[>] (0 : ℝ), C.IsSmallCoupling γ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast C.odd_L.pos
  have hL1 := C.one_lt_cast_L
  have hzpow : Tendsto (fun γ : ℝ ↦ γ ^ (-2 : ℤ)) (𝓝[>] 0) atTop :=
    tendsto_zpow_nhdsGT_zero_atTop (by norm_num)
  have hlog : Tendsto (fun γ : ℝ ↦ Real.log (γ ^ (-2 : ℤ))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_zpow_nhdsGT_zero_atTop (by norm_num)
  have hsq : Tendsto (fun γ : ℝ ↦ C.bUpp * γ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun γ : ℝ ↦ C.bUpp * γ ^ 2).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hone {f : ℝ → ℝ} {a : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) :
      Tendsto (fun γ : ℝ ↦ 1 + f γ / Real.log (γ ^ (-2 : ℤ))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hf.div_atTop hlog).const_add 1
  have h3 := (hone (tendsto_const_nhds (x := Real.log (3 / 2)))).rpow_const (p := C.pstar)
    (Or.inl one_ne_zero)
  have h4 := (hone hsq).pow C.r
  have h5 := (hone (tendsto_const_nhds (x := Real.log (1 + C.bUpp)))).pow C.r
  rw [Real.one_rpow] at h3
  rw [one_pow] at h4 h5
  have hdepth := Real.eventually_add_mul_logb_le_rpow
    (Real.logb L (16 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2)) L (C.p₀ + C.q₁ + 7 * C.r + 1)
    (r := (C.r : ℝ)) (by exact_mod_cast (show 0 < C.r by have := C.two_le_r; omega))
  simp only [Real.rpow_natCast] at hdepth
  filter_upwards [self_mem_nhdsWithin, hzpow.eventually_ge_atTop _,
    hsq.eventually_le_const (half_pos C.β₀_pos), hlog.eventually_ge_atTop _,
    h3.eventually_le_const one_lt_two, h4.eventually_lt_const hL1,
    h5.eventually_le_const (lt_add_of_pos_right 1 (one_div_pos.2 hL)),
    hsq.eventually_le_const (one_div_pos.2 hL), hlog.eventually_forall_ge_atTop hdepth]
    with γ h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact ⟨⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, h₈⟩

/-! ### The constants of the construction -/

/-- **The constants of the construction** ([WL] Appendix A) from the constants chosen before `γ`
and a `γ` which is small for them. -/
@[simps γ]
def toParameterConstants (γ : ℝ) (h : C.IsSmallCoupling γ) : ParameterConstants L where
  toPreCouplingConstants := C
  one_le_r := C.one_le_r
  one_le_pstar := C.one_le_pstar
  r_le_pstar := C.r_le_pstar
  γ := γ
  flowBounds := h.toIsSmallCoupling
  gamma_depth := h.gamma_depth

/-- Choosing `γ` leaves the constants of the preceding stages unchanged. -/
@[simp] theorem toParameterConstants_toPreCouplingConstants (γ : ℝ) (h : C.IsSmallCoupling γ) :
    (C.toParameterConstants γ h).toPreCouplingConstants = C := rfl

/-- **From all small `γ` to constants for all small `γ`**: if the constants of the construction
have the property `p` whenever `γ` is small, then for all small `γ` there are constants with this
`γ` and the property `p`. -/
theorem eventually_exists_toParameterConstants {p : ParameterConstants L → Prop}
    (h : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ hγ : C.IsSmallCoupling γ, p (C.toParameterConstants γ hγ)) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∃ hγ : C.IsSmallCoupling γ, p (C.toParameterConstants γ hγ) := by
  filter_upwards [h, C.eventually_isSmallCoupling] with γ hp hγ
  exact ⟨hγ, hp hγ⟩

/-- **Some constants chosen before `γ`**, for an odd `L ≥ 3`, with prescribed block sizes
`M₂ = L^{eM₂}`, `M = L^m` and softness `κ_s`: the exponents are `ConstructionExponents.wl`, and the
other numbers have simple values which are not those of [WL] (`A = 1`, `C_W = 0`, and `1` for `A₀`,
`A₁`, `C^α_0`, `C^α_1`).  They show that there are such constants; those of the
construction are given by all the fields (see the module docstring). -/
@[simps toConstructionExponents A δ m eM₂ CW A₀ A₁ Cα₀ Cα₁ κs]
def witness (hodd : Odd L) (hL : 3 ≤ L) {eM₂ m : ℕ} (hm : eM₂ + 2 ≤ m) {κs : ℝ} (hκ : 0 < κs)
    (hκ' : κs ≤ 1) : PreCouplingConstants L where
  toConstructionExponents := .wl
  odd_L := hodd
  three_le_L := hL
  A := 1
  δ := 0
  m := m
  eM₂ := eM₂
  CW := 0
  A₀ := 1
  A₁ := 1
  Cα₀ := 1
  Cα₁ := 1
  κs := κs
  A_pos := one_pos
  δ_nonneg := le_rfl
  δ_le := by norm_num
  eM₂_add_two_le := hm
  CW_nonneg := le_rfl
  A₀_pos := one_pos
  A₁_pos := one_pos
  Cα₀_pos := one_pos
  Cα₁_pos := one_pos
  κs_pos := hκ
  κs_le_one := hκ'

/-- **There are constants chosen before `γ` for every odd `L ≥ 3`** (`witness`). -/
theorem nonempty (hodd : Odd L) (hL : 3 ≤ L) : Nonempty (PreCouplingConstants L) :=
  ⟨witness hodd hL (Nat.zero_add 2).le one_pos le_rfl⟩

end PreCouplingConstants

namespace ParameterConstants

variable {L : ℕ}

/-! ### Settings with a history ([WL] `def:tube`) -/

/-- **There are tube settings with a history for every cutoff `K` and every order `k ≤ K`**: the
tube of the target coupling `γ₀` ([WL] `thm:coupling-flow`), on a large torus. -/
theorem exists_tubeSetting_isHistory (PC : ParameterConstants L) {K k : ℕ} (hk : k ≤ K) :
    ∃ S : PC.TubeSetting, S.K = K ∧ S.k = k ∧ ∃ x, S.tube.IsHistory S.K S.k x :=
  let S := TubeSetting.ofTube (ConstructionConstants.tube PC.γ₀_pos le_rfl) hk le_rfl
  ⟨S, rfl, rfl, S.exists_isHistory⟩

end ParameterConstants

end WilsonLoop

end CoreLean
