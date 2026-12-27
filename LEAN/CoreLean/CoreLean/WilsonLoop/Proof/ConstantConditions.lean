module

public import CoreLean.WilsonLoop.Core.SmallFieldStepValues
public import CoreLean.WilsonLoop.Proof.StepDensity
public import CoreLean.WilsonLoop.Proof.StepNumbers

/-!
# The conditions on the constants of the construction — [WL] `app:conditions`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) fixes the constants of the
construction in seven stages (`app:constants`) and lists the conditions on them by stage
(`app:conditions`), with those of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:constants`) and of the Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`).
The estimates of [WL] §5–§11 are proved for constants with these conditions.

This file states, as one predicate on the constants which the statements of the proof choose
before the bound `γ_♯` and the coupling `γ`, the conditions which are explicit in the constants as
Lean has them.  The statement that the construction exists provides it of the constants it
chooses, and the statements of the estimates assume it (`Proof/RGExistence.lean`,
`Proof/RGInduction.lean`).  The lower bounds of [WL] by numbers which Lean does not have yet are
thresholds (`WLThresholds`, `Proof/ConstantThresholds.lean`).

## Main definitions

* `domainSumRate`, `polymerLogRate`, `seedLossRate`, `wlMinRate`: the numbers `κ_c`, `κ₂`,
  `κ_loss` of the Core and the least rate `κ_min = 9 κ_loss + 19 κ_c + 75` which the conditions of
  Core `sec:constants` on `κ` allow.
* `twoRunDepth`, `twoRunSum`: the numbers `N_t` and `S'` of the recursion of two runs (Supplement
  `lem:two-run-recursion`).
* `TermConstants.IsSmallFieldStepValues T N L M κ`: the bound `E₀` and the radii `ᾱ₀`, `ᾱ₁` of
  the constants `T` are the values of Core `thm:small-field-step` at the block size `M` and the
  rate `κ`, for numbers `N` of the Core (`SmallFieldStepNumbers`,
  `Core/SmallFieldStepValues.lean`).
* `WLConstantConditions T C eMc O K`: the conditions of [WL] `app:conditions` and Core
  `sec:constants` on the constants `T` of the terms, the constants `C` before `γ`, the block size
  `M_c = L^{eMc}`, the numbers `O` of `lem:old-tests` and the constants `K` of the densities.

## Main statements

* `wlMinRate_le_iff`: `κ ≥ κ_min` is the condition `(10/9)(κ - κ_c - 3) ≥ κ' + κ_c + 4` of Core
  `lem:lower-scale-domains`, with `κ' = κ + κ_loss + 1`.
* `WLConstantConditions.max_le_κ`: `κ ≥ κ₃ = max {10 κ₂, 2¹⁵}` (Core `thm:small-field-step`).
* `WLConstantConditions.seedLossRate_add_le`: `(3/20) κ ≥ κ_loss + κ_c + 5` (Core
  `cor:assigned-terms`).
* `WLConstantConditions.two_pow_nine_mul_le_κ`: `κ ≥ 2⁹ (2 + 16 log 2)` ([WL] `lem:group-weight`).
* `WLConstantConditions.two_pow_nine_mul_add_two_le_κ`: `κ ≥ 2⁹ (6 log 2 + 1) + 2` (Core
  `prop:polarisation`).
* `WLConstantConditions.A_add_δ_add_CW_le`: `b' + C_W ≤ b̄` ([WL] `prop:construction-admissible`).
* `WLConstantConditions.min_ᾱ₀_ᾱ₁`, `five_mul_pow_mul_ᾱ₀_le`, `pow_mul_ᾱ₁_le`, `pow_mul_ᾱ₀_le`,
  `sixty_six_mul_le_E₀`: `𝗆 = ᾱ₀`, `5 M ᾱ₀ ≤ ᾱ₁`, `M ᾱ₁ ≤ 1/16`, `M ᾱ₀ ≤ 1 / (80 M)` and
  `E₀ ≥ 66 (M + 1)⁴ e^{15κ}`, for the values of Core `thm:small-field-step`.
* `TermConstants.exists_isSmallFieldStepValues_iff`: the constants are values of Core
  `thm:small-field-step` for some numbers iff `5 M ᾱ₀ ≤ ᾱ₁`, `M ᾱ₁ ≤ 1/16` and
  `E₀ ≥ 66 (M + 1)⁴ e^{15κ}`.
* `TermConstants.IsSmallFieldStepValues.twoRunDepth_le`: `N_t ≤ 6 m + N_t(c)` at the block size
  `M = L^m`, with the number `c` of the lower bound `ᾱ₀ ≥ c M⁻⁶` ([WL] `app:conditions`, stage 3:
  "`N_t = O(1 + κ + log M)`").

## Implementation notes

* **Conditions which are stated elsewhere.**  Stage 0: the inequalities of the exponents are
  `ConstructionExponents.IsStageZero`, and `κ_s = β/30` is a field of
  `RGConstruction.IsWLConstruction`.  Stage 1: `L` is odd (`PreCouplingConstants.odd_L`), and
  `L ≥ L₀(Λ_*)` is a hypothesis of the statements (`blockingThreshold`).  Stage 3: `L² M₂ ≤ M`
  (`PreCouplingConstants.eM₂_add_two_le`).  Stage 4: `κ₀ ≥ 13` and the signs of the constants of
  the terms are fields of `TermConstants`.  Stage 6: the conditions on `γ` are
  `PreCouplingConstants.IsSmallCoupling`, and `E^c_0 γ^{κ₀ - 4} ≤ E₀` (Core
  `eq:collected-constant`) is a field of `RGConstruction.IsWLConstruction`.
* **The rate `κ`.**  The conditions of Core `sec:constants` on `κ` (the row of `κ`; [WL]
  `app:constants`, stage 0, the row of `β = 3/80`) are in explicit numbers, and `κ ≥ κ_min` is the
  strongest of them: it is `(10/9)(κ - κ_c - 3) ≥ κ' + κ_c + 4` (`wlMinRate_le_iff`) and contains
  `κ ≥ κ₃ = 2¹⁵` (as `10 κ₂ ≤ 2¹⁵`), `κ ≥ κ_loss + 1`, `(3/20) κ ≥ κ_loss + κ_c + 5` and the
  bounds of `lem:group-weight` and `prop:polarisation`.
* **The recursion of two runs.**  `e^{-2κ} S' ≤ 1/2` (Supplement `lem:two-run-recursion`; [WL]
  `app:conditions`, stage 3: "the remaining upper restriction") is stated with
  `𝗆 = min {ᾱ₀, ᾱ₁}` (Supplement `prop:two-run-potentials`; it is `ᾱ₀`,
  `WLConstantConditions.min_ᾱ₀_ᾱ₁`) and with the Hölder exponent `β_d = 19/20`, the least
  which [WL] allows (`app:constants`, stage 0: `β ∈ [19/20, 1)`): `S'` decreases in `β_d`, so the
  condition here implies the one of the Supplement at every admissible exponent.  The exponent is
  not among the constants which the predicate reads.
* **Conditions which are thresholds.**  The lower bounds on the constants which [WL] chooses large,
  by numbers which are not yet defined in Lean, are not fields: `κ ≥ κ_Δ` (Supplement
  `prop:two-run-step`); `M ≥ M_*(κ₁)` (Core `def:block-size`), `M ≥ M''(κ, B_r)` (Core
  `thm:small-field-step`) and the other lower bounds on `M` of the Core and of the Supplement, with
  the rate `κ₁` of the localisation parameters chosen in terms of `κ` ([WL] `eq:count-conditions`);
  `C₂₀ e^{-δ₆ M / 2} ≤ θ_Δ 𝗆` (Core `prop:localised-action`, `thm:small-field-step`; Supplement
  `lem:scale-constituents`), which in the sources is a lower bound of `M` in terms of the radii
  and is held by a threshold as a lower bound of the radii in terms of `M`;
  `C_ct M ᾱ₀ ≤ θ_Δ / 4` (Supplement `lem:scale-constituents`), which holds beyond a threshold of
  the block size (see the values of the constants of the regular terms below);
  and at stage 6 `K_B A₁ ≤ 3 c₈ A₀` (Supplement `eq:band-constants`) and the lower bounds on `A₀`,
  `A₁`, `C^α_0` in terms of the stages 0 to 5.  The estimates are stated beyond thresholds which
  they choose, and the existence for all thresholds (`WLThresholds`).
* **Conditions which are not yet stated, each a debt.**  They are conditions on the values of
  constants which [WL] computes, or are written in numbers which are not constants of the Lean
  structures, so a statement which assumes the predicate is made for all constants without them.
  * Stage 3: the constants `B_r ≥ 1`, `C_J ≥ 1` of the spaces are not among the constants; the
    numbers `ρ̄` of the collection are related to `ᾱ₀`, `ᾱ₁` (Core `lem:collected-constants`).
  * Stage 4: the upper bounds of the radii by numbers of the Supplement which are not defined in
    Lean, to which [WL] reduces the radii of Core `thm:small-field-step` (`app:conditions`,
    stage 4: "Reduce `α₁`, `ᾱ₀` so that `C_cb α₁ ≤ α_r` and `(7/2) ᾱ₀` fits the other half";
    Supplement `eq:regular-conditions`, `eq:moved-conditions`, `eq:potentials-conditions`).  Some
    of these numbers depend on the rate `κ₁` of the localisation parameters, so the bounds hold
    beyond a threshold of the block size only if that threshold grows polynomially in `κ`
    (`WLThresholds.exists_m_le`); in general they need an upper threshold of the radii in terms of
    `κ` and `M`, which is not stated.  The numbers of the values are existential and are not tied
    to the statements of the Core which give them (see the values of the constants of the regular
    terms below).  Also the lower bound of `E^c_0` (Core `eq:collected-constant`) and the value
    `C_* M⁶ C₉` of the number of the coefficients (Core `def:reference-coefficient`; only its sign
    is stated).
  * Stage 5: the bounds `ε₁` and `ε^f` are not constants of the Lean structures; their conditions
    (among them [WL] `eq:t-one`) are conditions on the coupling.
  * After the constants of the Core: `f_𝔈 ≤ 8 B_♯` ([WL] `eq:core-pairs-constants`); `B_♯` is not
    among the constants.
  * No condition on the numbers `Hc` of Core `prop:history-regular`(ii) is stated, so the
    predicate does not take them.
* **The values of the constants of the regular terms.**  [WL] takes for `E₀`, `ᾱ₀`, `ᾱ₁` the
  constants "which Core `thm:small-field-step` gives in terms of the earlier constants"
  (`app:constants`, stage 4).  The field `exists_isSmallFieldStepValues` states it: they are the
  values of the theorem at the block size `M = L^m` and the rate `κ`
  (`TermConstants.IsSmallFieldStepValues`), for numbers of the Core (`SmallFieldStepNumbers`:
  `C_A`, `c'_Γ`, `γ_κ`, `c'_loc`, `a₆`, `b`, `C₁₈`, `B_r`, `dim 𝔤`, `N_𝒟 C_log`) which are
  existential and have their signs and `γ_κ ≤ 1` only: the statements of the Core which give
  these numbers are not yet tied to the constants of a construction.  So the field holds what is
  common to all choices of the numbers, and no more
  (`TermConstants.exists_isSmallFieldStepValues_iff`): `5 M ᾱ₀ ≤ ᾱ₁`, hence `𝗆 = ᾱ₀`;
  `M ᾱ₁ ≤ 1/16`, hence `M ᾱ₀ ≤ 1 / (80 M)`; and `E₀ ≥ 66 (M + 1)⁴ e^{15κ}`.  A reduction of the
  radii, as [WL] makes at stage 4 (`app:conditions`), is a choice of the numbers (a smaller
  `γ_κ`, a larger `B_r`), so the reduced radii are values too.

  The condition `C_ct M ᾱ₀ ≤ θ_Δ / 4` of the Supplement (`lem:scale-constituents`), which [WL]
  imposes at stage 3 with the conditions on the block size, strengthens the last condition
  `C_ct M ᾱ₀ ≤ 1/2` of Core `eq:localised-radii`, on the radius of the representatives on the
  cubes in the proof of Core `prop:localised-action`, which is `2 α'₀` at the pairs of the space
  of the new terms, and Core `thm:small-field-step` takes `α'₀ = ᾱ₀`.  So it is an upper bound
  `ᾱ₀ ≤ θ_Δ / (8 C_ct M)` of the radius `ᾱ₀` of the terms in terms of the block size.  The Core
  meets the condition through the number `c'_loc`, which it chooses small and which enters the
  values of the radii (through `γ^f(M) ≤ c_sp / 2`); at the background the same condition is on
  the bound `ε₁` of stage 5.  Here it follows from `M ᾱ₀ ≤ 1 / (80 M)` for
  `M ≥ C_ct / (10 θ_Δ)`, a lower bound of the block size by numbers which depend on `L`, `G` and
  the Hölder exponent only: an estimate which needs it chooses a threshold of the block size
  (`WLConstantConditions.exists_wlThresholds_mul_ᾱ₀_le`, `Proof/ConstantThresholds.lean`).
* **The numbers `c_θ`, `c_h` of the common radii.**  Only their signs are fields.  The Core
  chooses them small (the proof of `thm:step-density`: "chosen once after `B₀`, `M`, `κ`, and `A₀`
  so small that the bounds of the step on the rotations and the boundary fields hold"); the
  smallness is needed to prove the step on a density only, which is a part of the existence of
  the construction, and a density has its radii `θ_i`, `𝔡_i` in `(0, 1]` by definition
  (`BoundaryRadii.IsValid`).  So the estimates are stated for all `c_θ, c_h > 0`.  This `c_h` is
  not the number `c_h` of Core `prop:history-regular`.
* **The order of the choices.**  The predicate is stated on constants already chosen, so it does
  not depend on the order in which a statement quantifies them.

## References

* [WL] `app:constants`, `app:conditions`, `lem:group-weight`, `prop:coefficients`,
  `prop:construction-admissible`, `eq:soft-width`.
* Core `sec:constants`, `thm:polymer-logarithm`, `prop:seed-exponentiation`,
  `prop:localised-action`, `eq:localised-radii`, `thm:small-field-step`, `cor:assigned-terms`,
  `lem:lower-scale-domains`, `prop:polarisation`, `def:evaluation-pairs`, `def:collection`,
  `def:reference-coefficient`, `def:parameters`, `lem:old-tests`, `lem:step-term`,
  `thm:step-density`.
* Supplement `sec:age-weights`, `lem:scale-constituents`, `lem:two-run-recursion`,
  `prop:two-run-step`, `prop:two-run-potentials`, `eq:band-constants`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The explicit rates of the Core -/

/-- **The rate `κ_c = 2⁹ (6 log 2 + 1)`** of the sums over the domains (Core
`eq:domain-sum-tail`, `sec:constants`). -/
def domainSumRate : ℝ :=
  2 ^ 9 * (6 * Real.log 2 + 1)

/-- **The rate `κ₂ = 2¹⁰ (3 log 2 + 1)`** of Core `thm:polymer-logarithm`. -/
def polymerLogRate : ℝ :=
  2 ^ 10 * (3 * Real.log 2 + 1)

/-- **The loss `κ_loss = κ₂ + κ_c + 2⁹ + 1`** of the rate in the exponentiation over the seeds
(Core `prop:seed-exponentiation` and the remark after it). -/
def seedLossRate : ℝ :=
  polymerLogRate + domainSumRate + 2 ^ 9 + 1

/-- **The least rate `κ_min = 9 κ_loss + 19 κ_c + 75`** which the conditions of Core
`sec:constants` on `κ` allow (the row of `κ`; [WL] `app:constants`, stage 0, the row of `β`):
`κ ≥ κ_min` is the condition `(10/9)(κ - κ_c - 3) ≥ κ' + κ_c + 4` of Core
`lem:lower-scale-domains`(iii), with `κ' = κ + κ_loss + 1` (`wlMinRate_le_iff`), the strongest of
the row.  It is about `1.07 · 10⁵`. -/
def wlMinRate : ℝ :=
  9 * seedLossRate + 19 * domainSumRate + 75

theorem domainSumRate_mem_Ioo : domainSumRate ∈ Set.Ioo (2641 : ℝ) 2642 := by
  have h₁ := Real.log_two_gt_d9
  have h₂ := Real.log_two_lt_d9
  unfold domainSumRate
  constructor <;> norm_num <;> linarith

theorem polymerLogRate_mem_Ioo : polymerLogRate ∈ Set.Ioo (3153 : ℝ) 3154 := by
  have h₁ := Real.log_two_gt_d9
  have h₂ := Real.log_two_lt_d9
  unfold polymerLogRate
  constructor <;> norm_num <;> linarith

theorem seedLossRate_mem_Ioo : seedLossRate ∈ Set.Ioo (6307 : ℝ) 6309 := by
  have h₁ := domainSumRate_mem_Ioo
  have h₂ := polymerLogRate_mem_Ioo
  unfold seedLossRate
  constructor <;> norm_num <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem wlMinRate_mem_Ioo : wlMinRate ∈ Set.Ioo (107017 : ℝ) 107054 := by
  have h₁ := domainSumRate_mem_Ioo
  have h₂ := seedLossRate_mem_Ioo
  unfold wlMinRate
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **`κ ≥ κ_min` is the condition `(10/9)(κ - κ_c - 3) ≥ κ' + κ_c + 4`** of Core
`lem:lower-scale-domains`(iii) (`sec:constants`, the row of `κ`), with the rate
`κ' = κ + κ_loss + 1` of Core `prop:r-local-terms`(iii). -/
theorem wlMinRate_le_iff {κ : ℝ} :
    wlMinRate ≤ κ ↔
      κ + seedLossRate + 1 + domainSumRate + 4 ≤ 10 / 9 * (κ - domainSumRate - 3) := by
  unfold wlMinRate
  constructor <;> intro h <;> linarith

/-! ### The numbers of the recursion of two runs -/

/-- **The number `N_t`** of the recursion of two runs (Supplement `sec:age-weights`,
`lem:two-run-recursion`): the least `n` with `L^{-n} ≤ 𝗆`, for the radius `𝗆` of the regular
terms.  It is `0` when there is none (`L ≤ 1` or `𝗆 ≤ 0`). -/
def twoRunDepth (L : ℕ) (a : ℝ) : ℕ :=
  sInf {n : ℕ | ((L : ℝ) ^ n)⁻¹ ≤ a}

/-- `L^{-N_t} ≤ 𝗆`, for `L ≥ 2` and `𝗆 > 0`. -/
theorem inv_pow_twoRunDepth_le {L : ℕ} {a : ℝ} (hL : 1 < L) (ha : 0 < a) :
    ((L : ℝ) ^ twoRunDepth L a)⁻¹ ≤ a := by
  have hL' : ((L : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hL)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha hL'
  exact Nat.sInf_mem (s := {n : ℕ | ((L : ℝ) ^ n)⁻¹ ≤ a}) ⟨n, by simpa [inv_pow] using hn.le⟩

/-- `N_t` is the least `n` with `L^{-n} ≤ 𝗆`. -/
theorem twoRunDepth_le {L : ℕ} {a : ℝ} {n : ℕ} (h : ((L : ℝ) ^ n)⁻¹ ≤ a) :
    twoRunDepth L a ≤ n :=
  Nat.sInf_le h

/-- `N_t` grows as the radius shrinks. -/
theorem twoRunDepth_anti {L : ℕ} {a a' : ℝ} (hL : 1 < L) (ha : 0 < a) (h : a ≤ a') :
    twoRunDepth L a' ≤ twoRunDepth L a :=
  twoRunDepth_le ((inv_pow_twoRunDepth_le hL ha).trans h)

/-- **The number `S' = 2 (N_t + 1) + 4 (1 - L^{-β_d/2})⁻¹`** of the recursion of two runs
(Supplement `lem:two-run-recursion`), with the Hölder exponent `β_d = 19/20`, the least which [WL]
allows (`app:constants`, stage 0); `S'` decreases in `β_d`. -/
def twoRunSum (L : ℕ) (a : ℝ) : ℝ :=
  2 * (twoRunDepth L a + 1) + 4 * (1 - (L : ℝ) ^ (-(19 / 40) : ℝ))⁻¹

/-- `S' ≥ 2 (N_t + 1)`, for `L ≥ 2`. -/
theorem two_mul_twoRunDepth_add_one_le {L : ℕ} (hL : 1 < L) (a : ℝ) :
    2 * ((twoRunDepth L a : ℝ) + 1) ≤ twoRunSum L a := by
  have h : (L : ℝ) ^ (-(19 / 40) : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hL) (by norm_num)
  have h' : 0 ≤ (1 - (L : ℝ) ^ (-(19 / 40) : ℝ))⁻¹ := inv_nonneg.2 (sub_pos.2 h).le
  unfold twoRunSum
  linarith

/-- `S'` grows as the radius shrinks. -/
theorem twoRunSum_anti {L : ℕ} {a a' : ℝ} (hL : 1 < L) (ha : 0 < a) (h : a ≤ a') :
    twoRunSum L a' ≤ twoRunSum L a := by
  have := twoRunDepth_anti hL ha h
  unfold twoRunSum
  gcongr

/-- **`N_t` grows by at most `p` when the radius decreases by the factor `L^{-p}`**: if
`𝗆 ≥ c L^{-p}` then `N_t(𝗆) ≤ p + N_t(c)`.  For a radius which decreases as a power of the block
size `M = L^m` it gives `N_t = O(1 + log M)` ([WL] `app:conditions`, stage 3). -/
theorem twoRunDepth_le_add {L : ℕ} {a c : ℝ} {p : ℕ} (hL : 1 < L) (hc : 0 < c)
    (h : c / (L : ℝ) ^ p ≤ a) : twoRunDepth L a ≤ p + twoRunDepth L c := by
  refine twoRunDepth_le ?_
  calc ((L : ℝ) ^ (p + twoRunDepth L c))⁻¹
      = ((L : ℝ) ^ twoRunDepth L c)⁻¹ / (L : ℝ) ^ p := by
        rw [pow_add, mul_inv, div_eq_inv_mul]
    _ ≤ c / (L : ℝ) ^ p :=
        div_le_div_of_nonneg_right (inv_pow_twoRunDepth_le hL hc) (by positivity)
    _ ≤ a := h

/-! ### The values of the constants of the regular terms -/

/-- **The constants of the regular terms are the values of Core `thm:small-field-step`** at the
block size `M` and the rate `κ`, for the numbers `N` of the Core:
`ᾱ₁ = ½ min {γ^f(M), a₆, b / C₁₈}`, `ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)` and
`E₀ = max {1, 3 C_det, 66 d (M + 1)⁴ e^{15κ}}` ([WL] `app:constants`, stage 4: "the constants
`E₀`, `ᾱ₀`, `ᾱ₁` of the regular terms, which Core `thm:small-field-step` gives in terms of the
earlier constants"). -/
structure TermConstants.IsSmallFieldStepValues (T : TermConstants) (N : SmallFieldStepNumbers)
    (L M κ : ℝ) : Prop where
  /-- `ᾱ₁ = ½ min {γ^f(M), a₆, b / C₁₈}`. -/
  ᾱ₁_eq : T.ᾱ₁ = N.ᾱ₁ L M
  /-- `ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)`. -/
  ᾱ₀_eq : T.ᾱ₀ = N.ᾱ₀ L M
  /-- `E₀ = max {1, 3 C_det, 66 d (M + 1)⁴ e^{15κ}}`. -/
  E₀_eq : T.E₀ = N.E₀ L M κ

namespace TermConstants.IsSmallFieldStepValues

variable {T : TermConstants} {N : SmallFieldStepNumbers} {L M κ : ℝ}
  (h : T.IsSmallFieldStepValues N L M κ)
include h

/-- **`5 M ᾱ₀ ≤ ᾱ₁`** (Core `thm:small-field-step`: `ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)`). -/
theorem five_mul_ᾱ₀_le (hL : 0 < L) (hM : 0 < M) : 5 * M * T.ᾱ₀ ≤ T.ᾱ₁ :=
  h.ᾱ₀_eq ▸ h.ᾱ₁_eq ▸ N.five_mul_ᾱ₀_le hL hM

/-- `ᾱ₀ ≤ ᾱ₁`, for `M ≥ 1`. -/
theorem ᾱ₀_le_ᾱ₁ (hL : 0 < L) (hM : 1 ≤ M) : T.ᾱ₀ ≤ T.ᾱ₁ :=
  h.ᾱ₀_eq ▸ h.ᾱ₁_eq ▸ N.ᾱ₀_le_ᾱ₁ hL hM

/-- **`𝗆 = min {ᾱ₀, ᾱ₁} = ᾱ₀`** (Core `thm:small-field-step`), for `M ≥ 1`. -/
theorem min_ᾱ₀_ᾱ₁ (hL : 0 < L) (hM : 1 ≤ M) : min T.ᾱ₀ T.ᾱ₁ = T.ᾱ₀ :=
  min_eq_left (h.ᾱ₀_le_ᾱ₁ hL hM)

/-- **`M ᾱ₁ ≤ 1/16`** (Core `eq:fluctuation-radius`: `ᾱ₁ ≤ ½ γ^f(M) ≤ γ_κ / (16 M)`, and
`γ_κ ≤ 1`). -/
theorem mul_ᾱ₁_le (hM : 0 < M) : M * T.ᾱ₁ ≤ 1 / 16 :=
  h.ᾱ₁_eq ▸ N.mul_ᾱ₁_le hM

/-- **`M ᾱ₀ ≤ 1 / (80 M)`.** -/
theorem mul_ᾱ₀_le (hL : 0 < L) (hM : 0 < M) : M * T.ᾱ₀ ≤ 1 / (80 * M) :=
  h.ᾱ₀_eq ▸ N.mul_ᾱ₀_le hL hM

/-- **`E₀ ≥ 66 (M + 1)⁴ e^{15κ}`.** -/
theorem sixty_six_mul_le_E₀ (hM : 0 ≤ M) :
    66 * (M + 1) ^ (4 : ℕ) * Real.exp (15 * κ) ≤ T.E₀ :=
  h.E₀_eq ▸ N.sixty_six_mul_le_E₀ hM

omit h in
/-- **`N_t ≤ 6 m + N_t(c)`** for the radius `𝗆 = ᾱ₀` at the block size `M = L^m`, with the number
`c` of the lower bound `ᾱ₀ ≥ c M⁻⁶` (`SmallFieldStepNumbers.cᾱ`; Core, the proof of
`thm:small-field-step`, "The numbers"; [WL] `app:conditions`, stage 3:
"`N_t = O(1 + κ + log M)`"; Supplement `sec:age-weights`). -/
theorem twoRunDepth_le {L m : ℕ} (hL : 1 < L)
    (h : T.IsSmallFieldStepValues N L ((L : ℝ) ^ m) κ) :
    twoRunDepth L T.ᾱ₀ ≤ 6 * m + twoRunDepth L (N.cᾱ L) := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := one_pos.trans hL'
  refine twoRunDepth_le_add hL (N.cᾱ_pos hL0) ?_
  rw [h.ᾱ₀_eq, pow_mul']
  exact N.div_pow_le_ᾱ₀ hL0 (one_le_pow₀ hL'.le)

end TermConstants.IsSmallFieldStepValues

/-- **What the values of Core `thm:small-field-step` hold when the numbers are free**: for
`M ≥ 1` there are numbers `N` with which the constants `E₀`, `ᾱ₀`, `ᾱ₁` of `T` are the values at
the block size `M` and the rate `κ` iff `5 M ᾱ₀ ≤ ᾱ₁`, `M ᾱ₁ ≤ 1/16` and
`E₀ ≥ 66 (M + 1)⁴ e^{15κ}`.  So a statement which assumes the values for some numbers assumes
these three relations and no more; the numbers of the Core satisfy more (their defining
properties), which is not stated. -/
theorem TermConstants.exists_isSmallFieldStepValues_iff {T : TermConstants} {L M κ : ℝ}
    (hL : 0 < L) (hM : 1 ≤ M) :
    (∃ N : SmallFieldStepNumbers, T.IsSmallFieldStepValues N L M κ) ↔
      5 * M * T.ᾱ₀ ≤ T.ᾱ₁ ∧ M * T.ᾱ₁ ≤ 1 / 16 ∧
        66 * (M + 1) ^ (4 : ℕ) * Real.exp (15 * κ) ≤ T.E₀ := by
  have hM0 : 0 < M := one_pos.trans_le hM
  refine ⟨fun ⟨N, h⟩ ↦ ⟨h.five_mul_ᾱ₀_le hL hM0, h.mul_ᾱ₁_le hM0, h.sixty_six_mul_le_E₀ hM0.le⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  have h₀ := T.ᾱ₀_pos
  have hα₁ := T.ᾱ₁_pos
  have hD : 0 < 2 * (L * M + 1) ^ (4 : ℕ) * Real.exp (17 * (23 / 20 * κ + 2 + 1)) := by positivity
  -- `γ_κ = 1`, `C_A = 0`, `L c'_Γ ≥ 1` and `c_sp = 1 / (4 M)` give `γ^f(M) = 1 / (8 M)`; then
  -- `a₆ = b = 2 ᾱ₁`, `C₁₈ = 1`, `B_r = ᾱ₁ / (5 M ᾱ₀)`, `d = 1` and `3 C_det = E₀`.
  let N : SmallFieldStepNumbers :=
    { CA := 0
      cΓ' := 1 + 1 / L
      γ := 1
      cloc' := M / 4
      a₆ := 2 * T.ᾱ₁
      b := 2 * T.ᾱ₁
      C₁₈ := 1
      Br := T.ᾱ₁ / (5 * M * T.ᾱ₀)
      d := 1
      CD := T.E₀ / (3 * (2 * (L * M + 1) ^ (4 : ℕ) * Real.exp (17 * (23 / 20 * κ + 2 + 1))))
      CA_nonneg := le_rfl
      cΓ'_pos := by positivity
      γ_pos := one_pos
      γ_le_one := le_rfl
      cloc'_pos := by positivity
      a₆_pos := by positivity
      b_pos := by positivity
      C₁₈_pos := one_pos
      one_le_Br := by rwa [one_le_div (by positivity)]
      d_pos := one_pos
      CD_nonneg := div_nonneg T.E₀_pos.le (by positivity) }
  have hγf : N.γf L M = 1 / (8 * M) := by
    have h1 : min (L * (1 + 1 / L)) 1 = 1 := min_eq_right (by field_simp; linarith)
    have h2 : min (1 : ℝ) (1 + 1 / L) = 1 := min_eq_left (by linarith [one_div_pos.2 hL])
    simp only [SmallFieldStepNumbers.γf, SmallFieldStepNumbers.csp, WalkFamilies.gamF, N, h1, h2]
    rw [show M / 4 * 1 / M ^ (2 : ℕ) / 2 = 1 / (8 * M) by field_simp; ring,
      show 8 * M * (1 + 0 * M ^ (4 : ℕ)) = 8 * M by ring, min_self]
  have hᾱ₁ : N.ᾱ₁ L M = T.ᾱ₁ := by
    have h16 : 2 * T.ᾱ₁ ≤ 1 / (8 * M) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [SmallFieldStepNumbers.ᾱ₁, WalkFamilies.stepα₁, hγf]
    simp only [N, div_one, min_self, min_eq_right h16]
    ring
  refine ⟨N, hᾱ₁.symm, ?_, ?_⟩
  · rw [SmallFieldStepNumbers.ᾱ₀, hᾱ₁, WalkFamilies.stepα₀]
    simp only [N, max_self]
    field_simp
  · have hC : 3 * N.Cdet L M κ = T.E₀ := by
      simp only [SmallFieldStepNumbers.Cdet, N, Nat.cast_one, mul_one]
      field_simp
    rw [SmallFieldStepNumbers.E₀, hC]
    simp only [N, Nat.cast_one, mul_one]
    rw [max_eq_left h₃, max_eq_right T.one_le_E₀]

/-- `L > 1` as a real number, for the block size of the constants chosen before `γ`. -/
theorem PreCouplingConstants.one_lt_cast_L {L : ℕ} (C : PreCouplingConstants L) : (1 : ℝ) < L := by
  exact_mod_cast (show 1 < L by have := C.three_le_L; omega)

/-- **The conditions of [WL] on the constants of the construction** ([WL] `app:conditions`, with
Core `sec:constants`), as far as they can be stated: for the constants `T` of the terms (stage 4),
the constants `C` chosen before `γ` (stages 0, 3 and 6), the block size `M_c = L^{eMc}` (stage 3),
the numbers `O` of Core `lem:old-tests`, and the constants `K` of the densities (the rate `κ` and
the numbers `θ`, `ρ̄` of the collection of stage 3, the number `C_* M⁶ C₉` of the coefficients with
a reference length, the numbers `c_θ`, `c_h` of the common radii of the boundary and relic terms,
and the bound `b̄` of stage 6).

The conditions of `app:conditions` which are not fields are listed in the module docstring, each
with its label: they are stated elsewhere, or are a debt. -/
structure WLConstantConditions {L : ℕ} (T : TermConstants) (C : PreCouplingConstants L) (eMc : ℕ)
    (O : OldTestsConstants) (K : DensityConstructionConstants) : Prop where
  /-- Stage 3: `κ ≥ κ_min = 9 κ_loss + 19 κ_c + 75`, that is
  `(10/9)(κ - κ_c - 3) ≥ κ' + κ_c + 4` with `κ' = κ + κ_loss + 1` (Core `sec:constants`, the row
  of `κ`, `lem:lower-scale-domains`(iii); [WL] `app:constants`, stage 0, the row of `β`).  It
  contains the other conditions of the row: `κ ≥ κ₃ = max {10 κ₂, 2¹⁵}` (Core
  `thm:small-field-step`, `thm:fluctuation-integral`), `κ ≥ κ_loss + 1`,
  `(3/20) κ ≥ κ_loss + κ_c + 5` (Core `cor:assigned-terms`), `κ ≥ 2⁹ (6 log 2 + 1) + 2` (Core
  `prop:polarisation`), and `κ ≥ 2⁹ (2 + 16 log 2)` of [WL] `lem:group-weight` (`app:conditions`,
  stage 3). -/
  wlMinRate_le_κ : wlMinRate ≤ K.κ
  /-- Stage 3: `e^{-2κ} S' ≤ 1/2`, with `S' = 2 (N_t + 1) + 4 (1 - L^{-β_d/2})⁻¹` and `N_t` the
  least `n` with `L^{-n} ≤ 𝗆`, `𝗆 = min {ᾱ₀, ᾱ₁}` (Supplement `lem:two-run-recursion`; [WL]
  `app:conditions`, stage 3: "the remaining upper restriction").  It bounds the radii of the
  regular terms from below in terms of `κ`. -/
  exp_mul_twoRunSum_le : Real.exp (-2 * K.κ) * twoRunSum L (min T.ᾱ₀ T.ᾱ₁) ≤ 1 / 2
  /-- Stage 3: `θ ∈ [1/2, 1)` (Core `def:evaluation-pairs`, `def:collection`). -/
  θ_mem : K.θ ∈ Set.Ico (1 / 2 : ℝ) 1
  /-- Stage 3: `ρ̄₀ > 0` (Core `def:collection`). -/
  ρbar₀_pos : 0 < K.ρbar.1
  /-- Stage 3: `ρ̄₁ > 0` (Core `def:collection`). -/
  ρbar₁_pos : 0 < K.ρbar.2.1
  /-- Stage 3: `ρ̄₂ > 0` (Core `def:collection`). -/
  ρbar₂_pos : 0 < K.ρbar.2.2
  /-- Stages 0, 3 and 6: `κ_s ≤ 1/4`, `M_c ≤ M₂`, and `A₁ ≤ min {c₈, (π/2) C₁₂} A₀` (Core
  `lem:old-tests`, `def:parameters`, `lem:step-term`; [WL] `app:constants`, stage 6: "with
  `A₁ / A₀` small"): the constants fit every choice of the numbers of the Core on a step with the
  numbers `O` of `lem:old-tests` (`PreCouplingConstants.FitsStepConstants`, which reads the numbers
  of a step through `O` only). -/
  fitsStepConstants : ∀ Q : StepConstants, Q.O = O → C.FitsStepConstants eMc Q
  /-- Stage 4: the constants of the terms of `K` are `T`. -/
  terms_eq : K.terms = T
  /-- Stage 4: the bound `E₀` and the radii `ᾱ₀`, `ᾱ₁` of the regular terms are the values of
  Core `thm:small-field-step` at the block size `M = L^m` and the rate `κ` ([WL] `app:constants`,
  stage 4: "the constants `E₀`, `ᾱ₀`, `ᾱ₁` of the regular terms, which Core
  `thm:small-field-step` gives in terms of the earlier constants"), for numbers of the Core with
  their signs (`SmallFieldStepNumbers`).  The numbers are not tied to the statements of the Core
  which give them, so the field holds the relations common to all choices, and no more:
  `5 M ᾱ₀ ≤ ᾱ₁`, `M ᾱ₁ ≤ 1/16` and `E₀ ≥ 66 (M + 1)⁴ e^{15κ}`
  (`TermConstants.exists_isSmallFieldStepValues_iff`; see the module docstring). -/
  exists_isSmallFieldStepValues :
    ∃ N : SmallFieldStepNumbers, T.IsSmallFieldStepValues N L ((L : ℝ) ^ C.m) K.κ
  /-- Stage 4: the number `C_* M⁶ C₉` of the coefficients with a reference length is nonnegative
  (Core `def:reference-coefficient`). -/
  refCoeff_nonneg : 0 ≤ K.refCoeff
  /-- Stage 6: `b̄ = b^* + C_W` ([WL] `app:constants`, `prop:coefficients`,
  `prop:construction-admissible`). -/
  bBar_eq : K.bBar = C.bUpp + C.CW
  /-- Stage 6: `C^α_0 ≤ C^α_1`, so that the ratio `λ_r = C^α_1 / C^α_0` of the radii is at least
  `1` ([WL] `app:conditions`, stage 6). -/
  Cα₀_le_Cα₁ : C.Cα₀ ≤ C.Cα₁
  /-- `c_θ > 0`, the number of the radii of rotation `θ_i = c_θ g_{i-1} / ε_{i-1}` of the boundary
  and relic terms (Core `thm:step-density`: "with `c_θ, c_h > 0` fixed in the construction"; its
  proof, the constants chosen after the block sizes). -/
  cθ_pos : 0 < K.cθ
  /-- `c_h > 0`, the number of the radii of the boundary fields `𝔡_i = c_h g_{i-1}² / ε_{i-1}` of
  the boundary and relic terms (Core `thm:step-density`; not the number `c_h` of Core
  `prop:history-regular`). -/
  ch_pos : 0 < K.ch

namespace WLConstantConditions

variable {L : ℕ} {T : TermConstants} {C : PreCouplingConstants L} {eMc : ℕ}
  {O : OldTestsConstants} {K : DensityConstructionConstants}
  (h : WLConstantConditions T C eMc O K)
include h

/-- **`κ ≥ 2¹⁵`** (Core `thm:small-field-step`). -/
theorem two_pow_fifteen_le_κ : 2 ^ 15 ≤ K.κ := by
  have := wlMinRate_mem_Ioo.1
  linarith [h.wlMinRate_le_κ]

/-- **`κ ≥ κ₃ = max {10 κ₂, 2¹⁵}`** (Core `thm:small-field-step`; `thm:fluctuation-integral`:
`κ ≥ κ₂ / δ_L` with `δ_L = 1/10`).  The maximum is `2¹⁵`. -/
theorem max_le_κ : max (10 * polymerLogRate) (2 ^ 15) ≤ K.κ := by
  have := polymerLogRate_mem_Ioo.2
  rw [max_eq_right (by linarith)]
  exact h.two_pow_fifteen_le_κ

/-- The rate `κ` is positive. -/
theorem κ_pos : 0 < K.κ :=
  lt_of_lt_of_le (by norm_num) h.two_pow_fifteen_le_κ

/-- **`κ ≥ κ_loss + 1`** (Core `sec:constants`, the row of `κ`): the rate `κ' = κ + κ_loss + 1` of
Core `prop:r-local-terms`(iii) is at most `2κ`. -/
theorem seedLossRate_add_one_le_κ : seedLossRate + 1 ≤ K.κ := by
  have := seedLossRate_mem_Ioo.2
  linarith [h.two_pow_fifteen_le_κ]

/-- **`(3/20) κ ≥ κ_loss + κ_c + 5`** (Core `sec:constants`, the rows of `κ` and `β`;
`cor:assigned-terms`; [WL] `app:constants`, stage 0: `4 β κ ≥ κ_loss + κ_c + 5` with `β = 3/80`):
the regular terms at scale `n`, of the rate `23κ/20`, have `κ_T - κ' ≥ κ_c + 4`. -/
theorem seedLossRate_add_le : seedLossRate + domainSumRate + 5 ≤ 3 / 20 * K.κ := by
  have h₁ := seedLossRate_mem_Ioo.2
  have h₂ := domainSumRate_mem_Ioo.2
  have h₃ := wlMinRate_mem_Ioo.1
  linarith [h.wlMinRate_le_κ]

/-- **`(10/9)(κ - κ_c - 3) ≥ κ' + κ_c + 4`**, with `κ' = κ + κ_loss + 1` (Core
`lem:lower-scale-domains`(iii), `sec:constants`, the row of `κ`). -/
theorem add_le_ten_ninths_mul :
    K.κ + seedLossRate + 1 + domainSumRate + 4 ≤ 10 / 9 * (K.κ - domainSumRate - 3) :=
  wlMinRate_le_iff.1 h.wlMinRate_le_κ

/-- **`κ ≥ 2⁹ (2 + 16 log 2)`** ([WL] `lem:group-weight`, `app:conditions`, stage 3; Core
`lem:fluctuation-kp`(iv)), which contains `κ ≥ κ_c + 4 · 2⁹ + 2` of the Supplement. -/
theorem two_pow_nine_mul_le_κ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ K.κ := by
  have h₂ := Real.log_two_lt_d9
  have hκ := h.two_pow_fifteen_le_κ
  norm_num at hκ ⊢
  linarith

/-- **`κ ≥ 2⁹ (6 log 2 + 1) + 2`** (Core `prop:polarisation`, `sec:constants`): the rate is at least
`κ_c + 2`. -/
theorem two_pow_nine_mul_add_two_le_κ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ K.κ := by
  have h₂ := Real.log_two_lt_d9
  have hκ := h.two_pow_fifteen_le_κ
  norm_num at hκ ⊢
  linarith

/-- **`e^{-2κ} · 2 (N_t + 1) ≤ 1/2`**: the last `N_t + 1` scales of the recursion of two runs,
each with the factor `e^{-2κ}`, contribute at most one half (Supplement
`sec:age-weights`). -/
theorem exp_mul_twoRunDepth_le :
    Real.exp (-2 * K.κ) * (2 * ((twoRunDepth L (min T.ᾱ₀ T.ᾱ₁) : ℝ) + 1)) ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_left
    (two_mul_twoRunDepth_add_one_le (by have := C.three_le_L; omega) _)
    (Real.exp_pos _).le).trans h.exp_mul_twoRunSum_le

/-- **`b' + C_W ≤ b̄`**, with the constant `b' = A + δ'` of the upper end of the window ([WL]
`thm:coupling-flow`; `prop:construction-admissible`: "`thm:densities` applies with
`b̄ = b^* + C_W`"): the bound of the decrements of the couplings of the histories of a tube
(`Tube.IsHistory.abs_sub_succ_le`). -/
theorem A_add_δ_add_CW_le : C.A + C.δ + C.CW ≤ K.bBar := by
  rw [h.bBar_eq, C.bUpp_eq]
  linarith [C.δ_le, C.A_pos]

/-- **`5 M ᾱ₀ ≤ ᾱ₁`** at the block size `M = L^m` (Core `thm:small-field-step`:
`ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)`). -/
theorem five_mul_pow_mul_ᾱ₀_le : 5 * (L : ℝ) ^ C.m * T.ᾱ₀ ≤ T.ᾱ₁ := by
  obtain ⟨N, hN⟩ := h.exists_isSmallFieldStepValues
  have hL := C.one_lt_cast_L
  exact hN.five_mul_ᾱ₀_le (one_pos.trans hL) (pow_pos (one_pos.trans hL) _)

/-- `ᾱ₀ ≤ ᾱ₁`. -/
theorem ᾱ₀_le_ᾱ₁ : T.ᾱ₀ ≤ T.ᾱ₁ := by
  obtain ⟨N, hN⟩ := h.exists_isSmallFieldStepValues
  have hL := C.one_lt_cast_L
  exact hN.ᾱ₀_le_ᾱ₁ (one_pos.trans hL) (one_le_pow₀ hL.le)

/-- **`𝗆 = min {ᾱ₀, ᾱ₁} = ᾱ₀`**: the radius of the conditions of the Supplement is `ᾱ₀` (Core
`thm:small-field-step`: "`𝗆 = ᾱ₀`"; Supplement `prop:two-run-potentials`). -/
theorem min_ᾱ₀_ᾱ₁ : min T.ᾱ₀ T.ᾱ₁ = T.ᾱ₀ :=
  min_eq_left h.ᾱ₀_le_ᾱ₁

/-- **`M ᾱ₁ ≤ 1/16`** at the block size `M = L^m` (Core `eq:fluctuation-radius`). -/
theorem pow_mul_ᾱ₁_le : (L : ℝ) ^ C.m * T.ᾱ₁ ≤ 1 / 16 := by
  obtain ⟨N, hN⟩ := h.exists_isSmallFieldStepValues
  exact hN.mul_ᾱ₁_le (pow_pos (one_pos.trans C.one_lt_cast_L) _)

/-- **`M ᾱ₀ ≤ 1 / (80 M)`** at the block size `M = L^m`: an upper bound of the radius `ᾱ₀` of the
regular terms in terms of the block size, with which the bounds `C M ᾱ₀ ≤ θ` by numbers which do
not depend on `M` (the last condition of Core `eq:localised-radii`; Supplement
`lem:scale-constituents`: `C_ct M ᾱ₀ ≤ θ_Δ / 4`) hold for `M` large. -/
theorem pow_mul_ᾱ₀_le : (L : ℝ) ^ C.m * T.ᾱ₀ ≤ 1 / (80 * (L : ℝ) ^ C.m) := by
  obtain ⟨N, hN⟩ := h.exists_isSmallFieldStepValues
  have hL := C.one_lt_cast_L
  exact hN.mul_ᾱ₀_le (one_pos.trans hL) (pow_pos (one_pos.trans hL) _)

/-- **`E₀ ≥ 66 (M + 1)⁴ e^{15κ}`** at the block size `M = L^m` (Core `thm:small-field-step`). -/
theorem sixty_six_mul_le_E₀ :
    66 * ((L : ℝ) ^ C.m + 1) ^ (4 : ℕ) * Real.exp (15 * K.κ) ≤ T.E₀ := by
  obtain ⟨N, hN⟩ := h.exists_isSmallFieldStepValues
  exact hN.sixty_six_mul_le_E₀ (pow_pos (one_pos.trans C.one_lt_cast_L) _).le

/-- **`e^{-2κ} S' ≤ 1/2`, with `S'` formed at `𝗆 = ᾱ₀`** (Supplement `lem:two-run-recursion`,
`prop:two-run-potentials`). -/
theorem exp_mul_twoRunSum_ᾱ₀_le : Real.exp (-2 * K.κ) * twoRunSum L T.ᾱ₀ ≤ 1 / 2 :=
  h.min_ᾱ₀_ᾱ₁ ▸ h.exp_mul_twoRunSum_le

/-- `0 < θ`. -/
theorem θ_pos : 0 < K.θ :=
  lt_of_lt_of_le (by norm_num) h.θ_mem.1

/-- `θ < 1`. -/
theorem θ_lt_one : K.θ < 1 :=
  h.θ_mem.2

end WLConstantConditions

end WilsonLoop

end CoreLean
