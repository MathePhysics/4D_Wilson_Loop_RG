module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Order.LeftRightNhds
public import CoreLean.WilsonLoop.Proof.ParameterConstantsExist

/-!
# Smallness along the tubes for small `γ` — [WL] `app:constants`, stage 6

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `app:constants`) chooses the
bound `γ` on the couplings last, "small in terms of everything before it".  The hypotheses of the
Core on the numbers of a step which this choice has to meet are of three kinds, uniformly in the
tube, the torus and the order:

* a threshold `c ĝ_n (log ĝ_n⁻²)^p` is small.  It holds since `ĝ_n ≤ γ` and the threshold tends to
  zero with the coupling;
* a logarithm `log ĝ_n⁻²` or a cube size `R_n` is large (`R_{n+1} ≥ 50` in `lem:old-tests`).  It
  holds since `ĝ_n ≤ γ` and `R_n ≥ (log ĝ_n⁻²)^r ≥ log ĝ_n⁻²`;
* a tail `e^{-δ M₂ R_{n+1}}` or `e^{-δ M R_n}` is small against a power of `log ĝ_n⁻²` (Core
  `lem:old-tests`, `prop:boundary-change`, `eq:join-room`).  It holds since
  `R_{n+1} ≥ (log ĝ_{n+1}⁻²)^r ≥ log ĝ_{n+1}⁻² ≥ ½ log ĝ_n⁻²`.

`ParameterConstants.EventuallyForallTubeSettings` expresses uniformity in all constants.
Its method `.atConstants` gives `PreCouplingConstants.EventuallyForallTubeSettings` for fixed
constants, where `.and` combines bounds and `.eventually_forall` uses all settings at once.

## Main statements

* `Tube.eventually_forall_ref`: a property of all small couplings holds at all the reference
  couplings of all the tubes for small `γ`; `ParameterConstants.TubeSetting.eventually_forall_ref`
  for the tube settings, and `.eventually_forall_log_ref` for a property of all large logarithms.
* `ParameterConstants.TubeSetting.eventually_couplingThreshold_ref`: the thresholds
  `c ĝ_j (log ĝ_j⁻²)^p` are small.
* `ParameterConstants.TubeSetting.eventually_le_R`: the cube sizes `R_j` are large.
* `ParameterConstants.TubeSetting.eventually_exp_mul_log_rpow_le`: the tails `e^{-δ x}` for every
  `x ≥ ½ log ĝ_n⁻²` beat the powers of `log ĝ_n⁻²`; with `.log_ref_le_two_mul_M₂_mul_R_succ` for the
  exponents of the Core.
* `PreCouplingConstants.cascadeExponent`, `.cascadeCoeff`: the exponent `r_F` and the coefficient
  `2^{7+r} L²` of the factor of the cascade, chosen before `γ`.
* `PreCouplingConstants.eventually_cascadeThreshold_ref`, `.eventually_exp_mul_cascadeFactor_le`:
  the bounds `δ̄_j` of `prop:history-regular` are small, and the tails beat the factor of the
  cascade, for given constants `C` chosen before `γ`.

## Implementation notes

* The constants `PC` of the construction hold `γ` together with the constants chosen before it.  The
  statements which read no other constant are uniform in all `PC` with `PC.γ ≤ γ`; they apply to
  `C.toParameterConstants γ hγ` for constants `C` chosen before `γ`.  Those which read further
  constants (`r`, `p₀`, `A₀`) are stated for one such `C : PreCouplingConstants L`.
* The tail is compared with `e^{-c l}`, not with `e^{-c l^r}`: `R_{n+1} ≥ log ĝ_{n+1}⁻²` is enough
  against every power of the logarithm, and makes the bound uniform in `r` and in the block sizes.
  It is not enough against a power of `ĝ_n`, as in the condition
  `K e^{-δ d} ≤ c ρ_{0,n}` of `lem:kept-pieces`: this needs the full `R_n ≥ (log ĝ_n⁻²)^r`, `r ≥ 2`.

## References

* [WL] `app:constants`, `def:tube-parameters`, `lem:tube-cubes`, `prop:construction-admissible`.
* Core, `def:admissible`, `lem:cascade-factor`, `lem:old-tests`, `prop:boundary-change`,
  `eq:join-room`, `lem:kept-pieces`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Properties of small couplings along the tubes -/

namespace Tube

/-- **A property of all small couplings holds along all the tubes for small `γ`**: the reference
couplings of a tube are in `(0, γ]` (`Tube.ref_le_gamma`). -/
theorem eventually_forall_ref {Q : ℝ → Prop} (hQ : ∀ᶠ g in 𝓝[>] (0 : ℝ), Q g) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃𝔠 : TubeClass⦄, 𝔠.γ ≤ γ → ∀ (T : Tube 𝔠) (n : ℕ), Q (T.ref n) := by
  filter_upwards [eventually_nhdsGT_forall_le.2 hQ] with γ h 𝔠 h𝔠 T n
  exact h _ (T.ref_pos n) ((T.ref_le_gamma n).trans h𝔠)

end Tube

/-! ### Uniformity in the tube setting ([WL] `app:constants`, stage 6) -/

/-- With the constants `C` fixed before `γ`, every tube setting has property `p` for all small
`γ > 0` satisfying `PreCouplingConstants.IsSmallCoupling`. -/
def PreCouplingConstants.EventuallyForallTubeSettings {L : ℕ} (C : PreCouplingConstants L)
    (p : (PC : ParameterConstants L) → PC.TubeSetting → Prop) : Prop :=
  ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
    (S : (C.toParameterConstants γ hγ).TubeSetting), p (C.toParameterConstants γ hγ) S

namespace PreCouplingConstants.EventuallyForallTubeSettings

variable {L : ℕ} {C : PreCouplingConstants L}
  {p q : (PC : ParameterConstants L) → PC.TubeSetting → Prop}

/-- Two bounds hold together at every setting for the same small couplings. -/
theorem and (hp : C.EventuallyForallTubeSettings p) (hq : C.EventuallyForallTubeSettings q) :
    C.EventuallyForallTubeSettings fun PC S ↦ p PC S ∧ q PC S := by
  filter_upwards [hp, hq] with γ h k hγ S using ⟨h hγ S, k hγ S⟩

/-- For all small `γ` and every proof `hγ` of `C.IsSmallCoupling γ`, deduce `r γ hγ` from
`p` at all tube settings at once, for instance to construct a run family. Write `u = log γ⁻²`
and `ν_L = p₀ + q₁ + 7r + 1`. The conditions on the coupling are

* `0 < γ` and `(4 / β₀ - 1) C_W ≤ γ⁻²` (second bound of [WL] `eq:flow-gamma`),
* `b^* γ² ≤ β₀ / 2`, `p^* / β₀ ≤ u`, `(1 + log (3/2) / u)^{p^*} ≤ 2`,
  `(1 + b^* γ² / u)^r < L` and `(1 + log (1 + b^*) / u)^r ≤ 1 + 1 / L`
  ([WL] `eq:gamma-conditions`),
* the additional bound `b^* γ² ≤ 1 / L`,
* `log_L(16 L⁴ (L + 1)²) + ν_L log_L λ ≤ λ^r` for every `λ ≥ u` ([WL] `eq:gamma-depth`). -/
theorem eventually_forall (hp : C.EventuallyForallTubeSettings p)
    {r : ∀ γ, C.IsSmallCoupling γ → Prop}
    (f : ∀ γ (hγ : C.IsSmallCoupling γ), (∀ S, p (C.toParameterConstants γ hγ) S) → r γ hγ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ hγ : C.IsSmallCoupling γ, r γ hγ :=
  Filter.Eventually.mono hp fun γ h hγ ↦ f γ hγ (h hγ)

/-- Apply an implication separately at each tube setting. -/
theorem mono (hp : C.EventuallyForallTubeSettings p)
    (f : ∀ γ (hγ : C.IsSmallCoupling γ) S, p (C.toParameterConstants γ hγ) S →
      q (C.toParameterConstants γ hγ) S) : C.EventuallyForallTubeSettings q := by
  filter_upwards [hp] with γ h hγ S using f γ hγ S (h hγ S)

end PreCouplingConstants.EventuallyForallTubeSettings

namespace ParameterConstants

/-- One bound on `PC.γ` works uniformly in all other constants, including the blocking
factor `L`. This is stronger than required at stage 6 of [WL] `app:constants`, where the
other constants are fixed before choosing `γ`. -/
def EventuallyForallTubeSettings
    (p : ∀ {L : ℕ}, (PC : ParameterConstants L) → PC.TubeSetting → Prop) : Prop :=
  ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃L : ℕ⦄ (PC : ParameterConstants L), PC.γ ≤ γ →
    ∀ S : PC.TubeSetting, p PC S

namespace EventuallyForallTubeSettings

variable {p q : ∀ {L : ℕ}, (PC : ParameterConstants L) → PC.TubeSetting → Prop}

/-- Combine two bounds uniform in all the constants. -/
theorem and (hp : EventuallyForallTubeSettings p) (hq : EventuallyForallTubeSettings q) :
    EventuallyForallTubeSettings fun PC S ↦ p PC S ∧ q PC S := by
  filter_upwards [hp, hq] with γ h k L PC hγ S using ⟨h PC hγ S, k PC hγ S⟩

/-- Apply an implication uniform in all the constants. -/
theorem mono (hp : EventuallyForallTubeSettings p)
    (f : ∀ {L : ℕ} (PC : ParameterConstants L) S, p PC S → q PC S) :
    EventuallyForallTubeSettings q := by
  filter_upwards [hp] with γ h L PC hγ S using f PC S (h PC hγ S)

/-- Specialise a uniform bound to constants chosen before `γ`. -/
theorem atConstants (hp : EventuallyForallTubeSettings p) {L : ℕ} (C : PreCouplingConstants L) :
    C.EventuallyForallTubeSettings p := by
  filter_upwards [hp] with γ h hγ S using h _ le_rfl S

end EventuallyForallTubeSettings

namespace TubeSetting

/-! ### Properties of small couplings at the tube settings -/

/-- **A property of all small couplings holds at `ĝ_j` for all tube settings and all small `γ`**
(`Tube.eventually_forall_ref`). -/
theorem eventually_forall_ref {Q : ℝ → Prop} (hQ : ∀ᶠ g in 𝓝[>] (0 : ℝ), Q g) :
    EventuallyForallTubeSettings fun _ S ↦ ∀ j : ℕ, Q (S.ref j) := by
  filter_upwards [Tube.eventually_forall_ref hQ] with γ h L PC hγ S j
  exact h hγ S.tube _

/-- **A property of all large logarithms holds at `log ĝ_j⁻²` for all tube settings and all small
`γ`** (`eventually_forall_ref`), since `log g⁻² → ∞` as `g → 0⁺`. -/
theorem eventually_forall_log_ref {Q : ℝ → Prop} (hQ : ∀ᶠ y in atTop, Q y) :
    EventuallyForallTubeSettings fun _ S ↦ ∀ j : ℕ, Q (Real.log (S.ref j ^ (-2 : ℤ))) :=
  eventually_forall_ref (Q := fun g ↦ Q (Real.log (g ^ (-2 : ℤ))))
    ((Real.tendsto_log_zpow_nhdsGT_zero_atTop (by norm_num)).eventually hQ)

/-! ### Small thresholds -/

/-- **The thresholds `c ĝ_j (log ĝ_j⁻²)^p` of all tube settings are small for small `γ`**: a
property `Q` of all small numbers holds at them (`tendsto_couplingThreshold`); for instance
`Q x ↔ x ≤ ε` with `ε > 0`. -/
theorem eventually_couplingThreshold_ref (c p : ℝ) {Q : ℝ → Prop} (hQ : ∀ᶠ x in 𝓝 0, Q x) :
    EventuallyForallTubeSettings fun _ S ↦ ∀ j : ℕ, Q (couplingThreshold c p (S.ref j)) :=
  eventually_forall_ref ((tendsto_couplingThreshold c p).eventually hQ)

/-! ### Large cubes and small tails -/

/-- **The cube sizes `R_j` of all tube settings are large for small `γ`**, since
`R_j ≥ log ĝ_j⁻²`. -/
theorem eventually_le_R (a : ℝ) :
    EventuallyForallTubeSettings fun _ S ↦ ∀ j : ℕ, a ≤ S.cubeSystem.R j := by
  refine (eventually_forall_log_ref (eventually_ge_atTop a)).mono ?_
  exact fun _ S h j ↦ (h j).trans (S.log_ref_le_R j)

/-- **A tail `e^{-δ x}` with `x ≥ ½ log ĝ_n⁻²` beats every power of `log ĝ_n⁻²` for small `γ`**: for
`δ > 0`, `a ≥ 0` and `c > 0`, `a e^{-δ x} (log ĝ_n⁻²)^p ≤ c` for all tube settings, all orders and
all such `x`, since `l^p e^{-δ l / 2} → 0` as `l → ∞`.  It does not beat powers of `ĝ_n` (see the
implementation notes).  The exponents of the Core are
`x = M₂ R_{n+1}` (`log_ref_le_two_mul_M₂_mul_R_succ`: `lem:old-tests`, `prop:boundary-change`,
`eq:join-room`) and `x = M R_n` (`eq:join-room`). -/
theorem eventually_exp_mul_log_rpow_le (p : ℝ) {a δ c : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hc : 0 < c) :
    EventuallyForallTubeSettings fun _ S ↦ ∀ (n : ℕ) (x : ℝ),
      Real.log (S.ref n ^ (-2 : ℤ)) ≤ 2 * x →
        a * Real.exp (-(δ * x)) * Real.log (S.ref n ^ (-2 : ℤ)) ^ p ≤ c := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (δ / 2) (half_pos hδ)).const_mul a
  rw [mul_zero] at hlim
  filter_upwards [eventually_forall_log_ref (hlim.eventually (ge_mem_nhds hc))]
    with γ h L PC hγ S n x hx
  refine le_trans ?_ (h PC hγ S n)
  have hl : 0 ≤ Real.log (S.ref n ^ (-2 : ℤ)) := zero_le_two.trans (S.two_le_log_ref n)
  have hle := mul_le_mul_of_nonneg_left hx hδ.le
  rw [mul_right_comm, mul_assoc]
  gcongr
  linarith

end TubeSetting

end ParameterConstants

/-! ### The factor of the cascade, for constants chosen before `γ` -/

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L)

/-- The exponent `r_F = r log 4 / log L` of the factor of the cascade (Core `lem:cascade-factor`,
`eq:cascade-factor`), which does not depend on `γ`: it is `AdmissibleConstants.cascadeExponent` for
every `γ` (`admissibleConstants_cascadeExponent`). -/
def cascadeExponent : ℝ := WilsonLoop.cascadeExponent C.r L

/-- The coefficient `2^{7+r} L²` of the factor of the cascade (Core `lem:cascade-factor`,
`eq:cascade-factor`), which does not depend on `γ`. -/
def cascadeCoeff : ℝ := WilsonLoop.cascadeCoeff C.r L

/-- `r_F > 0`. -/
theorem cascadeExponent_pos : 0 < C.cascadeExponent :=
  WilsonLoop.cascadeExponent_pos (Nat.cast_pos.2 (two_pos.trans_le C.two_le_r))
    (by have := C.three_le_L; omega)

/-- `r_F < 2r`, as `L ≥ 3` (`WilsonLoop.cascadeExponent_lt_two_mul`). -/
theorem cascadeExponent_lt_two_mul : C.cascadeExponent < 2 * C.r :=
  WilsonLoop.cascadeExponent_lt_two_mul (Nat.cast_pos.2 (two_pos.trans_le C.two_le_r))
    C.three_le_L

/-- `2^{7+r} L² ≥ 1`. -/
theorem one_le_cascadeCoeff : 1 ≤ C.cascadeCoeff :=
  WilsonLoop.one_le_cascadeCoeff (Nat.cast_nonneg _) C.odd_L.pos

@[simp]
theorem admissibleConstants_cascadeExponent {γ : ℝ} (hγ : C.IsSmallCoupling γ) :
    (C.toParameterConstants γ hγ).admissibleConstants.cascadeExponent L = C.cascadeExponent :=
  rfl

@[simp]
theorem admissibleConstants_cascadeCoeff {γ : ℝ} (hγ : C.IsSmallCoupling γ) :
    (C.toParameterConstants γ hγ).admissibleConstants.cascadeCoeff L = C.cascadeCoeff :=
  rfl

/-- **The factor of the cascade for constants chosen before `γ`** (Core `eq:cascade-factor`): it is
`2^{7+r} L² (log ĝ_l⁻²)^{r_F}` with a coefficient and an exponent which do not depend on `γ`. -/
theorem admissibleConstants_cascadeFactor {γ : ℝ} (hγ : C.IsSmallCoupling γ) (ĝ : ℕ → ℝ) (l : ℕ) :
    (C.toParameterConstants γ hγ).admissibleConstants.cascadeFactor L ĝ l =
      C.cascadeCoeff * Real.log (ĝ l ^ (-2 : ℤ)) ^ C.cascadeExponent :=
  rfl

/-- **The bounds `δ̄_j` of `prop:history-regular` are small for small `γ`** (Core
`lem:cascade-factor`), for the tube settings of constants chosen before `γ`: a property `Q` of all
small numbers holds at `δ̄_j`, which is a threshold with the exponent `p₀ + r_F`
(`AdmissibleConstants.cascadeThreshold_eq_couplingThreshold`). -/
theorem eventually_cascadeThreshold_ref {Q : ℝ → Prop} (hQ : ∀ᶠ x in 𝓝 0, Q x) :
    C.EventuallyForallTubeSettings fun PC S ↦ ∀ j : ℕ,
      Q (PC.admissibleConstants.cascadeThreshold L S.ref j) := by
  refine ((ParameterConstants.TubeSetting.eventually_couplingThreshold_ref
    (C.cascadeCoeff * C.A₀) (C.p₀ + C.cascadeExponent) hQ).atConstants C).mono ?_
  intro γ hγ S h j
  rw [AdmissibleConstants.cascadeThreshold_eq_couplingThreshold (S.ref_pos j) (S.ref_lt_one j)]
  exact h j

/-- **A tail `e^{-δ x}` with `x ≥ ½ log ĝ_n⁻²` beats the factor of the cascade for small `γ`** (Core
`lem:old-tests` and `prop:boundary-change` with `ε̂ = δ̄_n`, `eq:join-room`), for the tube settings
of constants chosen before `γ`: for `δ > 0`, `a ≥ 0` and `c > 0`,
`a e^{-δ x} 2^{7+r} L² (log ĝ_n⁻²)^{r_F} ≤ c`
(`ParameterConstants.TubeSetting.eventually_exp_mul_log_rpow_le` with `p = r_F`). -/
theorem eventually_exp_mul_cascadeFactor_le {a δ c : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hc : 0 < c) :
    C.EventuallyForallTubeSettings fun PC S ↦ ∀ (n : ℕ) (x : ℝ),
      Real.log (S.ref n ^ (-2 : ℤ)) ≤ 2 * x → a * Real.exp (-(δ * x)) *
        PC.admissibleConstants.cascadeFactor L S.ref n ≤ c := by
  refine ((ParameterConstants.TubeSetting.eventually_exp_mul_log_rpow_le
    C.cascadeExponent (a := a * C.cascadeCoeff)
    (mul_nonneg ha (zero_le_one.trans C.one_le_cascadeCoeff)) hδ hc).atConstants C).mono ?_
  intro γ hγ S h n x hx
  refine le_of_eq_of_le ?_ (h n x hx)
  rw [admissibleConstants_cascadeFactor]
  ring

end PreCouplingConstants

end WilsonLoop

end CoreLean
