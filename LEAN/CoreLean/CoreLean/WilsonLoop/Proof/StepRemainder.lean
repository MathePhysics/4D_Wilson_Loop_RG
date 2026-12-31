module

public import CoreLean.WilsonLoop.Core.AdmissibleSystem
public import CoreLean.WilsonLoop.ForMathlib.Analysis.PowerBounds
public import CoreLean.WilsonLoop.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The small parameters of the steps and the remainder of a step — [WL] `eq:step-remainder`

The bounds of the class of dressed loops ([WL] `def:dressed-loop`) are stated with the small
parameters of the steps.  This file defines those which the scalar parts of the class
(`def:dressed-loop`(iv), `eq:scalar-bounds`) read:

* the parameters `τ_k`, `ρ_k`, `ρ_{t,k}` of the step `k` (`eq:class-parameters`), functions of the
  coupling `g_k` through the radius `r_k = A₁ (log g_k⁻²)^{p₀}` of the fluctuation cutoff, and
  `τ̂_k² = max(τ_k², C ρ̂_k)` with `ρ̂_k = C ρ_k`;
* the amplitude `𝔞_j = max(τ_{j-1}², 2 ρ_j)` of the step `j` (`def:amplitude`);
* the amplitude `𝔢̄(g) = exp(-(c_⋆/16)(log g⁻²)^{p_⋆})` of the groups which the `𝐑`-operation makes
  ([WL] `sec:large-field-step`);
* the remainder bound `ε_j(𝒞, T)` of the step `j` (`eq:step-remainder`), as a formula in the
  numbers of the step (`StepRemainderData`) with the constants of the construction
  (`StepRemainderConstants`);
* the quantities of an ensemble which it reads: `P(𝒞) = Σ_i P(C_i)`, `|𝒦(𝒞)| = Σ_i |𝒦(C_i)|`, and
  `r(𝒞) = min_i r(C_i)`.

## Main definitions

* `CoreLean.WilsonLoop.cutoffRadius`, `CoreLean.WilsonLoop.ClassParameterConstants`, with `tau`,
  `rho`, `rhoT`, `rhoHat`, `tauHatSq` and `amplitude`: `eq:class-parameters` and `def:amplitude`.
* `CoreLean.WilsonLoop.rAmplitude`: `𝔢̄(g)`.
* `CoreLean.WilsonLoop.unitConstant`: the unit constant `u_⋆ = 2⁸ K_D Λ_*` of the sizes.
* `CoreLean.WilsonLoop.StepRemainderConstants`, `CoreLean.WilsonLoop.StepRemainderData`,
  `CoreLean.WilsonLoop.stepRemainder`: `eq:step-remainder`.
* `Ensemble.perimeterSum`, `Ensemble.cornerCount`, `Ensemble.minIsolation`.

## Main statements

* `ClassParameterConstants.amplitude_nonneg`, `ClassParameterConstants.tauHatSq_nonneg`,
  `stepRemainder_nonneg`: the parameters and the remainders are nonnegative.
* `tendsto_cutoffRadius_atTop`, `tendsto_mul_one_add_cutoffRadius_pow`: `r(g) → ∞` and
  `g (1 + r(g))^m → 0` as `g → 0⁺`.
* `ClassParameterConstants.tendsto_tau`, `ClassParameterConstants.tendsto_rho`,
  `ClassParameterConstants.tendsto_tauHatSq`: the small parameters tend to zero with the coupling.
* `ClassParameterConstants.tau_le_tau`, `ClassParameterConstants.rho_le_rho`,
  `ClassParameterConstants.tauHatSq_le_tauHatSq`: they grow with the constants.

## Implementation notes

* The constants (`C_τ`, `c_τ`, `C_ρ`, `C_t`, the constant of `ρ̂_k = C ρ_k`, and those of
  `eq:step-remainder`) are fixed in [WL] Appendix `app:constants`, which is not formalised; here
  they are the fields of structures, which the statements about the run choose before the run.
* The indicator `𝟏_𝐑(j)` of an `𝐑`-step enters `eq:step-remainder` as a number
  (`StepRemainderData.rIndicator`); for the run it is that of `DepthConstants.IsRStep`.
* The lengths of a loop at the step `j` are `P_j(C) = P_q(C) a_j` and `r_j(C) = r_q(C) a_j`, with
  the number `a_j` of bonds of the lattice of the step `j` in a bond of the lattice of the loop
  ([WL] `lem:stopping-index`); the run file forms them.

## References

* [WL] `eq:class-parameters`, `def:amplitude`, `eq:step-remainder`, `eq:torus-margin`,
  `sec:large-field-step`, `cor:remainder-sum`.
-/

@[expose] public section

noncomputable section

open Filter

open scoped Topology

namespace CoreLean.WilsonLoop

/-! ### The small parameters of a step -/

/-- **The constants of the small parameters of the steps** ([WL] `eq:class-parameters`, fixed in
Appendix `app:constants`): `C_τ`, `c_τ`, `C_ρ`, `C_t` of `τ_k`, `ρ_k`, `ρ_{t,k}`, and the constant
`C` of `ρ̂_k = C ρ_k` ([WL] `def:dressed-loop`(ii)), and that of `τ̂_k² = max(τ_k², C ρ̂_k)`
(`eq:scalar-bounds`).  The constant `A₁` and the exponent `p₀` of the
radius `r_k = A₁ (log g_k⁻²)^{p₀}` of the fluctuation cutoff are those of the construction
(`PreCouplingConstants.A₁`, `DepthExponents.p₀`), and are parameters. -/
structure ClassParameterConstants (A₁ p₀ : ℝ) where
  /-- `C_τ`. -/
  Cτ : ℝ
  /-- `c_τ`. -/
  cτ : ℝ
  /-- `C_ρ`. -/
  Cρ : ℝ
  /-- `C_t`. -/
  Ct : ℝ
  /-- The constant `C` of `ρ̂_k = C ρ_k`. -/
  Cρhat : ℝ
  /-- The constant `C` of `τ̂_k² = max(τ_k², C ρ̂_k)`. -/
  Cτhat : ℝ
  Cτ_nonneg : 0 ≤ Cτ
  cτ_pos : 0 < cτ
  Cρ_nonneg : 0 ≤ Cρ
  Ct_nonneg : 0 ≤ Ct
  Cρhat_nonneg : 0 ≤ Cρhat
  Cτhat_nonneg : 0 ≤ Cτhat

/-- **The radius of the fluctuation cutoff in units of the coupling** ([WL], before
`eq:class-parameters`): `r(g) = A₁ (log g⁻²)^{p₀}`. -/
def cutoffRadius (A₁ p₀ g : ℝ) : ℝ := A₁ * Real.log (g ^ 2)⁻¹ ^ p₀

/-- **The cutoff in units of the coupling is the threshold of the construction**: `g r(g)` is the
threshold `A₁ g (log g⁻²)^{p₀}` (`couplingThreshold`, the threshold `ϑ` of the construction). -/
theorem mul_cutoffRadius (A₁ p₀ g : ℝ) : g * cutoffRadius A₁ p₀ g = couplingThreshold A₁ p₀ g := by
  rw [cutoffRadius, couplingThreshold, zpow_neg, zpow_ofNat]
  ring

/-- **The cutoff radius is nonnegative at couplings `|g| ≤ 1`** for `A₁ ≥ 0`. -/
theorem cutoffRadius_nonneg {A₁ g : ℝ} (p₀ : ℝ) (hA₁ : 0 ≤ A₁) (hg : |g| ≤ 1) :
    0 ≤ cutoffRadius A₁ p₀ g :=
  mul_nonneg hA₁ (Real.rpow_nonneg (Real.log_inv_sq_nonneg hg) p₀)

/-- **The cutoff radius tends to infinity at small couplings**: `r(g) = A₁ (log g⁻²)^{p₀} → ∞`
as `g → 0⁺`, for `A₁, p₀ > 0`. -/
theorem tendsto_cutoffRadius_atTop {A₁ p₀ : ℝ} (hA₁ : 0 < A₁) (hp₀ : 0 < p₀) :
    Tendsto (cutoffRadius A₁ p₀) (𝓝[>] 0) atTop := by
  refine (((tendsto_rpow_atTop hp₀).comp
    (Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num))).const_mul_atTop hA₁).congr
    fun g ↦ ?_
  simp [cutoffRadius]

/-- **A power of the cutoff radius times the coupling is a threshold**:
`g r(g)^i = A₁^i g (log g⁻²)^{p₀ i}` for `|g| ≤ 1` (`couplingThreshold`). -/
theorem mul_cutoffRadius_pow {A₁ g : ℝ} (p₀ : ℝ) (hg : |g| ≤ 1) (i : ℕ) :
    g * cutoffRadius A₁ p₀ g ^ i = couplingThreshold (A₁ ^ i) (p₀ * i) g := by
  rw [cutoffRadius, couplingThreshold, zpow_neg, zpow_ofNat,
    Real.rpow_mul_natCast (Real.log_inv_sq_nonneg hg)]
  ring

/-- **The coupling times a power of `1 + r(g)` tends to zero**: `g (1 + r(g))^m → 0` as `g → 0⁺`,
for all real `A₁`, `p₀`, since a power of `log g⁻²` is negligible against `g⁻¹`
(`tendsto_couplingThreshold`). -/
theorem tendsto_mul_one_add_cutoffRadius_pow (A₁ p₀ : ℝ) (m : ℕ) :
    Tendsto (fun g ↦ g * (1 + cutoffRadius A₁ p₀ g) ^ m) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun g ↦ ∑ i ∈ Finset.range (m + 1),
      couplingThreshold (A₁ ^ i) (p₀ * i) g * m.choose i) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (m + 1)) fun i _ ↦
      (tendsto_couplingThreshold (A₁ ^ i) (p₀ * i)).mul_const (m.choose i : ℝ)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with g hg
  have hg1 : |g| ≤ 1 := abs_le.2 ⟨by linarith [hg.1], hg.2.le⟩
  rw [add_comm 1, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_cutoffRadius_pow p₀ hg1 i, one_pow, mul_one, mul_assoc]

namespace ClassParameterConstants

variable {A₁ p₀ : ℝ} (P : ClassParameterConstants A₁ p₀)

/-- **`τ(g) = C_τ [g (1 + r)³ + e^{-c_τ r²}]`** ([WL] `eq:class-parameters`). -/
def tau (g : ℝ) : ℝ :=
  P.Cτ * (g * (1 + cutoffRadius A₁ p₀ g) ^ 3 + Real.exp (-(P.cτ * cutoffRadius A₁ p₀ g ^ 2)))

/-- **`ρ(g) = C_ρ g² (1 + r)⁴`** ([WL] `eq:class-parameters`). -/
def rho (g : ℝ) : ℝ := P.Cρ * g ^ 2 * (1 + cutoffRadius A₁ p₀ g) ^ 4

/-- **`ρ_t(g) = C_t g (1 + 2r)`** ([WL] `eq:class-parameters`). -/
def rhoT (g : ℝ) : ℝ := P.Ct * g * (1 + 2 * cutoffRadius A₁ p₀ g)

/-- **`ρ̂ = C ρ`** ([WL] `def:dressed-loop`(ii)). -/
def rhoHat (g : ℝ) : ℝ := P.Cρhat * P.rho g

/-- **`τ̂² = max(τ², C ρ̂)`** ([WL] `eq:scalar-bounds`). -/
def tauHatSq (g : ℝ) : ℝ := max (P.tau g ^ 2) (P.Cτhat * P.rhoHat g)

/-- **The amplitude of the step `j ≥ 1`** ([WL] `def:amplitude`, `eq:amplitude`):
`𝔞_j = max(τ_{j-1}², 2 ρ_j)`, for the couplings `g_j` of the run.  The value at `j = 0` (where
`j - 1 = 0`) is not used: the remainders are those of the steps `j ≥ 1`. -/
def amplitude (g : ℕ → ℝ) (j : ℕ) : ℝ := max (P.tau (g (j - 1)) ^ 2) (2 * P.rho (g j))

theorem rho_nonneg (g : ℝ) : 0 ≤ P.rho g :=
  mul_nonneg (mul_nonneg P.Cρ_nonneg (sq_nonneg g)) (by positivity)

theorem tauHatSq_nonneg (g : ℝ) : 0 ≤ P.tauHatSq g :=
  (sq_nonneg _).trans (le_max_left _ _)

theorem amplitude_nonneg (g : ℕ → ℝ) (j : ℕ) : 0 ≤ P.amplitude g j :=
  (sq_nonneg _).trans (le_max_left _ _)

/-- **The order of the constants by their amplitudes**: `P'` has the same rate `c_τ` as `P`,
and constants `C_τ`, `C_ρ`, `C_t` and those of `ρ̂_k`, `τ̂_k²` at least those of `P`, so that its
small parameters are larger.  [WL] asks the constants to be nondecreasing functions of `c_𝒞`
(`def:dressed-loop`(v), `app:constants`); a rate independent of `c_𝒞` is our reading, implied by
[WL] since the bounds weaken as the rates decrease. -/
structure AmplitudeLE (P P' : ClassParameterConstants A₁ p₀) : Prop where
  cτ_eq : P.cτ = P'.cτ
  Cτ_le : P.Cτ ≤ P'.Cτ
  Cρ_le : P.Cρ ≤ P'.Cρ
  Ct_le : P.Ct ≤ P'.Ct
  Cρhat_le : P.Cρhat ≤ P'.Cρhat
  Cτhat_le : P.Cτhat ≤ P'.Cτhat

instance : Preorder (ClassParameterConstants A₁ p₀) where
  le := AmplitudeLE
  le_refl _ := ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.cτ_eq.trans h'.cτ_eq, h.Cτ_le.trans h'.Cτ_le, h.Cρ_le.trans h'.Cρ_le,
    h.Ct_le.trans h'.Ct_le, h.Cρhat_le.trans h'.Cρhat_le, h.Cτhat_le.trans h'.Cτhat_le⟩

theorem le_def {P P' : ClassParameterConstants A₁ p₀} : P ≤ P' ↔ AmplitudeLE P P' := Iff.rfl

theorem rhoHat_nonneg (g : ℝ) : 0 ≤ P.rhoHat g :=
  mul_nonneg P.Cρhat_nonneg (P.rho_nonneg g)

/-- `τ(g) ≥ 0` at couplings `g ≥ 0` with `1 + r(g) ≥ 0`. -/
theorem tau_nonneg {g : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ 1 + cutoffRadius A₁ p₀ g) : 0 ≤ P.tau g :=
  mul_nonneg P.Cτ_nonneg (by positivity)

/-! ### The small parameters grow with the constants -/

variable {P} {P' : ClassParameterConstants A₁ p₀}

/-- **`τ` grows with the constants**, at couplings `g ≥ 0` with `1 + r(g) ≥ 0`. -/
theorem tau_le_tau (h : P ≤ P') {g : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ 1 + cutoffRadius A₁ p₀ g) :
    P.tau g ≤ P'.tau g := by
  unfold tau
  rw [h.cτ_eq]
  exact mul_le_mul_of_nonneg_right h.Cτ_le (by positivity)

/-- **`ρ` grows with the constants.** -/
theorem rho_le_rho (h : P ≤ P') (g : ℝ) : P.rho g ≤ P'.rho g := by
  unfold rho
  gcongr
  exact h.Cρ_le

/-- **`ρ̂` grows with the constants.** -/
theorem rhoHat_le_rhoHat (h : P ≤ P') (g : ℝ) : P.rhoHat g ≤ P'.rhoHat g :=
  mul_le_mul h.Cρhat_le (rho_le_rho h g) (P.rho_nonneg g) P'.Cρhat_nonneg

/-- **`τ̂²` grows with the constants**, at couplings `g ≥ 0` with `1 + r(g) ≥ 0`. -/
theorem tauHatSq_le_tauHatSq (h : P ≤ P') {g : ℝ} (hg : 0 ≤ g)
    (hr : 0 ≤ 1 + cutoffRadius A₁ p₀ g) : P.tauHatSq g ≤ P'.tauHatSq g :=
  max_le_max (pow_le_pow_left₀ (P.tau_nonneg hg hr) (tau_le_tau h hg hr) 2)
    (mul_le_mul h.Cτhat_le (rhoHat_le_rhoHat h g) (P.rhoHat_nonneg g) P'.Cτhat_nonneg)

/-! ### The small parameters at small couplings -/

variable (P)

/-- **`τ(g) → 0` as `g → 0⁺`** ([WL] `eq:class-parameters`), for a cutoff radius with
`A₁, p₀ > 0`: `g (1 + r)³ → 0` and `e^{-c_τ r²} → 0` as `r → ∞`. -/
theorem tendsto_tau (hA₁ : 0 < A₁) (hp₀ : 0 < p₀) : Tendsto P.tau (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun g ↦ Real.exp (-(P.cτ * cutoffRadius A₁ p₀ g ^ 2))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_pow_atTop two_ne_zero).comp (tendsto_cutoffRadius_atTop hA₁ hp₀)).const_mul_atTop
        P.cτ_pos)
  have h' := ((tendsto_mul_one_add_cutoffRadius_pow A₁ p₀ 3).add h).const_mul P.Cτ
  rw [add_zero, mul_zero] at h'
  exact h'

/-- **`ρ(g) → 0` as `g → 0⁺`** ([WL] `eq:class-parameters`), for all `A₁`, `p₀`. -/
theorem tendsto_rho : Tendsto P.rho (𝓝[>] 0) (𝓝 0) := by
  have h := (((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul
    (tendsto_mul_one_add_cutoffRadius_pow A₁ p₀ 4)).const_mul P.Cρ
  rw [mul_zero, mul_zero] at h
  refine h.congr fun g ↦ ?_
  simp only [rho, id]
  ring

/-- **`ρ̂(g) → 0` as `g → 0⁺`**, for all `A₁`, `p₀`. -/
theorem tendsto_rhoHat : Tendsto P.rhoHat (𝓝[>] 0) (𝓝 0) := by
  have h := P.tendsto_rho.const_mul P.Cρhat
  rw [mul_zero] at h
  exact h

/-- **`τ̂²(g) → 0` as `g → 0⁺`** ([WL] `eq:scalar-bounds`, the end of the proof of
`lem:term-bound`: "`τ̂_n² ≤ C g_n² (log g_n⁻²)^{6p₀}`"), for a cutoff radius with `A₁, p₀ > 0`. -/
theorem tendsto_tauHatSq (hA₁ : 0 < A₁) (hp₀ : 0 < p₀) :
    Tendsto P.tauHatSq (𝓝[>] 0) (𝓝 0) := by
  have h := ((P.tendsto_tau hA₁ hp₀).pow 2).max (P.tendsto_rhoHat.const_mul P.Cτhat)
  rw [mul_zero, zero_pow two_ne_zero, max_self] at h
  exact h

end ClassParameterConstants

/-- **The amplitude of the groups which the `𝐑`-operation makes** ([WL] `sec:large-field-step`):
`𝔢̄(g) = exp(-(c_⋆/16)(log g⁻²)^{p_⋆})`, with the constants `c_⋆`, `p_⋆` of the large-field
regions (Supplement `S-eq:operation-production`). -/
def rAmplitude (cstar pstar g : ℝ) : ℝ := Real.exp (-(cstar / 16 * Real.log (g ^ 2)⁻¹ ^ pstar))

theorem rAmplitude_nonneg (cstar pstar g : ℝ) : 0 ≤ rAmplitude cstar pstar g :=
  (Real.exp_pos _).le

/-! ### The remainder of a step -/

/-- **The unit constant of the sizes** `u_⋆ = 2⁸ K_D Λ`, `K_D = 2 · 9⁴ · 3⁸ · 1250` ([WL]
`app:constants`, at `Λ = Λ_*`): the groups which the `𝐑`-operation makes have
`#_k(X_g) + n_k(g)/M ≤ u_⋆ σ(g)` (Supplement `prop:operation-groups`(iv), whose proof gives this
constant).  The constant `L₀^×` of the blocking factor is `1.5 · 10⁶ u_⋆` at `Λ = 1`
(`blockingConstant`). -/
def unitConstant (Λ : ℝ) : ℝ := 2 ^ 8 * (2 * 9 ^ 4 * 3 ^ 8 * 1250) * Λ

theorem one_le_unitConstant {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ unitConstant Λ := by
  unfold unitConstant
  nlinarith

theorem unitConstant_pos {Λ : ℝ} (hΛ : 0 < Λ) : 0 < unitConstant Λ := by
  unfold unitConstant
  positivity

/-- **The constants of the remainder of a step** ([WL] `eq:step-remainder`, fixed in Appendix
`app:constants`): `C^𝒦_E = 2 C_{S'} + 2 C_ζ` and `c^T_E` (`thm:flat-part`), `C̄_Z` and `c^Z` (the
comparison of two tori, `eq:torus-limit`), `C_cr` and `ν_×` (the cross exponent,
`eq:cross-exponent`), `C^R_E`, `c^R_E` and `C^{𝐑×}_E` (`prop:r-flat-part`), and the constant `c_⋆`
of `𝔢̄(g)`; its exponent `p_⋆ = 2 p₁ - 14 r` is that of the construction.  The rates are positive,
as in [WL].  The unit constant `u_⋆ = 2⁸ K_D Λ_*` is not a field: [WL] fixes it
(`unitConstant`). -/
structure StepRemainderConstants where
  /-- `C^𝒦_E`. -/
  CEK : ℝ
  /-- `c^T_E`. -/
  cET : ℝ
  /-- `C̄_Z`. -/
  CZ : ℝ
  /-- `c^Z`. -/
  cZ : ℝ
  /-- `C_cr`. -/
  Ccr : ℝ
  /-- `ν_×`. -/
  νx : ℝ
  /-- `C^R_E`. -/
  CER : ℝ
  /-- `c^R_E`. -/
  cER : ℝ
  /-- `C^{𝐑×}_E`. -/
  CERx : ℝ
  /-- `c_⋆`. -/
  cstar : ℝ
  CEK_nonneg : 0 ≤ CEK
  CZ_nonneg : 0 ≤ CZ
  Ccr_nonneg : 0 ≤ Ccr
  CER_nonneg : 0 ≤ CER
  CERx_nonneg : 0 ≤ CERx
  cET_pos : 0 < cET
  cZ_pos : 0 < cZ
  νx_pos : 0 < νx
  cER_pos : 0 < cER
  cstar_pos : 0 < cstar

/-- **The numbers of the step `j` which enter its remainder** ([WL] `eq:step-remainder`): the
amplitude `𝔞_j`, the perimeters `P_{j-1}(𝒞)` and `P_j(𝒞)` and the corner isolations `r_{j-1}(𝒞)`,
`r_j(𝒞)` of the ensemble at the steps `j - 1` and `j`, its number of corners `|𝒦(𝒞)|`, the torus
margin `ι_{T,j}` (`eq:torus-margin`), the number `a_j` of bonds of the step in a bond of the
lattice of the loops, the block size `M`, the cube size `R_j`, the amplitude `𝔢̄(g_j)` of the
`𝐑`-operation, and the indicator `𝟏_𝐑(j)` of an `𝐑`-step. -/
structure StepRemainderData where
  /-- `𝔞_j`. -/
  amplitude : ℝ
  /-- `P_{j-1}(𝒞)`. -/
  perimeterPrev : ℝ
  /-- `P_j(𝒞)`. -/
  perimeter : ℝ
  /-- `|𝒦(𝒞)|`. -/
  corners : ℝ
  /-- `r_{j-1}(𝒞)`. -/
  isolationPrev : ℝ
  /-- `r_j(𝒞)`. -/
  isolation : ℝ
  /-- `ι_{T,j}`. -/
  margin : ℝ
  /-- `a_j`. -/
  scale : ℝ
  /-- `M`. -/
  blockSize : ℝ
  /-- `R_j`. -/
  cubeSize : ℝ
  /-- `𝔢̄(g_j)`. -/
  rAmplitude : ℝ
  /-- `𝟏_𝐑(j)`. -/
  rIndicator : ℝ

/-- **The remainder bound of the step `j`** ([WL] `eq:step-remainder`):

`ε_j = 𝔞_j [C^𝒦_E (P_{j-1} + |𝒦|) e^{-2 c^T_E r_{j-1}} + P_{j-1} (3 C̄_Z e^{-c^Z ι_{T,j}} +
C_cr e^{-ν_× a_j / M})] + 𝟏_𝐑(j) C^R_E M R_j 𝔢̄(g_j) [(P_j + |𝒦|) e^{-c^R_E r_j / (M R_j)} +
P_j e^{-c^R_E ι_{T,j} / (M R_j)}] + 𝟏_𝐑(j) C^{𝐑×}_E P_j 𝔢̄(g_j) e^{-ν a_j / (4 u_⋆ M)}`,

for the reserve `ν` and the unit constant `u_⋆` (`unitConstant`). -/
def stepRemainder (c : StepRemainderConstants) (ν uStar : ℝ) (d : StepRemainderData) : ℝ :=
  d.amplitude * (c.CEK * (d.perimeterPrev + d.corners) * Real.exp (-(2 * c.cET * d.isolationPrev)) +
      d.perimeterPrev * (3 * c.CZ * Real.exp (-(c.cZ * d.margin)) +
        c.Ccr * Real.exp (-(c.νx * d.scale / d.blockSize)))) +
    d.rIndicator * (c.CER * d.blockSize * d.cubeSize * d.rAmplitude *
      ((d.perimeter + d.corners) * Real.exp (-(c.cER * d.isolation / (d.blockSize * d.cubeSize))) +
        d.perimeter * Real.exp (-(c.cER * d.margin / (d.blockSize * d.cubeSize))))) +
    d.rIndicator * (c.CERx * d.perimeter * d.rAmplitude *
      Real.exp (-(ν * d.scale / (4 * uStar * d.blockSize))))

/-- **The remainder bound is nonnegative** for nonnegative numbers of the step. -/
theorem stepRemainder_nonneg (c : StepRemainderConstants) (ν uStar : ℝ) {d : StepRemainderData}
    (ha : 0 ≤ d.amplitude) (hP' : 0 ≤ d.perimeterPrev) (hP : 0 ≤ d.perimeter)
    (hK : 0 ≤ d.corners) (hM : 0 ≤ d.blockSize) (hR : 0 ≤ d.cubeSize) (he : 0 ≤ d.rAmplitude)
    (h1 : 0 ≤ d.rIndicator) : 0 ≤ stepRemainder c ν uStar d := by
  have := c.CEK_nonneg
  have := c.CZ_nonneg
  have := c.Ccr_nonneg
  have := c.CER_nonneg
  have := c.CERx_nonneg
  unfold stepRemainder
  positivity

namespace StepRemainderData

/-- **The numbers of a step before its `𝐑`-operation** ([WL] `eq:step-remainder`,
`eq:cross-bound`): those of the step with the indicator `𝟏_𝐑` set to `0`.  The terms of `ε_j` and
of `A^×_j` which carry the factor `𝟏_𝐑(j)` are made by the `𝐑`-operation of the step `j`: the
remainder `E^{∘,𝐑}_j` and the cross part `E^{𝐑×}_j` of the flat part which the operation
contributes ([WL] `prop:r-flat-part`), and the cross groups which it makes ([WL] `sec:assembly`,
"The cross species on the other terms"; Supplement `S-prop:operation-groups`(iv)).  Before the
operation they are absent. -/
def withoutOperation (d : StepRemainderData) : StepRemainderData := { d with rIndicator := 0 }

@[simp]
theorem rIndicator_withoutOperation (d : StepRemainderData) : d.withoutOperation.rIndicator = 0 :=
  rfl

/-- **The remainder before the operation** is the first line of [WL] `eq:step-remainder`, the
remainder of the flat part of the step itself. -/
theorem stepRemainder_withoutOperation (c : StepRemainderConstants) (ν uStar : ℝ)
    (d : StepRemainderData) :
    stepRemainder c ν uStar d.withoutOperation =
      d.amplitude * (c.CEK * (d.perimeterPrev + d.corners) *
          Real.exp (-(2 * c.cET * d.isolationPrev)) +
        d.perimeterPrev * (3 * c.CZ * Real.exp (-(c.cZ * d.margin)) +
          c.Ccr * Real.exp (-(c.νx * d.scale / d.blockSize)))) := by
  simp [stepRemainder, withoutOperation]

/-- **The operation only adds to the remainder**: the remainder before the operation is at most
the remainder of the step, for nonnegative numbers of the step. -/
theorem stepRemainder_withoutOperation_le (c : StepRemainderConstants) (ν uStar : ℝ)
    {d : StepRemainderData} (hP : 0 ≤ d.perimeter) (hK : 0 ≤ d.corners) (hM : 0 ≤ d.blockSize)
    (hR : 0 ≤ d.cubeSize) (he : 0 ≤ d.rAmplitude) (h1 : 0 ≤ d.rIndicator) :
    stepRemainder c ν uStar d.withoutOperation ≤ stepRemainder c ν uStar d := by
  have := c.CER_nonneg
  have := c.CERx_nonneg
  rw [stepRemainder_withoutOperation, stepRemainder, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

end StepRemainderData

namespace StepRemainderConstants

/-- **The order of the constants by their amplitudes**: `c'` has the same rates `c^T_E`, `c^Z`,
`ν_×`, `c^R_E`, `c_⋆` as `c`, and constants `C^𝒦_E`, `C̄_Z`, `C_cr`, `C^R_E`, `C^{𝐑×}_E` at least
those of `c`, so that its remainders are larger (see `ClassParameterConstants.AmplitudeLE`). -/
structure AmplitudeLE (c c' : StepRemainderConstants) : Prop where
  cET_eq : c.cET = c'.cET
  cZ_eq : c.cZ = c'.cZ
  νx_eq : c.νx = c'.νx
  cER_eq : c.cER = c'.cER
  cstar_eq : c.cstar = c'.cstar
  CEK_le : c.CEK ≤ c'.CEK
  CZ_le : c.CZ ≤ c'.CZ
  Ccr_le : c.Ccr ≤ c'.Ccr
  CER_le : c.CER ≤ c'.CER
  CERx_le : c.CERx ≤ c'.CERx

instance : Preorder StepRemainderConstants where
  le := AmplitudeLE
  le_refl _ := ⟨rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.cET_eq.trans h'.cET_eq, h.cZ_eq.trans h'.cZ_eq,
    h.νx_eq.trans h'.νx_eq, h.cER_eq.trans h'.cER_eq, h.cstar_eq.trans h'.cstar_eq,
    h.CEK_le.trans h'.CEK_le, h.CZ_le.trans h'.CZ_le, h.Ccr_le.trans h'.Ccr_le,
    h.CER_le.trans h'.CER_le, h.CERx_le.trans h'.CERx_le⟩

theorem le_def {c c' : StepRemainderConstants} : c ≤ c' ↔ AmplitudeLE c c' := Iff.rfl

end StepRemainderConstants

/-! ### The lengths of an ensemble -/

namespace Ensemble

variable {N n : ℕ} {G : GaugeGroup N} (E : Ensemble n G)

/-- **The perimeter of an ensemble** `P(𝒞) = Σ_i P(C_i)` ([WL] `sec:normalisation`), on the lattice
of the loops. -/
def perimeterSum : ℕ := (E.loops.map fun p ↦ p.1.perimeter).sum

/-- **The number of corners of an ensemble** `|𝒦(𝒞)| = Σ_i |𝒦(C_i)|` ([WL] `sec:normalisation`). -/
def cornerCount : ℕ := (E.loops.map fun p ↦ p.1.corners.length).sum

/-- **The corner isolation of an ensemble** `r(𝒞) = min_i r(C_i)` ([WL] `sec:normalisation`), on
the lattice of the loops. -/
def minIsolation : ℝ := ⨅ i : Fin E.loops.length, E.loops[i].1.cornerIsolation

end Ensemble

end CoreLean.WilsonLoop
