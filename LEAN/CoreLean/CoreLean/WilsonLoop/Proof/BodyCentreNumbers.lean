module

public import CoreLean.WilsonLoop.Proof.ChainRunNumbers

/-!
# The numbers for the centres of a component along the runs

At the new background the hypotheses of `prop:first-configuration` and `prop:second-configuration`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) on the reference field hold under conditions on
the numbers (`Label.RChoice.exists_isFirstCentre_isSecondCentre_of_boxGauge`): with `ε₁ = C₀a_⋆`,

* `M ≥ L^{m₀}`, `R_n ≥ L` and `M B₃ε₁ ≤ c_Λ`, for `lem:box-gauge`;
* `B₃ε₁ ≤ c_R`, for `lem:local-reference`(i);
* `a^v_0`, `C_dε` and `B₆C_dε` at most `aᵥ`, for the radius `C_dε` of the links.

This file proves that they hold along the runs at the settings of the construction.

## Main definitions

* `ParameterConstants.TubeSetting.HasBodyCentreNumbers`: the conditions along a run which do not
  name `ε`.

## Main statements

* `PreCouplingConstants.exists_eventually_hasBodyCentreNumbers`: they hold for small `a_⋆` and small
  `γ`, if `M ≥ L^{m₀}` and `a^v_0 ≤ aᵥ`.
* `ZeroCouplingSetting.eventually_hasBodyCentreNumbers`: the last two conditions hold at the
  settings of the construction.
* `MinimiserConstants.IsChainDataNumbers.exists_ε_le`: the radius `C_dε`, from numbers of the chain
  with the factor `(1 + B₆)A`;
  `MinimiserConstants.IsChainCentreNumbers.exists_isChainCentreNumbers_factor`: there are such.

## Implementation notes

**The order of the choices.**  The condition `M B₃C₀a_⋆ ≤ c_Λ` bounds `a_⋆` in terms of `M`.  This
is the order of the Core, where `a_⋆` is "chosen after `κ₁` and `M`" (`lem:two-minimisers`, the
remark after `eq:a-star`), and there is no circle: the bounds of `M` from below,
here `L^{m₀}` with `m₀` depending on `G` and `L`, are chosen before `a_⋆`.  In the regime of the
settings (`ZeroCouplingSetting`) the numbers `m₀` and `aᵥ` are thresholds of `M₁ = L^{eM₁}` and of
`a^v_0`, which are the first numbers to be chosen, and `M = L^e ≥ M₁`.

## References

* Core, `prop:first-configuration`, `prop:second-configuration`, `lem:box-gauge`,
  `lem:local-reference`, `eq:a-star`, `eq:chain-constants`, `sec:constants`.
* [WL] `app:constants`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-! ### The radius of the links -/

namespace MinimiserConstants

variable {r : ℝ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
  {Kc : CriticalExpansionNumbers}

/-- **Numbers of the chain for any larger factor** (Core, `sec:constants`): if there are numbers of
the chain, there are numbers with any other factor `A' > 0` and a smaller number `c` of the stages.
So the factor can depend on `Kd`, which is chosen before `c`. -/
theorem IsChainCentreNumbers.exists_isChainCentreNumbers_factor {hr : G.IsLogRadius r}
    {hG : G.LieInput} {P : PropagatorNumbers L K.R₂} {c₀ A c a : ℝ}
    (h : K.IsChainCentreNumbers hr hG P Kd Kc c₀ A c a) {A' : ℝ} (hA' : 0 < A') :
    ∃ c₁ > 0, c₁ ≤ c ∧ K.IsChainCentreNumbers hr hG P Kd Kc c₀ A' c₁ a := by
  obtain ⟨c₁, hc₁, hle, hN, H⟩ := h.toIsChainNumbers.exists_le hA'
  refine ⟨c₁, hc₁, hle, { hN with
    a_pos := h.a_pos
    hasExpansionFixedPoint := h.hasExpansionFixedPoint
    exists_ε := fun h₁ h₂ h₃ ↦ ?_ }⟩
  obtain ⟨ε, hε, hεa⟩ := H h₁ h₂ h₃ (mul_div_cancel₀ c₁ two_ne_zero).le le_rfl
  exact ⟨ε, le_of_eq_of_le (by ring) hε, hεa⟩

/-- **A radius of the links with small numbers** (Core, `prop:chain-real`, `sec:constants`): if the
data have the bounds of the chain for the factor `(1 + B₆)A`, there is an `ε` with the bound of the
chain for the factor `A` such that `C_dε` and `B₆C_dε` are at most `aᵥ ≥ a^v_0`. -/
theorem IsChainDataNumbers.exists_ε_le {eMc : ℕ} {A c ε₁ α₀ α₁ aᵥ : ℝ}
    (h : K.IsChainDataNumbers Kd Kc eMc ((1 + Kd.B₆) * A) c ε₁ α₀ α₁) (ha : K.a₀v ≤ aᵥ) :
    ∃ ε, A * ((K.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆) ^ 2) * ε₁ + α₀ + Kc.B₂ * (Kc.Cpf * α₀ + α₁) +
      (K.B₃ + 4) * c) ≤ ε ∧ Kd.Cd' * ε ≤ K.a₁v ∧ Kd.Cd * ε ≤ aᵥ ∧ Kd.B₆ * (Kd.Cd * ε) ≤ aᵥ := by
  obtain ⟨ε, h₁, h₂⟩ := h.exists_ε
  have hB₆ := Kd.B₆_nonneg
  have hB : 0 < 1 + Kd.B₆ := by linarith
  have ha₁ := K.a₁v_pos
  have hCd := Kd.Cd_pos
  have hCd' : 0 < Kd.Cd' := hCd.trans_le Kd.Cd_le_Cd'
  -- `a^v_1 ≤ a^v_0`
  have ha₁' : K.a₁v ≤ aᵥ := by
    nlinarith [K.two_mul_B₃_mul_a₁v_le, K.one_le_B₃]
  rcases le_total ε 0 with hε | hε
  · refine ⟨ε / (1 + Kd.B₆), ?_, ?_, ?_, ?_⟩
    · rwa [le_div_iff₀' hB, ← mul_assoc]
    all_goals
      have hε' : ε / (1 + Kd.B₆) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hε hB.le
      have h₃ := mul_nonpos_of_nonneg_of_nonpos hCd.le hε'
    · exact (mul_nonpos_of_nonneg_of_nonpos hCd'.le hε').trans ha₁.le
    · linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos hB₆ h₃]
  · have hε' : 0 ≤ ε / (1 + Kd.B₆) := div_nonneg hε hB.le
    have h₃ : (1 + Kd.B₆) * (Kd.Cd * (ε / (1 + Kd.B₆))) ≤ aᵥ := by
      rw [mul_left_comm, mul_div_cancel₀ _ hB.ne']
      exact (mul_le_mul_of_nonneg_right Kd.Cd_le_Cd' hε).trans (h₂.trans ha₁')
    have h₄ : 0 ≤ Kd.Cd * (ε / (1 + Kd.B₆)) := mul_nonneg hCd.le hε'
    refine ⟨ε / (1 + Kd.B₆), ?_, ?_, ?_, ?_⟩
    · rwa [le_div_iff₀' hB, ← mul_assoc]
    · exact (mul_le_mul_of_nonneg_left (div_le_self hε (by linarith)) hCd'.le).trans h₂
    · linarith [mul_nonneg hB₆ h₄]
    · linarith

end MinimiserConstants

/-! ### The conditions along a run -/

namespace ParameterConstants.TubeSetting

variable {PC : ParameterConstants L}

/-- **The numbers of a run for the centres of a component** (Core, `prop:first-configuration`,
`prop:second-configuration`, `lem:box-gauge`, `lem:local-reference`(i)), for the constant
`ε₁ = C₀a_⋆` of the data of the chain (`eq:chain-constants`), numbers `m₀` and `c_Λ` of
`lem:box-gauge`, `c_R` of `lem:local-reference`(i), and the bound `aᵥ` of `a^v_0`. -/
structure HasBodyCentreNumbers (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (m₀ : ℕ)
    (cΛ cR aᵥ C₀ : ℝ) : Prop where
  /-- `M ≥ L^{m₀}`. -/
  le_eM : m₀ ≤ S.cubeSystem.eM
  /-- `R_n ≥ L`. -/
  L_le_R : ∀ n ≤ S.k, S.cubeSystem.L ≤ S.cubeSystem.R n
  /-- `M B₃ε₁ ≤ c_Λ`. -/
  M_mul_le : ∀ n ≤ S.k,
    S.cubeSystem.M * (𝔇.c.minimiser.B₃ * (C₀ * (𝔇.op n).aStar)) ≤ cΛ
  /-- `B₃ε₁ ≤ c_R`. -/
  B₃_mul_le : ∀ n ≤ S.k, 𝔇.c.minimiser.B₃ * (C₀ * (𝔇.op n).aStar) ≤ cR
  /-- `a^v_0 ≤ aᵥ`. -/
  a₀v_le : 𝔇.c.minimiser.a₀v ≤ aᵥ

end ParameterConstants.TubeSetting

namespace PreCouplingConstants

open ParameterConstants.TubeSetting

/-- **The numbers for the centres of a component hold for small `a_⋆` and small `γ`** (Core,
`eq:a-star`, `sec:constants`): let `a^v_0 ≤ aᵥ` for the numbers `K` of `thm:minimiser`, and let the
block size be `M = L^m` with `m ≥ m₀`.  Then there is `a₁ > 0` such that for all constants `C` with
this block size and `0 < a_⋆ ≤ a₁`, for all small `γ` the run data of the tubes with these numbers
have them.  The bound `a₁` depends on `M`. -/
theorem exists_eventually_hasBodyCentreNumbers {r : ℝ} {K : MinimiserConstants G r L} {m₀ m : ℕ}
    (hm : m₀ ≤ m) {cΛ cR aᵥ : ℝ} (hcΛ : 0 < cΛ) (hcR : 0 < cR) (ha : K.a₀v ≤ aᵥ) (C₀ : ℝ) :
    ∃ a₁ > 0, ∀ (C : PreCouplingConstants L), C.m = m → ∀ {eMc : ℕ} {O : OldTestsConstants}
      {aStar : ℝ}, 0 < aStar → aStar ≤ a₁ →
      C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G) {M₀ : ℝ},
        𝔇.HasPreCouplingNumbers K eMc O → 𝔇.c.HasOperationNumbers M₀ aStar →
          S.HasBodyCentreNumbers 𝔇 m₀ cΛ cR aᵥ C₀ := by
  have h₁ : ∀ᶠ a in 𝓝 (0 : ℝ), ((L ^ m : ℕ) : ℝ) * (K.B₃ * (C₀ * a)) ≤ cΛ ∧
      K.B₃ * (C₀ * a) ≤ cR :=
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const hcΛ).and
      ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const hcR)
  obtain ⟨a₁, ha₁, H⟩ := Metric.eventually_nhds_iff.1 h₁
  refine ⟨a₁ / 2, half_pos ha₁, fun C hC {eMc O aStar} ha₀ ha' ↦ ?_⟩
  subst hC
  obtain ⟨hΛ, hR⟩ := H (y := aStar) (by
    rw [Real.dist_0_eq_abs, abs_of_pos ha₀]
    linarith)
  filter_upwards [(eventually_le_R L).atConstants C] with γ hγR hγ S 𝔇 M₀ hnum hop
  have hB₃ : 𝔇.c.minimiser.B₃ = K.B₃ ∧ 𝔇.c.minimiser.a₀v = K.a₀v := by
    obtain ⟨⟨h, -⟩, -⟩ := hnum
    exact ⟨congrArg (fun σ : Σ r, MinimiserConstants G r L ↦ σ.2.B₃) h,
      congrArg (fun σ : Σ r, MinimiserConstants G r L ↦ σ.2.a₀v) h⟩
  exact
    { le_eM := hm
      L_le_R := fun n _ ↦ by exact_mod_cast hγR hγ S n
      M_mul_le := fun n _ ↦ by
        rw [(hop n).2, hB₃.1, CubeSystem.M, cubeSystem_L, cubeSystem_eM]
        exact hΛ
      B₃_mul_le := fun n _ ↦ by rwa [(hop n).2, hB₃.1]
      a₀v_le := hB₃.2.trans_le ha }

end PreCouplingConstants

/-- **The numbers for the centres of a component hold at the settings of the construction** (Core,
`eq:a-star`, `sec:constants`; [WL] `app:constants`), for functions `m₀`, `c_Λ > 0` and `aᵥ > 0` of
the log radius, such as those of `Label.RChoice.exists_isFirstCentre_isSecondCentre_of_boxGauge`: at
the settings `P` of the construction, for every factor `C₀` and every `c_R > 0` there is a bound
`a₁ > 0` of `a_⋆` such that for the constants chosen before `γ` with the block size `M = L^e` of `P`
the run data have the numbers for all small `γ`.

Here `m₀ ≤ eM₁ ≤ e` (`eventually_le_eM₁`) and `a^v_0 ≤ aᵥ` (`eventually_a₀v_le`) hold by the choice
of the numbers of `thm:minimiser`, and `M B₃C₀a_⋆ ≤ c_Λ` by that of `a_⋆` after `M`. -/
theorem ZeroCouplingSetting.eventually_hasBodyCentreNumbers (m₀ : ℝ → ℕ) {cΛ aᵥ : ℝ → ℝ}
    (hcΛ : ∀ r, G.IsLogRadius r → 0 < cΛ r) (haᵥ : ∀ r, G.IsLogRadius r → 0 < aᵥ r) :
    ∀ᶠ P in wlRegime G L, ∀ (C₀ : ℝ) {cR : ℝ}, 0 < cR → ∃ a₁ > 0,
      ∀ (C : PreCouplingConstants L), C.m = P.e → ∀ {eMc : ℕ} {O : OldTestsConstants}
      {aStar : ℝ}, 0 < aStar → aStar ≤ a₁ →
      C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G) {M₀ : ℝ},
        𝔇.HasPreCouplingNumbers P.K eMc O → 𝔇.c.HasOperationNumbers M₀ aStar →
          S.HasBodyCentreNumbers 𝔇 (m₀ P.r) (cΛ P.r) cR (aᵥ P.r) C₀ := by
  filter_upwards [eventually_le_eM₁ m₀, eventually_a₀v_le (ā₀ := fun r _ _ ↦ aᵥ r)
    fun r hr _ _ ↦ haᵥ r hr] with P hm ha C₀ cR hcR
  exact PreCouplingConstants.exists_eventually_hasBodyCentreNumbers (hm.trans P.eM₁_le)
    (hcΛ P.r P.isLogRadius) hcR ha C₀

end CoreLean.WilsonLoop
