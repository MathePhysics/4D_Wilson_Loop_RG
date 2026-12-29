module

public import CoreLean.WilsonLoop.Core.FluctCoordRadius
public import CoreLean.WilsonLoop.Core.StepConstants
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul
public import CoreLean.WilsonLoop.Proof.HistoryDensity
public import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# The numbers of the steps for small `γ` — [WL] `prop:construction-admissible`, `app:constants`

The theorems of the Core on a step ask conditions on its numbers (`RunData.IsStepNumbers`): those of
`lem:old-tests`, `thm:step-identity`, `prop:boundary-change` and the case of a step of
`thm:fluctuation-coordinates`, with `ε̂_n = max {ε_n, δ̄_n}`.  This file derives them for run data
of a tube (`ParameterConstants.TubeSetting.IsRunData`) from conditions of the two kinds of [WL]
`app:constants`: inequalities between constants chosen before `γ`, and `γ` small.

Along a tube `ε_n ≤ δ̄_n`, so `ε̂_n = δ̄_n = F_n ε_n` with the factor `F_n` of the cascade
(`AdmissibleConstants.cascadeFactor`), and `ϑ_n = (A₁/A₀) ε_n`.  The conditions which `γ` has to
meet are then upper bounds on `δ̄_n` by constants, `R_{n+1} ≥ 50`, and upper bounds on a tail times
`F_n` by `A₁/A₀`; `Proof/TubeSmallness.lean` has all three.

## Main definitions

* `DensityConstants.HasPreCouplingNumbers`: the constants of the densities have given numbers of
  `thm:minimiser`, a given block size `M_c`, and the mean transports;
  `RunData.HasPreCouplingNumbers`: so have the run data, with given numbers of `lem:old-tests`.
* `DensityConstants.HasOperationNumbers`: the operations have given numbers `M₀` and `a_⋆`.
* `PreCouplingConstants.FitsStepConstants`: the conditions between the constants chosen before `γ`,
  the block size `M_c` and the numbers of the results of the Core on a step.
* `StepConstants.IsSmallThreshold`: the upper bounds on `δ̄_n` which the results ask.

## Main statements

* `ParameterConstants.TubeSetting.IsRunData.max_toReal_ε_δ_eq_cascadeThreshold`: `ε̂_n = δ̄_n`.
* `ParameterConstants.TubeSetting.IsRunData.ofReal_mul_cascadeThreshold_le_ϑ`: `t δ̄_n ≤ ϑ_n` if
  `t F_n ≤ A₁/A₀`.
* `ParameterConstants.TubeSetting.IsRunData.oldTestsNumbers`, `.stepIdentityHyp`,
  `.boundaryChangeNumbers`: the hypotheses of the three results of the Core on the numbers.
* `ParameterConstants.TubeSetting.IsRunData.isStepNumbers`: `RunData.IsStepNumbers` at one order of
  a tube, from the inequalities between the constants and the bounds which `γ` has to meet.
* `StepConstants.eventually_isSmallThreshold`: all small thresholds satisfy the upper bounds.
* `PreCouplingConstants.eventually_isStepNumbers`: for constants chosen before `γ` which fit the
  numbers of the Core, all run data of all tube settings with these numbers satisfy
  `RunData.IsStepNumbers` at every order of every history, for all small `γ`.

## References

* [WL] `prop:construction-admissible`, `app:constants`, stage 6.
* Core, `lem:old-tests`, `thm:step-identity`, `prop:boundary-change`,
  `thm:fluctuation-coordinates`, `lem:cascade-factor`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The numbers chosen before `γ` -/

/-- **The constants of the densities have the numbers `K` of `thm:minimiser` (with the log radius)
and the block size `M_c = L^{eMc}`, and use the mean transports** (Core `thm:minimiser`,
`eq:layer-condition`, `eq:deviation-test`): the numbers of the constants which are chosen before `γ`
and which the hypotheses of the Core on a step and on `prop:history-regular` read. -/
structure DensityConstants.HasPreCouplingNumbers {C : CubeSystem} (c : DensityConstants C G)
    {rG : ℝ} (K : MinimiserConstants G rG C.L) (eMc : ℕ) : Prop where
  /-- The log radius and the numbers of `thm:minimiser` are `r_G` and `K`. -/
  minimiser_eq : (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨rG, K⟩
  /-- The block size of the minimal sequences of the cubes is `L^{eMc}`. -/
  eMc_eq : c.eMc = eMc
  /-- The deviation tests use the mean transports. -/
  usesMeanTransports : c.historyTests.UsesMeanTransports

namespace DensityConstants.HasPreCouplingNumbers

variable {C : CubeSystem} {c : DensityConstants C G} {rG : ℝ} {K : MinimiserConstants G rG C.L}
  {eMc : ℕ} (h : c.HasPreCouplingNumbers K eMc)
include h

/-- The log radius of the constants is that of the numbers. -/
theorem r_eq : c.r = rG :=
  congrArg Sigma.fst h.minimiser_eq

/-- The exponent of `M₁` of the constants is that of the numbers. -/
theorem eM₁_eq : c.minimiser.eM₁ = K.eM₁ :=
  congrArg (fun σ : Σ r, MinimiserConstants G r C.L ↦ σ.2.eM₁) h.minimiser_eq

/-- `M₁` of the constants is that of the numbers. -/
theorem M₁_eq : c.minimiser.M₁ = K.M₁ :=
  congrArg (fun σ : Σ r, MinimiserConstants G r C.L ↦ σ.2.M₁) h.minimiser_eq

/-- `R₂` of the constants is that of the numbers. -/
theorem R₂_eq : c.minimiser.R₂ = K.R₂ :=
  congrArg (fun σ : Σ r, MinimiserConstants G r C.L ↦ σ.2.R₂) h.minimiser_eq

/-- `a^v_0` of the constants is that of the numbers. -/
theorem a₀v_eq : c.minimiser.a₀v = K.a₀v :=
  congrArg (fun σ : Σ r, MinimiserConstants G r C.L ↦ σ.2.a₀v) h.minimiser_eq

/-- `a^v_1` of the constants is that of the numbers. -/
theorem a₁v_eq : c.minimiser.a₁v = K.a₁v :=
  congrArg (fun σ : Σ r, MinimiserConstants G r C.L ↦ σ.2.a₁v) h.minimiser_eq

/-- `B₃` of the constants is that of the numbers. -/
theorem B₃_eq : c.minimiser.B₃ = K.B₃ :=
  congrArg (fun σ : Σ r, MinimiserConstants G r C.L ↦ σ.2.B₃) h.minimiser_eq

end DensityConstants.HasPreCouplingNumbers

/-- **The operations of the constants have the numbers `M₀` and `a_⋆` at every order** (Core
`sec:treated-regions`, `prop:box-general`): the numbers of the data of the operation which
`prop:history-regular` reads. -/
def DensityConstants.HasOperationNumbers {C : CubeSystem} (c : DensityConstants C G)
    (M₀ aStar : ℝ) : Prop :=
  ∀ j, (c.op j).M₀ = M₀ ∧ (c.op j).aStar = aStar

namespace RunData

variable {C : CubeSystem} {rG : ℝ}

/-- **The run data have the numbers `K` of `thm:minimiser` (with the log radius), the block size
`M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`, and use the mean transports** (Core
`thm:minimiser`, `lem:old-tests`, `eq:deviation-test`): the numbers of the run which are chosen
before `γ` and are not constants of the construction.  The hypotheses of the Core on a step and
those of `prop:history-regular` read the run data through these numbers and the parameters of the
tube (`ParameterConstants.TubeSetting.IsRunData`), besides the data of the operation. -/
structure HasPreCouplingNumbers (𝔇 : RunData C G) (K : MinimiserConstants G rG C.L) (eMc : ℕ)
    (O : OldTestsConstants) : Prop extends 𝔇.c.HasPreCouplingNumbers K eMc where
  /-- The numbers of `lem:old-tests` are `O`. -/
  O_eq : 𝔇.O = O

namespace HasPreCouplingNumbers

variable {𝔇 : RunData C G} {K : MinimiserConstants G rG C.L} {eMc : ℕ} {O : OldTestsConstants}
  (h : 𝔇.HasPreCouplingNumbers K eMc O)
include h

/-- **A property of the log radius, the numbers of `thm:minimiser`, `M_c` and the numbers of
`lem:old-tests` which holds for the given numbers holds for those of the run data.** -/
theorem transport {p : ∀ r : ℝ, G.IsLogRadius r → MinimiserConstants G r C.L → ℕ →
      OldTestsConstants → Prop} {hr : G.IsLogRadius rG} (hp : p rG hr K eMc O) :
    p 𝔇.c.r 𝔇.c.hr 𝔇.c.minimiser 𝔇.c.eMc 𝔇.O := by
  rw [h.eMc_eq, h.O_eq]
  exact MinimiserConstants.of_sigma_eq (p := fun r hr K ↦ p r hr K eMc O) h.minimiser_eq hp _

/-- Numbers of a step for `K` and `M_c` are numbers of a step for the numbers of the run data. -/
theorem isStepConstants {hr : G.IsLogRadius rG} {hG : G.LieInput} {Q : StepConstants}
    (hQ : K.IsStepConstants hr hG eMc Q) :
    𝔇.c.minimiser.IsStepConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc Q :=
  h.transport (p := fun _ hr K eMc _ ↦ K.IsStepConstants hr hG eMc Q) hQ

end HasPreCouplingNumbers

end RunData

/-! ### The conditions between the constants -/

/-- **The constants chosen before `γ` fit the numbers of the Core on a step** ([WL] `app:constants`,
stage 6: "with `A₁ / A₀` small"; Core `def:parameters`, `lem:old-tests`, `lem:step-term`): the
conditions of `RunData.IsStepNumbers` which are inequalities between constants chosen before `γ`.
The two bounds on `A₁` are the condition `A₁ ≤ min {c₈, (π/2) C₁₂} A₀` of the Core (proof of
`thm:step-density`, "The constants which are chosen after the block sizes").

[WL] (`app:constants` and `app:conditions`, stage 6) has further conditions on `A₀`, `A₁`, `C^α_0`,
`C^α_1`, which are not included, since `RunData.IsStepNumbers` does not read them:
`K_B A₁ ≤ 3 c₈ A₀`, with the constant `K_B` of the Supplement (its section on the bands, not yet
formalised), the lower bounds on `A₀`, `A₁` and `C^α_0` in terms of the stages 0–5, and
`C^α_0 ≤ C^α_1`.  They are to be asked where they are used. -/
structure PreCouplingConstants.FitsStepConstants {L : ℕ} (C : PreCouplingConstants L) (eMc : ℕ)
    (Q : StepConstants) : Prop where
  /-- `M_c ≤ M₂` (Core `def:parameters`). -/
  eMc_le : eMc ≤ C.eM₂
  /-- `κ_s ≤ ¼` (Core `lem:old-tests`). -/
  κs_le : C.κs ≤ 1 / 4
  /-- `A₁ ≤ c₈ A₀`, so that `ϑ_n ≤ c₈ ε_n` (Core `lem:old-tests`). -/
  A₁_le_c₈_mul : C.A₁ ≤ Q.O.c₈ * C.A₀
  /-- `A₁ ≤ (π/2) C₁₂ A₀`, so that `ϑ_n ≤ (π/2) C₁₂ ε_n` (Core `lem:step-term`). -/
  A₁_le_C₁₂_mul : C.A₁ ≤ Real.pi / 2 * (Q.O.C₁₂ * C.A₀)

/-! ### The bounds on the threshold -/

/-- **The threshold `x` is small for a step** (Core `lem:old-tests`, `thm:step-identity`,
`thm:fluctuation-coordinates`, `prop:boundary-change`): the upper bounds on the threshold `ε̂_n` in
the hypotheses of the results of the Core on a step, for their numbers `Q`, the log radius `r_G`,
the softness `κ_s` and the ratio `ρ = A₁ / A₀`.  They hold for all small `x`
(`eventually_isSmallThreshold`). -/
structure StepConstants.IsSmallThreshold (Q : StepConstants) (G : GaugeGroup N)
    [CompactSpace G.carrier] (rG : ℝ) (L : ℕ) (κs ρ x : ℝ) : Prop where
  /-- `2 x ≤ c₈` (Core `lem:old-tests`). -/
  two_mul_le_c₈ : 2 * x ≤ Q.O.c₈
  /-- `C₁₂ x ≤ a₈ / 8`, for the radius `a₈` of `thm:fluctuation-coordinates` (Core
  `thm:step-identity`). -/
  C₁₂_mul_le_fluctCoordRadius : Q.O.C₁₂ * x ≤ fluctCoordRadius rG L / 8
  /-- `C₁₂ x ≤ r_G` (Core `thm:step-identity`). -/
  C₁₂_mul_le_radius : Q.O.C₁₂ * x ≤ rG
  /-- `2 (1 + κ_s) x` is at most the constant of the mean transports (Core `thm:step-identity`). -/
  two_mul_le_meanTransportConst : 2 * (1 + κs) * x ≤ meanTransportConst G rG L
  /-- `ρ x ≤ c_bc`, which bounds `ϑ_n` by `c_bc` (Core `prop:boundary-change`). -/
  ratio_mul_le_c_bc : ρ * x ≤ Q.B.c_bc
  /-- `2 L² (1 + κ_s) x ≤ c_ref`, the regularity of the new data in the step case of Core
  `thm:fluctuation-coordinates`. -/
  two_mul_le_cRef : 2 * (L : ℝ) ^ 2 * (1 + κs) * x ≤ Q.cRef

/-- **The bounds on the threshold hold for all small thresholds.** -/
theorem StepConstants.eventually_isSmallThreshold (Q : StepConstants) (G : GaugeGroup N)
    [CompactSpace G.carrier] {rG : ℝ} (hr : 0 < rG) {L : ℕ} (hL : 0 < L) (κs ρ : ℝ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), Q.IsSmallThreshold G rG L κs ρ x := by
  filter_upwards [eventually_const_mul_le_nhds_zero 2 Q.O.c₈_pos,
    eventually_const_mul_le_nhds_zero Q.O.C₁₂
      (div_pos (fluctCoordRadius_pos hr hL) (by norm_num : (0 : ℝ) < 8)),
    eventually_const_mul_le_nhds_zero Q.O.C₁₂ hr,
    eventually_const_mul_le_nhds_zero (2 * (1 + κs)) (meanTransportConst_pos G hr hL),
    eventually_const_mul_le_nhds_zero ρ Q.B.c_bc_pos,
    eventually_const_mul_le_nhds_zero (2 * (L : ℝ) ^ 2 * (1 + κs)) Q.cRef_pos]
    with x h₁ h₂ h₃ h₄ h₅ h₆ using ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

/-! ### The hypotheses of the Core along a tube -/

namespace ParameterConstants.TubeSetting

namespace IsRunData

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
  (h : S.IsRunData 𝔇)
include h

/-- `ε_n = A₀ ĝ_n (log ĝ_n⁻²)^{p₀}` as a real number. -/
theorem toReal_ε (n : ℕ) : (𝔇.c.ε n).toReal = couplingThreshold PC.A₀ PC.p₀ (S.ref n) := by
  rw [h.ε_eq, ENNReal.toReal_ofReal (S.couplingThreshold_ref_pos PC.A₀_pos _ n).le]

/-- **`ε̂_n = max {ε_n, δ̄_n} = δ̄_n` along a tube** (Core `lem:cascade-factor`(i)). -/
theorem max_toReal_ε_δ_eq_cascadeThreshold (n : ℕ) :
    max (𝔇.c.ε n).toReal (𝔇.δ n) = PC.admissibleConstants.cascadeThreshold L S.ref n := by
  rw [h.toReal_ε, h.δ_eq]
  have hlog : 1 ≤ Real.log (S.ref n ^ (-2 : ℤ)) := one_le_two.trans (S.two_le_log_ref n)
  exact max_eq_right (AdmissibleConstants.couplingThreshold_le_cascadeThreshold
    (a := PC.admissibleConstants) (ĝ := S.ref) PC.odd_L.pos (S.ref_pos n) hlog)

/-- `ε_n ≤ δ̄_n`. -/
theorem ε_le_ofReal_cascadeThreshold (n : ℕ) :
    𝔇.c.ε n ≤ ENNReal.ofReal (PC.admissibleConstants.cascadeThreshold L S.ref n) := by
  rw [h.ε_eq, ← h.toReal_ε, ← h.max_toReal_ε_δ_eq_cascadeThreshold]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- A multiple of `ε_n` is at most `b` if the multiple of `δ̄_n` is. -/
theorem ofReal_mul_ε_le {a b : ℝ} (ha : 0 ≤ a) {n : ℕ}
    (hb : a * PC.admissibleConstants.cascadeThreshold L S.ref n ≤ b) :
    ENNReal.ofReal a * 𝔇.c.ε n ≤ ENNReal.ofReal b :=
  (mul_le_mul_right (h.ε_le_ofReal_cascadeThreshold n) _).trans
    ((ENNReal.ofReal_mul ha).symm.trans_le (ENNReal.ofReal_le_ofReal hb))

/-- **A tail times `δ̄_n` is at most `ϑ_n`** if the tail times the factor `F_n` of the cascade is at
most `A₁/A₀`: `δ̄_n = F_n ε_n` and `ϑ_n = (A₁/A₀) ε_n`. -/
theorem ofReal_mul_cascadeThreshold_le_ϑ {t : ℝ} {n : ℕ}
    (ht : t * PC.admissibleConstants.cascadeFactor L S.ref n ≤ PC.A₁ / PC.A₀) :
    ENNReal.ofReal (t * PC.admissibleConstants.cascadeThreshold L S.ref n) ≤ 𝔇.c.ϑ n := by
  rw [h.ϑ_eq, AdmissibleConstants.cascadeThreshold, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ht
    (S.couplingThreshold_ref_pos PC.A₀_pos _ n).le)

/-- **The hypotheses of `lem:old-tests` on the numbers along a tube** (Core): for `n < k`, from
`M_c ≤ M₂`, `κ_s ≤ ¼` and `A₁ ≤ c₈ A₀`, conditions between constants chosen before `γ`, and from
`2 δ̄_n ≤ c₈`, `R_{n+1} ≥ 50` and the tail `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} F_n ≤ A₁/A₀`, met by `γ`.  The
Core asks the bound `2 ε_n ≤ c₈` and the tail against `ϑ_n / ε_n`; they follow, since `ε_n ≤ δ̄_n`.
The comparison of `ε_n` and `ε_{n+1}` is [WL] `lem:tube-thresholds`(ii). -/
theorem oldTestsNumbers {n : ℕ} (hn : n < S.k) (heMc : 𝔇.c.eMc ≤ PC.eM₂) (hκ : PC.κs ≤ 1 / 4)
    (hA : PC.A₁ ≤ 𝔇.O.c₈ * PC.A₀)
    (hδ : 2 * PC.admissibleConstants.cascadeThreshold L S.ref n ≤ 𝔇.O.c₈)
    (hR : 50 ≤ S.cubeSystem.R (n + 1))
    (ht : 𝔇.O.tailBound S.cubeSystem (n + 1) * PC.admissibleConstants.cascadeFactor L S.ref n ≤
      PC.A₁ / PC.A₀) :
    𝔇.c.historyTests.OldTestsNumbers 𝔇.O n := by
  have hε (j : ℕ) := S.couplingThreshold_ref_pos PC.A₀_pos PC.p₀ j
  have hsucc {a b : ℝ} (hab : a ≤ 2 * b) : ENNReal.ofReal a ≤ 2 * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal hab
  refine
    { eMc_le_eM₂ := heMc
      κs_pos := PC.κs_pos.trans_eq h.κs_eq.symm
      κs_le := h.κs_eq.trans_le hκ
      ε_pos := ?_
      ϑ_pos := ?_
      ϑ_le := ?_
      ε_le_two_mul_succ := ?_
      ε_succ_le := ?_
      two_mul_ε_le := ?_
      fifty_le_R := hR
      tailBound_mul_le := ?_ }
  · change 0 < 𝔇.c.ε n
    exact h.ε_eq n ▸ ENNReal.ofReal_pos.2 (hε n)
  · change 0 < 𝔇.c.ϑ n
    exact h.ϑ_eq n ▸ ENNReal.ofReal_pos.2 (mul_pos (div_pos PC.A₁_pos PC.A₀_pos) (hε n))
  · change 𝔇.c.ϑ n ≤ ENNReal.ofReal 𝔇.O.c₈ * 𝔇.c.ε n
    rw [h.ϑ_eq, h.ε_eq, ← ENNReal.ofReal_mul 𝔇.O.c₈_pos.le]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ PC.A₀_pos).2 hA) (hε n).le)
  · change 𝔇.c.ε n ≤ 2 * 𝔇.c.ε (n + 1)
    rw [h.ε_eq, h.ε_eq]
    exact hsucc (S.couplingThreshold_ref_le_two_mul_succ PC.A₀_pos.le PC.p₀_nonneg
      PC.p₀_le_pstar hn)
  · change 𝔇.c.ε (n + 1) ≤ 2 * 𝔇.c.ε n
    rw [h.ε_eq, h.ε_eq]
    exact hsucc (S.couplingThreshold_ref_succ_le_two_mul PC.A₀_pos.le PC.p₀_nonneg hn)
  · have := h.ofReal_mul_ε_le zero_le_two hδ
    rwa [ENNReal.ofReal_ofNat] at this
  · refine le_trans ?_ (h.ofReal_mul_cascadeThreshold_le_ϑ ht)
    exact h.ofReal_mul_ε_le (𝔇.O.tailBound_nonneg _ _) le_rfl

/-- **The hypotheses of `thm:step-identity` on the numbers along a tube** (Core): from those of
`lem:old-tests`, a positive coupling and a number `a₈` with the condition of
`thm:fluctuation-coordinates`, chosen before `γ`, and from upper bounds on `δ̄_n`, met by `γ`.  The
Core asks these bounds of `ε_n ≤ δ̄_n`. -/
theorem stepIdentityHyp {n : ℕ} (hnum : 𝔇.c.historyTests.OldTestsNumbers 𝔇.O n) {g a₈ : ℝ}
    (hg : 0 < g)
    (ha₈ : (2 + 4 * (L : ℝ) ^ 3 * unitConst 𝔇.c.r L) * a₈ ≤ unitFixedRadius 𝔇.c.r L)
    (h₁ : 𝔇.O.C₁₂ * PC.admissibleConstants.cascadeThreshold L S.ref n ≤ a₈ / 8)
    (h₂ : 𝔇.O.C₁₂ * PC.admissibleConstants.cascadeThreshold L S.ref n ≤ 𝔇.c.r)
    (h₃ : 2 * (1 + PC.κs) * PC.admissibleConstants.cascadeThreshold L S.ref n ≤
      meanTransportConst G 𝔇.c.r L) :
    𝔇.c.historyTests.StepIdentityHyp 𝔇.O n g a₈ where
  numbers := hnum
  g_pos := hg
  C₁₂_mul_ε_le := h.ofReal_mul_ε_le 𝔇.O.C₁₂_nonneg h₁
  a₈_le := ha₈
  C₁₂_mul_ε_le_radius := h.ofReal_mul_ε_le 𝔇.O.C₁₂_nonneg h₂
  two_mul_ε_le := by
    have hκ : 𝔇.c.historyTests.κs = PC.κs := h.κs_eq
    rw [hκ]
    exact h.ofReal_mul_ε_le (by linarith [PC.κs_pos]) h₃

/-- **The hypotheses of `prop:boundary-change` on the numbers along a tube** (Core), with
`ε̂ = δ̄_n`: `(L + 9) M₂ ≤ M` holds since `L² M₂ ≤ M` and `L ≥ 28`, and the others are an upper
bound on `δ̄_n` and two tails, met by `γ`. -/
theorem boundaryChangeNumbers {n : ℕ} (B : BoundaryChangeConstants)
    (hϑ : PC.A₁ / PC.A₀ * PC.admissibleConstants.cascadeThreshold L S.ref n ≤ B.c_bc)
    (hB : B.C₁₃ ^ 2 *
        Real.exp (-(𝔇.O.δ₂ * S.cubeSystem.M₂ * S.cubeSystem.R (n + 1))) *
          PC.admissibleConstants.cascadeFactor L S.ref n ≤ PC.A₁ / PC.A₀)
    (ht : 12 * 𝔇.O.tailBound S.cubeSystem (n + 1) *
        PC.admissibleConstants.cascadeFactor L S.ref n ≤ PC.A₁ / PC.A₀) :
    𝔇.c.historyTests.BoundaryChangeNumbers B 𝔇.O n
      (PC.admissibleConstants.cascadeThreshold L S.ref n) where
  ϑ_le_cbc := by
    change 𝔇.c.ϑ n ≤ _
    have hρ : 0 ≤ PC.A₁ / PC.A₀ := (div_pos PC.A₁_pos PC.A₀_pos).le
    rw [h.ϑ_eq, ENNReal.ofReal_mul hρ, ← h.ε_eq]
    exact h.ofReal_mul_ε_le hρ hϑ
  M_le := by
    have hL : 28 ≤ L := 𝔇.hL
    change (L + 9) * L ^ PC.eM₂ ≤ L ^ PC.m
    calc (L + 9) * L ^ PC.eM₂ ≤ L ^ 2 * L ^ PC.eM₂ := Nat.mul_le_mul_right _ (by nlinarith)
      _ = L ^ (PC.eM₂ + 2) := by rw [pow_add, mul_comm]
      _ ≤ L ^ PC.m := Nat.pow_le_pow_right (by omega) PC.eM₂_add_two_le
  C₁₃_mul_fieldBound_le := by
    refine le_of_eq_of_le (congrArg ENNReal.ofReal ?_) (h.ofReal_mul_cascadeThreshold_le_ϑ hB)
    rw [BoundaryChangeConstants.fieldBound]
    ring
  twelve_mul_tailBound_le := by
    rw [← mul_assoc]
    exact h.ofReal_mul_cascadeThreshold_le_ϑ ht

/-- **The numbers of a step along a tube** (Core `lem:old-tests`, `thm:step-identity`,
`prop:boundary-change`, `thm:fluctuation-coordinates`; [WL] `prop:construction-admissible`): run
data of the tube with the numbers `K` of `thm:minimiser`, the block size `M_c` and the numbers `Q.O`
(`RunData.HasPreCouplingNumbers`), where `Q` are the numbers of the results of the Core on a step,
satisfy `RunData.IsStepNumbers` at the order `n < k` and any positive coupling, if

* the constants chosen before `γ` satisfy the conditions `FitsStepConstants` between them;
* `δ̄_n` is a small threshold for the step (`StepConstants.IsSmallThreshold`), `R_{n+1} ≥ 50`, and
  the two tails are at most `A₁/A₀` against the factor of the cascade.  These are the conditions
  which `γ` has to meet (`PreCouplingConstants.eventually_isStepNumbers`). -/
theorem isStepNumbers {rG : ℝ} {K : MinimiserConstants G rG L} {hrG : G.IsLogRadius rG}
    {hG : G.LieInput} {eMc : ℕ} {Q : StepConstants} (hQ : K.IsStepConstants hrG hG eMc Q)
    (hC : PC.toPreCouplingConstants.FitsStepConstants eMc Q)
    (hnumbers : 𝔇.HasPreCouplingNumbers K eMc Q.O)
    {n : ℕ} (hn : n < S.k) {g : ℕ → ℝ} (hg : 0 < g n)
    (hδ : Q.IsSmallThreshold G rG L PC.κs (PC.A₁ / PC.A₀)
      (PC.admissibleConstants.cascadeThreshold L S.ref n))
    (hR : 50 ≤ S.cubeSystem.R (n + 1))
    (ht₁₂ : 12 * Q.O.tailBound S.cubeSystem (n + 1) *
      PC.admissibleConstants.cascadeFactor L S.ref n ≤ PC.A₁ / PC.A₀)
    (ht₁₃ : Q.B.C₁₃ ^ 2 * Real.exp (-(Q.O.δ₂ * S.cubeSystem.M₂ * S.cubeSystem.R (n + 1))) *
      PC.admissibleConstants.cascadeFactor L S.ref n ≤ PC.A₁ / PC.A₀) :
    𝔇.IsStepNumbers g n := by
  obtain ⟨hK, -, -, hB, href⟩ := hnumbers.isStepConstants hQ
  have hO := hnumbers.O_eq
  have heMc : 𝔇.c.eMc ≤ PC.eM₂ := hnumbers.eMc_eq.trans_le hC.eMc_le
  have hA₈ : PC.A₁ ≤ Q.O.c₈ * PC.A₀ := hC.A₁_le_c₈_mul
  have hA₁₂ : PC.A₁ ≤ Real.pi / 2 * (Q.O.C₁₂ * PC.A₀) := hC.A₁_le_C₁₂_mul
  have hc₈ := hδ.two_mul_le_c₈
  have hC₁₂ := hδ.C₁₂_mul_le_fluctCoordRadius
  have hC₁₂' := hδ.C₁₂_mul_le_radius
  obtain rfl := hnumbers.r_eq
  rw [← hO] at hA₈ hA₁₂ hc₈ hC₁₂ hC₁₂' ht₁₂ ht₁₃ hB
  have hF : 0 ≤ PC.admissibleConstants.cascadeFactor L S.ref n :=
    zero_le_one.trans (AdmissibleConstants.one_le_cascadeFactor PC.odd_L.pos
      (one_le_two.trans (S.two_le_log_ref n)))
  have ht : 𝔇.O.tailBound S.cubeSystem (n + 1) *
      PC.admissibleConstants.cascadeFactor L S.ref n ≤ PC.A₁ / PC.A₀ := by
    linarith [mul_nonneg (𝔇.O.tailBound_nonneg S.cubeSystem (n + 1)) hF]
  have hnum := h.oldTestsNumbers hn heMc hC.κs_le hA₈ hc₈ hR ht
  exact
    { minimiserSetting := 𝔇.c.minimiserSetting hK heMc
      stepIdentityHyp := ⟨_, h.stepIdentityHyp hnum hg
        (mul_fluctCoordRadius_le 𝔇.c.hr.pos PC.odd_L.pos) hC₁₂ hC₁₂'
        hδ.two_mul_le_meanTransportConst⟩
      le_c₈ := by
        rw [h.max_toReal_ε_δ_eq_cascadeThreshold]
        linarith [𝔇.O.c₈_pos]
      tail_le := by
        rw [h.max_toReal_ε_δ_eq_cascadeThreshold]
        exact h.ofReal_mul_cascadeThreshold_le_ϑ ht
      usesMeanTransports := hnumbers.usesMeanTransports
      boundaryChange := by
        rw [h.max_toReal_ε_δ_eq_cascadeThreshold]
        exact ⟨Q.B, hB, h.boundaryChangeNumbers Q.B hδ.ratio_mul_le_c_bc ht₁₃ ht₁₂⟩
      ϑ_le := by
        rw [HistoryTests.stepRadius, DensityConstants.historyTests_ϑ,
          DensityConstants.historyTests_ε, h.ϑ_eq, h.toReal_ε, ← mul_assoc]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
          (S.couplingThreshold_ref_pos PC.A₀_pos _ n).le)
        rw [div_le_iff₀ PC.A₀_pos, mul_assoc]
        exact hA₁₂
      referenceFamily := by
        refine ⟨Q.cRef, href, ?_⟩
        rw [h.max_toReal_ε_δ_eq_cascadeThreshold, HistoryTests.newDataConstant]
        have hκ' : 𝔇.c.historyTests.κs = PC.κs := h.κs_eq
        rw [hκ']
        exact hδ.two_mul_le_cRef }

end IsRunData

end ParameterConstants.TubeSetting

open ParameterConstants.TubeSetting in
/-- **The numbers of the steps for small `γ`** ([WL] `prop:construction-admissible`,
`app:constants`, stage 6: `γ` "small in terms of everything before it"; Core `lem:old-tests`,
`thm:step-identity`, `prop:boundary-change`, `thm:fluctuation-coordinates`).  Let the numbers `K` of
`thm:minimiser`, the block size `M_c`, the numbers `Q` of the results of the Core on a step
(`MinimiserConstants.IsStepConstants`) and the constants `C` be chosen before `γ`, with the
conditions `FitsStepConstants` between them.  Then for all small `γ` and all tube settings of the
constants with this `γ`, run data of the tube with these numbers and the mean transports
(`RunData.HasPreCouplingNumbers`) satisfy the hypotheses of the Core on the numbers of the step at
every order of every history (`RunData.IsStepNumbers`).  The bounds of
`ParameterConstants.TubeSetting.IsRunData.isStepNumbers` hold for small `γ` by
`Proof/TubeSmallness.lean`.  That such run data exist is
`PreCouplingConstants.eventually_isStepNumbers_runData` (`Proof/RunDataExist.lean`). -/
theorem PreCouplingConstants.eventually_isStepNumbers {L : ℕ} {C : PreCouplingConstants L} {rG : ℝ}
    {K : MinimiserConstants G rG L} {hrG : G.IsLogRadius rG} {hG : G.LieInput} {eMc : ℕ}
    {Q : StepConstants} (hQ : K.IsStepConstants hrG hG eMc Q) (hC : C.FitsStepConstants eMc Q) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ (𝔇 : RunData S.cubeSystem G),
      S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc Q.O →
        ∀ x, S.tube.IsHistory S.K S.k x →
          ∀ n < S.k, 𝔇.IsStepNumbers (S.parameterSystem x).coupling n := by
  have hρ : 0 < C.A₁ / C.A₀ := div_pos C.A₁_pos C.A₀_pos
  filter_upwards [C.eventually_cascadeThreshold_ref (Q.eventually_isSmallThreshold G hrG.pos
      (zero_lt_one.trans K.one_lt_L) C.κs (C.A₁ / C.A₀)),
    (eventually_le_R 50).atConstants C,
    C.eventually_exp_mul_cascadeFactor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) Q.O.C₁₂_nonneg)
      (div_pos Q.O.δ₂_pos (by norm_num : (0 : ℝ) < 4)) hρ,
    C.eventually_exp_mul_cascadeFactor_le (sq_nonneg Q.B.C₁₃) Q.O.δ₂_pos hρ]
    with γ hδ hR h₁₂ h₁₃ hγ S 𝔇 h𝔇 hnumbers x hx n hn
  have hx₂ := S.log_ref_le_two_mul_M₂_mul_R_succ hn
  refine h𝔇.isStepNumbers hQ hC hnumbers hn (inv_pos.2 (Real.sqrt_pos.2 (hx.pos hn.le)))
    (hδ hγ S n) (by exact_mod_cast hR hγ S (n + 1)) ?_ ?_
  · rw [OldTestsConstants.tailBound_eq_mul_exp_neg_mul, ← mul_assoc]
    exact h₁₂ hγ S n _ hx₂
  · rw [mul_assoc Q.O.δ₂]
    exact h₁₃ hγ S n _ hx₂

end WilsonLoop

end CoreLean
