module

public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.StepLocalTerms
public import CoreLean.WilsonLoop.Core.StepActionChangeTaylor
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.TaylorIntegralDependsOn
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorTwoOfIsBigO

/-!
# The local remainder of the action in the setting of a step — `lem:remainder-local`

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`),
the part `𝐏_g` of the remainder of the fluctuation (`DomainSeq.stepActionRemainder`) is a sum of
local terms (`lem:remainder-local`(i)–(iii), (v)), and is bounded by the cube of the field.

## Main statements

* `DomainSeq.exists_sum_eq_neg_action_expMul`: the construction of the local functions `F_Y` of
  the action at `e^{ia₀𝓗(B')}U_{n+1}` and of the gauge fixing (the proof of
  `lem:remainder-local`), from the terms of the cubes and of the gauge fixing
  (`DomainSeq.exists_stepCubeTerms`, `DomainSeq.exists_stepGaugeFixing_eq_sum`,
  `Core/StepLocalTerms.lean`, stated, not proved) by `eq:parameter-localisation`
  (`ParamExp.IsLocalisedFamily`) and the bound of the proof of (iii).
* `DomainSeq.exists_stepActionRemainder_eq_sum_sub_taylor`: `lem:remainder-local`(i), (ii) and
  the construction of `𝐕_g` in its proof, `𝐏_g(1; A) = Σ_Y (F_Y(A) - T₂F_Y(A))` with functions
  `F_Y` holomorphic on a polydisc, local and bounded: from the former, from
  `𝐏_g(1; A) = O(‖A‖_∞³)` (`DomainSeq.isBigO_stepActionRemainder_one`,
  `Core/StepActionChangeAnalytic.lean`) and from `prop:action-fluctuation`
  (`DomainSeq.exists_isStepMoveField`), by the Taylor polynomial of degree two of an expansion on
  the real fields (`ContDiffAt.taylor_two_eq_of_isBigO`).
* `DomainSeq.exists_stepActionRemainder_eq_sum_quadratic`: `lem:remainder-local`(i), (ii), (iii),
  (v) at real `A` and `g = 1`, `𝐏_g(1; A) = Σ_Y ½ ⟨A, 𝒬(Y; A) A⟩` with symmetric kernels
  `𝒬(Y; ·)` which read the field in `Y` only and satisfy `eq:remainder-local-bounds`, from the
  former by Taylor's formula and Cauchy's estimates.
* `DomainSeq.exists_abs_stepActionRemainder_one_le`: a consequence of `lem:remainder-local`(i),
  (iii), (v) with `eq:domain-sum`, at `g = 1`: `|𝐏_g(1; A)| ≤ C_V ‖A‖_∞ Σ_b |A(b)|²` for
  `‖A‖_∞ ≤ r₀`; `DomainSeq.exists_abs_stepActionRemainder_le` at every `g > 0`.

## Implementation notes

* **The bound.**  `exists_abs_stepActionRemainder_one_le` is the consequence of
  `lem:remainder-local` which the Core uses at the background (the proof of
  `lem:deviation-test-action`): the summed bound for real `A`.  It is proved from the local
  terms (`exists_stepActionRemainder_eq_sum_quadratic`) by the sum of local
  quadratic forms (`FluctuationGeometry.IsCoreGeometry.norm_sum_quadratic_le`,
  `Core/LocalQuadraticSum.lean`), at `κ₁ = κ_c + 3`.  The local terms are proved from the local
  functions `F_Y` of `exists_stepActionRemainder_eq_sum_sub_taylor` by Taylor's
  formula and Cauchy's estimates.  The local terms are not a
  bridge to upstream's `WalkFamilies.remainder_local` (`RemLocalWrap.lean`): that lemma is
  conditional, on `prop:parameter-field` (`PFConclusions`), on the expansion
  `eq:fluctuation-weight` itself (`hreal`), on `hgood`, on the admissibility of the background and
  on the walk expansions, none of which is proved in the setting of a step.
* **Lemma (i).**  `prop:action-fluctuation` gives `A(U_n(e^{iB'}V^{(n)})) = A(e^{ia₀𝓗(B')}U_{n+1})`,
  so that on the real fields `𝐏_g(1; A) = ½ ⟨A, C^*Δ^{(n)}C A⟩ + Σ_Y F_Y(A)`; since `𝐏_g(1; ·)`
  vanishes to the third order, the Taylor polynomial of degree two of `Σ_Y F_Y` at `0` is
  `-½ ⟨A, C^*Δ^{(n)}C A⟩` on the real fields, and (i) follows.
* **The old sequence.**  `A(U_n(V^{(n)})) = A(U_{n+1})`, which the bound asserts at `A = 0`, is
  `thm:minimiser`(ii) for the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` (the remark after
  `def:step-setting`); the bound takes the minimal orbit of the old sequence (`D.truncate n`) as a
  hypothesis, which `DomainSeq.IsStepSetting` (the new sequence) does not provide.
* **The rule.**  The bound is stated for the mean rule of the Core (`def:transports`), the rule of
  the torus and of the tests.

## References

* Core, `def:step-setting`, `def:fluctuation-remainder`, `eq:fluctuation-weight`,
  `lem:remainder-local`, `eq:remainder-local-bounds`, `eq:domain-sum`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator Topology

open Asymptotics

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

/-! ### The bound of `lem:remainder-local` -/

section Bound

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The arithmetic of the bound of the cubes in the proof of `lem:remainder-local`(iii): for
`a ≥ 0`, `y e^{-(κ₁ - 1)(y - a)} ≤ e^{a κ₁} e^{-(κ₁ - 2) y}`, from `y e^{-y} ≤ 1`. -/
private theorem mul_exp_neg_sub_le (y : ℝ) {a κ₁ : ℝ} (ha : 0 ≤ a) :
    y * Real.exp (-(κ₁ - 1) * (y - a)) ≤ Real.exp (a * κ₁) * Real.exp (-((κ₁ - 2) * y)) := by
  have hy : y * Real.exp (-y) ≤ 1 := by
    calc y * Real.exp (-y) ≤ Real.exp y * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
            (Real.add_one_le_exp y)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc y * Real.exp (-(κ₁ - 1) * (y - a)) =
        y * Real.exp (-y) * (Real.exp (a * (κ₁ - 1)) * Real.exp (-((κ₁ - 2) * y))) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ 1 * (Real.exp (a * κ₁) * Real.exp (-((κ₁ - 2) * y))) := by
        gcongr
        nlinarith
    _ = _ := one_mul _

/-- **The local functions `F_Y` of the action and the gauge fixing at the moved background**
(Core, the construction of `𝐕_g` in the proof of `lem:remainder-local`, with
`prop:parameter-field`, `eq:parameter-localisation` and the walk expansions): for a connected `G`
and `L ≥ 28` there is a block size `M_*(κ₁)` for each `κ₁ ≥ 1` such that for the logarithm radius
`r_G`, the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` and every radius `a₈ > 0` of the moves
there are numbers `c_rl > 0` and `C_F ≥ 0` with the following property, for every `κ₁ ≥ 1` and
every block size `M = L^e ≥ M_*(κ₁)`, with a bound `ε₀ > 0` on `ε₁`.  In the setting of a step of
the order `n` with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, and for the mean
rule, let `𝓗` be a field of the moves at `U_{n+1}` on the polydisc `‖B'‖_∞ < a₈`
(`IsStepMoveField`, `prop:action-fluctuation`).  Then there are functions `F_Y` of the
`𝔤^c`-valued functions on `𝖻^*(𝒪)`, for `Y ∈ 𝐃_n`, local, holomorphic on the polydisc
`‖A‖_∞ < r_* = c_rl e^{-128 κ₁}` and bounded there by `C_F e^{256 κ₁} M⁴ e^{-(κ₁ - 2) #(Y)}`, such
that for real `A` with `‖A‖_∞ < r_*` the move `B'(A)` lies in the polydisc and
`Σ_Y F_Y(A) = -[A(e^{ia₀𝓗(B'(A))}U_{n+1}) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})]`.

In the Core, `F_Y = -(Σ_{□ : Y_c(□) ⊂ Y} f_{□,Y} + Σ_{y : Y_y = Y} G_y)`: the action of
`e^{ia₀𝓗}U_{n+1}` is a sum over the cubes `□` of the step of functions of the field with the
parameters of `prop:parameter-field`, localised by `eq:parameter-localisation` to the domains
`Y_c(□)` (the terms `f_{□,Y}`), and the gauge fixing a sum over the blocks `y` of `Γ_{n+1}` (the
terms `G_y`).  The bound is the one of the proof of `lem:remainder-local`(iii).

The proof assembles the terms of the cubes (`exists_stepCubeTerms`) and of the gauge fixing
(`exists_stepGaugeFixing_eq_sum`): `F_Y` is minus the sum of the localised term of `Y` of the
cubes (`ParamExp.localisedTerm`), read at the field restricted to the bonds in `Y`, and of the term
of `Y` of the gauge fixing.  The cubes sum to `A(e^{ia₀𝓗}U_{n+1}) - A(U_{n+1})` by
`eq:parameter-localisation` (`ParamExp.IsLocalisedFamily.sum_localisedTerm_connected`) and
`eq:cube-partition` (`DirectAction.phiBox_sum`).

The configuration `e^{ia₀𝓗(B')}U_{n+1}` is `CoreLean.expMul`, the move of a configuration by a
`1`-form with values in `𝔤^c`.  The left side reads `𝓗` at real moves only, where
`A(e^{ia₀𝓗(B')}U_{n+1})` is the least action of the old sequence for the moved data
(`IsStepMoveField.action_orderBackground_eq`): it is the same for every field of the moves.  The
departures from the Core's statement are those of `exists_stepActionRemainder_eq_sum_sub_taylor`.
-/
theorem exists_sum_eq_neg_action_expMul [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v →
      ∀ a₈ > (0 : ℝ), ∃ crl > (0 : ℝ), ∃ CF ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ,
      Mstar κ₁ ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ {B₆ δ : ℝ} {𝓗}, D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
          (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V) a₈ B₆ δ 𝓗 →
        ∃ F : Cubes.domains (S.grid (e + n) (by omega)).num →
            ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ,
          (∀ Y, DependsOn (F Y) ((D.stepFluctGeometry n hn).bondsIn Y : Set _)) ∧
          (∀ Y, AnalyticOnNhd ℂ (F Y) (Metric.ball 0 (crl * Real.exp (-(128 * κ₁))))) ∧
          (∀ Y, ∀ A ∈ Metric.ball 0 (crl * Real.exp (-(128 * κ₁))), ‖F Y A‖ ≤
            CF * Real.exp (256 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 *
              Real.exp (-((κ₁ - 2) * #(Y : Finset (S.grid (e + n) (by omega)).Idx)))) ∧
          (∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < crl * Real.exp (-(128 * κ₁)) →
            (fun c ↦ LieSpace.toLieC hG
                (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A c)) ∈
              Metric.ball 0 a₈ ∧
            ∑ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
                F Y (fun b ↦ LieSpace.toLieC hG (A b)) =
              -(((CoreLean.action (CoreLean.expMul (S.spacing 0 : ℂ)
                  (𝓗 fun c ↦ LieSpace.toLieC hG
                    (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A c))
                  (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V))).re -
                (CoreLean.action (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v
                  V)).re +
                D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℝ) :
                ℂ)) := by
  obtain ⟨M₁, h₁⟩ := exists_stepCubeTerms hG hL
  obtain ⟨M₃, h₃⟩ := exists_stepGaugeFixing_eq_sum hG hL
  refine ⟨fun κ₁ ↦ max (M₁ κ₁) M₃, fun {r} hr a₀v a₁v B₃ ha₁ a₈ ha₈ ↦ ?_⟩
  obtain ⟨c₁, hc₁, C₁, hC₁, h₁⟩ := h₁ hr a₀v a₁v B₃ ha₁ a₈ ha₈
  obtain ⟨c₃, hc₃, C₃, hC₃, h₃⟩ := h₃ hr a₀v a₁v B₃ ha₁
  refine ⟨min c₁ c₃, lt_min hc₁ hc₃, 2 ^ 4 * C₁ + C₃, by positivity, fun κ₁ hκ e he ↦ ?_⟩
  obtain ⟨ε₁₀, hε₁₀, h₁⟩ := h₁ κ₁ hκ e ((le_max_left _ _).trans he)
  obtain ⟨ε₃₀, hε₃₀, h₃⟩ := h₃ e ((le_max_right _ _).trans he)
  refine ⟨min ε₁₀ ε₃₀, lt_min hε₁₀ hε₃₀, fun {S} hSL {he'} {R} _ {D} {n} hn {V} {ε₁} hset hmin hε
    {B₆} {δ} {𝓗} h𝓗 ↦ ?_⟩
  classical
  obtain ⟨K, _, ζ, Yc, f, hζ, hconn, hcard, hcount, hfam, hbd, hloc, hreal⟩ :=
    h₁ hSL hn (hset.mono_blockSize (le_max_left _ _)) hmin (hε.trans (min_le_left _ _)) h𝓗
  obtain ⟨GY, hGdep, hGan, hGbd, hGsupp, hGsum⟩ :=
    h₃ hSL hn (hset.mono_blockSize (le_max_right _ _)) (hε.trans (min_le_right _ _))
  have hρ₁ : min c₁ c₃ * Real.exp (-(128 * κ₁)) ≤ c₁ * Real.exp (-(128 * κ₁)) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
  have hρ₃ : min c₁ c₃ * Real.exp (-(128 * κ₁)) ≤ c₃ :=
    (mul_le_of_le_one_right (le_min hc₁.le hc₃.le)
      (Real.exp_le_one_iff.2 (by linarith))).trans (min_le_right _ _)
  have hr₁ : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 (by linarith)
  -- the restriction of a field to the bonds in a union of cubes
  let res (Y : Finset (S.grid (e + n) (by omega)).Idx) :
      ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) →L[ℂ]
        ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) :=
    ContinuousLinearMap.pi fun b ↦
      if b ∈ (D.stepFluctGeometry n hn).bondsIn Y then ContinuousLinearMap.proj b else 0
  have hres_apply (Y A b) : res Y A b =
      if b ∈ (D.stepFluctGeometry n hn).bondsIn Y then A b else 0 := by
    simp only [res, ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  have hres_ball (Y) {ρ : ℝ} {A} (hA : A ∈ Metric.ball 0 ρ) : res Y A ∈ Metric.ball 0 ρ := by
    rw [mem_ball_zero_iff] at hA ⊢
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun b ↦ ?_) hA
    rw [hres_apply]
    split_ifs
    exacts [norm_le_pi_norm A b, by simp]
  refine ⟨fun Y A ↦ -(ParamExp.localisedTerm (wallGraph _) Yc f Y (res Y A) + GY Y A),
    fun Y A A' h ↦ ?_, fun Y ↦ ?_, fun Y A hA ↦ ?_, fun A hA ↦ ?_⟩
  · -- the locality
    have : res Y A = res Y A' := funext fun b ↦ by
      rw [hres_apply, hres_apply]
      split_ifs with hb
      exacts [h b hb, rfl]
    simp only [this, hGdep Y h]
  · -- the holomorphy
    exact (((hfam.analyticOnNhd_localisedTerm Metric.isOpen_ball hr₁ Y).comp
      ((res Y).analyticOnNhd _) fun A hA ↦ Metric.ball_subset_ball hρ₁ (hres_ball Y hA)).add
      ((hGan Y).mono (Metric.ball_subset_ball hρ₃))).neg
  · -- the bound
    obtain ⟨Y, hYd⟩ := Y
    have hA₁ := Metric.ball_subset_ball hρ₁ (hres_ball Y hA)
    have hcube := hfam.norm_localisedTerm_le hκ hA₁ (C := fun _ ↦ C₁ * ((L ^ e : ℕ) : ℝ) ^ 4)
      (fun k s hs ↦ hbd k _ hA₁ s hs) Y
    have hterm (k) (_ : k ∈ ({k | Yc k ⊆ Y} : Finset K)) :
        C₁ * ((L ^ e : ℕ) : ℝ) ^ 4 * Real.exp (-(κ₁ - 1) * #(Y \ Yc k)) ≤
          C₁ * ((L ^ e : ℕ) : ℝ) ^ 4 * Real.exp (-(κ₁ - 1) * (#Y - 4 ^ 4)) := by
      have hc : (#Y : ℝ) ≤ #(Y \ Yc k) + 4 ^ 4 := by
        exact_mod_cast (card_le_card_sdiff_add_card).trans (by gcongr; exact hcard k)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      nlinarith
    have hsum := (sum_le_card_nsmul _ _ _ hterm).trans
      (nsmul_le_nsmul_left (by positivity) (hcount Y))
    have hY := mul_exp_neg_sub_le (#Y : ℝ)
      (a := 4 ^ 4) (κ₁ := κ₁) (by positivity)
    have hgauge : ‖GY ⟨Y, hYd⟩ A‖ ≤ C₃ * Real.exp (256 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 *
        Real.exp (-((κ₁ - 2) * #Y)) := by
      by_cases h16 : 2 ^ 4 < #Y
      · rw [hGsupp ⟨Y, hYd⟩ h16]
        simp only [Pi.zero_apply, norm_zero]
        positivity
      · have h1 : (1 : ℝ) ≤ Real.exp (256 * κ₁) *
            Real.exp (-((κ₁ - 2) * #Y)) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have : (#Y : ℝ) ≤ 2 ^ 4 := by
            exact_mod_cast not_lt.1 h16
          nlinarith
        calc ‖GY ⟨Y, hYd⟩ A‖ ≤ C₃ * ((L ^ e : ℕ) : ℝ) ^ 4 :=
              hGbd ⟨Y, hYd⟩ A (Metric.ball_subset_ball hρ₃ hA)
          _ ≤ C₃ * ((L ^ e : ℕ) : ℝ) ^ 4 * (Real.exp (256 * κ₁) *
              Real.exp (-((κ₁ - 2) * #Y))) :=
            le_mul_of_one_le_right (by positivity) h1
          _ = _ := by ring
    have hcubes : ‖ParamExp.localisedTerm (wallGraph _) Yc f Y (res Y A)‖ ≤
        2 ^ 4 * C₁ * Real.exp (256 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 *
          Real.exp (-((κ₁ - 2) * #Y)) := by
      refine (hcube.trans hsum).trans ?_
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hY' := mul_le_mul_of_nonneg_left hY
        (by positivity : (0 : ℝ) ≤ 2 ^ 4 * C₁ * ((L ^ e : ℕ) : ℝ) ^ 4)
      norm_num at hY' ⊢
      linarith
    rw [norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add hcubes hgauge).trans_eq ?_)
    ring
  · -- the identity at real fields
    have hA₁ := Metric.ball_subset_ball hρ₁
      (show (fun b ↦ LieSpace.toLieC hG (A b)) ∈ Metric.ball 0 (min c₁ c₃ *
        Real.exp (-(128 * κ₁))) by rwa [mem_ball_zero_iff, norm_toLieC_comp_eq_norm_lieForm])
    obtain ⟨hmove, hf1⟩ := hreal A (hA.trans_le hρ₁)
    refine ⟨hmove, ?_⟩
    obtain ⟨hH, -, -⟩ := h𝓗.isMinimal _ hmove
    have him (U : Config N S.size) (hU : U.IsGaugeField) : (CoreLean.action U).im = 0 := by
      simpa using im_weightedAction_eq_zero 1 hU
    have hU := GField.isGaugeField_toConfig
      (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V)
    have hmoved : (CoreLean.expMul (S.spacing 0 : ℂ)
        (𝓗 fun c ↦ LieSpace.toLieC hG
          (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A c))
        (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v
          V).toConfig).IsGaugeField := by
      rw [← GField.toConfig_move_smul _ hH]
      exact GField.isGaugeField_toConfig _
    rw [sum_neg_distrib, sum_add_distrib, hGsum A (hA.trans_le hρ₃)]
    rw [show ∑ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
        ParamExp.localisedTerm (wallGraph _) Yc f Y (res Y fun b ↦ LieSpace.toLieC hG (A b)) =
        ∑ Y ∈ Cubes.domains (S.grid (e + n) (by omega)).num,
          ParamExp.localisedTerm (wallGraph _) Yc f Y fun b ↦ LieSpace.toLieC hG (A b) from
      (sum_coe_sort _ fun Y ↦ ParamExp.localisedTerm (wallGraph _) Yc f Y
        (res Y fun b ↦ LieSpace.toLieC hG (A b))).trans
      (sum_congr rfl fun Y _ ↦ hfam.localisedTerm_congr hr₁ (hres_ball Y hA₁) hA₁
        fun k hk s hs ↦ hloc k Y hk _ (hres_ball Y hA₁) _ hA₁
          (fun b hb ↦ by simp only [hres_apply, hb, ↓reduceIte]) s hs)]
    rw [Cubes.domains, show (∑ Y with Cubes.IsConn Y, ParamExp.localisedTerm (wallGraph _) Yc f Y
      fun b ↦ LieSpace.toLieC hG (A b)) = _ from hfam.sum_localisedTerm_connected hr₁ hconn hA₁]
    simp only [hf1]
    rw [DirectAction.phiBox_sum univ ζ hζ]
    congr 1
    apply Complex.ext <;> simp [him _ hU, him _ hmoved, stepBackground]

/-- **The remainder of the action and the gauge fixing as a sum of local remainders of order
three** (Core, `lem:remainder-local`(i), (ii) and the construction of `𝐕_g` in its proof, at real
`A` and `g = 1`, at the background `(U_{n+1}, 0, 0, J(U_{n+1}))`): for a connected `G` and
`L ≥ 28` there is a block size `M_*(κ₁)` for each parameter `κ₁ ≥ 1` of `def:block-size`, and for
the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` numbers
`c_rl > 0` and `C_F ≥ 0` such that, for every `κ₁ ≥ 1` and every block size `M = L^e ≥ M_*(κ₁)`,
there is a bound `ε₀ > 0` on `ε₁` (`eq:background-admissible`) with the following property.  In
the setting of a step of the order `n` (`DomainSeq.IsStepSetting`) with `ε₁ ≤ ε₀`, in which
`thm:minimiser` holds for the old sequence, and for the mean rule, there are functions `F_Y` of the
`𝔤^c`-valued functions `A` on `𝖻^*(𝒪)`, for the domains `Y ∈ 𝐃_n`, such that, with
`r_* = c_rl e^{-128 κ₁}`:
* (ii) `F_Y` depends on the values of `A` at the bonds in `Y` only (`DependsOn`);
* (ii) `F_Y` is holomorphic on the polydisc `‖A‖_∞ < r_*` (`AnalyticOnNhd ℂ` on the ball of the
  supremum norm);
* `|F_Y(A)| ≤ C_F e^{256 κ₁} M⁴ e^{-(κ₁ - 2) #(Y)}` there;
* (i) for real `A` with `‖A‖_∞ < r_*`, `𝐏_g(1; A) = Σ_Y (F_Y(A) - T₂F_Y(A))`, with the Taylor
  polynomial `T₂F_Y(A) = F_Y(0) + DF_Y(0) A + ½ D²F_Y(0)(A, A)` of the degree `2` at `0`.

The proof: the local functions of the action at `e^{ia₀𝓗(B'(A))}U_{n+1}` and of the gauge fixing
(`exists_sum_eq_neg_action_expMul`), for the field `𝓗` of the moves of `prop:action-fluctuation`
(`exists_isStepMoveField`), sum to `𝐏_g(1; A) - ½ ⟨A, C^*Δ^{(n)}C A⟩`
(`IsStepMoveField.action_orderBackground_eq`); with `𝐏_g(1; A) = O(‖A‖_∞³)`
(`isBigO_stepActionRemainder_one`) the Taylor polynomial of degree two of `Σ_Y F_Y` is
`-½ ⟨A, C^*Δ^{(n)}C A⟩` on the real fields (`ContDiffAt.taylor_two_eq_of_isBigO`).

In the Core, `F_Y = -(Σ_{□ : Y_c(□) ⊂ Y} f_{□,Y} + Σ_{y : Y_y = Y} G_y)`, the terms of the cubes
of the step (the action as a sum over the cubes, with the parameters of `prop:parameter-field` and
`eq:parameter-localisation`) and of the blocks of the gauge fixing, and
`𝐕_g(Y; A) = F_Y(A) - T₂F_Y(A)`; (i) is `Σ_Y 𝐕_g(Y) = E_g - T₂E_g = 𝐏_g` of the proof of (i).
The bound of `F_Y` is the one of the proof of (iii): `C' M⁴ e^{-(κ₁ - 1)(#(Y) - 4⁴)}` for each of
the at most `2⁴ #(Y)` cubes, with `#(Y) e^{-#(Y)} ≤ 1`, and `C L⁴ r_*²` for each of the at most
`C M⁴ #(Y)` blocks, which occur for `#(Y) ≤ 2⁴` only.  The rest of the proof of (iii), Cauchy's
estimates and Taylor's formula, is proved: `exists_stepActionRemainder_eq_sum_quadratic`.

The departures from the Core's statement:
* **At the background only**: the functions are those at the quadruple
  `(U_{n+1}, 0, 0, J(U_{n+1}))`; the holomorphy of (ii) in the quadruple is not stated.
* **The identity at real `A` only**: `F_Y` is holomorphic in the complex field, but (i) is stated
  for real `A`, at `g = 1` (the Core extends it to the polydisc by `lem:real-points`(i)).
* No gauge covariance and no support condition of (ii); constants which may depend on `r_G` and on
  the numbers of `thm:minimiser`, as in `exists_stepActionRemainder_eq_sum_quadratic`.
* `F_Y` is a total function of the `𝔤^c`-valued functions on all of `𝖻^*(𝒪)`, local by `DependsOn`
  (the Core's function of the values in `Y`, extended to the other bonds by locality). -/
theorem exists_stepActionRemainder_eq_sum_sub_taylor [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v →
      0 < a₁v →
      ∃ crl > (0 : ℝ), ∃ CF ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ, Mstar κ₁ ≤ L ^ e →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∃ F : Cubes.domains (S.grid (e + n) (by omega)).num →
            ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → ℂ,
          (∀ Y, DependsOn (F Y) ((D.stepFluctGeometry n hn).bondsIn Y : Set _)) ∧
          (∀ Y, AnalyticOnNhd ℂ (F Y) (Metric.ball 0 (crl * Real.exp (-(128 * κ₁))))) ∧
          (∀ Y, ∀ A ∈ Metric.ball 0 (crl * Real.exp (-(128 * κ₁))), ‖F Y A‖ ≤
            CF * Real.exp (256 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 *
              Real.exp (-((κ₁ - 2) * #(Y : Finset (S.grid (e + n) (by omega)).Idx)))) ∧
          (∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < crl * Real.exp (-(128 * κ₁)) →
            ((D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℝ) :
                ℂ) =
              ∑ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
                (F Y (fun b ↦ LieSpace.toLieC hG (A b)) - F Y 0 -
                  fderiv ℂ (F Y) 0 (fun b ↦ LieSpace.toLieC hG (A b)) -
                  (2 : ℝ)⁻¹ • fderiv ℂ (fderiv ℂ (F Y)) 0 (fun b ↦ LieSpace.toLieC hG (A b))
                    (fun b ↦ LieSpace.toLieC hG (A b)))) := by
  obtain ⟨Mc, B₆, -, δ, -, hP⟩ := exists_isStepMoveField hG hL
  obtain ⟨MF, hF⟩ := exists_sum_eq_neg_action_expMul hG hL
  obtain ⟨Mb, hb⟩ := isBigO_stepActionRemainder_one hG hL
  refine ⟨fun κ₁ ↦ max (max Mc Mb) (max (MF κ₁) L), fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨a₈, ha₈, ε₀P, hε₀P, hP⟩ := hP hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨ε₀b, hε₀b, hb⟩ := hb hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨crl, hcrl, CF, hCF, hF⟩ := hF hr a₀v a₁v B₃ ha₁ a₈ ha₈
  refine ⟨crl, hcrl, CF, hCF, fun κ₁ hκ₁ e hMe ↦ ?_⟩
  obtain ⟨ε₀F, hε₀F, hF⟩ := hF κ₁ hκ₁ e ((le_max_left _ _).trans ((le_max_right _ _).trans hMe))
  refine ⟨min (min ε₀P ε₀b) (min ε₀F a₁v), lt_min (lt_min hε₀P hε₀b) (lt_min hε₀F ha₁),
    fun {S} hSL {he} {R} _ {D} {n} hn {V} {ε₁} hset hold hε ↦ ?_⟩
  have hMc : Mc ≤ max (max Mc Mb) (max (MF κ₁) L) := (le_max_left _ _).trans (le_max_left _ _)
  have hMb : Mb ≤ max (max Mc Mb) (max (MF κ₁) L) := (le_max_right _ _).trans (le_max_left _ _)
  have hMF : MF κ₁ ≤ max (max Mc Mb) (max (MF κ₁) L) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hLM : S.L ≤ max (max Mc Mb) (max (MF κ₁) L) :=
    hSL ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hε₁a : ε₁ ≤ a₁v := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the field of the moves at `U_{n+1}` (`prop:action-fluctuation`)
  obtain ⟨𝓗, h𝓗⟩ := hP hSL hn (hset.mono_blockSize hMc) hold
    (hε.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hset.isMinimal_stepBackgroundField hLM hε₁a (TransportRule.mean S hr hG))
  -- the local functions of the action at the moved background
  obtain ⟨F, hdep, han, hbd, hid⟩ := hF hSL hn (hset.mono_blockSize hMF) hold
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) h𝓗
  refine ⟨F, hdep, han, hbd, fun A hA ↦ ?_⟩
  set ρ := crl * Real.exp (-(128 * κ₁))
  set ι : D.StepFluct hG n hn →ₗ[ℝ] (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG :=
    LinearMap.pi fun b ↦ (LieSpace.toLieC hG).toLinearMap ∘ₗ LinearMap.proj b
  have hι (A : D.StepFluct hG n hn) : ι A = fun b ↦ LieSpace.toLieC hG (A b) := rfl
  set Ftot := fun z ↦ ∑ Y, F Y z
  have hρ : 0 < ρ := by positivity
  -- `𝐏_g(1; A) = ½ ⟨A, C^*Δ^{(n)}C A⟩ + Σ_Y F_Y(A)` on the polydisc
  have key : ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < ρ →
      ((D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℝ) : ℂ) =
        ((D.stepGaussForm hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V A / 2 : ℝ) : ℂ) +
          Ftot (ι A) := by
    intro A hA
    obtain ⟨hmem, hsum⟩ := hid A hA
    have hact := h𝓗.action_orderBackground_eq (hset.two_mul_L_le hLM) hold
      (TransportRule.mean S hr hG) hmem
    rw [← stepOldBackground_eq_orderBackground] at hact
    rw [stepActionRemainder, hact, one_pow, inv_one, one_mul]
    simp only [Ftot, hι, hsum, stepBackground]
    push_cast
    ring
  -- `𝐏_g(1; ·)` vanishes to the third order, hence so does `Σ_Y F_Y - (-½ ⟨·, C^*Δ^{(n)}C ·⟩)`
  set q : D.StepFluct hG n hn → ℂ := fun A ↦
    ((-(D.stepGaussForm hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V A / 2) : ℝ) : ℂ)
  have hq (t : ℝ) (A : D.StepFluct hG n hn) : q (t • A) = t ^ 2 • q A := by
    simp only [q, QuadraticMap.map_smul, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have hO : (fun A ↦ Ftot (ι A) - q A) =O[𝓝 0] fun A ↦ ‖A‖ ^ 3 := by
    have hb' := hb hSL hn (hset.mono_blockSize hMb) hold
      (hε.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hbC : (fun A : D.StepFluct hG n hn ↦
        ((D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℝ) :
          ℂ)) =O[𝓝 0]
          fun A ↦ ‖A‖ ^ 3 :=
      IsBigO.of_norm_left (by simpa only [Complex.norm_real] using hb'.norm_left)
    refine hbC.congr' ?_ Filter.EventuallyEq.rfl
    have hc : Continuous fun A : D.StepFluct hG n hn ↦ ‖lieForm hG _ A‖ :=
      (LinearMap.continuous_of_finiteDimensional _).norm
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)]
      with A hA
    rw [key A hA]
    simp only [q]
    push_cast
    ring
  -- the Taylor polynomial of degree two of `Σ_Y F_Y` is `-½ ⟨A, C^*Δ^{(n)}C A⟩` on the real fields
  have hFY (Y) : ContDiffAt ℂ 2 (F Y) 0 :=
    (han Y 0 (Metric.mem_ball_self hρ)).contDiffAt
  have hT := ContDiffAt.taylor_two_eq_of_isBigO (ContDiffAt.sum fun Y _ ↦ hFY Y) ι hq hO A
  rw [fderiv_fun_sum fun Y _ ↦ (hFY Y).differentiableAt (by norm_num),
    fderiv_fderiv_fun_sum_apply fun Y _ ↦ hFY Y] at hT
  rw [key A hA]
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, sum_apply] at hT ⊢
  simp only [Ftot, hι, q] at hT ⊢
  push_cast at hT ⊢
  linear_combination hT

/-- **The remainder of the action and the gauge fixing as a sum of local quadratic forms** (Core,
`lem:remainder-local`(i), (ii), (iii), (v) for real `A`, at `g = 1` and the background
`(U_{n+1}, 0, 0, J(U_{n+1}))`, with the identity `Σ_Y 𝐕_g(Y; A) = E_g - T₂E_g` of the proof of
(i)): for a connected `G` and `L ≥ 28` there is a block size `M_*(κ₁)` for each parameter `κ₁ ≥ 1`
of `def:block-size`, depending on `L` and `G` only, and for the logarithm radius `r_G` and the
numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` numbers `c_rl > 0` and `C_rl ≥ 0` such that, for
every `κ₁ ≥ 1` and every block size `M = L^e ≥ M_*(κ₁)`, there is a bound `ε₀ > 0` on `ε₁`
(`eq:background-admissible`) with the following property.  In the setting of a step of the order
`n` (`DomainSeq.IsStepSetting`) with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence
(the remark after `def:step-setting`), and for the mean rule, there are kernels `𝒬(Y; A)(b, b')`,
for the domains `Y ∈ 𝐃_n` (the connected unions of cubes of `π_n`, `DomainSeq.stepFluctGeometry`),
the `𝔤`-valued functions `A` on `𝖻^*(𝒪)` and the bonds `b, b'` of `𝖻^*(𝒪)`, such that, with
`r_* = c_rl e^{-128 κ₁}`:
* (ii) `𝒬(Y; A)` depends on the values of `A` at the bonds in `Y` only (`DependsOn`);
* (iii) `𝒬(Y; A)` is symmetric, `𝒬(Y; A)(b, b')(X, X') = 𝒬(Y; A)(b', b)(X', X)`;
* (iii) for `‖A‖_∞ ≤ ½ r_*`,
  `‖𝒬(Y; A)(b, b')(X, X')‖ ≤ C_rl e^{640 κ₁} M⁴ ‖A‖_∞ e^{-(κ₁ - 2) #(Y)} ‖X‖ ‖X'‖`
  (`eq:remainder-local-bounds`), so that `𝒬(Y; 0) = 0`;
* (i) for `‖A‖_∞ < r_*`,
  `𝐏_g(1; A) = Σ_Y ½ ⟨A, 𝒬(Y; A) A⟩ = Σ_Y ½ Σ_{b, b' ∈ Y} 𝒬(Y; A)(b, b')(A(b), A(b'))`.

The kernels are chosen before `A`: they are the functions `𝒬(Y; ·)` of the Core, and the locality
makes the terms local.  The domains of (i) and (iii) are the Core's, `‖A‖_∞ < r_*` and
`‖A‖_∞ ≤ ½ r_*`; the norm is that of the field on all bonds, which by the locality gives the same
statement as the norm of its values in `Y`: the norm is the supremum norm of the extension by `0`,
so the field which is `A` on the bonds in `Y` and `0` elsewhere has the norm of `A` on `Y`.  A
bond is in `Y` if its two ends are (`FluctuationGeometry.bondsIn`).

The departures from the Core's statement:
* **The part of the action.**  `lem:remainder-local`(i) states
  `𝐏^{(n)} = Σ_Y (𝐕_g(Y; A) + 𝐕_J(Y; A))`; its proof shows `Σ_Y 𝐕_g(Y) = E_g - T₂E_g` and
  `Σ_Y 𝐕_J(Y) = E_J = log(𝒥/𝒥|_{A=0})` separately, and `E_g - T₂E_g` is `𝐏_g`
  (`stepActionRemainder`), since `T₂E_g = -½⟨A, C^*Δ^{(n)}CA⟩`.  This statement is the first of
  the two identities.
* **Weaker in what it keeps**: only real `A` and `g = 1` (no holomorphy, no complex `A`), no gauge
  covariance and no support condition of (ii), and the bound of an entry as a real bilinear map in
  the operator norm of `𝔤` (the Core's entries are complex linear maps paired by the normalised
  trace, `|tr X Z X'| ≤ ‖X‖ ‖Z‖ ‖X'‖`, as in `FluctuationData.IsData`).
* **The constants**: the Core's `c_rl`, `C_rl` depend on `L`, `G` and `β` only; here they may also
  depend on the logarithm radius and on the numbers of `thm:minimiser`, which the Core fixes with
  `G` and `L`.  `M_*(κ₁)` is some block size, not the least power of `L` of `def:block-size`.

The proof is the Core's proof of (iii), from the local functions `F_Y` with
`𝐕_g(Y; A) = F_Y(A) - T₂F_Y(A)` of `exists_stepActionRemainder_eq_sum_sub_taylor` (the open step:
the walk expansions and the field with parameters of `prop:parameter-field`): `𝒬(Y; A)` is the
remainder form `𝒬_{F_Y}(0, A)` of Taylor's formula (`quadraticRemainderForm`), its entries at
real values symmetrised (`LieSpace.symmEntry`); it reads the bonds in `Y` only, and its entries
vanish off `Y` (`taylor_remainder_two_eq_sum_quadraticRemainderForm_of_dependsOn`); Cauchy's
estimates (`AnalyticOnNhd.norm_quadraticRemainderForm_le`) give the bound with
`C_rl = 512/9 C_F / c_rl³`.  Upstream's `WalkFamilies.remainder_local` (`RemLocalWrap.lean`) proves
the lemma in its setting conditionally on the walk expansions and `prop:parameter-field` (see
`exists_abs_stepActionRemainder_one_le`). -/
theorem exists_stepActionRemainder_eq_sum_quadratic [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v →
      0 < a₁v →
      ∃ crl > (0 : ℝ), ∃ Crl ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ, Mstar κ₁ ≤ L ^ e →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∃ Q : Cubes.domains (S.grid (e + n) (by omega)).num → D.StepFluct hG n hn →
            (D.stepCoordinateSets n hn).starBonds → (D.stepCoordinateSets n hn).starBonds →
            LinearMap.BilinMap ℝ (LieSpace hG) ℂ,
          (∀ Y, DependsOn (Q Y) ((D.stepFluctGeometry n hn).bondsIn Y : Set _)) ∧
          (∀ Y A b b' X X', Q Y A b b' X X' = Q Y A b' b X' X) ∧
          (∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ ≤ crl * Real.exp (-(128 * κ₁)) / 2 →
            ∀ Y b b' X X', ‖Q Y A b b' X X'‖ ≤
              Crl * Real.exp (640 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 * ‖lieForm hG _ A‖ *
                Real.exp (-((κ₁ - 2) * #(Y : Finset (S.grid (e + n) (by omega)).Idx))) *
                ‖LieSpace.val X‖ * ‖LieSpace.val X'‖) ∧
          (∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < crl * Real.exp (-(128 * κ₁)) →
            ((D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A : ℝ) :
                ℂ) =
              ∑ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
                (1 / 2 : ℂ) * ∑ b ∈ (D.stepFluctGeometry n hn).bondsIn Y,
                  ∑ b' ∈ (D.stepFluctGeometry n hn).bondsIn Y, Q Y A b b' (A b) (A b')) := by
  obtain ⟨Mstar, h⟩ := exists_stepActionRemainder_eq_sum_sub_taylor (N := N) hG hL
  refine ⟨Mstar, fun hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨crl, hcrl, CF, hCF, h⟩ := h hr a₀v a₁v B₃ ha₀ ha₁
  refine ⟨crl, hcrl, 512 / 9 * CF / crl ^ 3, by positivity, fun κ₁ hκ₁ e hM ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := h κ₁ hκ₁ e hM
  refine ⟨ε₀, hε₀, fun {S} hS {he R} _ {D n} hn {V ε₁} hset hold hε ↦ ?_⟩
  obtain ⟨F, hloc, han, hbd, hsum⟩ := h hS hn hset hold hε
  set rs := crl * Real.exp (-(128 * κ₁)) with hrs
  have hrs0 : 0 < rs := by positivity
  -- the field `A` read as a `𝔤^c`-valued field, and the remainder form `𝒬_{F_Y}(0, A)`
  set ι : D.StepFluct hG n hn → (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG :=
    fun A b ↦ LieSpace.toLieC hG (A b) with hι
  set B := fun Y (A : D.StepFluct hG n hn) ↦ quadraticRemainderForm ℂ (F Y) 0 (ι A) with hB
  have hιA : ∀ A : D.StepFluct hG n hn, ‖ι A‖ = ‖lieForm hG _ A‖ :=
    norm_toLieC_comp_eq_norm_lieForm
  -- the kernel: the entries of `𝒬_{F_Y}(0, A)` at real values, symmetrised
  refine ⟨fun Y A ↦ LieSpace.symmEntry (B Y A), fun Y ↦ ?_,
    fun Y A b b' X X' ↦ LieSpace.symmEntry_apply_comm _ b b' X X', fun A hA Y b b' X X' ↦ ?_,
    fun A hA ↦ ?_⟩
  · -- (ii) the locality
    exact ((dependsOn_quadraticRemainderForm (𝕜 := ℂ) (hloc Y) 0).precomp
      fun _ ↦ LieSpace.toLieC hG).comp LieSpace.symmEntry
  · -- (iii) the bound, by Cauchy's estimates
    have hB : ‖B Y A‖ ≤ 512 / 9 * (CF * Real.exp (256 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 *
        Real.exp (-((κ₁ - 2) * #(Y : Finset (S.grid (e + n) (by omega)).Idx)))) *
          ‖lieForm hG _ A‖ / rs ^ 3 := by
      rw [← hιA]
      exact (han Y).norm_quadraticRemainderForm_le (hbd Y) (by rw [hιA]; exact hA)
    have hexp : Real.exp (640 * κ₁) * Real.exp (-(128 * κ₁)) ^ 3 = Real.exp (256 * κ₁) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    calc ‖LieSpace.symmEntry (B Y A) b b' X X'‖ ≤ ‖B Y A‖ * ‖LieSpace.val X‖ * ‖LieSpace.val X'‖ :=
          LieSpace.norm_symmEntry_apply_le _ b b' X X'
      _ ≤ 512 / 9 * (CF * Real.exp (256 * κ₁) * ((L ^ e : ℕ) : ℝ) ^ 4 *
          Real.exp (-((κ₁ - 2) * #(Y : Finset (S.grid (e + n) (by omega)).Idx)))) *
            ‖lieForm hG _ A‖ / rs ^ 3 * ‖LieSpace.val X‖ * ‖LieSpace.val X'‖ := by gcongr
      _ = _ := by
        rw [← hexp, hrs]
        field_simp
  · -- (i) the identity, by Taylor's formula
    rw [hsum A hA]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hT := taylor_remainder_two_eq_sum_quadraticRemainderForm_of_dependsOn (hloc Y) (x := 0)
      (h := ι A) fun t ht ↦ ((han Y) _ ?_).contDiffAt
    · rw [zero_add] at hT
      rw [hT, LieSpace.sum_sum_symmEntry_apply, Complex.real_smul,
        show (((2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 2 by norm_num]
      rfl
    · rw [zero_add, Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg ht.1, hιA]
      calc t * ‖lieForm hG _ A‖ ≤ 1 * ‖lieForm hG _ A‖ := by gcongr; exact ht.2
        _ < rs := by rw [one_mul]; exact hA

/-- **The remainder of the action and the gauge fixing at `g = 1`** (Core, a consequence of
`lem:remainder-local`(i), (iii), (v) with `eq:remainder-local-bounds` and `eq:domain-sum`, as the
proof of `lem:deviation-test-action` uses them): for a connected `G` and `L ≥ 28` (the Core's
standing assumptions, `sec:group`, `sec:small-field`) there is a bound `M_c` of the block size,
depending on `L` and `G` only (`def:block-size`), and for the numbers `a^v_0, a^v_1, B₃` of
`thm:minimiser` (with `a^v_1 > 0`, as in the Core), the logarithm radius `r_G` and the block size
`M = L^e ≥ M_c` numbers `C_V ≥ 0`, `ε₀ > 0` and `r₀ > 0`, such that in the setting of a step of
the order `n` (`DomainSeq.IsStepSetting`) with the regularity constant `ε₁ ≤ ε₀`, in which
`thm:minimiser` holds for the old sequence as well (its minimal orbit for `D.truncate n`; the
remark after `def:step-setting`), for the mean rule, and for every `𝔤`-valued `A` on `𝖻^*(𝒪)`
with `‖A‖_∞ ≤ r₀`, `|𝐏_g(1; A)| ≤ C_V ‖A‖_∞ Σ_b |A(b)|²`.  This is a consequence of
`lem:remainder-local`, not the lemma: it keeps the summed bound for real `A`, with no local terms
`𝐕_g(Y; A)`, no holomorphy and no complex `A`.

The Core's proof: by `lem:remainder-local`(i), (v) with `Λ = 𝒪`,
`𝐏_g(1; A) = Σ_Y 𝐕_g(Y; A) = Σ_Y ½ ⟨A, 𝒬(Y; A) A⟩` (`eq:remainder-local`, (iii)), the sum over the
connected unions `Y` of cubes of `π_n`; by `eq:remainder-local-bounds` a term `Y` is at most
`½ √N q_Y (Σ_{b ∈ Y} |A(b)|)² ≤ ½ √N q_Y · 8 M⁴ #(Y) Σ_{b ∈ Y} |A(b)|²` with
`q_Y = C_rl e^{640 κ₁} M⁴ ‖A‖_∞ e^{-(κ₁ - 2) #(Y)}`, and `eq:domain-sum` sums over `Y`;
`r₀ = ½ r_*`, and `ε₀` is the condition `eq:background-admissible` of (i).  At `A = 0` it says
`A(U_n(V^{(n)})) = A(U_{n+1})`, `thm:minimiser`(ii) for the old sequence.

Upstream's `WalkFamilies.remainder_local` (`RemLocalWrap.lean`; `RemSumLocal`, `RemVgIII`,
`RemBound`) is the lemma in upstream's setting of a step (`Lattices.SeqDom`, reached through
`DomainSeq.IsStepSetting.toStepData`), but conditional: it takes `prop:parameter-field`
(`PFConclusions`), the expansion `eq:fluctuation-weight` (`hreal`), `hgood`, the admissibility of
the background and the walk expansions as hypotheses, so that it does not give this statement by
a bridge.

The proof here: the local terms of `lem:remainder-local` at `κ₁ = κ_c + 3`
(`exists_stepActionRemainder_eq_sum_quadratic`), summed by
`FluctuationGeometry.IsCoreGeometry.norm_sum_quadratic_le` on the domains of the step
(`isCoreGeometry_stepFluctGeometry`, `eq:domain-sum` at the rate `κ₁ - 3 = κ_c`), with
`‖X‖_op ≤ √N ‖X‖` (`LieSpace.norm_val_le`): `C_V = 4 N c_dom C_rl e^{640 κ₁} M⁸` and
`r₀ = ½ r_*`. -/
theorem exists_abs_stepActionRemainder_one_le [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ) (e : ℕ), 0 < a₀v →
      0 < a₁v → Mc ≤ L ^ e →
      ∃ CV ≥ (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ ≤ r₀ →
          |D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A| ≤
            CV * ‖lieForm hG _ A‖ * fluctPairing _ (LieSpace hG) A A := by
  obtain ⟨Mstar, h⟩ := exists_stepActionRemainder_eq_sum_quadratic (N := N) hG hL
  -- the parameter `κ₁ = κ_c + 3`, for which `eq:domain-sum` applies at the rate `κ₁ - 3 = κ_c`
  refine ⟨Mstar (kappaC + 3), fun hr a₀v a₁v B₃ e ha₀ ha₁ hMc ↦ ?_⟩
  obtain ⟨crl, hcrl, Crl, hCrl, h⟩ := h hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨ε₀, hε₀, h⟩ := h (kappaC + 3) (by linarith [kappaC_pos]) e hMc
  set M : ℝ := ((L ^ e : ℕ) : ℝ)
  refine ⟨4 * M ^ 8 * PolymerGrid.D7 * Crl * Real.exp (640 * (kappaC + 3)) * N,
    by have := PolymerGrid.D7_pos; positivity, ε₀, hε₀, crl * Real.exp (-(128 * (kappaC + 3))) / 2,
    by positivity, fun {S} hS {he R} _ {D n} hn {V ε₁} hset hold hε A hA ↦ ?_⟩
  obtain ⟨Q, -, -, hQ, hsum⟩ := h hS hn hset hold hε
  have hA' : ‖lieForm hG _ A‖ < crl * Real.exp (-(128 * (kappaC + 3))) := by
    have : 0 < crl * Real.exp (-(128 * (kappaC + 3))) := by positivity
    linarith
  have hS' : ((S.L ^ e : ℕ) : ℝ) = M := by rw [hS]
  -- `eq:remainder-local-bounds` with `eq:domain-sum`
  have key := (D.isCoreGeometry_stepFluctGeometry n hn le_rfl).norm_sum_quadratic_le
    kappaC_pos.le (D.size_stepFluctGeometry_le_card n hn) (κ' := kappaC + 3 - 2) (by linarith)
    (by positivity) (k := fun Y b b' ↦ Q Y A b b' (A b) (A b'))
    (x := fun b ↦ ‖LieSpace.val (A b)‖) fun Y b _ b' _ ↦ hQ A hA Y b b' (A b) (A b')
  -- `‖X‖_op² ≤ N ‖X‖²`
  have hval : ∑ b, ‖LieSpace.val (A b)‖ ^ 2 ≤ N * fluctPairing _ (LieSpace hG) A A := by
    rw [fluctPairing_self_eq_sum_norm_sq, mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    calc ‖LieSpace.val (A b)‖ ^ 2 ≤ (Real.sqrt N * ‖A b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (LieSpace.norm_val_le _) 2
      _ = N * ‖A b‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsum A hA', ← mul_sum, norm_mul,
    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  rw [hS'] at key
  have hq : 0 ≤ 8 * M ^ 4 * PolymerGrid.D7 *
      (Crl * Real.exp (640 * (kappaC + 3)) * M ^ 4 * ‖lieForm hG _ A‖) := by
    have := PolymerGrid.D7_pos; positivity
  calc 1 / 2 * ‖∑ Y : Cubes.domains (S.grid (e + n) (by omega)).num,
        ∑ b ∈ (D.stepFluctGeometry n hn).bondsIn Y,
          ∑ b' ∈ (D.stepFluctGeometry n hn).bondsIn Y, Q Y A b b' (A b) (A b')‖
      ≤ 1 / 2 * (8 * M ^ 4 * PolymerGrid.D7 *
          (Crl * Real.exp (640 * (kappaC + 3)) * M ^ 4 * ‖lieForm hG _ A‖) *
          ∑ b, ‖LieSpace.val (A b)‖ ^ 2) := by gcongr; exact key
    _ ≤ 1 / 2 * (8 * M ^ 4 * PolymerGrid.D7 *
          (Crl * Real.exp (640 * (kappaC + 3)) * M ^ 4 * ‖lieForm hG _ A‖) *
          (N * fluctPairing _ (LieSpace hG) A A)) := by gcongr
    _ = _ := by ring

/-- **The remainder of the action and the gauge fixing at every coupling** (Core,
`lem:remainder-local`(i), (iii), (iv), (v)): with the numbers of
`exists_abs_stepActionRemainder_one_le`, in the setting of a step with `ε₁ ≤ ε₀` and the minimal
orbit of the old sequence, for every
`g > 0` and every `𝔤`-valued `A` on `𝖻^*(𝒪)` with `g ‖A‖_∞ ≤ r₀`,
`|𝐏_g(g; A)| ≤ C_V g ‖A‖_∞ Σ_b |A(b)|²`: the case `g = 1` at `gA`, by the scaling
`g² 𝐏_g(g; A) = 𝐏_g(1; gA)` (`sq_mul_stepActionRemainder`). -/
theorem exists_abs_stepActionRemainder_le [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ) (e : ℕ), 0 < a₀v →
      0 < a₁v → Mc ≤ L ^ e →
      ∃ CV ≥ (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ {g : ℝ}, 0 < g → ∀ A : D.StepFluct hG n hn, g * ‖lieForm hG _ A‖ ≤ r₀ →
          |D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g A| ≤
            CV * g * ‖lieForm hG _ A‖ * fluctPairing _ (LieSpace hG) A A := by
  obtain ⟨Mc, h⟩ := exists_abs_stepActionRemainder_one_le (N := N) hG hL
  refine ⟨Mc, fun hr a₀v a₁v B₃ e ha₀ ha₁ hMc ↦ ?_⟩
  obtain ⟨CV, hCV, ε₀, hε₀, r₀, hr₀, h⟩ := h hr a₀v a₁v B₃ e ha₀ ha₁ hMc
  refine ⟨CV, hCV, ε₀, hε₀, r₀, hr₀,
    fun {S} hS {he R} _ {D n} hn {V ε₁} hset hold hε {g} hg A hA ↦ ?_⟩
  have hgA : ‖lieForm hG _ (g • A)‖ = g * ‖lieForm hG _ A‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hg.le]
  have key := h hS hn hset hold hε (g • A) (hgA ▸ hA)
  rw [← sq_mul_stepActionRemainder _ _ _ _ _ _ _ _ _ hg.ne', hgA, abs_mul, abs_pow, abs_of_pos hg]
    at key
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at key
  have hg2 : 0 < g ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hg2
  calc g ^ 2 * |_| ≤ _ := key
    _ = g ^ 2 * (CV * g * ‖lieForm hG _ A‖ * fluctPairing _ (LieSpace hG) A A) := by ring

end Bound

end DomainSeq

end CoreLean.WilsonLoop
