module

public import CoreLean.WilsonLoop.Core.UnitAverageBridge
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Constructions
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Analytic
public import CoreLean.RelativeAverageAnalytic

@[expose] public section

/-!
# The analyticity of the block average and of the left side of `eq:unit-average`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) calls the block average and the left side
`F(B)(c) = (1/i) log(M(e^{iB}V)(c) M(V)(c)⁻¹)` of `eq:unit-average` holomorphic
(`lem:average-domain`(ii), `lem:unit-average-bond`(i)), and the proof of
`lem:unit-average-bond`(ii) bounds Taylor coefficients of `C̃(·)(c)` at `0` by Cauchy estimates.
Complex differentiability does not give the iterated derivatives which these coefficients are,
since Mathlib does not know that a complex differentiable map of several variables is analytic.
This file proves the analyticity as `Core/UnitAverageBridge.lean` proves the differentiability:
the block average is upstream's `avgM` where the loops lie strictly inside the ball, and `avgM`
is analytic there (upstream's `RelativeAverage.avgM_analyticAt`).

## Main statements

* `CoreLean.Config.analyticAt_blockAverage_apply`: the block average is analytic where the loops
  lie strictly inside the ball, along analytic families of configurations (the holomorphy part
  of `lem:average-domain`(ii)).
* `CoreLean.Config.analyticAt_gauge_apply`, `CoreLean.AverageHolo.analyticAt_moveC_apply`,
  `CoreLean.AverageHolo.analyticAt_gauge_moveC_one_apply`: gauge transforms and `e^{iB}U` of
  analytic families are analytic.
* `CoreLean.WilsonLoop.analyticAt_unitAvgLog_apply_comp`,
  `analyticOnNhd_unitAvgLog_apply_of_forall`, `differentiableOn_unitAvgLog_apply_of_forall`:
  `F(B)(c)` is analytic, jointly in the configuration and in `B`, where the loops lie strictly
  inside the ball and the matrix under the logarithm lies within `1` of `1`;
  `analyticAt_unitAvgLog_apply_zero`, `differentiableAt_unitAvgLog_apply_zero`: at `B = 0`.
* `CoreLean.WilsonLoop.analyticAt_fderiv_unitAvgLog_apply_comp`,
  `analyticAt_smul_unitQc_comp`, `analyticAt_unitC_apply_comp`: along analytic families of
  configurations, the linear part `L Q̃` of `F`, the map `L q_c` and the remainder `C̃` are analytic
  (the holomorphy "in `A` at a fixed `u`" of `lem:unit-average-bond`(i)–(iii)).

## Implementation notes

The `DifferentiableAt` forms along differentiable families (`Core/UnitAverageBridge.lean`) are
kept: their hypotheses on the families are weaker.  For a fixed configuration the holomorphy of
`F(·)(c)` is derived from its analyticity (`differentiableOn_unitAvgLog_apply_of_forall`).

## References

* Core, `lem:average-domain`(ii), `lem:unit-average-bond`(i)–(iii).
-/

open Matrix Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The block average and the configurations -/

namespace Config

variable {n : ℕ} {r : ℝ} {L : ℕ} {μ : Fin 4} {y : Site n} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **The block average is analytic where the loops lie strictly inside the ball** (Core, the
holomorphy part of `lem:average-domain`(ii), at points of the strict set): for odd `L` and
`r ≤ 1`, along a family of configurations with analytic values at `p₀` whose loops at the bond
`c` lie strictly inside the ball of radius `r` at `p₀`, `p ↦ M(U p)(c)` is analytic at `p₀`; from
upstream's `RelativeAverage.avgM_analyticAt`.  The rest of `lem:average-domain`(ii), that
`e^{iaA}U ∈ 𝒪_c ∩ 𝒪_{c⁻¹}` and that the values lie in `G^c`, is not formalised (ledger #168). -/
theorem analyticAt_blockAverage_apply [NeZero (L * n)] (hL : Odd L) (hr : r ≤ 1)
    {U : E → Config N (L * n)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (h : (U p₀).AvgLoopsLtAt r L μ y) :
    AnalyticAt ℂ (fun p ↦ (((U p).blockAverage r L μ y : GLN) : Mat)) p₀ := by
  have he := blockAverage_eventuallyEq_avgM hL (fun σ w ↦ (hU σ w).continuousAt) h
  exact (RelativeAverage.avgM_analyticAt U hU _ μ (L / 2) (h.loopsGood hL hr)).congr
    (he.fun_comp fun W : GLN ↦ (W : Mat)).symm

/-- The values on the positive bonds of the gauge transform `U(p)^g` by a fixed `g` are analytic
in `p` where those of `U(p)` are. -/
theorem analyticAt_gauge_apply {U : E → Config N n} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (g : Site n → GLN)
    (σ : Fin 4) (w : Site n) :
    AnalyticAt ℂ (fun p ↦ (((U p).gauge g σ w : GLN) : Mat)) p₀ := by
  simp only [gauge, Units.val_mul]
  exact (analyticAt_const.mul (hU σ w)).mul analyticAt_const

end Config

/-- The values on the positive bonds of `e^{iB(p)} U(p)` are analytic in `p` where those of `U(p)`
and the form `B(p)` are.  This generalises upstream's `RelativeAverage.moveC_analyticAt` (a fixed
configuration, `B(p) = p`). -/
theorem AverageHolo.analyticAt_moveC_apply {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : E → Config N n} {B : E → Form1 N n} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (hB : AnalyticAt ℂ B p₀)
    (σ : Fin 4) (w : Site n) :
    AnalyticAt ℂ (fun p ↦ ((moveC (U p) (B p) σ w : GLN) : Mat)) p₀ := by
  simp only [moveC, Units.val_mul, expU_val]
  have hBσw : AnalyticAt ℂ (fun p ↦ B p σ w) p₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) w).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site n → Mat) σ)).analyticAt _
      |>.comp hB
  exact ((NormedSpace.exp_analytic _).comp_of_eq (hBσw.fun_const_smul (c := Complex.I)) rfl).mul
    (hU σ w)

/-- The values on the positive bonds of the gauge transform `(e^{iA(p)})^g` of the field
`e^{iA(p)}` by a fixed `g` are analytic in `p` where the form `A(p)` is: such are the configurations
of the hypothesis of `lem:unit-average-bond` (`isNearTrivialWith_gauge_moveC_one`) along an
analytic family of forms. -/
theorem AverageHolo.analyticAt_gauge_moveC_one_apply {n : ℕ} [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : E → Form1 N n} {p₀ : E} (hA : AnalyticAt ℂ A p₀)
    (g : Site n → GLN) (σ : Fin 4) (w : Site n) :
    AnalyticAt ℂ (fun p ↦ (((moveC (1 : Config N n) (A p)).gauge g σ w : GLN) : Mat)) p₀ :=
  Config.analyticAt_gauge_apply
    (fun σ w ↦ analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const) hA σ w) g σ w

/-! ### The left side of `eq:unit-average` -/

namespace WilsonLoop

open AverageHolo

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)} {μ : Fin 4}
  {y : Site m}

/-- **`F` is analytic, jointly in the configuration and the form** (Core, the holomorphy in the
first statement of `lem:unit-average-bond`(i), from `lem:average-domain`(ii)): for odd `L` and
`r ≤ 1`, along families `V(p)`, `B(p)` analytic at `p₀`, `p ↦ F(B(p))(c)` formed with `V(p)` is
analytic at `p₀` if at `p₀` the loops of `c` of `V` and of `e^{iB}V` lie strictly inside the ball
of radius `r` and the matrix under the logarithm lies within `1` of `1`. -/
theorem analyticAt_unitAvgLog_apply_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hL : Odd L) (hr : r ≤ 1) {V : E → Config N (L * m)} {B : E → Form1 N (L * m)} {p₀ : E}
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (hB : AnalyticAt ℂ B p₀)
    (hV₀ : (V p₀).AvgLoopsLtAt r L μ y) (hVB₀ : (moveC (V p₀) (B p₀)).AvgLoopsLtAt r L μ y)
    (hlog : ‖(((moveC (V p₀) (B p₀)).blockAverage r L μ y * ((V p₀).blockAverage r L μ y)⁻¹ :
      GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun p ↦ unitAvgLog r L (V p) (B p) μ y) p₀ := by
  have h1 := Config.analyticAt_blockAverage_apply hL hr
    (AverageHolo.analyticAt_moveC_apply hV hB) hVB₀
  have h2 := RelativeAverage.inv_analyticAt (Config.analyticAt_blockAverage_apply hL hr hV hV₀)
  have hlogd := analyticOnNhd_LogM (N := N) _ hlog
  simp only [unitAvgLog, Units.val_mul] at hlogd ⊢
  exact (hlogd.comp_of_eq (h1.mul h2) rfl).fun_const_smul

/-- `F(·)(c)` is analytic on an open set of forms `B` at which the loops of `c` of `e^{iB}V` lie
strictly inside the ball of radius `r` and the matrix under the logarithm lies within `1` of `1`,
if the loops of `V` do, for odd `L` and `r ≤ 1`. -/
theorem analyticOnNhd_unitAvgLog_apply_of_forall (hL : Odd L) (hr : r ≤ 1)
    {s : Set (Form1 N (L * m))} (hV : V.AvgLoopsLtAt r L μ y)
    (hs : ∀ B ∈ s, (moveC V B).AvgLoopsLtAt r L μ y ∧
      ‖(((moveC V B).blockAverage r L μ y * (V.blockAverage r L μ y)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    AnalyticOnNhd ℂ (fun B ↦ unitAvgLog r L V B μ y) s := fun B hB ↦
  analyticAt_unitAvgLog_apply_comp (V := fun _ ↦ V) hL hr (fun _ _ ↦ analyticAt_const)
    analyticAt_id hV (hs B hB).1 (hs B hB).2

/-- `F(·)(c)` is holomorphic on a set of forms `B` at which the loops of `c` of `e^{iB}V` lie
strictly inside the ball of radius `r` and the matrix under the logarithm lies within `1` of
`1`, if the loops of `V` do, for odd `L` and `r ≤ 1` (`analyticOnNhd_unitAvgLog_apply_of_forall`).
-/
theorem differentiableOn_unitAvgLog_apply_of_forall (hL : Odd L) (hr : r ≤ 1)
    {s : Set (Form1 N (L * m))} (hV : V.AvgLoopsLtAt r L μ y)
    (hs : ∀ B ∈ s, (moveC V B).AvgLoopsLtAt r L μ y ∧
      ‖(((moveC V B).blockAverage r L μ y * (V.blockAverage r L μ y)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    DifferentiableOn ℂ (fun B ↦ unitAvgLog r L V B μ y) s :=
  (analyticOnNhd_unitAvgLog_apply_of_forall hL hr hV hs).differentiableOn

/-- **`F(·)(c)` is analytic at `0`** where the loops of `c` lie strictly inside the ball of radius
`r ≤ 1`, for odd `L` (Core, `def:unit-average`(i)): at `B = 0` the matrix under the logarithm is
`1` (`analyticOnNhd_unitAvgLog_apply_of_forall`). -/
theorem analyticAt_unitAvgLog_apply_zero (hL : Odd L) (hr : r ≤ 1)
    (hV : V.AvgLoopsLtAt r L μ y) : AnalyticAt ℂ (fun B ↦ unitAvgLog r L V B μ y) 0 := by
  refine analyticOnNhd_unitAvgLog_apply_of_forall hL hr (s := {0}) hV ?_ 0 rfl
  rintro B rfl
  simp only [AverageHolo.moveC_zero, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
  exact ⟨hV, one_pos⟩

/-- `F(·)(c)` is holomorphic at `0` where the loops of `c` lie strictly inside the ball of radius
`r ≤ 1`, for odd `L` (`analyticAt_unitAvgLog_apply_zero`). -/
theorem differentiableAt_unitAvgLog_apply_zero (hL : Odd L) (hr : r ≤ 1)
    (hV : V.AvgLoopsLtAt r L μ y) : DifferentiableAt ℂ (fun B ↦ unitAvgLog r L V B μ y) 0 :=
  (analyticAt_unitAvgLog_apply_zero hL hr hV).differentiableAt

/-- **The linear part of `F` is analytic in the configuration**: for odd `L` and `r ≤ 1`, along
a family of configurations `V(p)` analytic at `p₀` whose loops of `c` lie strictly inside the ball
of radius `r` at `p₀`, the derivative `D_B F(0)(c)` formed with `V(p)` is analytic at `p₀`.  It is
the partial derivative at `(p₀, 0)` of the analytic map `(p, B) ↦ F(B)(c)` formed with `V(p)`
(`analyticAt_unitAvgLog_apply_comp`, `AnalyticAt.fderiv_curry_right_curry_left`). -/
theorem analyticAt_fderiv_unitAvgLog_apply_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hL : Odd L) (hr : r ≤ 1) {V : E → Config N (L * m)} {p₀ : E}
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀)
    (hV₀ : (V p₀).AvgLoopsLtAt r L μ y) :
    AnalyticAt ℂ (fun p ↦ fderiv ℂ (fun B ↦ unitAvgLog r L (V p) B μ y) 0) p₀ := by
  have hG : AnalyticAt ℂ (fun q : E × Form1 N (L * m) ↦ unitAvgLog r L (V q.1) q.2 μ y)
      (p₀, 0) := by
    refine analyticAt_unitAvgLog_apply_comp hL hr
      (fun σ w ↦ (hV σ w).comp_of_eq (analyticAt_fst (p := (p₀, 0))) rfl)
      analyticAt_snd hV₀ (by rwa [AverageHolo.moveC_zero]) ?_
    simp [AverageHolo.moveC_zero]
  exact hG.fderiv_curry_right_curry_left

/-- **`L q_c` is analytic in the configuration** (Core, `lem:unit-average-bond`(i)): along a
family of configurations `V(p)` analytic at `p₀` whose loops of `c` lie strictly inside the ball
of radius `r` at `p₀`, `p ↦ L q_c(V(p)) = D_B F(0)(c) ∘ δ_{b_0(c)}` is analytic at `p₀`
(`analyticAt_fderiv_unitAvgLog_apply_comp`). -/
theorem analyticAt_smul_unitQc_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hL : Odd L) (hr : r ≤ 1) {V : E → Config N (L * m)} {c : Fin 4 × Site m} {p₀ : E}
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀)
    (hV₀ : (V p₀).AvgLoopsLtAt r L c.1 c.2) :
    AnalyticAt ℂ (fun p ↦ (L : ℂ) • unitQc r L (V p) c) p₀ := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  have e : ∀ p, (L : ℂ) • unitQc r L (V p) c = fderiv ℂ (fun B ↦ unitAvgLog r L (V p) B c.1 c.2)
      0 ∘L Form1.single (unitCentralBond L c) := fun p ↦ by
    ext1 Z
    rw [smul_apply, ContinuousLinearMap.comp_apply, unitQc_apply, unitQ_apply,
      smul_smul, mul_inv_cancel₀ hL0, one_smul]
  simp_rw [e]
  exact (analyticAt_fderiv_unitAvgLog_apply_comp hL hr hV hV₀).clm_comp analyticAt_const

/-- **`C̃` is analytic, jointly in the configuration and the form** (Core, the holomorphy of
`C̃ = F - L Q̃` in `lem:unit-average-bond`(ii), (iii)): for odd `L` and `r ≤ 1`, along families
`V(p)`, `B(p)` analytic at `p₀`, `p ↦ C̃(B(p))(c)` formed with `V(p)` is analytic at `p₀` if at `p₀`
the loops of `c` of `V` and of `e^{iB}V` lie strictly inside the ball of radius `r` and the matrix
under the logarithm lies within `1` of `1`. -/
theorem analyticAt_unitC_apply_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hL : Odd L) (hr : r ≤ 1) {V : E → Config N (L * m)} {B : E → Form1 N (L * m)} {p₀ : E}
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (hB : AnalyticAt ℂ B p₀)
    (hV₀ : (V p₀).AvgLoopsLtAt r L μ y) (hVB₀ : (moveC (V p₀) (B p₀)).AvgLoopsLtAt r L μ y)
    (hlog : ‖(((moveC (V p₀) (B p₀)).blockAverage r L μ y * ((V p₀).blockAverage r L μ y)⁻¹ :
      GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun p ↦ unitC r L (V p) (B p) μ y) p₀ := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  have e : ∀ p, unitC r L (V p) (B p) μ y = unitAvgLog r L (V p) (B p) μ y -
      fderiv ℂ (fun B ↦ unitAvgLog r L (V p) B μ y) 0 (B p) := fun p ↦ by
    rw [unitC, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, unitQ_apply, smul_smul,
      mul_inv_cancel₀ hL0, one_smul]
  simp_rw [e]
  exact (analyticAt_unitAvgLog_apply_comp hL hr hV hB hV₀ hVB₀ hlog).sub
    ((analyticAt_fderiv_unitAvgLog_apply_comp hL hr hV hV₀).clm_apply hB)

end WilsonLoop

end CoreLean
