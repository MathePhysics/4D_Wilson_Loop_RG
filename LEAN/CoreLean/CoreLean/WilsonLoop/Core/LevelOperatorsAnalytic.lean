module

public import CoreLean.SFAnalytic
public import CoreLean.SFAnalyticG
public import CoreLean.WilsonLoop.Core.LevelFunctionalClosedForm
public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.Core.RelativeAverageReference
public import CoreLean.WilsonLoop.Core.UnitAverageTrivial
public import CoreLean.WilsonLoop.Core.UnitConfigAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.AverageCovariance
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Determinant
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.Lattice.ConfigAnalytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The operators and the functionals of the levels are analytic in the configuration

Supplement `S-sec:symbols`, "The operators", and Step 1 of `S-prop:one-loop-window`: the
functional `F_j` of a level is formed with the Hessian `𝐇 = Δ(U)`, the covariant derivatives
`D̄_i = D_{M^i(U)}` and the linear parts `Q(M^i(U))` of the relative averages, and the window
identity differentiates it twice in the configuration.  All these operators are holomorphic in
the configuration near the trivial one (Core `def:hessian`, `lem:average-domain`(ii),
`prop:relative-average`(i)), so their real compressions are real analytic along real analytic
families of configurations through `1`; and the closed form `S-eq:two-brackets` of `F_j`, a
composite of inverses and determinants of invertible operators, is then real analytic as well.

## Main statements

* `analyticAt_feynmanLevelFunctional`: **the closed form `-½ log det S - ½ log det(D̄ᵀ S⁻¹ D̄)` of
  the functional of a level is analytic** along analytic families of operators which are in the
  setting `S-eq:linear-setting` at the base point.
* `analyticAt_levelFunctional_id`: **the functional `F_0` of the level `0` is analytic** along
  analytic families of operators which satisfy the hypotheses on `D` and `h` of
  `S-eq:linear-setting` at the base point.
* `analyticAt_levelHessian_apply`, `analyticAt_covariantDerivative_apply`: `𝐇 = Δ(U)` and `D_U`
  are real analytic along real analytic families.
* `analyticAt_smul_Qstep_apply_of_eq_one`, `analyticAt_levelStepAt_apply`: the linear part of the
  relative average and the step `Q̃(V)` are analytic along analytic families through `1`.
* `analyticAt_levelGaugeAction_apply`, `analyticAt_levelStep_apply`,
  `analyticAt_seqComp_levelStep_apply`: the coarse gauge actions `D̄_j`, the steps `Q̃_j` and
  their composites `Q̃_{j-1} ⋯ Q̃_0` are real analytic along real analytic families through `1`.

## Implementation notes

The operators are the real compressions of upstream's complex operators, which are holomorphic
along complex families (`SFAnalytic.hessOp_analyticAt_of_links`, `SFBounds.Dfw_analyticAt_of_links`
with `MultiscaleAverages.analyticAt_Mpow_inBall_apply`, `SFAnalytic.Qlin_family_analyticAt`); the
passage to real families is `Config.analyticAt_comp_of_forall_analyticAt`, and the compression a
continuous real linear function of the complex operator.

## References

* Supplement `S-sec:symbols`, `S-eq:two-brackets`, `S-prop:one-loop-window` (Step 1).
* Core `def:hessian`, `lem:average-domain`(ii), `prop:relative-average`(i).
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Ring Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The closed form of the functional of a level -/

section Feynman

variable {E X Y Z Ybar : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar] {t₀ : E}

/-- **The Feynman form `Δ_F = h + D Dᵀ` is analytic** along analytic families of operators. -/
theorem analyticAt_feynmanForm_apply {D : E → Y →ₗ[ℝ] X} {h : E → X →ₗ[ℝ] X}
    (hD : ∀ y, AnalyticAt ℝ (fun t ↦ D t y) t₀) (hh : ∀ x, AnalyticAt ℝ (fun t ↦ h t x) t₀)
    (x : X) : AnalyticAt ℝ (fun t ↦ feynmanForm (D t) (h t) x) t₀ :=
  (hh x).add (AnalyticAt.linearMap_comp hD (AnalyticAt.linearMap_adjoint hD) x)

/-- **The closed form of the functional of a level is analytic** (Supplement `S-eq:two-brackets`):
along analytic families of operators `D`, `h`, `Q`, `D̄` which satisfy the hypotheses
`S-eq:linear-setting` at `t₀`, `t ↦ -½ log det S - ½ log det(D̄ᵀ S⁻¹ D̄)`,
`S = Q (h + D Dᵀ)⁻¹ Qᵀ`, is analytic at `t₀`: `h + D Dᵀ` and `S` are invertible at `t₀`
(`IsLinearGaugeSetting.isUnit_feynmanForm`, `isUnit_feynmanAverageCovariance`), so their inverses
are analytic, and both determinants are positive there. -/
theorem analyticAt_feynmanLevelFunctional {D : E → Y →ₗ[ℝ] X} {h : E → X →ₗ[ℝ] X}
    {Q : E → X →ₗ[ℝ] Z} {Dbar : E → Ybar →ₗ[ℝ] Z} (hD : ∀ y, AnalyticAt ℝ (fun t ↦ D t y) t₀)
    (hh : ∀ x, AnalyticAt ℝ (fun t ↦ h t x) t₀) (hQ : ∀ x, AnalyticAt ℝ (fun t ↦ Q t x) t₀)
    (hDbar : ∀ y, AnalyticAt ℝ (fun t ↦ Dbar t y) t₀) {P : Y →ₗ[ℝ] Ybar}
    (hS : IsLinearGaugeSetting (D t₀) (h t₀) (Q t₀) P (Dbar t₀)) :
    AnalyticAt ℝ (fun t ↦ feynmanLevelFunctional (D t) (h t) (Q t) (Dbar t)) t₀ := by
  have hF := analyticAt_feynmanForm_apply hD hh
  have hS' : ∀ z, AnalyticAt ℝ (fun t ↦ feynmanAverageCovariance (D t) (h t) (Q t) z) t₀ :=
    .linearMap_averageCovariance hF hS.isUnit_feynmanForm hQ
  have hM : ∀ y, AnalyticAt ℝ (fun t ↦ ((Dbar t).adjoint ∘ₗ
      (feynmanAverageCovariance (D t) (h t) (Q t))⁻¹ʳ ∘ₗ Dbar t) y) t₀ :=
    AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hDbar) (AnalyticAt.linearMap_comp
      (AnalyticAt.linearMap_ringInverse hS' hS.isUnit_feynmanAverageCovariance) hDbar)
  have h₁ : AnalyticAt ℝ (fun t ↦ LinearMap.det (feynmanAverageCovariance (D t) (h t) (Q t))) t₀ :=
    AnalyticAt.linearMap_det hS'
  have h₂ : AnalyticAt ℝ (fun t ↦ LinearMap.det ((Dbar t).adjoint ∘ₗ
      (feynmanAverageCovariance (D t) (h t) (Q t))⁻¹ʳ ∘ₗ Dbar t)) t₀ :=
    AnalyticAt.linearMap_det hM
  have h₃ := hS.det_adjoint_comp_ringInverse_feynmanAverageCovariance_comp_pos
  exact (((analyticAt_log hS.det_feynmanAverageCovariance_pos).comp_of_eq h₁ rfl).neg.div_const
    (c := 2)).sub (((analyticAt_log h₃).comp_of_eq h₂ rfl).div_const (c := 2))

/-- **The functional of the level `0` is analytic** (Supplement `S-def:level-functionals` at
`Q_0 = 1`, `D̄_0 = D`, and `S-eq:two-brackets`, the first bracket): along analytic families of
operators `D` and `h` with `h` symmetric and `h D = 0` near `t₀`, `D` injective at `t₀` and `h`
positive definite on `(ran D)^⊥` at `t₀`, `t ↦ F_0 = ½ log det_⊥ h - ½ log det(Dᵀ D)` is analytic
at `t₀`.  Near `t₀` it is `½ log det Δ_F - log det(Dᵀ D)`, `Δ_F = h + D Dᵀ`
(`levelFunctional_id_eq_of_det_ne_zero`), and both determinants are analytic and positive at `t₀`
(`LinearMap.IsSymmetric.det_add_comp_adjoint`).  Only the hypotheses of `S-eq:linear-setting`
which concern `D` and `h` enter, and the positivity is asked at `t₀` only. -/
theorem analyticAt_levelFunctional_id {D : E → Y →ₗ[ℝ] X} {h : E → X →ₗ[ℝ] X}
    (hD : ∀ y, AnalyticAt ℝ (fun t ↦ D t y) t₀) (hh : ∀ x, AnalyticAt ℝ (fun t ↦ h t x) t₀)
    (hsymm : ∀ᶠ t in 𝓝 t₀, (h t).IsSymmetric) (hhD : ∀ᶠ t in 𝓝 t₀, h t ∘ₗ D t = 0)
    (hinj : Function.Injective (D t₀))
    (hpos : ∀ x ∈ (LinearMap.range (D t₀))ᗮ, x ≠ 0 → 0 < ⟪x, h t₀ x⟫) :
    AnalyticAt ℝ (fun t ↦ levelFunctional (h t) LinearMap.id (D t)) t₀ := by
  have ha := AnalyticAt.linearMap_det
    (AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hD) hD)
  have hc : AnalyticAt ℝ (fun t ↦ LinearMap.det (feynmanForm (D t) (h t))) t₀ :=
    AnalyticAt.linearMap_det (analyticAt_feynmanForm_apply hD hh)
  have ha₀ : 0 < LinearMap.det ((D t₀).adjoint ∘ₗ D t₀) :=
    LinearMap.det_adjoint_comp_self_pos hinj
  -- at `t₀`, `det Δ_F = det(Dᵀ D) det_⊥ h > 0`
  have hc₀ : 0 < LinearMap.det (feynmanForm (D t₀) (h t₀)) := by
    have hs := hsymm.self_of_nhds
    have hp : ∀ x : (LinearMap.range (D t₀))ᗮ, x ≠ 0 →
        0 < ⟪x, (h t₀).compress (LinearMap.range (D t₀))ᗮ x⟫ := fun x hx ↦ by
      rw [LinearMap.inner_compress]
      exact hpos x x.2 fun h0 ↦ hx (Subtype.ext h0)
    rw [feynmanForm, hs.det_add_comp_adjoint hinj hhD.self_of_nhds]
    exact mul_pos ha₀ (((hs.compress _).isPositive_of_forall_inner_self_pos hp).det_pos
      (LinearMap.isUnit_of_forall_inner_self_pos hp))
  refine ((((analyticAt_log hc₀).comp_of_eq hc rfl).div_const (c := 2)).sub
    ((analyticAt_log ha₀).comp_of_eq ha rfl)).congr ?_
  filter_upwards [hsymm, hhD, ha.continuousAt.eventually_const_lt ha₀,
    hc.continuousAt.eventually_const_lt hc₀] with t hst hDt hat hct
  -- near `t₀`, `D` is injective, since `det(Dᵀ D) > 0`
  exact (levelFunctional_id_eq_of_det_ne_zero hst hDt
    (LinearMap.det_adjoint_comp_self_pos_iff.1 hat) hct.ne').symm

end Feynman

/-! ### The operators of the levels -/

section Levels

open _root_.CoreLean.GaugeGroup MultiscaleAverages SequenceOperators RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The Hessian `𝐇 = Δ(U)` is real analytic in the configuration** (Core `def:hessian`): along
every family of configurations with values real analytic at `p₀`, `p ↦ 𝐇(U(p)) f` is real analytic
at `p₀`.  `Δ(U)` is holomorphic in the links (`SFAnalytic.hessOp_analyticAt_of_links`). -/
theorem analyticAt_levelHessian_apply [NeZero N] {n : ℕ} [NeZero n] {U : E → Config N n}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    AnalyticAt ℝ (fun p ↦ levelHessian hG (U p) f) p₀ := by
  have hc : AnalyticAt ℝ (fun p ↦ hessLin 1 hG one_ne_zero (U p) (LieSpace.valForm1L2 hG n f))
      p₀ :=
    Config.analyticAt_comp_of_forall_analyticAt
      (F := fun V ↦ hessLin 1 hG one_ne_zero V (LieSpace.valForm1L2 hG n f))
      (fun _ _ hV _ ↦ analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦
        SFAnalytic.hessOp_analyticAt_of_links hG 1 hV _ μ x) hU
  exact ((LieSpace.projForm1L2 hG n).toContinuousLinearMap.analyticAt _).comp hc

/-- **The covariant derivative `D_U` is real analytic in the configuration** (Core
`def:differences`): along every family of configurations with values real analytic at `p₀`,
`p ↦ D_{U(p)} f` is real analytic at `p₀`, at every spacing `a`.  `D_U` is holomorphic in the
links (`SFBounds.Dfw_analyticAt_of_links`). -/
theorem analyticAt_covariantDerivative_apply {n : ℕ} [NeZero n] {U : E → Config N n}
    (a : ℂ) (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (f : LieSpace.L2 hG (Site n)) :
    AnalyticAt ℝ (fun p ↦ covariantDerivative hG a (U p) f) p₀ := by
  have hc : AnalyticAt ℝ (fun p ↦ D0L a (U p) (LieSpace.valL2 hG _ f)) p₀ :=
    Config.analyticAt_comp_of_forall_analyticAt (F := fun V ↦ D0L a V (LieSpace.valL2 hG _ f))
      (fun _ _ hV _ ↦ analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦
        SFBounds.Dfw_analyticAt_of_links a (f := fun _ ↦ LieSpace.valL2 hG _ f) hV
          (fun _ ↦ analyticAt_const) μ x) hU
  exact ((LieSpace.projForm1L2 hG n).toContinuousLinearMap.analyticAt _).comp hc

variable {h m k : ℕ} {r : ℝ} {U : E → Config N (nn h m k 0)}

/-- **The averaged configurations `M^j(U)` are holomorphic along complex families through `1`**
(`MultiscaleAverages.analyticAt_Mpow_inBall_apply`, whose loop conditions hold at `1`). -/
theorem analyticAt_Mpow_inBall_apply_of_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {V : X → Config N (nn h m k 0)} {X₀ : X} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hV : ∀ σ w, AnalyticAt ℂ (fun X ↦ ((V X σ w : GLN) : Mat)) X₀) (h1 : V X₀ = 1) {j : ℕ}
    (hj : j ≤ k) (κ : Fin 4) (y : Site (nn h m k j)) :
    AnalyticAt ℂ (fun X ↦ ((Mpow h m k (Average.InBall r) Average.logU (V X) j κ y : GLN) : Mat))
      X₀ :=
  analyticAt_Mpow_inBall_apply hr₁ hV j hj (by rw [h1]; exact mpowAvgLoopsLtIn_one hr j) κ y

/-- **The averaged configurations `M^j(U)` are real analytic along real families through `1`**
(`analyticAt_Mpow_inBall_apply_of_eq_one`, `Config.analyticAt_comp_of_forall_analyticAt`). -/
theorem analyticAt_real_Mpow_inBall_apply_of_eq_one (hr : 0 < r) (hr₁ : r ≤ 1)
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1) {j : ℕ}
    (hj : j ≤ k) (κ : Fin 4) (y : Site (nn h m k j)) :
    AnalyticAt ℝ (fun p ↦ ((Mpow h m k (Average.InBall r) Average.logU (U p) j κ y : GLN) : Mat))
      p₀ :=
  Config.analyticAt_comp_of_forall_analyticAt
    (F := fun V ↦ ((Mpow h m k (Average.InBall r) Average.logU V j κ y : GLN) : Mat))
    (fun _ _ hV hV₀ ↦ analyticAt_Mpow_inBall_apply_of_eq_one hr hr₁ hV (hV₀.trans h1) hj κ y) hU

/-- **The coarse gauge action `D̄_j` is real analytic along real families through `1`** (Core
`def:differences`, `lem:average-domain`(ii)): for `0 < r ≤ 1`, along every family of
configurations with values real analytic at `p₀` and `U(p₀) = 1`, `p ↦ D̄_j(U(p)) f` is real
analytic at `p₀`, `j ≤ k`: `D̄_j(U) = D_{M^j(U)}` (`analyticAt_covariantDerivative_apply`), and
`M^j` is real analytic along real families through `1`
(`analyticAt_real_Mpow_inBall_apply_of_eq_one`). -/
theorem analyticAt_levelGaugeAction_apply (hr : 0 < r) (hr₁ : r ≤ 1)
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1) {j : ℕ}
    (hj : j ≤ k) (f : LieSpace.L2 hG (Site (nn h m k j))) :
    AnalyticAt ℝ (fun p ↦ levelGaugeAction hG h m k (Average.InBall r) Average.logU (U p) j f)
      p₀ :=
  analyticAt_covariantDerivative_apply hG _
    (analyticAt_real_Mpow_inBall_apply_of_eq_one hr hr₁ hU h1 hj) f

/-- **The linear part `L² Q(W)` of the relative average is holomorphic along complex families
through `1`** (Core `prop:relative-average`(i); `RelativeAverage.analyticAt_Qlin_apply_of_eq_one`
at every bond). -/
theorem analyticAt_smul_Qstep_apply_of_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {j : ℕ} {W : X → Config N (nn h m k j)} {X₀ : X}
    (hW : ∀ σ w, AnalyticAt ℂ (fun X ↦ ((W X σ w : GLN) : Mat)) X₀) (h1 : W X₀ = 1)
    (B : Form1 N (nn h m k j)) :
    AnalyticAt ℂ (fun X ↦ (((2 * h + 1 : ℕ) : ℂ) ^ 2 • Qstep h m k j (W X)) B) X₀ :=
  AnalyticAt.fun_const_smul (c := ((2 * h + 1 : ℕ) : ℂ) ^ 2) <|
    analyticAt_pi_iff.2 fun κ ↦ analyticAt_pi_iff.2 fun y ↦
      analyticAt_Qlin_apply_of_eq_one hW h1 (up h m k j y) κ B

/-- **The step `Q̃(V)` is real analytic along real families through `1`** (Core
`prop:relative-average`(i)): along every family of configurations of the level `j` with values
real analytic at `p₀` and `V(p₀) = 1`, `p ↦ Q̃(V(p)) f` is real analytic at `p₀`
(`analyticAt_smul_Qstep_apply_of_eq_one`). -/
theorem analyticAt_levelStepAt_apply {j : ℕ} {V : E → Config N (nn h m k j)}
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1)
    (f : LieSpace.L2 hG (Fin 4 × Site (nn h m k j))) :
    AnalyticAt ℝ (fun p ↦ levelStepAt hG h m k j (V p) f) p₀ :=
  ((LieSpace.projForm1L2 hG (nn h m k (j + 1))).toContinuousLinearMap.analyticAt _).comp
    (Config.analyticAt_comp_of_forall_analyticAt (F := fun W ↦ (((2 * h + 1 : ℕ) : ℂ) ^ 2 •
      Qstep h m k j W) (LieSpace.valForm1L2 hG _ f))
      (fun _ _ hW hW₀ ↦ analyticAt_smul_Qstep_apply_of_eq_one hW (hW₀.trans h1) _) hV)

/-- **The step `Q̃_j` is real analytic along real families through `1`** (Core
`prop:relative-average`(i), `lem:average-domain`(ii)): for `0 < r ≤ 1`, along every family of
configurations with values real analytic at `p₀` and `U(p₀) = 1`, `p ↦ Q̃_j(U(p)) f` is real
analytic at `p₀`, `j < k`: `Q̃_j(U) = Q̃(M^j(U))` (`analyticAt_levelStepAt_apply`), and `M^j` is
real analytic along real families through `1` (`analyticAt_real_Mpow_inBall_apply_of_eq_one`). -/
theorem analyticAt_levelStep_apply (hr : 0 < r) (hr₁ : r ≤ 1)
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1) {j : ℕ}
    (hj : j < k) (f : LieSpace.L2 hG (Fin 4 × Site (nn h m k j))) :
    AnalyticAt ℝ (fun p ↦ levelStep hG h m k (Average.InBall r) Average.logU (U p) j f) p₀ :=
  analyticAt_levelStepAt_apply hG (analyticAt_real_Mpow_inBall_apply_of_eq_one hr hr₁ hU h1 hj.le)
    (by rw [h1, Mpow_inBall_one hj.le]) f

/-- **The composite `Q̃_{j-1} ⋯ Q̃_0` of the steps is real analytic along real families through
`1`**, `j ≤ k` (`analyticAt_levelStep_apply`, `AnalyticAt.linearMap_comp`). -/
theorem analyticAt_seqComp_levelStep_apply (hr : 0 < r) (hr₁ : r ≤ 1)
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    {j : ℕ} (hj : j ≤ k) (f : LieSpace.L2 hG (Fin 4 × Site (nn h m k 0))) :
      AnalyticAt ℝ (fun p ↦ seqComp (levelStep hG h m k (Average.InBall r) Average.logU (U p)) j f)
        p₀ := by
  induction j generalizing f with
  | zero => exact analyticAt_const
  | succ j ih =>
    exact AnalyticAt.linearMap_comp (analyticAt_levelStep_apply hG hr hr₁ hU h1 (by omega))
      (ih (by omega)) f

end Levels

end CoreLean.WilsonLoop
