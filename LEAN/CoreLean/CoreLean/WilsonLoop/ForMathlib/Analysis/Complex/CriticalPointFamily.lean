module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContractionZero
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Convex.Strong
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCoercive
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormDual

/-!
# Critical points of a holomorphic function depending on parameters

Let `E` be a real inner product space of finite dimension, `X` its complexification
(`RealForm.WithInner`), and `Y` a complex normed space of parameters. Let `Φ` be a holomorphic
function on the ball of radius `ρ` in `X × Y` whose derivative in `X` is bounded by `Γ`, which is
real on `E × R`, where `R ⊂ Y` is the set of the real parameters, and whose second derivative in the
directions of `E` at the origin is at least `κ > 0` (`RealForm.IsCoerciveHolomorphic`). On the ball
of radius `a`, where `18 Γ a ≤ κ ρ²`, the second derivative in `X` differs by at most `κ / 2` from
that at the origin, by Cauchy's estimates. Hence `Φ(·, y)` has exactly one critical point there, for
each parameter `y` of norm at most `a` at which the derivative at `0` is at most `κ a / 2`. It is
holomorphic in `y`, and at real `y` it is real and the unique minimum of `Φ(·, y)` on the real ball.

## Main definitions

* `RealForm.partialDual Φ p`: the derivative of `Φ` at `p` in the first variable, a linear form.
* `RealForm.IsCoerciveHolomorphic e R Φ ρ Γ κ`: the hypotheses above.

## Main statements

* `RealForm.IsCoerciveHolomorphic.exists_differentiableOn_partialDual_eq_zero`: the critical points
  form a holomorphic family, with uniqueness in the ball and the bound `2 κ⁻¹ ‖∂Φ(0, y)‖`.
* `RealForm.IsCoerciveHolomorphic.exists_isMinOn_of_partialDual_eq_zero`: at a real parameter the
  critical point is real, is the unique minimum on the real ball and is the only point of the real
  ball at which the derivative of the real function vanishes.

## Implementation notes

The family of zeros is that of `ChordIteration.exists_differentiableOn_eq_zero_of_mapsTo`, applied
to the gradient, the vector which represents the derivative by the complex bilinear extension of
the inner product (`RealForm.dualVector`); the minimum is that of
`Convex.isMinOn_of_gradient_eq_zero`.

The critical points are found by the chord iteration and not by the analytic implicit function
theorem (`AnalyticAt.exists_analyticAt_eventually_apply_eq` in
`ForMathlib/Analysis/Analytic/ImplicitFunction.lean`). That theorem is local: it gives the critical
points for the parameters near a given one, on a neighbourhood of unspecified size, while Core
`prop:free-data` needs one radius `a`, explicit in `ρ`, `Γ` and `κ`, on which the critical point
exists for every admissible parameter and is the only one, and the bound `2 κ⁻¹ ‖∂Φ(0, y)‖`. The
iteration gives all of these at once. The implicit function theorem could supply only the
holomorphy, and only at interior points of the set of the parameters.

The parameter is not restricted to an open set: the family is differentiable within the closed set
of the admissible parameters, as in Core `prop:free-data`(iii), where they form a closed polydisc.

## References

Core, `prop:free-data`, "The gradient", "The second derivative", "The contraction",
`eq:free-remainder`, `eq:free-data-room`.
-/

@[expose] public section

open ContinuousLinearMap Function Metric Set
open scoped InnerProductSpace Topology

noncomputable section

namespace RealForm

variable {E V Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup V]
  [Module ℂ V] {e : RealForm E V} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- **The derivative of `Φ` at `p` in the first variable**, a complex linear form on the
complexification. -/
def partialDual (Φ : e.WithInner × Y → ℂ) (p : e.WithInner × Y) : StrongDual ℂ e.WithInner :=
  (fderiv ℂ Φ p).comp (.inl ℂ e.WithInner Y)

theorem partialDual_apply (Φ : e.WithInner × Y → ℂ) (p : e.WithInner × Y) (v : e.WithInner) :
    partialDual Φ p v = fderiv ℂ Φ p (v, 0) :=
  rfl

/-- `partialDual` is the derivative of the restriction to the slice at the given parameter. -/
theorem hasFDerivAt_partialDual {Φ : e.WithInner × Y → ℂ} {x : e.WithInner} {y : Y}
    (h : DifferentiableAt ℂ Φ (x, y)) :
    HasFDerivAt (fun z ↦ Φ (z, y)) (partialDual Φ (x, y)) x :=
  h.hasFDerivAt.comp (f := fun z ↦ (z, y)) x (hasFDerivAt_prodMk_left x y)

variable (e) in
/-- **Holomorphic functions with parameters which are real and coercive on the real form** (Core
`prop:free-data`, "The gradient" and "The second derivative"): `Φ` is analytic on the ball of radius
`ρ` with a derivative in the first variable of norm at most `Γ`, it is real at the points of `E × R`
of the ball, and its second derivative at the origin in a direction `a` of `E` is at least
`κ ‖a‖²`. -/
structure IsCoerciveHolomorphic (R : Set Y) (Φ : e.WithInner × Y → ℂ) (ρ Γ κ : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ Φ (ball 0 ρ)
  norm_partialDual_le : ∀ p ∈ ball (0 : e.WithInner × Y) ρ, ‖partialDual Φ p‖ ≤ Γ
  im_eq_zero : ∀ a, ∀ y ∈ R, (e.inclₗᵢ a, y) ∈ ball (0 : e.WithInner × Y) ρ →
    (Φ (e.inclₗᵢ a, y)).im = 0
  coercive : ∀ a, κ * ‖a‖ ^ 2 ≤
    (fderiv ℂ (fderiv ℂ Φ) 0 (e.inclₗᵢ a, 0) (e.inclₗᵢ a, 0)).re

omit [NormedSpace ℂ Y] in
private theorem eventually_mem_ball {ρ : ℝ} {y : Y} {b : E}
    (hb : (e.inclₗᵢ b, y) ∈ ball (0 : e.WithInner × Y) ρ) :
    ∀ᶠ c in 𝓝 b, (e.inclₗᵢ c, y) ∈ ball (0 : e.WithInner × Y) ρ :=
  (e.inclₗᵢ.continuous.prodMk continuous_const).continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds hb)

/-- The derivative of the restriction to the real form at a real point. -/
theorem IsCoerciveHolomorphic.hasFDerivAt_comp_inclₗᵢ {R : Set Y} {Φ : e.WithInner × Y → ℂ}
    {ρ Γ κ : ℝ} {y : Y} {b : E} (h : e.IsCoerciveHolomorphic R Φ ρ Γ κ)
    (hb : (e.inclₗᵢ b, y) ∈ ball (0 : e.WithInner × Y) ρ) :
    HasFDerivAt (fun c ↦ Φ (e.inclₗᵢ c, y))
      (((partialDual Φ (e.inclₗᵢ b, y)).restrictScalars ℝ).comp e.inclₗᵢ.toContinuousLinearMap) b :=
  ((hasFDerivAt_partialDual (h.analytic _ hb).differentiableAt).restrictScalars ℝ).comp b
    e.inclₗᵢ.toContinuousLinearMap.hasFDerivAt

variable [FiniteDimensional ℝ E]

/-- **The gradient in the first variable** (Core `prop:free-data`, "The gradient"): the vector which
represents the derivative by the bilinear extension of the inner product. -/
def partialGradient (Φ : e.WithInner × Y → ℂ) (p : e.WithInner × Y) : e.WithInner :=
  e.dualVector (partialDual Φ p)

@[simp]
theorem norm_partialGradient (Φ : e.WithInner × Y → ℂ) (p : e.WithInner × Y) :
    ‖partialGradient Φ p‖ = ‖partialDual Φ p‖ :=
  e.dualVector.norm_map _

@[simp]
theorem partialGradient_eq_zero_iff {Φ : e.WithInner × Y → ℂ} {p : e.WithInner × Y} :
    partialGradient Φ p = 0 ↔ partialDual Φ p = 0 :=
  e.dualVector.map_eq_zero_iff

/-- The gradient as a continuous linear image of the derivative. -/
private def gradientMap : StrongDual ℂ (e.WithInner × Y) →L[ℂ] e.WithInner :=
  e.dualVector.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((compL ℂ e.WithInner (e.WithInner × Y) ℂ).flip (.inl ℂ e.WithInner Y))

namespace IsCoerciveHolomorphic

variable {R : Set Y} {Φ : e.WithInner × Y → ℂ} {ρ Γ κ a : ℝ} {x : e.WithInner} {y : Y} {b : E}

/-- The gradient is analytic where `Φ` is. -/
theorem analyticOnNhd_partialGradient (h : e.IsCoerciveHolomorphic R Φ ρ Γ κ) :
    AnalyticOnNhd ℂ (partialGradient Φ) (ball 0 ρ) := fun p hp ↦
  ((gradientMap (e := e) (Y := Y)).analyticAt _).comp (h.analytic.fderiv p hp)

/-- The derivative of the gradient at the origin represents the second derivative of `Φ`. -/
theorem inner_fderiv_partialGradient (h : e.IsCoerciveHolomorphic R Φ ρ Γ κ) (hρ : 0 < ρ)
    (b : E) (v : e.WithInner × Y) :
    ⟪e.inclₗᵢ b, fderiv ℂ (partialGradient Φ) 0 v⟫_ℂ =
      fderiv ℂ (fderiv ℂ Φ) 0 v (e.inclₗᵢ b, 0) := by
  have hd := (h.analytic.fderiv 0 (mem_ball_self hρ)).differentiableAt.hasFDerivAt
  have hg : HasFDerivAt (partialGradient Φ) _ 0 :=
    (gradientMap (e := e) (Y := Y)).hasFDerivAt.comp 0 hd
  rw [hg.fderiv]
  exact e.inner_inclₗᵢ_dualVector b _

/-- At a real parameter the gradient at a real point is real. -/
theorem exists_inclₗᵢ_eq_partialGradient (h : e.IsCoerciveHolomorphic R Φ ρ Γ κ)
    (hy : y ∈ R) (hb : (e.inclₗᵢ b, y) ∈ ball (0 : e.WithInner × Y) ρ) :
    ∃ c, e.inclₗᵢ c = partialGradient Φ (e.inclₗᵢ b, y) := by
  refine e.exists_inclₗᵢ_eq_dualVector fun a ↦ ?_
  have hd := Complex.imCLM.hasFDerivAt.comp b (h.hasFDerivAt_comp_inclₗᵢ hb)
  have h₀ : Complex.imCLM ∘ (fun c ↦ Φ (e.inclₗᵢ c, y)) =ᶠ[𝓝 b] fun _ ↦ 0 :=
    (eventually_mem_ball hb).mono fun c hc ↦ h.im_eq_zero c y hy hc
  exact congrArg (· a) (hd.unique ((hasFDerivAt_const 0 b).congr_of_eventuallyEq h₀))

/-- At a real parameter the real function has the real gradient. -/
theorem hasFDerivAt_re (h : e.IsCoerciveHolomorphic R Φ ρ Γ κ) {c : E}
    (hb : (e.inclₗᵢ b, y) ∈ ball (0 : e.WithInner × Y) ρ)
    (hc : e.inclₗᵢ c = partialGradient Φ (e.inclₗᵢ b, y)) :
    HasFDerivAt (fun b ↦ (Φ (e.inclₗᵢ b, y)).re) (innerSL ℝ c) b := by
  refine (Complex.reCLM.hasFDerivAt.comp b (h.hasFDerivAt_comp_inclₗᵢ hb)).congr_fderiv ?_
  ext a
  change (partialDual Φ (e.inclₗᵢ b, y) (e.inclₗᵢ a)).re = ⟪c, a⟫_ℝ
  rw [← inner_inclₗᵢ_dualVector, ← partialGradient, ← hc, inner_inclₗᵢ_inclₗᵢ, Complex.ofReal_re,
    real_inner_comm]

/-- **The second derivative at the origin** (Core `prop:free-data`, "The second derivative"): the
derivative `Q` of the gradient in the first variable maps the real form to itself, where it is
bounded below by `κ`, so it is invertible with an inverse of norm at most `κ⁻¹`. -/
theorem exists_equiv (h : e.IsCoerciveHolomorphic R Φ ρ Γ κ) (h₀ : 0 ∈ R) (hρ : 0 < ρ)
    (hκ : 0 < κ) :
    ∃ (Q : e.WithInner ≃L[ℂ] e.WithInner) (q : E →L[ℝ] E),
      (Q : e.WithInner →L[ℂ] e.WithInner) =
        (fderiv ℂ (partialGradient Φ) 0).comp (.inl ℂ e.WithInner Y) ∧
      ‖(Q.symm : e.WithInner →L[ℂ] e.WithInner)‖ ≤ κ⁻¹ ∧
      (∀ v, Q (e.inclₗᵢ v) = e.inclₗᵢ (q v)) ∧ ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, q v⟫_ℝ := by
  let T := (fderiv ℂ (partialGradient Φ) 0).comp (.inl ℂ e.WithInner Y)
  have hreal (v : E) : ∃ w, e.inclₗᵢ w = T (e.inclₗᵢ v) := by
    refine e.exists_inclₗᵢ_eq_of_im_inner_eq_zero fun c ↦ ?_
    have hG := ((h.analyticOnNhd_partialGradient 0
      (mem_ball_self hρ)).differentiableAt.hasFDerivAt.comp (f := fun z ↦ (z, (0 : Y)))
        (0 : e.WithInner) (hasFDerivAt_prodMk_left 0 0)).restrictScalars ℝ
    rw [← map_zero e.inclₗᵢ] at hG
    have hd := (Complex.imCLM.comp
      ((innerSL ℂ (e.inclₗᵢ c)).restrictScalars ℝ)).hasFDerivAt.comp (0 : E)
        (hG.comp (0 : E) e.inclₗᵢ.toContinuousLinearMap.hasFDerivAt)
    have hb : (e.inclₗᵢ 0, (0 : Y)) ∈ ball (0 : e.WithInner × Y) ρ := by
      rw [map_zero]; exact mem_ball_self hρ
    refine congrArg (· v) (hd.unique ((hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq
      ((eventually_mem_ball hb).mono fun b hb ↦ ?_)))
    obtain ⟨w, hw⟩ := h.exists_inclₗᵢ_eq_partialGradient h₀ hb
    change (⟪e.inclₗᵢ c, partialGradient Φ (e.inclₗᵢ b, 0)⟫_ℂ).im = 0
    rw [← hw, inner_inclₗᵢ_inclₗᵢ, Complex.ofReal_im]
  -- the restriction `q` of `T` to the real form, as the real part
  let q : E →ₗ[ℝ] E :=
    e.reHom ∘ₗ (e.toWithInner.symm.toLinearMap ∘ₗ T.toLinearMap).restrictScalars ℝ ∘ₗ
      e.inclₗᵢ.toLinearMap
  have hq (v : E) : T (e.inclₗᵢ v) = e.inclₗᵢ (q v) := by
    obtain ⟨w, hw⟩ := hreal v
    have hqw : q v = w := by
      change e.reHom (T (e.inclₗᵢ v)).ofInner = w
      rw [← hw]
      exact e.reHom_equiv w 0
    rw [hqw, hw]
  have hcoer (v : E) : κ * ‖v‖ ^ 2 ≤ ⟪v, q v⟫_ℝ := by
    have hv := h.inner_fderiv_partialGradient hρ v (e.inclₗᵢ v, 0)
    refine (h.coercive v).trans_eq ?_
    rw [← hv]
    change (⟪e.inclₗᵢ v, T (e.inclₗᵢ v)⟫_ℂ).re = _
    rw [hq, inner_inclₗᵢ_inclₗᵢ, Complex.ofReal_re]
  have hT (x : e.WithInner) : T x = e.toWithInner (e.extend q x.ofInner) := by
    refine congrArg (· x) (e.ext_inclₗᵢ (f := T.toLinearMap)
      (g := e.toWithInner.toLinearMap ∘ₗ e.extend q ∘ₗ e.toWithInner.symm.toLinearMap) fun v ↦ ?_)
    exact (hq v).trans (congrArg e.toWithInner (e.extend_incl q v).symm)
  have hbound (x : e.WithInner) : κ * ‖x‖ ≤ ‖T x‖ := by
    rcases (norm_nonneg x).eq_or_lt with hx | hx
    · rw [← hx, mul_zero]
      exact norm_nonneg _
    have hc : κ * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re := by
      rw [hT, ← Complex.ofReal_re (‖x‖ ^ 2), Complex.ofReal_pow]
      have hx₂ : ((‖x‖ : ℝ) : ℂ) ^ 2 = ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq_to_K x).symm
      rw [hx₂]
      exact e.mul_re_sesqExtend_le_re_sesqExtend_extend hcoer x.ofInner
    refine le_of_mul_le_mul_right ?_ hx
    calc κ * ‖x‖ * ‖x‖ = κ * ‖x‖ ^ 2 := by ring
      _ ≤ ‖x‖ * ‖T x‖ := hc.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      _ = ‖T x‖ * ‖x‖ := mul_comm _ _
  have hinj : Injective T.toLinearMap := (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    have hx' := hbound x
    rw [show T x = 0 from hx, norm_zero] at hx'
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right hx' hκ)
  let Q := (LinearEquiv.ofInjectiveEndo T.toLinearMap hinj).toContinuousLinearEquiv
  have hQ (x : e.WithInner) : Q x = T x := rfl
  refine ⟨Q, q.toContinuousLinearMap, rfl, ?_, hq, hcoer⟩
  refine opNorm_le_bound _ (inv_nonneg.2 hκ.le) fun x ↦ ?_
  have hx := hbound (Q.symm x)
  rw [← hQ, Q.apply_symm_apply] at hx
  rw [inv_mul_eq_div, le_div_iff₀' hκ]
  exact hx

/-- **Cauchy's estimate for the second derivative** (Core `prop:free-data`, `eq:free-remainder`):
the derivative of the gradient in the first variable on the ball of radius `a` differs from that at
the origin by at most `κ / 2`. -/
theorem norm_fderiv_slice_sub_le (h : e.IsCoerciveHolomorphic R Φ ρ Γ κ) (ha : 3 * a < ρ)
    (hΓ : 18 * Γ * a ≤ κ * ρ ^ 2) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
    ‖fderiv ℂ (fun z ↦ partialGradient Φ (z, y)) x -
      (fderiv ℂ (partialGradient Φ) 0).comp (.inl ℂ e.WithInner Y)‖ ≤ κ / 2 := by
  have ha₀ : 0 ≤ a := (norm_nonneg x).trans hx
  have hρ : 0 < ρ := by linarith
  have hp : ‖((x, y) : e.WithInner × Y)‖ ≤ a := max_le hx hy
  have hmem : ((x, y) : e.WithInner × Y) ∈ ball 0 (ρ / 3) := by
    rw [mem_ball_zero_iff]; linarith
  have h3 : 3 * (ρ / 3) = ρ := by ring
  have hΓ₀ : 0 ≤ Γ := (norm_nonneg _).trans (h.norm_partialDual_le 0 (mem_ball_self hρ))
  have hlip := (lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le (g := partialGradient Φ)
    (x := 0) (M := Γ) (show 0 < ρ / 3 by positivity)
    (by rw [h3]; exact h.analyticOnNhd_partialGradient.differentiableOn)
    (by rw [h3]; exact fun p hp ↦ (norm_partialGradient Φ p).trans_le (h.norm_partialDual_le p hp))
    ).dist_le_mul _ hmem 0 (mem_ball_self (by positivity))
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_zero_right] at hlip
  have hd : fderiv ℂ (fun z ↦ partialGradient Φ (z, y)) x =
      (fderiv ℂ (partialGradient Φ) (x, y)).comp (.inl ℂ e.WithInner Y) :=
    ((h.analyticOnNhd_partialGradient _ (ball_subset_ball (by linarith) hmem)
      ).differentiableAt.hasFDerivAt.comp (f := fun z ↦ (z, y)) x
        (hasFDerivAt_prodMk_left x y)).fderiv
  rw [hd, ← sub_comp]
  calc _ ≤ ‖fderiv ℂ (partialGradient Φ) (x, y) - fderiv ℂ (partialGradient Φ) 0‖ * 1 :=
        (opNorm_comp_le _ _).trans (by gcongr; exact norm_inl_le_one _ _ _)
    _ ≤ Γ / (ρ / 3) ^ 2 * a := by rw [mul_one]; exact hlip.trans (by gcongr)
    _ = 18 * Γ * a / (2 * ρ ^ 2) := by field_simp; ring
    _ ≤ κ * ρ ^ 2 / (2 * ρ ^ 2) := by gcongr
    _ = κ / 2 := by field_simp

omit [NormedSpace ℂ Y] [FiniteDimensional ℝ E] in
private theorem mem_ball_of_le (ha : 3 * a < ρ) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
    (x, y) ∈ ball (0 : e.WithInner × Y) ρ := by
  have hp : ‖((x, y) : e.WithInner × Y)‖ ≤ a := max_le hx hy
  rw [mem_ball_zero_iff]
  linarith [(norm_nonneg x).trans hx]

private theorem differentiableAt_slice (h : e.IsCoerciveHolomorphic R Φ ρ Γ κ) (ha : 3 * a < ρ)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
    DifferentiableAt ℂ (fun z ↦ partialGradient Φ (z, y)) x :=
  (h.analyticOnNhd_partialGradient _ (mem_ball_of_le ha hx hy)).differentiableAt.comp
    (f := fun z ↦ (z, y)) x (hasFDerivAt_prodMk_left x y).differentiableAt

private theorem inv_mul_le_half {κ a s : ℝ} (hκ : 0 < κ) (hs : s ≤ κ * a / 2) :
    κ⁻¹ * s ≤ a / 2 := by
  rw [inv_mul_le_iff₀ hκ]
  linarith

private theorem norm_symm_partialGradient_le {Q : e.WithInner ≃L[ℂ] e.WithInner}
    {p : e.WithInner × Y} (hQ : ‖(Q.symm : e.WithInner →L[ℂ] e.WithInner)‖ ≤ κ⁻¹) :
    ‖Q.symm (partialGradient Φ p)‖ ≤ κ⁻¹ * ‖partialDual Φ p‖ :=
  ((Q.symm : e.WithInner →L[ℂ] e.WithInner).le_of_opNorm_le hQ _).trans_eq
    (by rw [norm_partialGradient])

/-- **The holomorphic family of critical points** (Core `prop:free-data`, "The contraction"): for
`18 Γ a ≤ κ ρ²` and every parameter `y` of norm at most `a` at which the derivative of `Φ(·, y)` at
`0` is at most `κ a / 2`, there is exactly one critical point `f y` of `Φ(·, y)` in the ball of
radius `a`; it is holomorphic in `y`, and `‖f y‖ ≤ 2 κ⁻¹ ‖∂Φ(0, y)‖`. -/
theorem exists_differentiableOn_partialDual_eq_zero (h : e.IsCoerciveHolomorphic R Φ ρ Γ κ)
    (h₀ : 0 ∈ R) (hκ : 0 < κ) (ha₀ : 0 ≤ a) (ha : 3 * a < ρ) (hΓ : 18 * Γ * a ≤ κ * ρ ^ 2) :
    ∃ f : Y → e.WithInner,
      DifferentiableOn ℂ f {y | ‖y‖ ≤ a ∧ ‖partialDual Φ (0, y)‖ ≤ κ * a / 2} ∧
      ∀ y, ‖y‖ ≤ a → ‖partialDual Φ (0, y)‖ ≤ κ * a / 2 →
        ‖f y‖ ≤ a ∧ partialDual Φ (f y, y) = 0 ∧
        (∀ x, ‖x‖ ≤ a → partialDual Φ (x, y) = 0 → x = f y) ∧
        ‖f y‖ ≤ 2 * (κ⁻¹ * ‖partialDual Φ (0, y)‖) := by
  obtain ⟨Q, q, hQ, hQi, -, -⟩ := h.exists_equiv h₀ (by linarith) hκ
  have hD (y : Y) (hy : ‖y‖ ≤ a) (x : e.WithInner) (hx : x ∈ closedBall 0 a) :
      ‖fderiv ℂ (fun z ↦ partialGradient Φ (z, y)) x -
        (Q : e.WithInner →L[ℂ] e.WithInner)‖ ≤ κ / 2 := by
    rw [hQ]
    exact h.norm_fderiv_slice_sub_le ha hΓ (mem_closedBall_zero_iff.1 hx) hy
  obtain ⟨f, hf, H⟩ := ChordIteration.exists_differentiableOn_eq_zero_of_mapsTo
    (s := {y | ‖y‖ ≤ a ∧ ‖partialDual Φ (0, y)‖ ≤ κ * a / 2}) ha₀ hκ hQi
    (fun p hp ↦ (h.analyticOnNhd_partialGradient p (mem_ball_of_le ha
      (mem_closedBall_zero_iff.1 hp.1) hp.2.1)).differentiableAt) (fun y hy ↦ hD y hy.1)
    fun y hy ↦ ChordIteration.mapsTo_closedBall_of_norm_le hκ hQi
      (fun x hx ↦ h.differentiableAt_slice ha (mem_closedBall_zero_iff.1 hx) hy.1) (hD y hy.1)
      ((norm_symm_partialGradient_le hQi).trans (inv_mul_le_half hκ hy.2))
  refine ⟨f, hf, fun y hy hy' ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := H y ⟨hy, hy'⟩
  exact ⟨h₁, partialGradient_eq_zero_iff.1 h₂,
    fun x hx hx' ↦ h₃ x hx (partialGradient_eq_zero_iff.2 hx'),
    h₄.trans (by gcongr; exact norm_symm_partialGradient_le hQi)⟩

/-- **At a real parameter the critical point is real and is the unique minimum** (Core
`prop:free-data`, "The contraction", its last sentences): a critical point of `Φ(·, y)` in the ball
of radius `a` is a point `b` of the real form, and on the ball of radius `a` of the real form it is
the only minimum of the real function `Φ(·, y)` and the only point where its derivative vanishes. -/
theorem exists_isMinOn_of_partialDual_eq_zero (h : e.IsCoerciveHolomorphic R Φ ρ Γ κ)
    (h₀ : 0 ∈ R) (hκ : 0 < κ) (ha : 3 * a < ρ) (hΓ : 18 * Γ * a ≤ κ * ρ ^ 2) (hyR : y ∈ R)
    (hy : ‖y‖ ≤ a) (hy' : ‖partialDual Φ (0, y)‖ ≤ κ * a / 2) (hx : ‖x‖ ≤ a)
    (hx₀ : partialDual Φ (x, y) = 0) :
    ∃ b, e.inclₗᵢ b = x ∧
      IsMinOn (fun c ↦ (Φ (e.inclₗᵢ c, y)).re) (closedBall 0 a) b ∧
      ∀ c ∈ closedBall 0 a, (IsMinOn (fun c ↦ (Φ (e.inclₗᵢ c, y)).re) (closedBall 0 a) c ∨
        fderiv ℝ (fun c ↦ (Φ (e.inclₗᵢ c, y)).re) c = 0) → c = b := by
  have ha₀ : 0 ≤ a := (norm_nonneg y).trans hy
  obtain ⟨Q, q, hQ, hQi, hQq, hq⟩ := h.exists_equiv h₀ (by linarith) hκ
  have hdiff (z : e.WithInner) (hz : z ∈ closedBall 0 a) :=
    h.differentiableAt_slice ha (mem_closedBall_zero_iff.1 hz) hy
  have hD (z : e.WithInner) (hz : z ∈ closedBall 0 a) :
      ‖fderiv ℂ (fun z ↦ partialGradient Φ (z, y)) z -
        (Q : e.WithInner →L[ℂ] e.WithInner)‖ ≤ κ / 2 := by
    rw [hQ]
    exact h.norm_fderiv_slice_sub_le ha hΓ (mem_closedBall_zero_iff.1 hz) hy
  have hincl {b : E} (hb : b ∈ closedBall 0 a) : e.inclₗᵢ b ∈ closedBall 0 a := by
    rwa [mem_closedBall_zero_iff, e.inclₗᵢ.norm_map, ← mem_closedBall_zero_iff]
  have hball {b : E} (hb : b ∈ closedBall 0 a) :=
    mem_ball_of_le ha (mem_closedBall_zero_iff.1 (hincl hb)) hy
  -- the real gradient
  choose! g hg using fun b (hb : b ∈ closedBall (0 : E) a) ↦
    h.exists_inclₗᵢ_eq_partialGradient hyR (hball hb)
  have hqs : Surjective q := by
    refine (LinearMap.injective_iff_surjective (f := q.toLinearMap)).1
      ((injective_iff_map_eq_zero _).2 fun v hv ↦ e.inclₗᵢ.injective (Q.injective ?_))
    rw [hQq, map_zero, map_zero]
    exact (congrArg e.inclₗᵢ hv).trans (map_zero _)
  -- the critical point is real
  obtain ⟨b, rfl⟩ : x ∈ range e.inclₗᵢ := by
    refine ChordIteration.mem_of_eq_zero_of_mapsTo (a := a)
      (G := fun z ↦ partialGradient Φ (z, y)) hκ hQi hdiff hD
      (ChordIteration.mapsTo_closedBall_of_norm_le hκ hQi hdiff hD
        ((norm_symm_partialGradient_le hQi).trans (inv_mul_le_half hκ hy')))
      e.inclₗᵢ.isometry.isClosedEmbedding.isClosed_range
      ⟨0, ⟨0, map_zero _⟩, mem_closedBall_self ha₀⟩ ?_ (mem_closedBall_zero_iff.2 hx)
      (partialGradient_eq_zero_iff.2 hx₀)
    rintro _ ⟨⟨b, rfl⟩, hb⟩
    have hb' : b ∈ closedBall 0 a := by
      rwa [mem_closedBall_zero_iff, e.inclₗᵢ.norm_map, ← mem_closedBall_zero_iff] at hb
    obtain ⟨v, hv⟩ := hqs (g b)
    refine ⟨b - v, ?_⟩
    change _ = e.inclₗᵢ b - Q.symm (partialGradient Φ (e.inclₗᵢ b, y))
    rw [← hg b hb', ← hv, ← hQq, Q.symm_apply_apply, map_sub]
  have hb : b ∈ closedBall 0 a := by
    rwa [mem_closedBall_zero_iff, ← e.inclₗᵢ.norm_map]
  have hmono := (convex_closedBall (0 : E) a).le_inner_sub_of_norm_fderiv_sub_le (𝕜 := ℂ)
    (F := fun z ↦ partialGradient Φ (z, y)) (Q := (Q : e.WithInner →L[ℂ] e.WithInner)) (q := q)
    (g := g) e.inclₗᵢ (by rintro _ ⟨c, hc, rfl⟩; exact hdiff _ (hincl hc))
    (by rintro _ ⟨c, hc, rfl⟩; exact hD _ (hincl hc)) (fun c hc ↦ (hg c hc).symm) hQq hq
  have hmin {c : E} (hc : c ∈ closedBall 0 a) (hc₀ : g c = 0) :=
    (convex_closedBall (0 : E) a).isMinOn_of_gradient_eq_zero (g := g)
      (fun c hc ↦ (h.hasFDerivAt_re (hball hc) (hg c hc)).hasFDerivWithinAt) (half_pos hκ) hmono
      hc hc₀
  have hgb : g b = 0 := e.inclₗᵢ.injective <| by
    rw [hg b hb, map_zero]
    exact partialGradient_eq_zero_iff.2 hx₀
  refine ⟨b, rfl, (hmin hb hgb).1, fun c hc hc' ↦ (hmin hb hgb).2 c hc ?_⟩
  refine hc'.elim id fun hc₀ ↦ (hmin hc ?_).1
  rw [(h.hasFDerivAt_re (hball hc) (hg c hc)).fderiv] at hc₀
  exact inner_self_eq_zero.1 (congrArg (· (g c)) hc₀)

end IsCoerciveHolomorphic

end RealForm
