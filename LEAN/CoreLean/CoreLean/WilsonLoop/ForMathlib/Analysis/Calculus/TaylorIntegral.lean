module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Taylor's formula with the remainder in integral form, for maps between normed spaces

Let `f : E → F` be a map between normed spaces over `𝕜 = ℝ` or `ℂ`, of class `C²` at every point of
the segment `x + [0, 1] h`. Taylor's formula along the real segment `t ↦ x + t h` gives
* `f (x + h) - f x - D f(x) h = ∫₀¹ (1 - t) D² f(x + t h)(h, h) dt`, and
* `f (x + h) - T₂ f = ∫₀¹ (1 - t) (D² f(x + t h) - D² f(x))(h, h) dt = ½ 𝒬_f(x, h)(h, h)`,

where `T₂ f = f x + D f(x) h + ½ D² f(x)(h, h)` is the Taylor polynomial of order `2` at `x`,
evaluated at `x + h`, and
`𝒬_f(x, h) = 2 ∫₀¹ (1 - t) (D² f(x + t h) - D² f(x)) dt`
is a continuous bilinear map, symmetric when the second derivatives are, and zero for `h = 0`.
This is the form in which BALABAN_CORE.tex, lem:remainder-local(iii), writes the part of the third
order of a holomorphic function, `f₃(A) = ½ ⟨A, 𝒬_f A⟩`.

The scalars `t` of the segment are real, and the map is differentiable over `𝕜`: for `𝕜 = ℂ` this
is the integral along a real segment of a holomorphic map, which the Core uses. The integrals are
Bochner integrals over `ℝ`, so `F` carries a compatible real structure (`IsScalarTower ℝ 𝕜 F`, as
for `NormedSpace.complexToReal`); no real structure is needed on `E`.

## Main definitions

* `quadraticRemainderForm 𝕜 f x h`: the bilinear map `𝒬_f(x, h)`, as an element of
  `E →L[𝕜] E →L[𝕜] F`.

## Main statements

* `taylor_integral_remainder_fderiv`: Taylor's formula of order one with the integral remainder.
* `taylor_integral_remainder_two_fderiv`: Taylor's formula of order two with the integral
  remainder.
* `taylor_remainder_two_eq_quadraticRemainderForm`: `f (x + h) - T₂ f = ½ 𝒬_f(x, h)(h, h)`.
* `quadraticRemainderForm_zero_right`, `quadraticRemainderForm_apply_comm`,
  `norm_quadraticRemainderForm_le`: `𝒬_f(x, 0) = 0`, the symmetry, and the bound by a Lipschitz
  constant of `D² f` at `x` along the segment, `‖𝒬_f(x, h)‖ ≤ C / 3`.
* `norm_taylor_remainder_two_le`: the bound of the remainder of order three by the third
  derivative along the segment, `‖f (x + h) - T₂ f‖ ≤ C ‖h‖³ / 6` when `‖D³ f‖ ≤ C`.
* `norm_sub_taylor_two_le_of_isBigO`: for `f = O(‖y - x‖²)` at `x`, the Taylor polynomial is
  `½ D² f(x)(h, h)`, and `‖f (x + h) - ½ D² f(x)(h, h)‖ ≤ C ‖h‖³ / 6`.

## Implementation notes

The second derivative is written `fderiv 𝕜 (fderiv 𝕜 f)`, a map to `E →L[𝕜] E →L[𝕜] F`; it is
`iteratedFDeriv 𝕜 2 f` up to currying (`iteratedFDeriv_two_apply`). The hypotheses are `C²` at the
points of the closed segment only, which is weaker than `C²` on an open set containing it.

Orders one and two are the cases `n = 1, 2` of the formula of order `n`,
`f (x + h) - ∑_{k ≤ n} D^k f(x) h^k / k! = ∫₀¹ (1 - t)^n / n! • D^(n+1) f(x + t h) h^(n+1) dt`,
for `f` of class `C^(n+1)` along the segment; that formula, the analogue of Mathlib's
`taylor_integral_remainder` for maps of normed spaces, is owed before a Mathlib pull request.

Mathlib has Taylor's formula with the integral remainder for functions of one real variable,
`taylor_integral_remainder`, in terms of `iteratedDerivWithin`; the statements here are its
analogues of orders one and two for maps of normed spaces, proved by the fundamental theorem of
calculus for `t ↦ (1 - t) D f(x + t h) h + f(x + t h)` rather than by identifying the derivatives
within `[0, 1]`. A Mathlib candidate, for `Mathlib/Analysis/Calculus/Taylor.lean`.

## References

* BALABAN_CORE.tex, lem:remainder-local, proof of (iii).
-/

@[expose] public section

open Set intervalIntegral

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x h : E}

section Line

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
  [IsScalarTower ℝ 𝕜 G] {g : E → G} {g' : E →L[𝕜] G}

/-- **The chain rule along a real line**: if `g` has the derivative `g'` over `𝕜` at
`x + t • h`, then `s ↦ g (x + s • h)`, a function of the real variable `s`, has the derivative
`g' h` at `t`. -/
theorem HasFDerivAt.hasDerivAt_comp_real_line {t : ℝ} (hg : HasFDerivAt g g' (x + (t : 𝕜) • h)) :
    HasDerivAt (fun s : ℝ ↦ g (x + (s : 𝕜) • h)) (g' h) t := by
  have hline : HasDerivAt (fun s : 𝕜 ↦ x + s • h) h (t : 𝕜) := by
    simpa using ((hasDerivAt_id (t : 𝕜)).smul_const h).const_add x
  simpa [Function.comp_def] using
    (hg.comp_hasDerivAt (t : 𝕜) hline).scomp t (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt

end Line

section Continuity

/-- The second derivative of a map which is `C²` at the points of the segment `x + [0, 1] h` is
continuous along it. -/
theorem continuousOn_fderiv_fderiv_segment
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt 𝕜 2 f (x + (t : 𝕜) • h)) :
    ContinuousOn (fun t : ℝ ↦ fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h)) (Icc 0 1) := by
  intro t ht
  have h2 : ContDiffAt 𝕜 0 (fderiv 𝕜 (fderiv 𝕜 f)) (x + (t : 𝕜) • h) :=
    ((hf t ht).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)
  exact (h2.continuousAt.comp (f := fun s : ℝ ↦ x + (s : 𝕜) • h)
    (by fun_prop : Continuous fun s : ℝ ↦ x + (s : 𝕜) • h).continuousAt).continuousWithinAt

end Continuity

variable [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]

section Taylor

omit [IsScalarTower ℝ 𝕜 F] in
/-- The integrand `t ↦ (1 - t) D² f(x + t h)(h, h)` of Taylor's formula is integrable on `[0, 1]`
for `f` of class `C²` at the points of the segment. -/
private theorem intervalIntegrable_one_sub_smul
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt 𝕜 2 f (x + (t : 𝕜) • h)) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) • fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) h h)
      MeasureTheory.volume 0 1 :=
  ContinuousOn.intervalIntegrable <| by
    rw [uIcc_of_le zero_le_one]
    exact (continuous_const.sub continuous_id).continuousOn.smul
      (((continuousOn_fderiv_fderiv_segment hf).clm_apply continuousOn_const).clm_apply
        continuousOn_const)

/-- **Taylor's formula of order one with the remainder in integral form**: for `f` of class `C²`
at the points of the segment `x + [0, 1] h`,
`f (x + h) - f x - D f(x) h = ∫₀¹ (1 - t) D² f(x + t h)(h, h) dt`. -/
theorem taylor_integral_remainder_fderiv [CompleteSpace F]
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt 𝕜 2 f (x + (t : 𝕜) • h)) :
    f (x + h) - f x - fderiv 𝕜 f x h =
      ∫ t in (0 : ℝ)..1, (1 - t) • fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) h h := by
  -- the primitive `t ↦ (1 - t) D f(x + t h) h + f(x + t h)` of the integrand
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ ↦ (1 - s) • fderiv 𝕜 f (x + (s : 𝕜) • h) h + f (x + (s : 𝕜) • h))
      ((1 - t) • fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) h h) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hft := hf t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ f (x + (s : 𝕜) • h)) (fderiv 𝕜 f (x + (t : 𝕜) • h) h) t :=
      (hft.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt_comp_real_line
    have h2 : HasDerivAt (fun s : ℝ ↦ fderiv 𝕜 f (x + (s : 𝕜) • h) h)
        (fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) h h) t :=
      (((ContinuousLinearMap.apply 𝕜 F h).hasFDerivAt.comp _
        (hft.differentiableAt_fderiv le_rfl).hasFDerivAt)).hasDerivAt_comp_real_line
    refine (((hasDerivAt_id t).const_sub 1).smul h2 |>.add h1).congr_deriv ?_
    simp [sub_smul]
  rw [integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_one_sub_smul hf)]
  simp only [sub_self, zero_smul, zero_add, RCLike.ofReal_one, one_smul, sub_zero,
    RCLike.ofReal_zero, add_zero]
  abel

/-- `∫₀¹ (1 - t) dt = 1 / 2`. -/
private theorem integral_one_sub : ∫ t in (0 : ℝ)..1, (1 - t) = 2⁻¹ := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := fun t _ ↦
    ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by simp)
  rw [integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
  norm_num

/-- **Taylor's formula of order two with the remainder in integral form**: for `f` of class `C²`
at the points of the segment `x + [0, 1] h`,
`f (x + h) - T₂ f = ∫₀¹ (1 - t) (D² f(x + t h) - D² f(x))(h, h) dt`, with the Taylor polynomial
`T₂ f = f x + D f(x) h + ½ D² f(x)(h, h)`. BALABAN_CORE.tex, lem:remainder-local, proof of (iii):
"Taylor's formula along `t ↦ tA`". -/
theorem taylor_integral_remainder_two_fderiv [CompleteSpace F]
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt 𝕜 2 f (x + (t : 𝕜) • h)) :
    f (x + h) - f x - fderiv 𝕜 f x h - (2 : ℝ)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) x h h =
      ∫ t in (0 : ℝ)..1, (1 - t) •
        (fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) h h - fderiv 𝕜 (fderiv 𝕜 f) x h h) := by
  simp_rw [smul_sub]
  rw [integral_sub (intervalIntegrable_one_sub_smul hf) ((by fun_prop : Continuous fun t : ℝ ↦
      (1 - t) • fderiv 𝕜 (fderiv 𝕜 f) x h h).intervalIntegrable 0 1),
    intervalIntegral.integral_smul_const, integral_one_sub, ← taylor_integral_remainder_fderiv hf]

end Taylor

section QuadraticRemainderForm

variable (𝕜) in
/-- **The bilinear form of the remainder of order three**:
`𝒬_f(x, h) = 2 ∫₀¹ (1 - t) (D² f(x + t h) - D² f(x)) dt`, so that
`f (x + h) - T₂ f = ½ 𝒬_f(x, h)(h, h)` (`taylor_remainder_two_eq_quadraticRemainderForm`), with the
Taylor polynomial `T₂ f` of order `2` at `x`. It is symmetric if the second derivatives along the
segment are (`quadraticRemainderForm_apply_comm`), and it vanishes for `h = 0`.

BALABAN_CORE.tex, lem:remainder-local, proof of (iii): the operator `𝒬_f` at `x = 0` and
`h = A`, whose entries `𝒬_f(b, b')` are those of this bilinear form in the values at the bonds `b`
and `b'`. -/
noncomputable def quadraticRemainderForm (f : E → F) (x h : E) : E →L[𝕜] E →L[𝕜] F :=
  ∫ t in (0 : ℝ)..1,
    (2 * (1 - t)) • (fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) - fderiv 𝕜 (fderiv 𝕜 f) x)

/-- `𝒬_f(x, 0) = 0`. -/
@[simp]
theorem quadraticRemainderForm_zero_right : quadraticRemainderForm 𝕜 f x 0 = 0 := by
  simp [quadraticRemainderForm]

/-- The value of the integral of a family of bilinear maps at `(u, v)` is the integral of the
values, for an integrable family. -/
private theorem intervalIntegral_apply_apply [CompleteSpace F] {Φ : ℝ → E →L[𝕜] E →L[𝕜] F}
    (hΦ : IntervalIntegrable Φ MeasureTheory.volume 0 1) (u v : E) :
    (∫ t in (0 : ℝ)..1, Φ t) u v = ∫ t in (0 : ℝ)..1, Φ t u v :=
  (((ContinuousLinearMap.apply 𝕜 F v).comp (ContinuousLinearMap.apply 𝕜 (E →L[𝕜] F) u))
    |>.intervalIntegral_comp_comm hΦ).symm

/-- The values of `𝒬_f(x, h)`, if the second derivative is integrable along the segment:
`𝒬_f(x, h)(u, v) = ∫₀¹ 2 (1 - t) (D² f(x + t h)(u, v) - D² f(x)(u, v)) dt`. -/
theorem quadraticRemainderForm_apply [CompleteSpace F]
    (hint : IntervalIntegrable (fun t : ℝ ↦ fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h))
      MeasureTheory.volume 0 1) (u v : E) :
    quadraticRemainderForm 𝕜 f x h u v = ∫ t in (0 : ℝ)..1,
      (2 * (1 - t)) •
        (fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) u v - fderiv 𝕜 (fderiv 𝕜 f) x u v) := by
  rw [quadraticRemainderForm, intervalIntegral_apply_apply
    ((hint.sub intervalIntegrable_const).continuousOn_smul (by fun_prop))]
  simp

/-- **`𝒬_f(x, h)` is symmetric** if the second derivatives of `f` at the points of the segment
`x + [0, 1] h` are. -/
theorem quadraticRemainderForm_apply_comm [CompleteSpace F]
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, IsSymmSndFDerivAt 𝕜 f (x + (t : 𝕜) • h)) (u v : E) :
    quadraticRemainderForm 𝕜 f x h u v = quadraticRemainderForm 𝕜 f x h v u := by
  have hx : IsSymmSndFDerivAt 𝕜 f x := by simpa using hf 0 (by simp)
  rw [quadraticRemainderForm]
  by_cases hΦ : IntervalIntegrable (fun t : ℝ ↦ (2 * (1 - t)) •
    (fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) - fderiv 𝕜 (fderiv 𝕜 f) x)) MeasureTheory.volume 0 1
  · rw [intervalIntegral_apply_apply hΦ, intervalIntegral_apply_apply hΦ]
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp [(hf t ht).eq u v, hx.eq u v]
  · simp [integral_undef hΦ]

/-- **`𝒬_f(x, h)` is symmetric** if `f` is of class `C²` at the points of the segment
`x + [0, 1] h`. -/
theorem quadraticRemainderForm_apply_comm_of_contDiffAt [CompleteSpace F]
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt 𝕜 2 f (x + (t : 𝕜) • h)) (u v : E) :
    quadraticRemainderForm 𝕜 f x h u v = quadraticRemainderForm 𝕜 f x h v u :=
  quadraticRemainderForm_apply_comm (fun t ht ↦ (hf t ht).isSymmSndFDerivAt (by simp)) u v

/-- **Taylor's formula of order two with the remainder `½ 𝒬_f(x, h)(h, h)`**: for `f` of class
`C²` at the points of the segment `x + [0, 1] h`, `f (x + h) - T₂ f = ½ 𝒬_f(x, h)(h, h)`, with the
Taylor polynomial `T₂ f = f x + D f(x) h + ½ D² f(x)(h, h)`. BALABAN_CORE.tex,
lem:remainder-local, proof of (iii): `f₃(A) = ½ ⟨A, 𝒬_f A⟩`. -/
theorem taylor_remainder_two_eq_quadraticRemainderForm [CompleteSpace F]
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt 𝕜 2 f (x + (t : 𝕜) • h)) :
    f (x + h) - f x - fderiv 𝕜 f x h - (2 : ℝ)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) x h h =
      (2 : ℝ)⁻¹ • quadraticRemainderForm 𝕜 f x h h h := by
  have hint := (continuousOn_fderiv_fderiv_segment hf).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) zero_le_one
  rw [taylor_integral_remainder_two_fderiv hf, quadraticRemainderForm_apply hint]
  simp_rw [mul_smul, integral_smul, smul_smul]
  norm_num

/-- **A bound of `𝒬_f(x, h)` by a Lipschitz constant of the second derivative at `x`**: if
`‖D² f(x + t h) - D² f(x)‖ ≤ C t` for `t ∈ [0, 1]`, then `‖𝒬_f(x, h)‖ ≤ C / 3`,
the integral of `2 (1 - t) C t` over `[0, 1]`. -/
theorem norm_quadraticRemainderForm_le {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) - fderiv 𝕜 (fderiv 𝕜 f) x‖ ≤ C * t) :
    ‖quadraticRemainderForm 𝕜 f x h‖ ≤ C / 3 := by
  -- `∫₀¹ 2 (1 - t) C t dt = C / 3`
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ C * (s ^ 2 - 2 / 3 * s ^ 3))
      (2 * (1 - t) * (C * t)) t := fun t _ ↦
    (((hasDerivAt_pow 2 t).sub ((hasDerivAt_pow 3 t).const_mul (2 / 3))).const_mul C).congr_deriv
      (by ring)
  have hint : ∫ t in (0 : ℝ)..1, 2 * (1 - t) * (C * t) = C / 3 := by
    rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t : ℝ ↦
      2 * (1 - t) * (C * t)).intervalIntegrable 0 1)]
    ring
  rw [quadraticRemainderForm, ← hint]
  refine norm_integral_le_of_norm_le zero_le_one (MeasureTheory.ae_of_all _ fun t ht ↦ ?_)
    ((by fun_prop : Continuous fun t : ℝ ↦ 2 * (1 - t) * (C * t)).intervalIntegrable 0 1)
  rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
  exact mul_le_mul_of_nonneg_left (hC t (Ioc_subset_Icc_self ht)) (by linarith [ht.2])

/-- **The remainder of order three is bounded by the third derivative**: for `f` of class `C³` at
the points of the segment `x + [0, 1] h`, with `‖D³ f‖ ≤ C` there,
`‖f (x + h) - T₂ f‖ ≤ C ‖h‖³ / 6`, with the Taylor polynomial
`T₂ f = f x + D f(x) h + ½ D² f(x)(h, h)`.  By the mean value inequality the second derivative is
Lipschitz along the segment, `‖D² f(x + t h) - D² f(x)‖ ≤ C ‖h‖ t`, and
`‖𝒬_f(x, h)‖ ≤ C ‖h‖ / 3` (`norm_quadraticRemainderForm_le`). -/
theorem norm_taylor_remainder_two_le [CompleteSpace F] {C : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt 𝕜 3 f (x + (t : 𝕜) • h))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv 𝕜 3 f (x + (t : 𝕜) • h)‖ ≤ C) :
    ‖f (x + h) - f x - fderiv 𝕜 f x h - (2 : ℝ)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) x h h‖ ≤
      C / 6 * ‖h‖ ^ 3 := by
  set φ := fderiv 𝕜 (fderiv 𝕜 f)
  -- the second derivative is `C ‖h‖`-Lipschitz along the segment
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ ↦ φ (x + (s : 𝕜) • h))
      (fderiv 𝕜 φ (x + (t : 𝕜) • h) h) (Icc 0 1) t := fun t ht ↦
    ((((hf t ht).fderiv_right (m := 2) le_rfl).fderiv_right (m := 1) (by norm_num))
      |>.differentiableAt one_ne_zero |>.hasFDerivAt.hasDerivAt_comp_real_line).hasDerivWithinAt
  have hlip : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (x + (t : 𝕜) • h) - φ x‖ ≤ C * ‖h‖ * t := by
    intro t ht
    have := norm_image_sub_le_of_norm_deriv_le_segment' (C := C * ‖h‖) hd (fun s hs ↦ ?_) t ht
    · simpa using this
    calc ‖fderiv 𝕜 φ (x + (s : 𝕜) • h) h‖ ≤ ‖fderiv 𝕜 φ (x + (s : 𝕜) • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖h‖ := by
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right (hC s (Ico_subset_Icc_self hs)) (norm_nonneg _)
  have hQ := norm_quadraticRemainderForm_le hlip
  rw [taylor_remainder_two_eq_quadraticRemainderForm fun t ht ↦ (hf t ht).of_le (by norm_num),
    norm_smul, norm_inv, Real.norm_two]
  calc 2⁻¹ * ‖quadraticRemainderForm 𝕜 f x h h h‖
      ≤ 2⁻¹ * (‖quadraticRemainderForm 𝕜 f x h‖ * ‖h‖ * ‖h‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ 2⁻¹ * (C * ‖h‖ / 3 * ‖h‖ * ‖h‖) := by gcongr
    _ = C / 6 * ‖h‖ ^ 3 := by ring

/-- **The remainder of order three of a map vanishing to the second order**: if
`f(y) = O(‖y - x‖²)` at `x`, then `f x = 0` and `D f(x) = 0`, so that the Taylor polynomial of
order `2` at `x` is `½ D² f(x)(h, h)`; for `f` of class `C³` at the points of the segment
`x + [0, 1] h`, with `‖D³ f‖ ≤ C` there, `‖f (x + h) - ½ D² f(x)(h, h)‖ ≤ C ‖h‖³ / 6`
(`norm_taylor_remainder_two_le`). -/
theorem norm_sub_taylor_two_le_of_isBigO [CompleteSpace F] {C : ℝ}
    (h₂ : f =O[nhds x] fun y ↦ ‖y - x‖ ^ 2)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt 𝕜 3 f (x + (t : 𝕜) • h))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv 𝕜 3 f (x + (t : 𝕜) • h)‖ ≤ C) :
    ‖f (x + h) - (2 : ℝ)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) x h h‖ ≤ C / 6 * ‖h‖ ^ 3 := by
  have := norm_taylor_remainder_two_le hf hC
  rwa [h₂.eq_zero_of_norm_pow two_ne_zero, (h₂.hasFDerivAt one_lt_two).fderiv,
    zero_apply, sub_zero, sub_zero] at this

end QuadraticRemainderForm
