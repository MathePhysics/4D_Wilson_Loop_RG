module

public import CoreLean.AnalyticSeries
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # `lem:remainder-local`(iii), RL1: the remainder of the second order as a quadratic form

BALABAN_CORE.tex, the proof of `lem:remainder-local`(iii): for a function `f` holomorphic on the polydisc of the
functions `A` on a finite set of bonds with `‖A(b)‖ < R` at every bond (the ball of the radius `R` of the sup norm),
bounded there by `F`, and `f₃ ≔ f − T₂f`,
* (Taylor's formula along `t ↦ tA`) `f₃(A) = ½∑_{b,b'}𝒬_f(A)(b, b')(A(b), A(b'))`, with the entries
  `𝒬_f(A)(b, b') = 2∫₀¹(1 − t)(∂_b∂_{b'}f(tA) − ∂_b∂_{b'}f(0)) dt` (`taylor_three`);
* the entries are symmetric, `𝒬_f(A)(b, b')(X, Y) = 𝒬_f(A)(b', b)(Y, X)` (`Qf_symm`), and vanish at `A = 0`
  (`Qf_zero`);
* for `‖A‖ ≤ R/2`, `‖𝒬_f(A)(b, b')‖ ≤ 243F‖A‖/R³` (`norm_Qf_le`).
The entries are the bilinear forms of the second derivative in the values at `b` and `b'`; the core's maps of `𝔤^c` are
their representatives with respect to the trace pairing. The core bounds the difference of the second derivatives by the
lemma of Schwarz on the polydisc of the radius `3R/4`; here it is the mean value inequality with Cauchy's estimate
`‖D³f‖ ≤ 729F/R³` on the ball of the radius `2R/3` (`norm_iteratedFDeriv_le` with `ρ = R/9`), which gives the bound of
the same form, `C F g³‖A‖_∞ r^{-3}` for `R = r/g`.
* `T2`, `d2`, `Qf`, `taylor_three`, `Qf_symm`, `Qf_zero`, `norm_Qf_le`. -/

open Metric Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Taylor polynomial of the degree `2` at `0`, `T₂f(A) = f(0) + Df(0)A + ½D²f(0)(A, A)`. -/
def T2 (f : (ι → E) → ℂ) (A : ι → E) : ℂ :=
  f 0 + fderiv ℂ f 0 A + 1 / 2 * fderiv ℂ (fderiv ℂ f) 0 A A

/-- The second derivative in the values at `b` and `b'`, `∂_b∂_{b'}f(A)`. -/
def d2 (f : (ι → E) → ℂ) (A : ι → E) (b b' : ι) : E →L[ℂ] E →L[ℂ] ℂ :=
  (fderiv ℂ (fderiv ℂ f) A).bilinearComp (ContinuousLinearMap.single ℂ (fun _ : ι => E) b)
    (ContinuousLinearMap.single ℂ (fun _ : ι => E) b')

/-- The form `2∫₀¹(1 − t)(D²f(tA) − D²f(0)) dt` of the functions on the bonds. -/
def Hf (f : (ι → E) → ℂ) (A : ι → E) : (ι → E) →L[ℂ] (ι → E) →L[ℂ] ℂ :=
  (2 : ℂ) • ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) • (fderiv ℂ (fderiv ℂ f) ((t : ℂ) • A) - fderiv ℂ (fderiv ℂ f) 0)

/-- The entries `𝒬_f(A)(b, b') = 2∫₀¹(1 − t)(∂_b∂_{b'}f(tA) − ∂_b∂_{b'}f(0)) dt`. -/
def Qf (f : (ι → E) → ℂ) (A : ι → E) (b b' : ι) : E →L[ℂ] E →L[ℂ] ℂ :=
  (Hf f A).bilinearComp (ContinuousLinearMap.single ℂ (fun _ : ι => E) b)
    (ContinuousLinearMap.single ℂ (fun _ : ι => E) b')

lemma norm_bilinearComp_le {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H] (L : F →L[ℂ] G →L[ℂ] ℂ) (g : H →L[ℂ] F)
    (h : H →L[ℂ] G) : ‖L.bilinearComp g h‖ ≤ ‖L‖ * ‖g‖ * ‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  rw [ContinuousLinearMap.bilinearComp_apply]
  calc ‖L (g X) (h Y)‖ ≤ ‖L (g X)‖ * ‖h Y‖ := (L (g X)).le_opNorm _
    _ ≤ (‖L‖ * ‖g X‖) * (‖h‖ * ‖Y‖) := by
        gcongr
        · exact L.le_opNorm _
        · exact h.le_opNorm _
    _ ≤ (‖L‖ * (‖g‖ * ‖X‖)) * (‖h‖ * ‖Y‖) := by gcongr; exact g.le_opNorm _
    _ = ‖L‖ * ‖g‖ * ‖h‖ * ‖X‖ * ‖Y‖ := by ring

omit [CompleteSpace E] in
lemma d2_sub (f : (ι → E) → ℂ) (A B : ι → E) (b b' : ι) :
    d2 f A b b' - d2 f B b b' = (fderiv ℂ (fderiv ℂ f) A - fderiv ℂ (fderiv ℂ f) B).bilinearComp
      (ContinuousLinearMap.single ℂ (fun _ : ι => E) b) (ContinuousLinearMap.single ℂ (fun _ : ι => E) b') := by
  ext X Y
  simp [d2]

omit [CompleteSpace E] in
lemma norm_single_le (b : ι) : ‖ContinuousLinearMap.single ℂ (fun _ : ι => E) b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => by
    rw [one_mul, ContinuousLinearMap.single_apply, Pi.norm_single]

omit [DecidableEq ι] [CompleteSpace E] in
lemma line_mem {R : ℝ} {A : ι → E} (hA : A ∈ ball (0 : ι → E) R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) • A ∈ ball (0 : ι → E) R := by
  rw [mem_ball_zero_iff] at hA ⊢
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖A‖ ≤ 1 * ‖A‖ := by gcongr; exact ht.2
    _ < R := by rw [one_mul]; exact hA

variable {f : (ι → E) → ℂ} {R F : ℝ}

omit [DecidableEq ι] [CompleteSpace E] in
/-- The derivatives along the complex line `z ↦ zA`. -/
lemma hasDerivAt_line (hf : AnalyticOnNhd ℂ f (ball 0 R)) {A : ι → E} {z : ℂ} (hz : z • A ∈ ball (0 : ι → E) R) :
    HasDerivAt (fun w : ℂ => f (w • A)) (fderiv ℂ f (z • A) A) z ∧
    HasDerivAt (fun w : ℂ => fderiv ℂ f (w • A) A) (fderiv ℂ (fderiv ℂ f) (z • A) A A) z := by
  have hl : HasDerivAt (fun w : ℂ => w • A) A z := by simpa using (hasDerivAt_id z).smul_const A
  refine ⟨((hf _ hz).differentiableAt.hasFDerivAt).comp_hasDerivAt z hl, ?_⟩
  have h2 : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) (z • A)) (z • A) :=
    ((hf.fderiv _ hz).differentiableAt).hasFDerivAt
  have h3 := ((ContinuousLinearMap.apply ℂ ℂ A).hasFDerivAt.comp (z • A) h2).comp_hasDerivAt z hl
  convert h3 using 1 <;> rfl

omit [DecidableEq ι] [CompleteSpace E] in
/-- **Taylor's formula with the integral remainder of the order `3`.** -/
lemma taylor_integral (hf : AnalyticOnNhd ℂ f (ball 0 R)) {A : ι → E} (hA : A ∈ ball (0 : ι → E) R) :
    f A - T2 f A = ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) *
      (fderiv ℂ (fderiv ℂ f) ((t : ℂ) • A) A A - fderiv ℂ (fderiv ℂ f) 0 A A) := by
  set φ1 : ℝ → ℂ := fun t => fderiv ℂ f ((t : ℂ) • A) A
  set φ2 : ℝ → ℂ := fun t => fderiv ℂ (fderiv ℂ f) ((t : ℂ) • A) A A
  -- `ψ(t) = f(tA) + (1 − t)φ'(t)` has the derivative `(1 − t)φ''(t)`
  have hψ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f ((t : ℂ) • A) + ((1 - t : ℝ) : ℂ) * φ1 t)
      (((1 - t : ℝ) : ℂ) * φ2 t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨h1, h2⟩ := hasDerivAt_line hf (line_mem hA ht)
    have h1' := h1.comp_ofReal
    have h2' := h2.comp_ofReal
    have hc : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1) t := by
      have := ((hasDerivAt_id t).const_sub 1).ofReal_comp
      simpa using this
    have := h1'.add (hc.mul h2')
    convert this using 1
    simp only [φ2]
    ring
  have hcont : ContinuousOn φ2 (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd : ContinuousAt (fderiv ℂ (fderiv ℂ f)) ((t : ℂ) • A) :=
      (hf.fderiv.fderiv _ (line_mem hA ht)).continuousAt
    have hg : ContinuousAt (fun w : ℂ => fderiv ℂ (fderiv ℂ f) (w • A)) (t : ℂ) :=
      ContinuousAt.comp (g := fderiv ℂ (fderiv ℂ f)) (f := fun w : ℂ => w • A) hd
        ((continuous_id.smul continuous_const).continuousAt)
    have hg2 : ContinuousAt (fun w : ℂ => fderiv ℂ (fderiv ℂ f) (w • A) A A) (t : ℂ) :=
      (hg.clm_apply continuousAt_const).clm_apply continuousAt_const
    exact (hg2.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => ((1 - t : ℝ) : ℂ) * φ2 t) volume 0 1 :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.mul hcont).intervalIntegrable
  have hftc := integral_eq_sub_of_hasDerivAt hψ hint
  have hsplit : ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * (φ2 t - φ2 0) =
      (∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * φ2 t) - (∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ)) * φ2 0 := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hint]
    · congr 1; funext t; ring
    · exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).intervalIntegrable _ _
  have h1t : ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) = 1 / 2 := by
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_sub, intervalIntegral.integral_const, integral_id]
    · norm_num
    · exact intervalIntegrable_const
    · exact intervalIntegrable_id
  have hφ20 : φ2 0 = fderiv ℂ (fderiv ℂ f) 0 A A := by simp [φ2]
  show f A - T2 f A = ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * (φ2 t - fderiv ℂ (fderiv ℂ f) 0 A A)
  rw [← hφ20, hsplit, hftc, h1t]
  simp only [T2, φ1, hφ20, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, sub_self, sub_zero,
    zero_mul, add_zero, one_mul]
  ring

omit [DecidableEq ι] [CompleteSpace E] in
lemma continuousOn_D2_line (hf : AnalyticOnNhd ℂ f (ball 0 R)) {A : ι → E} (hA : A ∈ ball (0 : ι → E) R) :
    ContinuousOn (fun t : ℝ => fderiv ℂ (fderiv ℂ f) ((t : ℂ) • A)) (uIcc 0 1) := by
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hd : ContinuousAt (fderiv ℂ (fderiv ℂ f)) ((t : ℂ) • A) :=
    (hf.fderiv.fderiv _ (line_mem hA ht)).continuousAt
  exact (ContinuousAt.comp (g := fderiv ℂ (fderiv ℂ f)) (f := fun s : ℝ => (s : ℂ) • A) hd
    ((Complex.continuous_ofReal.smul continuous_const).continuousAt)).continuousWithinAt

omit [DecidableEq ι] [CompleteSpace E] in
lemma intervalIntegrable_Hf (hf : AnalyticOnNhd ℂ f (ball 0 R)) {A : ι → E} (hA : A ∈ ball (0 : ι → E) R) :
    IntervalIntegrable (fun t : ℝ => ((1 - t : ℝ) : ℂ) • (fderiv ℂ (fderiv ℂ f) ((t : ℂ) • A) -
      fderiv ℂ (fderiv ℂ f) 0)) volume 0 1 :=
  (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).smul
    ((continuousOn_D2_line hf hA).sub continuousOn_const)).intervalIntegrable

omit [DecidableEq ι] [CompleteSpace E] in
lemma Hf_apply (hf : AnalyticOnNhd ℂ f (ball 0 R)) {A : ι → E} (hA : A ∈ ball (0 : ι → E) R) (X Y : ι → E) :
    Hf f A X Y = 2 * ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) *
      (fderiv ℂ (fderiv ℂ f) ((t : ℂ) • A) X Y - fderiv ℂ (fderiv ℂ f) 0 X Y) := by
  have h1 := intervalIntegrable_Hf hf hA
  have h2 : IntervalIntegrable (fun t : ℝ => (((1 - t : ℝ) : ℂ) • (fderiv ℂ (fderiv ℂ f) ((t : ℂ) • A) -
      fderiv ℂ (fderiv ℂ f) 0)) X) volume 0 1 :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn).smul
      ((continuousOn_D2_line hf hA).sub continuousOn_const)).clm_apply continuousOn_const |>.intervalIntegrable
  simp only [Hf, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.intervalIntegral_apply h1, ContinuousLinearMap.intervalIntegral_apply h2]
  congr 1

/-- **`f₃(A) = ½∑_{b,b'}𝒬_f(A)(b, b')(A(b), A(b'))`.** -/
theorem taylor_three (hf : AnalyticOnNhd ℂ f (ball 0 R)) {A : ι → E} (hA : A ∈ ball (0 : ι → E) R) :
    f A - T2 f A = 1 / 2 * ∑ b, ∑ b', Qf f A b b' (A b) (A b') := by
  have hsum : ∑ b, ∑ b', Qf f A b b' (A b) (A b') = Hf f A A A := by
    have hA' : ∑ b, Pi.single b (A b) = A := Finset.univ_sum_single A
    have e : Hf f A A A = Hf f A (∑ b, Pi.single b (A b)) (∑ b', Pi.single b' (A b')) := by rw [hA']
    rw [e]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, Qf, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.single_apply]
    exact Finset.sum_comm
  rw [hsum, Hf_apply hf hA, taylor_integral hf hA]
  ring

/-- **The entries are symmetric.** -/
theorem Qf_symm (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R)) {A : ι → E} (hA : A ∈ ball (0 : ι → E) R)
    (b b' : ι) (X Y : E) : Qf f A b b' X Y = Qf f A b' b Y X := by
  have hsym : ∀ B ∈ ball (0 : ι → E) R, ∀ V W : ι → E,
      fderiv ℂ (fderiv ℂ f) B V W = fderiv ℂ (fderiv ℂ f) B W V := fun B hB V W =>
    ((hf B hB).contDiffAt (n := ω)).isSymmSndFDerivAt (by simp) V W
  simp only [Qf, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.single_apply]
  rw [Hf_apply hf hA, Hf_apply hf hA]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [hsym _ (line_mem hA ht), hsym 0 (mem_ball_self hR)]

omit [CompleteSpace E] in
/-- **The entries vanish at `A = 0`.** -/
theorem Qf_zero (b b' : ι) : Qf f 0 b b' = 0 := by
  simp [Qf, Hf]

omit [CompleteSpace E] in
/-- **`‖𝒬_f(A)(b, b')‖ ≤ 243F‖A‖/R³` for `‖A‖ ≤ R/2`.** -/
theorem norm_Qf_le (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hb : ∀ A ∈ ball (0 : ι → E) R, ‖f A‖ ≤ F)
    {A : ι → E} (hA : ‖A‖ ≤ R / 2) (b b' : ι) : ‖Qf f A b b'‖ ≤ 243 * F * ‖A‖ / R ^ 3 := by
  have hF : 0 ≤ F := (norm_nonneg _).trans (hb 0 (mem_ball_self hR))
  have hAb : A ∈ ball (0 : ι → E) R := by rw [mem_ball_zero_iff]; linarith
  set K := F / (R / 9) ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  -- Cauchy's estimate of the third derivative on the ball of the radius `2R/3`
  have h3 : ∀ x ∈ ball (0 : ι → E) (2 * R / 3), ‖fderiv ℂ (fderiv ℂ (fderiv ℂ f)) x‖ ≤ K := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have hxR : x ∈ ball (0 : ι → E) R := by rw [mem_ball_zero_iff]; linarith
    have h := AnalyticSeries.norm_iteratedFDeriv_le hf hb 3 (ρ := R / 9) (by positivity) hxR fun z hz => by
      rw [mem_ball_zero_iff]
      have := norm_le_of_mem_closedBall (mem_closedBall.2 (le_refl (dist z x)))
      have h1 : ‖z‖ ≤ dist z x + ‖x‖ := by
        rw [dist_eq_norm]; calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      push_cast at hz
      linarith
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact h
  -- the mean value inequality for the second derivative
  have hmv : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℂ (fderiv ℂ f) ((t : ℂ) • A) - fderiv ℂ (fderiv ℂ f) 0‖ ≤ K * (t * ‖A‖) := by
    intro t ht
    have hs : ∀ x ∈ ball (0 : ι → E) (2 * R / 3), DifferentiableAt ℂ (fderiv ℂ (fderiv ℂ f)) x := fun x hx =>
      (hf.fderiv.fderiv x (by rw [mem_ball_zero_iff] at hx ⊢; linarith)).differentiableAt
    have htA : ‖(t : ℂ) • A‖ = t * ‖A‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hmem : (t : ℂ) • A ∈ ball (0 : ι → E) (2 * R / 3) := by
      rw [mem_ball_zero_iff, htA]
      have : t * ‖A‖ ≤ 1 * (R / 2) := mul_le_mul ht.2 hA (norm_nonneg _) zero_le_one
      linarith
    have h := (convex_ball (0 : ι → E) (2 * R / 3)).norm_image_sub_le_of_norm_fderiv_le hs h3
      (mem_ball_self (by positivity)) hmem
    rwa [sub_zero, htA] at h
  -- the integral
  have hint : ‖Hf f A‖ ≤ 2 * (K * ‖A‖ / 6) := by
    rw [Hf, norm_smul, Complex.norm_ofNat]
    gcongr
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
      (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) • (fderiv ℂ (fderiv ℂ f) ((t : ℂ) • A) - fderiv ℂ (fderiv ℂ f) 0))
      (g := fun t : ℝ => (1 - t) * (K * (t * ‖A‖)))
      (Filter.Eventually.of_forall fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht'.2])]
        exact mul_le_mul_of_nonneg_left (hmv t ht') (by linarith [ht'.2]))
      ((by fun_prop : Continuous fun t : ℝ => (1 - t) * (K * (t * ‖A‖))).intervalIntegrable _ _)
    refine hle.trans (le_of_eq ?_)
    have e : (fun t : ℝ => (1 - t) * (K * (t * ‖A‖))) = fun t => (K * ‖A‖) * (t - t ^ 2) := by
      funext t; ring
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_id
      ((continuous_pow 2).intervalIntegrable _ _), integral_id, integral_pow]
    norm_num
    ring
  calc ‖Qf f A b b'‖ ≤ ‖Hf f A‖ * 1 * 1 := (norm_bilinearComp_le _ _ _).trans (by
        gcongr
        · exact norm_single_le b
        · exact norm_single_le b')
    _ ≤ 2 * (K * ‖A‖ / 6) := by rw [mul_one, mul_one]; exact hint
    _ = 243 * F * ‖A‖ / R ^ 3 := by rw [hK]; field_simp; ring

/-! ### RL6a: sums of the remainders, and the dependence on `gA` -/

/-- **A finite sum of remainders of the third order** (`lem:remainder-local`(iii)): for functions `f_k` holomorphic on the
ball of the radius `R` and bounded there by `F_k`, and numbers `c_k`, `Σ_kc_k(f_k − T₂f_k) = ½Σ_{b,b'}𝒬(b, b')(A(b), A(b'))`
with `𝒬 = Σ_kc_k𝒬_{f_k}`, symmetric, `0` at `A = 0`, and `‖𝒬(A)(b, b')‖ ≤ Σ_k|c_k|·243F_k‖A‖/R³` for `‖A‖ ≤ R/2`. -/
theorem remainder_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → E) → ℂ) (c : κ → ℂ) (F : κ → ℝ) (hR : 0 < R)
    (hf : ∀ k ∈ s, AnalyticOnNhd ℂ (f k) (ball 0 R)) (hb : ∀ k ∈ s, ∀ A ∈ ball (0 : ι → E) R, ‖f k A‖ ≤ F k) :
    (∀ A ∈ ball (0 : ι → E) R, ∑ k ∈ s, c k * (f k A - T2 (f k) A) =
      1 / 2 * ∑ b, ∑ b', (∑ k ∈ s, c k • Qf (f k) A b b') (A b) (A b')) ∧
    (∀ A ∈ ball (0 : ι → E) R, ∀ b b' X Y,
      (∑ k ∈ s, c k • Qf (f k) A b b') X Y = (∑ k ∈ s, c k • Qf (f k) A b' b) Y X) ∧
    (∀ b b', (∑ k ∈ s, c k • Qf (f k) 0 b b') = 0) ∧
    (∀ A : ι → E, ‖A‖ ≤ R / 2 → ∀ b b',
      ‖∑ k ∈ s, c k • Qf (f k) A b b'‖ ≤ ∑ k ∈ s, ‖c k‖ * (243 * F k * ‖A‖ / R ^ 3)) := by
  refine ⟨fun A hA => ?_, fun A hA b b' X Y => ?_, fun b b' => ?_, fun A hA b b' => ?_⟩
  · have h : ∀ k ∈ s, c k * (f k A - T2 (f k) A) = 1 / 2 * ∑ b, ∑ b', (c k • Qf (f k) A b b') (A b) (A b') := by
      intro k hk
      rw [taylor_three (hf k hk) hA, Finset.mul_sum, Finset.mul_sum]
      simp only [Finset.mul_sum, ContinuousLinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [ContinuousLinearMap.sum_apply]
  · simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Qf_symm hR (hf k hk) hA]
  · exact Finset.sum_eq_zero fun k _ => by rw [Qf_zero, smul_zero]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_Qf_le hR (hf k hk) (hb k hk) hA b b') (norm_nonneg _)

/-- **`T₂` commutes with the dilation `A ↦ gA`** (`lem:remainder-local`(iv)): `T₂(ψ(g·))(A) = (T₂ψ)(gA)`. -/
theorem T2_comp_smul {ψ : (ι → E) → ℂ} (g : ℂ) (hψ : AnalyticAt ℂ ψ 0) (A : ι → E) :
    T2 (fun A' => ψ (g • A')) A = T2 ψ (g • A) := by
  have hψ1 : ∀ᶠ x in 𝓝 (0 : ι → E), DifferentiableAt ℂ ψ x := hψ.eventually_analyticAt.mono fun x hx => hx.differentiableAt
  -- the first derivative of `ψ(g·)`
  have hL : ∀ x : ι → E, fderiv ℂ (fun A' => g • A') x = g • ContinuousLinearMap.id ℂ (ι → E) := fun x => by
    have : (fun A' : ι → E => g • A') = fun A' => (g • ContinuousLinearMap.id ℂ (ι → E)) A' := by funext; simp
    rw [this, ContinuousLinearMap.fderiv]
  have hD1 : ∀ᶠ x in 𝓝 (0 : ι → E), fderiv ℂ (fun A' => ψ (g • A')) x = g • (fderiv ℂ ψ (g • x)) := by
    have hc : Filter.Tendsto (fun x : ι → E => g • x) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_const_smul g).tendsto (0 : ι → E))
    filter_upwards [hc.eventually hψ1] with x hx
    have hcomp := (hx.hasFDerivAt.comp x ((g • ContinuousLinearMap.id ℂ (ι → E)).hasFDerivAt (x := x)))
    have e : (fun A' => ψ (g • A')) = ψ ∘ HSMul.hSMul g := rfl
    rw [e, hcomp.fderiv]
    ext v
    simp
  have hD10 : fderiv ℂ (fun A' => ψ (g • A')) 0 = g • fderiv ℂ ψ 0 := by
    rw [hD1.self_of_nhds, smul_zero]
  -- the second derivative
  have hD2 : fderiv ℂ (fderiv ℂ (fun A' => ψ (g • A'))) 0 = g • ((fderiv ℂ (fderiv ℂ ψ) 0).comp
      (g • ContinuousLinearMap.id ℂ (ι → E))) := by
    have hD1' : (fun x => fderiv ℂ (fun A' => ψ (g • A')) x) =ᶠ[𝓝 (0 : ι → E)] fun x => g • fderiv ℂ ψ (g • x) := hD1
    rw [hD1'.fderiv_eq]
    have hd2 : DifferentiableAt ℂ (fderiv ℂ ψ) (g • (0 : ι → E)) := by
      rw [smul_zero]; exact hψ.fderiv.differentiableAt
    have hcomp := (hd2.hasFDerivAt.comp (0 : ι → E) ((g • ContinuousLinearMap.id ℂ (ι → E)).hasFDerivAt))
    have e2 : (fun x : ι → E => g • fderiv ℂ ψ (g • x)) = g • ((fderiv ℂ ψ) ∘ HSMul.hSMul g) := rfl
    rw [e2, fderiv_const_smul (hcomp.differentiableAt), hcomp.fderiv, smul_zero]
  unfold T2
  rw [hD10, hD2]
  simp only [smul_zero, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, map_smul]

end RemainderLocal
end CoreLean
