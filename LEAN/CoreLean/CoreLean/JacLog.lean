module

public import CoreLean.AnalyticSeries
public import CoreLean.TacticBase
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# `lem:jacobian-factor`: the logarithm of a map near the identity

On a complex normed space `V` of finite dimension, for a linear map `T` of a norm less than `1`:
* `logOne T = Σ_{m ≥ 1}(-1)^{m-1}T^m/m`, the series of `log(I + T)`, with `‖log(I + T)‖ ≤ ‖T‖/(1 - ‖T‖)`
  (`norm_logOne_le`);
* `trL`, the trace as a continuous linear functional;
* `exp_trL_logOne`: `exp tr log(I + T) = det(I + T)`.

The proof of the last identity is by differentiation in `t`: on the disc `|t| < r`, `r‖T‖ < 1`, the function
`h(t) = det(I + tT)e^{-tr log(I + tT)}` has the derivative
`h(t)(tr((I + tT)^{-1}T) - tr(T(I + tT)^{-1})) = 0`: the derivative of `det(I + tT)` is `det(I + tT)` times the
derivative at `0` of `s ↦ det(I + sM)`, `M = (I + tT)^{-1}T`, which is `tr M` (`Matrix.derivative_det_one_add_X_smul`),
and the derivative of the series of `log(I + tT)` is `Σ_m(-t)^mT^{m+1} = T(I + tT)^{-1}`, term by term. So
`h(1) = h(0) = 1`.
-/

open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace JacLog

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The coefficient `(-1)^m/(m + 1)` of `T^{m+1}` in `log(I + T)`. -/
def logCoeff (m : ℕ) : ℂ := (-1) ^ m / (m + 1)

lemma norm_logCoeff_le (m : ℕ) : ‖logCoeff m‖ ≤ 1 := by
  unfold logCoeff
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
  have h1 : (1 : ℝ) ≤ ‖((m : ℂ) + 1)‖ := by
    have : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos m
  exact div_le_one_of_le₀ h1 (by positivity)

/-- **`log(I + T)`** by its series. -/
def logOne (T : V →L[ℂ] V) : V →L[ℂ] V := ∑' m : ℕ, logCoeff m • T ^ (m + 1)

omit [FiniteDimensional ℂ V] in
lemma norm_pow_succ_le (T : V →L[ℂ] V) (m : ℕ) : ‖T ^ (m + 1)‖ ≤ ‖T‖ ^ (m + 1) :=
  norm_pow_le' T (Nat.succ_pos m)

omit [FiniteDimensional ℂ V] in
lemma norm_term_le (T : V →L[ℂ] V) (m : ℕ) : ‖logCoeff m • T ^ (m + 1)‖ ≤ ‖T‖ * ‖T‖ ^ m := by
  rw [norm_smul, ← pow_succ']
  calc ‖logCoeff m‖ * ‖T ^ (m + 1)‖ ≤ 1 * ‖T‖ ^ (m + 1) :=
        mul_le_mul (norm_logCoeff_le m) (norm_pow_succ_le T m) (norm_nonneg _) zero_le_one
    _ = ‖T‖ ^ (m + 1) := one_mul _

lemma summable_logOne {T : V →L[ℂ] V} (hT : ‖T‖ < 1) : Summable fun m : ℕ => logCoeff m • T ^ (m + 1) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hT).mul_left ‖T‖) (norm_term_le T)

omit [FiniteDimensional ℂ V] in
/-- **`‖log(I + T)‖ ≤ ‖T‖/(1 - ‖T‖)`**. -/
theorem norm_logOne_le {T : V →L[ℂ] V} (hT : ‖T‖ < 1) : ‖logOne T‖ ≤ ‖T‖ / (1 - ‖T‖) := by
  have hs := (summable_geometric_of_lt_one (norm_nonneg _) hT).mul_left ‖T‖
  calc ‖logOne T‖ ≤ ∑' m : ℕ, ‖T‖ * ‖T‖ ^ m :=
        tsum_of_norm_bounded hs.hasSum (norm_term_le T)
    _ = ‖T‖ / (1 - ‖T‖) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hT, div_eq_mul_inv]

omit [FiniteDimensional ℂ V] in
lemma logOne_zero : logOne (0 : V →L[ℂ] V) = 0 := by
  simp [logOne, zero_pow (Nat.succ_ne_zero _)]

/-- **The trace** as a continuous linear functional on the linear maps of `V`. -/
def trL : (V →L[ℂ] V) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ))

lemma trL_apply (T : V →L[ℂ] V) : trL T = LinearMap.trace ℂ V (T : V →ₗ[ℂ] V) := rfl

lemma trL_mul_comm (S T : V →L[ℂ] V) : trL (S * T) = trL (T * S) := by
  simp only [trL_apply, ContinuousLinearMap.toLinearMap_mul]
  exact LinearMap.trace_mul_comm ℂ _ _

/-- The determinant of a continuous linear map of `V`. -/
def detL (T : V →L[ℂ] V) : ℂ := LinearMap.det (T : V →ₗ[ℂ] V)

omit [FiniteDimensional ℂ V] in
lemma detL_mul (S T : V →L[ℂ] V) : detL (S * T) = detL S * detL T := by
  simp only [detL, ContinuousLinearMap.toLinearMap_mul]
  exact LinearMap.det_comp _ _

omit [FiniteDimensional ℂ V] in
lemma detL_one : detL (1 : V →L[ℂ] V) = 1 := by
  simp [detL, ContinuousLinearMap.toLinearMap_one]

/-- **The derivative of `s ↦ det(I + sM)` at `0` is `tr M`.** -/
lemma hasDerivAt_det_one_add (M : V →L[ℂ] V) :
    HasDerivAt (fun s : ℂ => detL (1 + s • M)) (trL M) 0 := by
  classical
  set b := Module.finBasis ℂ V
  set Mm := LinearMap.toMatrix b b (M : V →ₗ[ℂ] V) with hMm
  set p : Polynomial ℂ := Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • Mm.map Polynomial.C) with hp
  have hval : ∀ s : ℂ, detL (1 + s • M) = p.eval s := fun s => by
    rw [detL, ← LinearMap.det_toMatrix b, hp, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_one, ContinuousLinearMap.toLinearMap_smul,
      map_add, map_smul, LinearMap.toMatrix_one, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, Polynomial.coe_evalRingHom,
      Matrix.one_apply]
    split_ifs <;> simp [Mm] <;> ring
  have hd := Polynomial.hasDerivAt p (0 : ℂ)
  rw [hp, Matrix.derivative_det_one_add_X_smul, ← hp] at hd
  rw [trL_apply, LinearMap.trace_eq_matrix_trace ℂ b]
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => hval s)

/-- **`I + x` is invertible for `‖x‖ < 1`**, with `(I + x)^{-1} = Σ_m(-x)^m`. -/
lemma isUnit_one_add {x : V →L[ℂ] V} (hx : ‖x‖ < 1) : IsUnit (1 + x) := by
  have h : ‖-x‖ < 1 := by rwa [norm_neg]
  have : IsUnit (1 - (-x)) := ⟨Units.oneSub (-x) h, rfl⟩
  rwa [sub_neg_eq_add] at this

/-- **The derivative of `det(I + tT)`** where `‖tT‖ < 1`: `det(I + tT)·tr((I + tT)^{-1}T)`. -/
lemma hasDerivAt_det (T : V →L[ℂ] V) {t : ℂ} (ht : ‖t • T‖ < 1) :
    HasDerivAt (fun s : ℂ => detL (1 + s • T)) (detL (1 + t • T) * trL (Ring.inverse (1 + t • T) * T)) t := by
  set P := 1 + t • T with hP
  have hPu : IsUnit P := isUnit_one_add ht
  set M := Ring.inverse P * T with hM
  have hPM : P * M = T := by rw [hM, ← mul_assoc, Ring.mul_inverse_cancel P hPu, one_mul]
  -- `I + (t + s)T = P(I + sM)`
  have hfac : ∀ s : ℂ, detL (1 + (s + t) • T) = detL P * detL (1 + s • M) := fun s => by
    rw [← detL_mul]
    congr 1
    rw [mul_add, mul_one, mul_smul_comm, hPM, hP, add_smul]
    abel
  have h0 := (hasDerivAt_det_one_add M).const_mul (detL P)
  have h1 : HasDerivAt (fun s : ℂ => detL (1 + (s + t) • T)) (detL P * trL M) 0 :=
    h0.congr_of_eventuallyEq (Eventually.of_forall fun s => hfac s)
  have h1' : HasDerivAt (fun s : ℂ => detL (1 + (s + t) • T)) (detL P * trL M) (t - t) := by rwa [sub_self]
  have h2 := h1'.comp_sub_const t t
  simp only [sub_add_cancel] at h2
  exact h2

/-- The terms of the series of `log(I + tT)` as functions of `t`, and their derivatives. -/
def gTerm (T : V →L[ℂ] V) (m : ℕ) (t : ℂ) : V →L[ℂ] V := (logCoeff m * t ^ (m + 1)) • T ^ (m + 1)

def gTerm' (T : V →L[ℂ] V) (m : ℕ) (t : ℂ) : V →L[ℂ] V := ((-t) ^ m) • T ^ (m + 1)

omit [FiniteDimensional ℂ V] in
lemma hasDerivAt_gTerm (T : V →L[ℂ] V) (m : ℕ) (t : ℂ) : HasDerivAt (gTerm T m) (gTerm' T m t) t := by
  have h := ((hasDerivAt_pow (m + 1) t).const_mul (logCoeff m)).smul_const (T ^ (m + 1))
  convert h using 1
  show ((-t) ^ m) • T ^ (m + 1) = _
  congr 1
  unfold logCoeff
  have hm : ((m : ℂ) + 1) ≠ 0 := by
    have : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  push_cast
  rw [neg_pow]
  field_simp
  rfl

omit [FiniteDimensional ℂ V] in
lemma logOne_smul (T : V →L[ℂ] V) (t : ℂ) : logOne (t • T) = ∑' m : ℕ, gTerm T m t := by
  unfold logOne gTerm
  congr 1
  funext m
  rw [smul_pow, smul_smul]

/-- **The derivative of `tr log(I + tT)`**: `tr(T(I + tT)^{-1})`, term by term on the disc `|t| < r`, `r‖T‖ < 1`. -/
lemma hasDerivAt_trLog (T : V →L[ℂ] V) {r : ℝ} (hr : 0 < r) (hrT : r * ‖T‖ < 1) {t : ℂ} (ht : t ∈ ball (0 : ℂ) r) :
    HasDerivAt (fun s : ℂ => trL (logOne (s • T))) (trL (T * Ring.inverse (1 + t • T))) t := by
  have hq : r * ‖T‖ < 1 := hrT
  have hu : Summable fun m : ℕ => r ^ m * ‖T‖ ^ (m + 1) := by
    have := (summable_geometric_of_lt_one (by positivity) hq).mul_left ‖T‖
    refine this.congr fun m => ?_
    rw [mul_pow, pow_succ]; ring
  have hbound : ∀ m (y : ℂ), y ∈ ball (0 : ℂ) r → ‖gTerm' T m y‖ ≤ r ^ m * ‖T‖ ^ (m + 1) := fun m y hy => by
    rw [gTerm', norm_smul, norm_pow, norm_neg]
    have hy' : ‖y‖ ≤ r := (mem_ball_zero_iff.1 hy).le
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy' m) (norm_pow_succ_le T m) (norm_nonneg _)
      (by positivity)
  have hsum0 : Summable fun m => gTerm T m (0 : ℂ) := by
    simp only [gTerm, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_smul]
    exact summable_zero
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun m y _ => hasDerivAt_gTerm T m y) hbound (mem_ball_self hr) hsum0 ht
  -- the sum of the derivatives
  have htT : ‖-(t • T)‖ < 1 := by
    rw [norm_neg, norm_smul]
    have := mem_ball_zero_iff.1 ht
    calc ‖t‖ * ‖T‖ ≤ r * ‖T‖ := mul_le_mul_of_nonneg_right this.le (norm_nonneg _)
      _ < 1 := hq
  have hgeo := geom_series_eq_inverse (-(t • T)) htT
  have hsg : Summable fun m : ℕ => (-(t • T)) ^ m := summable_geometric_of_norm_lt_one htT
  have hsum : ∑' m, gTerm' T m t = T * Ring.inverse (1 + t • T) := by
    rw [sub_neg_eq_add] at hgeo
    rw [← hgeo, ← hsg.tsum_mul_left]
    congr 1
    funext m
    rw [gTerm', ← neg_smul, smul_pow, mul_smul_comm, ← pow_succ']
  rw [← hsum]
  have hf : (fun s : ℂ => trL (logOne (s • T))) = fun s => trL (∑' m, gTerm T m s) :=
    funext fun s => by rw [logOne_smul]
  rw [hf]
  exact trL.hasFDerivAt.comp_hasDerivAt t hd

/-- **`exp tr log(I + T) = det(I + T)`** for `‖T‖ < 1` (see the module documentation). -/
theorem exp_trL_logOne {T : V →L[ℂ] V} (hT : ‖T‖ < 1) :
    Complex.exp (trL (logOne T)) = detL (1 + T) := by
  set r : ℝ := 2 / (1 + ‖T‖) with hr
  have hT0 := norm_nonneg T
  have hr0 : 0 < r := by positivity
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ (by positivity)]; linarith
  have hrT : r * ‖T‖ < 1 := by
    rw [hr, div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  have hsm : ∀ t ∈ ball (0 : ℂ) r, ‖t • T‖ < 1 := fun t ht => by
    rw [norm_smul]
    calc ‖t‖ * ‖T‖ ≤ r * ‖T‖ := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 ht).le hT0
      _ < 1 := hrT
  -- `h(t) = det(I + tT)e^{-tr log(I + tT)}` has the derivative `0`
  set h : ℂ → ℂ := fun t => detL (1 + t • T) * Complex.exp (-trL (logOne (t • T))) with hh
  have hderiv : ∀ t ∈ ball (0 : ℂ) r, HasDerivAt h 0 t := fun t ht => by
    have h1 := hasDerivAt_det T (hsm t ht)
    have h2 := ((hasDerivAt_trLog T hr0 hrT ht).neg).cexp
    have h3 := h1.mul h2
    convert h3 using 1
    rw [trL_mul_comm (Ring.inverse (1 + t • T)) T]
    ring
  have hdiff : DifferentiableOn ℂ h (ball (0 : ℂ) r) := fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  have hzero : ∀ t ∈ ball (0 : ℂ) r, fderivWithin ℂ h (ball (0 : ℂ) r) t = 0 := fun t ht => by
    rw [fderivWithin_of_isOpen isOpen_ball ht, (hderiv t ht).hasFDerivAt.fderiv]
    ext; simp
  have h01 := (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero hdiff hzero (mem_ball_self hr0)
    (show (1 : ℂ) ∈ ball (0 : ℂ) r by rw [mem_ball_zero_iff, norm_one]; exact hr1)
  have hh0 : h 0 = 1 := by simp [hh, logOne_zero, detL_one]
  have hh1 : h 1 = detL (1 + T) * Complex.exp (-trL (logOne T)) := by simp [hh]
  rw [hh0, hh1] at h01
  have he : Complex.exp (trL (logOne T)) * Complex.exp (-trL (logOne T)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hne : Complex.exp (-trL (logOne T)) ≠ 0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ hne
  rw [he, ← h01]

/-- **`log(I + T)` is holomorphic** on `‖T‖ < 1`. -/
theorem analyticAt_logOne {T : V →L[ℂ] V} (hT : ‖T‖ < 1) : AnalyticAt ℂ logOne T := by
  set R : ℝ := (1 - ‖T‖) / 2 with hR
  set ρ : ℝ := (1 + ‖T‖) / 2 with hρ
  have hT0 := norm_nonneg T
  have hR0 : 0 < R := by rw [hR]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hball : ∀ x ∈ ball T R, ‖x‖ ≤ ρ := fun x hx => by
    have := norm_le_norm_add_norm_sub' x T
    have hd : ‖x - T‖ < R := by rw [← dist_eq_norm]; exact hx
    rw [hρ]; rw [hR] at hd; linarith
  have h := CoreLean.AnalyticSeries.analyticAt_tsum (f := fun (m : ℕ) (x : V →L[ℂ] V) => logCoeff m • x ^ (m + 1))
    (M := fun m => ρ * ρ ^ m) hR0 (fun m x _ => by fun_prop)
    (fun m x hx => (norm_term_le x m).trans (mul_le_mul (hball x hx) (pow_le_pow_left₀ (norm_nonneg _) (hball x hx) m)
      (by positivity) hρ0)) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left ρ)
  exact h

/-- **`|tr T| ≤ (dim V)‖T‖`**: the trace is the sum of the eigenvalues with their multiplicities, each of a modulus
of at most `‖T‖`. -/
theorem norm_trL_le (T : V →L[ℂ] V) : ‖trL T‖ ≤ Module.finrank ℂ V * ‖T‖ := by
  set f : Module.End ℂ V := (T : V →ₗ[ℂ] V)
  have hspl : f.charpoly.Splits := IsAlgClosed.splits _
  rw [trL_apply, Module.End.trace_eq_sum_roots_charpoly_of_splits hspl]
  have hroot : ∀ μ ∈ f.charpoly.roots, ‖μ‖ ≤ ‖T‖ := fun μ hμ => by
    have hr : f.charpoly.IsRoot μ := (Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero).1 hμ
    obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).2 hr).exists_hasEigenvector
    have hTv : T v = μ • v := hv.apply_eq_smul
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv.2
    have h1 : ‖μ‖ * ‖v‖ ≤ ‖T‖ * ‖v‖ := by rw [← norm_smul, ← hTv]; exact T.le_opNorm v
    exact le_of_mul_le_mul_right h1 hv0
  have hcard : f.charpoly.roots.card = Module.finrank ℂ V := by
    rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
  calc ‖f.charpoly.roots.sum‖ ≤ (f.charpoly.roots.map (fun μ => ‖μ‖)).sum := norm_multiset_sum_le _
    _ ≤ (f.charpoly.roots.map (fun _ => ‖T‖)).sum := Multiset.sum_map_le_sum_map _ _ hroot
    _ = Module.finrank ℂ V * ‖T‖ := by rw [Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul]

end JacLog
end CoreLean

end
