module

public import CoreLean.RetainedLandauGaugeStatement
public import CoreLean.RetainedLandauDivergenceVertexBounds

@[expose] public section

/-! The physical divergence remainder in the Landau correction. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete
  SFBounds SmallFieldBlocks WalkBridge WalkLocal
open NormedSpace Matrix Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Site[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Form[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Scalar[" S "]" => Form0 N (SequenceAverages.N0 S)

def correctionProduct (l a d : Mat) : Mat :=
  exp (-(Complex.I • l)) * exp (Complex.I • a) * exp (Complex.I • (l + d))

/-- The logarithm of the transformed fluctuation on a single bond. -/
def correctionLog (l a d : Mat) : Mat :=
  (-Complex.I) • LogM (correctionProduct l a d)

/-- The field after the correction, in the exponential chart at the same base. -/
def correctedField (S : SeqDom) (U₀ : Cfg[S]) (A : Form[S]) (lam : Scalar[S]) : Form[S] :=
  fun μ x => (aC S)⁻¹ • correctionLog (lam x) (aC S • A μ x)
    (aC S • D0 (aC S) U₀ lam μ x)

/-- The two linear terms of the divergence have been subtracted. -/
def divergenceRemainder (S : SeqDom) (U₀ : Cfg[S]) (A : Form[S])
    (lam : Scalar[S]) : Scalar[S] :=
  Ds1 (aC S) U₀ (correctedField S U₀ A lam) - Ds1 (aC S) U₀ A - Lap (aC S) U₀ lam

/-- The closed ball in the scaled norm used for the correction. -/
def GaugeCorrectionBound (S : SeqDom) (U₀ : Cfg[S]) (lam : Scalar[S]) (r : ℝ) : Prop :=
  (∀ x, ‖lam x‖ ≤ r) ∧
    (∀ μ x, vectorBlockSpacing S x * ‖D0 (aC S) U₀ lam μ x‖ ≤ r) ∧
    (∀ x, vectorBlockSpacing S x ^ 2 * ‖Lap (aC S) U₀ lam x‖ ≤ r)

/-- The weighted remainder bound and its Lipschitz estimate for the actual corrected field. -/
def GaugeDivergenceEstimates (S : SeqDom) (U₀ : Cfg[S]) (A : Form[S]) (β : ℝ) : Prop :=
  let C : ℝ := 32 * 2 ^ 12 * (S.L : ℝ) ^ 2
  (∀ (lam : Scalar[S]) (r : ℝ), 0 ≤ r → r ≤ (2 : ℝ)⁻¹ ^ 14 →
    GaugeCorrectionBound S U₀ lam r →
    ∀ x, vectorBlockSpacing S x ^ 2 * ‖divergenceRemainder S U₀ A lam x‖ ≤
      C * ((S.L : ℝ) ^ 4 * β + r) * r) ∧
  (∀ (lam lam' : Scalar[S]) (r d : ℝ), 0 ≤ r → 2 * r ≤ (2 : ℝ)⁻¹ ^ 14 →
    0 ≤ d → GaugeCorrectionBound S U₀ lam r → GaugeCorrectionBound S U₀ lam' r →
    GaugeCorrectionBound S U₀ (lam - lam') d →
    ∀ x, vectorBlockSpacing S x ^ 2 *
      ‖divergenceRemainder S U₀ A lam x - divergenceRemainder S U₀ A lam' x‖ ≤
      8 * C * ((S.L : ℝ) ^ 4 * β + 2 * r) * d)

private theorem correctionProduct_near {l a d : Mat}
    (hl : ‖l‖ ≤ 1 / 32) (ha : ‖a‖ ≤ 1 / 32) (hd : ‖d‖ ≤ 1 / 32) :
    ‖correctionProduct l a d - 1‖ ≤ 1 / 4 := by
  have hsum : ‖l‖ + ‖a‖ + ‖l + d‖ ≤ 1 / 8 := by
    linarith [norm_add_le l d]
  have h := (RegularAverages.prod_exp_small
    [-(Complex.I • l), Complex.I • a, Complex.I • (l + d)] (T := 1 / 8)
    (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        norm_neg, norm_smul, Complex.norm_I, one_mul, add_zero]
      linarith) (by norm_num)).2
  norm_num [correctionProduct, mul_assoc] at h ⊢
  exact h

private theorem correctionLog_bound {l a d : Mat}
    (hl : ‖l‖ ≤ 1 / 32) (ha : ‖a‖ ≤ 1 / 32) (hd : ‖d‖ ≤ 1 / 32) :
    ‖correctionLog l a d‖ ≤ 1 / 2 := by
  have h := correctionProduct_near hl ha hd
  have hLog := RegularAverages.norm_LogM_le (h.trans (by norm_num))
  simp only [correctionLog, norm_smul, norm_neg, Complex.norm_I, one_mul]
  linarith

/-- Holomorphy of the correction logarithm in analytic parameters inside the small chart. -/
theorem correctionLog_analytic_at {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {l a d : E → Mat} {p : E}
    (hl : AnalyticAt ℂ l p) (ha : AnalyticAt ℂ a p) (hd : AnalyticAt ℂ d p)
    (hlb : ‖l p‖ ≤ 1 / 32) (hab : ‖a p‖ ≤ 1 / 32) (hdb : ‖d p‖ ≤ 1 / 32) :
    AnalyticAt ℂ (fun p => correctionLog (l p) (a p) (d p)) p := by
  have he₁ : AnalyticAt ℂ (fun q => exp (-(Complex.I • l q))) p :=
    (exp_analytic _).comp_of_eq (hl.const_smul (c := Complex.I)).neg rfl
  have he₂ : AnalyticAt ℂ (fun q => exp (Complex.I • a q)) p :=
    (exp_analytic _).comp_of_eq (ha.const_smul (c := Complex.I)) rfl
  have he₃ : AnalyticAt ℂ (fun q => exp (Complex.I • (l q + d q))) p :=
    (exp_analytic _).comp_of_eq ((hl.add hd).const_smul (c := Complex.I)) rfl
  have hlog := analyticOnNhd_LogM _
    (show ‖correctionProduct (l p) (a p) (d p) - 1‖ < 1 from
      (correctionProduct_near hlb hab hdb).trans_lt (by norm_num))
  exact (hlog.comp_of_eq ((he₁.mul he₂).mul he₃) rfl).const_smul (c := -Complex.I)

private lemma exp_Ad_matrix (W : GLN) (A : Mat) : exp (Ad W A) = Ad W (exp A) := by
  exact (congrArg (fun u : GLN => (u : Mat)) (expU_conj W A)).symm

private lemma correctionLog_covariant (W : GLN) (l a d : Mat) :
    correctionLog (Ad W l) (Ad W a) (Ad W d) = Ad W (correctionLog l a d) := by
  unfold correctionLog correctionProduct
  rw [Ad_smul, ← CoreLean.LogM_Ad]
  simp only [Ad_mul_mul, ← exp_Ad_matrix, Ad_neg, Ad_smul, Ad_add]

private lemma correctionLog_zero_right {l a : Mat}
    (hl : ‖l‖ ≤ 1 / 32) (ha : ‖a‖ ≤ 1 / 32) :
    correctionLog l a 0 = Ad (expU (Complex.I • (-l))) a := by
  let u := expU (Complex.I • (-l))
  have hProd :
      correctionProduct l a 0 = Ad u (exp (Complex.I • a)) := by
    simp [correctionProduct, u, Ad_expU, smul_neg]
  have hNorm : ‖Ad u a‖ < Real.log 2 := by
    have hAd := norm_Ad_exp_sub_le (X := -l) (by simpa using hl) a
    have hErr : ‖Ad u a - a‖ ≤ 6 * (1 / 32) * (1 / 32) := by
      exact hAd.trans (by rw [norm_neg]; gcongr)
    have hSum := norm_add_le (Ad u a - a) a
    rw [sub_add_cancel] at hSum
    linarith [Real.log_two_gt_d9]
  rw [correctionLog, hProd, ← exp_Ad_matrix, Ad_smul,
    LogM_exp (by simpa [norm_smul] using hNorm), smul_smul]
  simp [u]

private def correctionLinear (l : Mat) : Mat →L[ℂ] Mat :=
  fderiv ℂ (fun d => correctionLog l 0 d) 0

private def correctionNonlinear (l a d : Mat) : Mat :=
  correctionLog l a d - Ad (expU (Complex.I • (-l))) a - correctionLinear l d

private lemma correctionLinear_analytic {l : Mat} (hl : ‖l‖ ≤ 1 / 32) :
    AnalyticAt ℂ correctionLinear l := by
  apply SFAnalytic.analyticAt_partial_fderiv (fun p : Mat × Mat => correctionLog p.1 0 p.2)
  exact correctionLog_analytic_at
    ((ContinuousLinearMap.fst ℂ Mat Mat).analyticAt (l, 0)) analyticAt_const
    ((ContinuousLinearMap.snd ℂ Mat Mat).analyticAt (l, 0)) hl (by norm_num) (by norm_num)

private lemma correctionLinear_zero :
    correctionLinear (0 : Mat) = ContinuousLinearMap.id ℂ Mat := by
  unfold correctionLinear
  refine (((ContinuousLinearMap.id ℂ Mat).hasFDerivAt (x := (0 : Mat))).congr_of_eventuallyEq ?_).fderiv
  filter_upwards [ball_mem_nhds (0 : Mat) (show 0 < (1 / 32 : ℝ) by norm_num)] with d hd
  have hd' : ‖Complex.I • d‖ < Real.log 2 := by
    rw [mem_ball_zero_iff] at hd
    simpa [norm_smul] using hd.trans (show (1 / 32 : ℝ) < Real.log 2 by
      linarith [Real.log_two_gt_d9])
  simp [correctionLog, correctionProduct, LogM_exp hd', smul_smul]

private lemma correctionLog_slice_diff {l : Mat} (hl : ‖l‖ ≤ 1 / 32) :
    DifferentiableOn ℂ (fun d => correctionLog l 0 d) (ball 0 (1 / 32)) := by
  intro d hd
  exact (correctionLog_analytic_at analyticAt_const analyticAt_const analyticAt_id hl
    (by norm_num) (mem_ball_zero_iff.mp hd).le).differentiableAt.differentiableWithinAt

private lemma correctionLinear_bound {l : Mat} (hl : ‖l‖ ≤ 1 / 32) :
    ‖correctionLinear l‖ ≤ 16 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have h := SchwarzCauchy.cauchy_fderiv (correctionLog_slice_diff hl)
    (K := 1 / 2) (fun d hd => correctionLog_bound hl (by norm_num) (mem_ball_zero_iff.mp hd).le)
    (mem_ball_self (by norm_num)) v
  change ‖fderiv ℂ (fun d => correctionLog l 0 d) 0 v‖ ≤ 16 * ‖v‖
  rw [sub_self, norm_zero, sub_zero] at h
  convert h using 1 <;> ring

private lemma correctionLinear_lip {l l' : Mat}
    (hl : ‖l‖ ≤ 1 / 64) (hl' : ‖l'‖ ≤ 1 / 64) :
    ‖correctionLinear l - correctionLinear l'‖ ≤ 1024 * ‖l - l'‖ := by
  have h := RelativeAverage.lip_half_ball (R := 1 / 32) (K := 16) (by norm_num)
    (fun x hx => (correctionLinear_analytic (mem_ball_zero_iff.mp hx).le).differentiableAt.differentiableWithinAt)
    (fun x hx => correctionLinear_bound (mem_ball_zero_iff.mp hx).le)
    (by norm_num at hl ⊢; exact hl) (by norm_num at hl' ⊢; exact hl')
  norm_num at h
  exact h

private lemma correctionLog_double_diff {l a d : Mat}
    (hl : ‖l‖ ≤ 1 / 32) (ha : ‖a‖ < 1 / 32) (hd : ‖d‖ < 1 / 32) :
    ‖(correctionLog l a d - correctionLog l a 0) -
      (correctionLog l 0 d - correctionLog l 0 0)‖ ≤ 2048 * ‖a‖ * ‖d‖ := by
  let F : Mat × Mat → Mat := fun p =>
    (correctionLog l p.1 p.2 - correctionLog l p.1 0) -
      (correctionLog l 0 p.2 - correctionLog l 0 0)
  have hFd : DifferentiableOn ℂ F (ball 0 (1 / 32) ×ˢ ball 0 (1 / 32)) := by
    intro p hp
    have h₁ := (mem_ball_zero_iff.mp hp.1).le
    have h₂ := (mem_ball_zero_iff.mp hp.2).le
    have hf := (ContinuousLinearMap.fst ℂ Mat Mat).analyticAt p
    have hs := (ContinuousLinearMap.snd ℂ Mat Mat).analyticAt p
    have h1 := correctionLog_analytic_at analyticAt_const hf hs hl h₁ h₂
    have h2 := correctionLog_analytic_at analyticAt_const hf
      (analyticAt_const (v := (0 : Mat))) hl h₁ (by norm_num)
    have h3 := correctionLog_analytic_at analyticAt_const
      (analyticAt_const (v := (0 : Mat))) hs hl (by norm_num) h₂
    exact ((h1.sub h2).sub (h3.sub analyticAt_const)).differentiableAt.differentiableWithinAt
  have hFb : ∀ x ∈ ball 0 (1 / 32), ∀ y ∈ ball 0 (1 / 32), ‖F (x, y)‖ ≤ 2 := by
    intro x hx y hy
    have hx' := (mem_ball_zero_iff.mp hx).le
    have hy' := (mem_ball_zero_iff.mp hy).le
    have h1 := correctionLog_bound hl hx' hy'
    have h2 := correctionLog_bound (d := 0) hl hx' (by norm_num)
    have h3 := correctionLog_bound (a := 0) hl (by norm_num) hy'
    have h4 := correctionLog_bound (a := 0) (d := 0) hl (by norm_num) (by norm_num)
    have hb1 := norm_sub_le (correctionLog l x y) (correctionLog l x 0)
    have hb2 := norm_sub_le (correctionLog l 0 y) (correctionLog l 0 0)
    dsimp only [F]
    exact (norm_sub_le _ _).trans (by linarith)
  have h := (RelativeAverage.holomorphic_estimates (by norm_num) (by norm_num) hFd hFb).1
    (fun x => by simp [F]) (fun y => by simp [F])
    a (mem_ball_zero_iff.mpr ha) d (mem_ball_zero_iff.mpr hd)
  convert h using 1 <;> norm_num [F, div_eq_mul_inv] <;> ring

private lemma correctionLog_quadratic {l d : Mat}
    (hl : ‖l‖ ≤ 1 / 32) (hd : ‖d‖ < 1 / 32) :
    ‖correctionLog l 0 d - correctionLinear l d‖ ≤ 1024 * ‖d‖ ^ 2 := by
  let f : Mat → Mat := (fun d => correctionLog l 0 d) - ⇑(correctionLinear l)
  have h0 : correctionLog l 0 0 = 0 := by
    rw [correctionLog_zero_right hl (by norm_num)]
    simp [Ad]
  have hf0 : f 0 = 0 := by simp [f, h0]
  have hFd := correctionLog_slice_diff hl
  have hder : HasFDerivAt (fun d => correctionLog l 0 d) (correctionLinear l) 0 :=
    (hFd.differentiableAt (ball_mem_nhds _ (by norm_num))).hasFDerivAt
  have hfDer : HasFDerivAt f (0 : Mat →L[ℂ] Mat) 0 := by
    change HasFDerivAt _ _ _
    rw [← sub_self (correctionLinear l)]
    exact hder.sub (correctionLinear l).hasFDerivAt
  have hfD : DifferentiableOn ℂ f (ball 0 (1 / 32)) :=
    hFd.sub (correctionLinear l).differentiable.differentiableOn
  have hfB : ∀ d ∈ ball 0 (1 / 32), ‖f d - f 0‖ ≤ 1 := by
    intro d hd
    have hd' := (mem_ball_zero_iff.mp hd).le
    rw [hf0, sub_zero]
    change ‖correctionLog l 0 d - correctionLinear l d‖ ≤ 1
    have hLinear : ‖correctionLinear l d‖ ≤ 1 / 2 := calc
      ‖correctionLinear l d‖ ≤ ‖correctionLinear l‖ * ‖d‖ := (correctionLinear l).le_opNorm d
      _ ≤ 16 * (1 / 32) := mul_le_mul (correctionLinear_bound hl) hd' (norm_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
    have hLog := correctionLog_bound (a := 0) hl (by norm_num) hd'
    exact (norm_sub_le _ _).trans (by linarith)
  have h := SchwarzCauchy.schwarz_two hfD hfB hfDer (mem_ball_zero_iff.mpr hd)
  rw [hf0, sub_zero] at h
  convert h using 1 <;> simp only [f, Pi.sub_apply, sub_zero, one_mul] <;> ring

private lemma correctionNonlinear_bound {l a d : Mat} (hl : ‖l‖ ≤ 1 / 32)
    (ha : ‖a‖ < 1 / 32) (hd : ‖d‖ < 1 / 32) :
    ‖correctionNonlinear l a d‖ ≤ 4096 * (‖a‖ + ‖d‖) * ‖d‖ := by
  have hZero : correctionLog l 0 0 = 0 := by
    rw [correctionLog_zero_right hl (by norm_num)]
    simp [Ad]
  have hMix := correctionLog_double_diff hl ha hd
  rw [correctionLog_zero_right hl ha.le, hZero, sub_zero] at hMix
  have hQuad := correctionLog_quadratic hl hd
  have hSplit : correctionNonlinear l a d =
      (correctionLog l a d - Ad (expU (Complex.I • (-l))) a - correctionLog l 0 d) +
        (correctionLog l 0 d - correctionLinear l d) := by
    unfold correctionNonlinear
    abel
  rw [hSplit]
  exact (norm_add_le _ _).trans (by
    nlinarith [norm_nonneg a, norm_nonneg d, mul_nonneg (norm_nonneg a) (norm_nonneg d), sq_nonneg ‖d‖])

private def correctionAdjoint (l : Mat) : Mat →L[ℂ] Mat :=
  RelativeAverage.AdL (expU (Complex.I • (-l)))

private lemma correctionLog_split (l a d : Mat) :
    correctionLog l a d =
      correctionAdjoint l a + correctionLinear l d + correctionNonlinear l a d := by
  change correctionLog l a d = Ad (expU (Complex.I • (-l))) a +
    correctionLinear l d + correctionNonlinear l a d
  unfold correctionNonlinear
  abel

private def correctionDifferenceError (c : ℂ) (l m a b d e : Mat) : Mat :=
  c⁻¹ • ((correctionAdjoint m - correctionAdjoint l) b +
    (correctionLinear m - correctionLinear l) e +
    c⁻¹ • (correctionNonlinear m (c • b) (c • e) - correctionNonlinear l (c • a) (c • d)))

private lemma correctionDifference_split {c : ℂ} (hc : c ≠ 0) (l m a b d e : Mat) :
    c⁻¹ • (c⁻¹ • correctionLog m (c • b) (c • e) -
      c⁻¹ • correctionLog l (c • a) (c • d)) =
      correctionAdjoint l (c⁻¹ • (b - a)) + correctionLinear l (c⁻¹ • (e - d)) +
        correctionDifferenceError c l m a b d e := by
  rw [correctionLog_split m, correctionLog_split l]
  simp only [correctionDifferenceError, map_smul, map_sub, ContinuousLinearMap.sub_apply,
    smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]
  module

private lemma correctionDifferenceError_bound {c : ℂ} (hc : c ≠ 0) {l m a b d e : Mat}
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hl : ‖l‖ ≤ 1 / 64) (hm : ‖m‖ ≤ 1 / 64) (hDiff : ‖m - l‖ ≤ ‖c‖ * R)
    (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) (hd : ‖d‖ ≤ R) (he : ‖e‖ ≤ R)
    (has : ‖c • a‖ < 1 / 32) (hbs : ‖c • b‖ < 1 / 32)
    (hds : ‖c • d‖ < 1 / 32) (hes : ‖c • e‖ < 1 / 32) :
    ‖correctionDifferenceError c l m a b d e‖ ≤ 16384 * (K + R) * R := by
  have hcpos := norm_pos_iff.mpr hc
  have hAdj := norm_Ad_exp_sub_Ad_exp_le (X := -l) (X' := -m)
    (by rw [norm_neg]; exact hl.trans (by norm_num))
    (by rw [norm_neg]; exact hm.trans (by norm_num)) b
  rw [show -m - -l = -(m - l) by abel, norm_neg] at hAdj
  have hAdj' : ‖(correctionAdjoint m - correctionAdjoint l) b‖ ≤ 8 * (‖c‖ * R) * K :=
    hAdj.trans (by gcongr)
  have hLin : ‖(correctionLinear m - correctionLinear l) e‖ ≤ 1024 * (‖c‖ * R) * R :=
    ((correctionLinear m - correctionLinear l).le_opNorm e).trans
      (by gcongr; exact (correctionLinear_lip hm hl).trans (by gcongr))
  have hNonl : ∀ x a' d' : Mat, ‖x‖ ≤ 1 / 32 → ‖c • a'‖ < 1 / 32 →
      ‖c • d'‖ < 1 / 32 → ‖a'‖ ≤ K → ‖d'‖ ≤ R →
      ‖correctionNonlinear x (c • a') (c • d')‖ ≤
        4096 * (‖c‖ * K + ‖c‖ * R) * (‖c‖ * R) := by
    intro x a' d' hx ha' hd' hka hdr
    calc
      _ ≤ 4096 * (‖c • a'‖ + ‖c • d'‖) * ‖c • d'‖ :=
        correctionNonlinear_bound hx ha' hd'
      _ ≤ _ := by rw [norm_smul, norm_smul]; gcongr
  have hNonl₁ := hNonl m b e (hm.trans (by norm_num)) hbs hes hb he
  have hNonl₂ := hNonl l a d (hl.trans (by norm_num)) has hds ha hd
  have hNonlSum :
      ‖correctionNonlinear m (c • b) (c • e) - correctionNonlinear l (c • a) (c • d)‖ ≤
        8192 * (‖c‖ * K + ‖c‖ * R) * (‖c‖ * R) := by
    exact (norm_sub_le _ _).trans (by linarith)
  unfold correctionDifferenceError
  rw [norm_smul, norm_inv]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  calc
    _ ≤ ‖c‖⁻¹ * (8 * (‖c‖ * R) * K + 1024 * (‖c‖ * R) * R +
        ‖c‖⁻¹ * (8192 * (‖c‖ * K + ‖c‖ * R) * (‖c‖ * R))) := by
      rw [norm_smul, norm_inv]
      gcongr
      exact (norm_add_le _ _).trans (add_le_add hAdj' hLin)
    _ = 8 * R * K + 1024 * R * R + 8192 * (K + R) * R := by
      field_simp [hcpos.ne']
      <;> ring
    _ ≤ _ := by nlinarith [mul_nonneg hK hR, sq_nonneg R]

private def correctionBondError (S : SeqDom) (U₀ : Cfg[S]) (A : Form[S])
    (lam : Scalar[S]) (μ : Fin 4) (x : Site[S]) : Mat :=
  let y := x - unit (SequenceAverages.N0 S) μ
  let T := U₀.val ⟨x, μ, false⟩
  correctionDifferenceError (aC S) (lam x) (Ad T (lam y))
    (A μ x) (Ad T (A μ y)) (D0 (aC S) U₀ lam μ x) (Ad T (D0 (aC S) U₀ lam μ y))

private lemma correctedDivergence_split (S : SeqDom) (U₀ : Cfg[S]) (A : Form[S])
    (lam : Scalar[S]) (x : Site[S]) :
    Ds1 (aC S) U₀ (correctedField S U₀ A lam) x =
      correctionAdjoint (lam x) (Ds1 (aC S) U₀ A x) +
        correctionLinear (lam x) (Lap (aC S) U₀ lam x) +
        ∑ μ, correctionBondError S U₀ A lam μ x := by
  simp only [Ds1, Lap, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [Dbw, correctedField, Ad_smul, ← correctionLog_covariant, correctionBondError]
  exact correctionDifference_split (aC_ne S) _ _ _ _ _ _

theorem a0_le_correctionSpacing (S : SeqDom) (x : Site[S]) :
    a0 S ≤ vectorBlockSpacing S x := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L.trans' (by decide)
  unfold vectorBlockSpacing
  simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := S.toDomSeq.sc x)) (a0_pos S).le

private lemma correctionSpacing_neighbor (S : SeqDom)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (μ : Fin 4) (x : Site[S]) :
    vectorBlockSpacing S x ≤ (S.L : ℝ) * vectorBlockSpacing S (x - unit (SequenceAverages.N0 S) μ) := by
  have hOne : landauWeightOfRate (S := S) 0 (fun _ => 1) :=
    ⟨fun _ => by norm_num, fun _ _ => by simp⟩
  exact (landau_near_weight_spacing (by norm_num) hRM _ hOne x _
    ((d1_sub_unit_le x μ).trans (by norm_num))).2

private lemma correctionSpacing_moved_bound (S : SeqDom)
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (μ : Fin 4) (x : Site[S])
    {Y : Mat} {B : ℝ} (hB : vectorBlockSpacing S (x - unit (SequenceAverages.N0 S) μ) * ‖Y‖ ≤ B) :
    vectorBlockSpacing S x * ‖Y‖ ≤ (S.L : ℝ) * B := by
  calc
    _ ≤ ((S.L : ℝ) * vectorBlockSpacing S (x - unit (SequenceAverages.N0 S) μ)) * ‖Y‖ :=
      mul_le_mul_of_nonneg_right (correctionSpacing_neighbor S hRM μ x) (norm_nonneg _)
    _ = (S.L : ℝ) * (vectorBlockSpacing S (x - unit (SequenceAverages.N0 S) μ) * ‖Y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

private lemma correctionBondError_weighted_bound (S : SeqDom) (U₀ : Cfg[S])
    (A : Form[S]) (lam : Scalar[S])
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : ∀ μ x, ((U₀ μ x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (hKs : K ≤ (2 : ℝ)⁻¹ ^ 14)
    (hrs : r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ K)
    (hLam : GaugeCorrectionBound S U₀ lam r) (μ : Fin 4) (x : Site[S]) :
    vectorBlockSpacing S x ^ 2 * ‖correctionBondError S U₀ A lam μ x‖ ≤
      16384 * (S.L : ℝ)^2 * (K + r) * r := by
  let y := x - unit (SequenceAverages.N0 S) μ
  let T := U₀.val ⟨x, μ, false⟩
  let s := vectorBlockSpacing S x
  let k := (S.L : ℝ) * K / s
  let t := (S.L : ℝ) * r / s
  have hs : 0 < s := vectorBlockSpacing_pos S x
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L.trans' (by decide)
  have hTu : (T : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    change ((U₀.val ⟨x, μ, false⟩ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
    simp only [Config.val, Bool.false_eq_true, ite_false]
    exact SupportCont.unitary_inv (hU μ y)
  have hScaleNorm : ‖aC S‖ = a0 S := by
    simp [aC, abs_of_pos (a0_pos S)]
  have hsmall {z : Site[S]} {Z : Mat} {p : ℝ}
      (h : vectorBlockSpacing S z * ‖Z‖ ≤ p) (hp : p ≤ (2 : ℝ)⁻¹ ^ 14) :
      ‖aC S • Z‖ < 1 / 32 := by
    rw [norm_smul, hScaleNorm]
    exact ((mul_le_mul_of_nonneg_right (a0_le_correctionSpacing S z) (norm_nonneg _)).trans
      (h.trans hp)).trans_lt (by norm_num)
  have hAt : ‖A μ x‖ ≤ k := by
    apply (le_div_iff₀ hs).mpr
    rw [mul_comm]
    exact (hA μ x).trans (le_mul_of_one_le_left hK hL)
  have hAy : ‖Ad T (A μ y)‖ ≤ k := by
    rw [SupportCont.opNorm_Ad_unitary hTu]
    apply (le_div_iff₀ hs).mpr
    rw [mul_comm]
    exact correctionSpacing_moved_bound S hRM μ x (hA μ y)
  have hDt : ‖D0 (aC S) U₀ lam μ x‖ ≤ t := by
    apply (le_div_iff₀ hs).mpr
    rw [mul_comm]
    exact (hLam.2.1 μ x).trans (le_mul_of_one_le_left hr hL)
  have hDy : ‖Ad T (D0 (aC S) U₀ lam μ y)‖ ≤ t := by
    rw [SupportCont.opNorm_Ad_unitary hTu]
    apply (le_div_iff₀ hs).mpr
    rw [mul_comm]
    exact correctionSpacing_moved_bound S hRM μ x (hLam.2.1 μ y)
  have hDiff : Ad T (lam y) - lam x = -(aC S • Ad T (D0 (aC S) U₀ lam μ y)) := by
    have h := Dbw_eq_neg_Ad_Dfw (aC S) U₀ μ lam x
    change (aC S)⁻¹ • (Ad T (lam y) - lam x) = -Ad T (D0 (aC S) U₀ lam μ y) at h
    have hc := congrArg (fun Z : Mat => aC S • Z) h
    simpa only [smul_smul, mul_inv_cancel₀ (aC_ne S), one_smul, smul_neg] using hc
  have hDiffB : ‖Ad T (lam y) - lam x‖ ≤ ‖aC S‖ * t := by
    rw [hDiff, norm_neg, norm_smul]
    gcongr
  have h := correctionDifferenceError_bound (aC_ne S) (K := k) (R := t)
    (by dsimp [k]; positivity) (by dsimp [t]; positivity)
    ((hLam.1 x).trans (hrs.trans (by norm_num)))
    (by rw [SupportCont.opNorm_Ad_unitary hTu]; exact (hLam.1 y).trans (hrs.trans (by norm_num)))
    hDiffB hAt hAy hDt hDy
    (hsmall (hA μ x) hKs)
    (by rw [norm_smul, SupportCont.opNorm_Ad_unitary hTu, ← norm_smul]; exact hsmall (hA μ y) hKs)
    (hsmall (hLam.2.1 μ x) hrs)
    (by rw [norm_smul, SupportCont.opNorm_Ad_unitary hTu, ← norm_smul]; exact hsmall (hLam.2.1 μ y) hrs)
  calc
    _ ≤ s ^ 2 * (16384 * (k + t) * t) := by
      exact mul_le_mul_of_nonneg_left h (sq_nonneg s)
    _ = _ := by
      dsimp only [k, t]
      field_simp [hs.ne']
      <;> ring

/-- The weighted quadratic divergence estimate of the correction. -/
theorem divergenceRemainder_bound (S : SeqDom) (U₀ : Cfg[S]) (A : Form[S]) (lam : Scalar[S])
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : ∀ μ x, ((U₀ μ x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14)
    (hrs : r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ (S.L : ℝ) * β)
    (hDA : ∀ x, vectorBlockSpacing S x ^ 2 * ‖Ds1 (aC S) U₀ A x‖ ≤ 4 * (S.L : ℝ)^4 * β)
    (hLam : GaugeCorrectionBound S U₀ lam r) (x : Site[S]) :
    vectorBlockSpacing S x ^ 2 * ‖divergenceRemainder S U₀ A lam x‖ ≤
      (32 * 2 ^ 12 * (S.L : ℝ)^2) * ((S.L : ℝ)^4 * β + r) * r := by
  let s := vectorBlockSpacing S x
  let D := Ds1 (aC S) U₀ A x
  let Δ := Lap (aC S) U₀ lam x
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L.trans' (by decide)
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
  have hL4 : (S.L : ℝ) ≤ (S.L : ℝ)^4 := by
    simpa using (pow_le_pow_right₀ hL (show (1 : ℕ) ≤ 4 by decide))
  have hAdj : s ^ 2 * ‖correctionAdjoint (lam x) D - D‖ ≤
      24 * (S.L : ℝ)^4 * β * r := by
    have h := norm_Ad_exp_sub_le (X := -(lam x))
      (by rw [norm_neg]; exact (hLam.1 x).trans (hrs.trans (by norm_num))) D
    rw [norm_neg] at h
    calc
      _ ≤ s ^ 2 * (6 * (‖lam x‖ * ‖D‖)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
        change ‖Ad (expU (Complex.I • (-lam x))) D - D‖ ≤ _
        linarith
      _ = 6 * ‖lam x‖ * (s ^ 2 * ‖D‖) := by ring
      _ ≤ 6 * r * (4 * (S.L : ℝ)^4 * β) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hLam.1 x) (by norm_num)) (hDA x)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hLin : s ^ 2 * ‖correctionLinear (lam x) Δ - Δ‖ ≤ 1024 * r ^ 2 := by
    have hOp := correctionLinear_lip (l := lam x) (l' := 0)
      ((hLam.1 x).trans (hrs.trans (by norm_num))) (by norm_num)
    rw [correctionLinear_zero, sub_zero] at hOp
    have hApp := (correctionLinear (lam x) - ContinuousLinearMap.id ℂ Mat).le_opNorm Δ
    calc
      _ ≤ s ^ 2 * ((1024 * r) * ‖Δ‖) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
        exact hApp.trans (by gcongr; exact hOp.trans (by gcongr; exact hLam.1 x))
      _ = 1024 * r * (s ^ 2 * ‖Δ‖) := by ring
      _ ≤ 1024 * r * r := mul_le_mul_of_nonneg_left (hLam.2.2 x) (by positivity)
      _ = _ := by ring
  have hBond := correctionBondError_weighted_bound S U₀ A lam hRM hU
    (K := (S.L : ℝ) * β) (by positivity) hr hβs hrs hA hLam
  have hSum : s ^ 2 * ‖∑ μ, correctionBondError S U₀ A lam μ x‖ ≤
      65536 * (S.L : ℝ)^2 * ((S.L : ℝ) * β + r) * r := calc
    _ ≤ s ^ 2 * ∑ μ, ‖correctionBondError S U₀ A lam μ x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg s)
    _ = ∑ μ, s ^ 2 * ‖correctionBondError S U₀ A lam μ x‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ _ : Fin 4, 16384 * (S.L : ℝ)^2 * ((S.L : ℝ) * β + r) * r :=
      Finset.sum_le_sum fun μ _ => hBond μ x
    _ = _ := by simp; ring
  have hEq : divergenceRemainder S U₀ A lam x =
      (correctionAdjoint (lam x) D - D) + (correctionLinear (lam x) Δ - Δ) +
        ∑ μ, correctionBondError S U₀ A lam μ x := by
    simp only [divergenceRemainder, Pi.sub_apply, correctedDivergence_split, D, Δ]
    abel
  rw [hEq]
  let E₁ := correctionAdjoint (lam x) D - D
  let E₂ := correctionLinear (lam x) Δ - Δ
  let E₃ := ∑ μ, correctionBondError S U₀ A lam μ x
  have hTri : ‖E₁ + E₂ + E₃‖ ≤ ‖E₁‖ + ‖E₂‖ + ‖E₃‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  change s ^ 2 * ‖E₁ + E₂ + E₃‖ ≤ _
  refine (mul_le_mul_of_nonneg_left hTri (sq_nonneg s)).trans ?_
  rw [mul_add, mul_add]
  refine (add_le_add (add_le_add hAdj hLin) hSum).trans ?_
  have h₁ : (S.L : ℝ) * β ≤ (S.L : ℝ)^4 * β := mul_le_mul_of_nonneg_right hL4 hβ
  have h₂ : 24 * ((S.L : ℝ)^4 * β) * r ≤
      24 * (S.L : ℝ)^2 * ((S.L : ℝ)^4 * β + r) * r := by
    calc
      _ ≤ 24 * (1 : ℝ) * ((S.L : ℝ)^4 * β + r) * r := by nlinarith [mul_nonneg (pow_nonneg (by positivity : 0 ≤ (S.L : ℝ)) 4) hβ, sq_nonneg r]
      _ ≤ _ := by gcongr
  have h₃ : 1024 * r ^ 2 ≤ 1024 * (S.L : ℝ)^2 * ((S.L : ℝ)^4 * β + r) * r := by
    calc
      _ ≤ 1024 * (1 : ℝ) * ((S.L : ℝ)^4 * β + r) * r := by nlinarith [mul_nonneg (mul_nonneg (pow_nonneg (by positivity : 0 ≤ (S.L : ℝ)) 4) hβ) hr]
      _ ≤ _ := by gcongr
  have h₄ : 65536 * (S.L : ℝ)^2 * ((S.L : ℝ) * β + r) * r ≤
      65536 * (S.L : ℝ)^2 * ((S.L : ℝ)^4 * β + r) * r := by gcongr
  have hNonneg : 0 ≤ (S.L : ℝ)^2 * ((S.L : ℝ)^4 * β + r) * r := by positivity
  nlinarith [h₂, h₃, h₄]

private lemma GaugeCorrectionBound.mono {S : SeqDom} {U₀ : Cfg[S]} {p : Scalar[S]} {r t : ℝ}
    (hp : GaugeCorrectionBound S U₀ p r) (h : r ≤ t) : GaugeCorrectionBound S U₀ p t :=
  ⟨fun x => (hp.1 x).trans h, fun μ x => (hp.2.1 μ x).trans h,
    fun x => (hp.2.2 x).trans h⟩

private lemma GaugeCorrectionBound.affine {S : SeqDom} {U₀ : Cfg[S]} {p q : Scalar[S]} {r d : ℝ}
    (hp : GaugeCorrectionBound S U₀ p r) (hq : GaugeCorrectionBound S U₀ q d) (t : ℂ) :
    GaugeCorrectionBound S U₀ (p + t • q) (r + ‖t‖ * d) := by
  have hBound (X Y : Mat) {w : ℝ} (hw : 0 ≤ w) (hX : w * ‖X‖ ≤ r)
      (hY : w * ‖Y‖ ≤ d) : w * ‖X + t • Y‖ ≤ r + ‖t‖ * d := calc
    _ ≤ w * (‖X‖ + ‖t • Y‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ = w * ‖X‖ + ‖t‖ * (w * ‖Y‖) := by rw [norm_smul]; ring
    _ ≤ _ := add_le_add hX (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simpa only [one_mul, Pi.add_apply, Pi.smul_apply] using
      hBound (p x) (q x) (w := 1) (by norm_num) (by simpa using hp.1 x) (by simpa using hq.1 x)
  · intro μ x
    change vectorBlockSpacing S x * ‖D0L (aC S) U₀ (p + t • q) μ x‖ ≤ _
    rw [map_add, map_smul]
    exact hBound _ _ (vectorBlockSpacing_pos S x).le (hp.2.1 μ x) (hq.2.1 μ x)
  · intro x
    change vectorBlockSpacing S x ^ 2 *
      ‖(Ds1L (aC S) U₀ ∘ₗ D0L (aC S) U₀) (p + t • q) x‖ ≤ _
    rw [map_add, map_smul]
    exact hBound _ _ (sq_nonneg _) (hp.2.2 x) (hq.2.2 x)

private lemma correctionLocalArgument_bound (S : SeqDom) (x : Site[S]) {Y : Mat} {r : ℝ}
    (h : vectorBlockSpacing S x * ‖Y‖ ≤ r) (hr : r ≤ (2 : ℝ)⁻¹ ^ 14) :
    ‖aC S • Y‖ ≤ 1 / 32 := by
  simp only [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
  exact (mul_le_mul_of_nonneg_right (a0_le_correctionSpacing S x) (norm_nonneg _)).trans
    (h.trans (hr.trans (by norm_num)))

private lemma divergenceRemainder_analytic_line (S : SeqDom) (U₀ : Cfg[S])
    (A : Form[S]) (p q : Scalar[S]) {K r : ℝ}
    (hKs : K ≤ (2 : ℝ)⁻¹ ^ 14) (hrs : r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ K)
    (t : ℂ) (ht : GaugeCorrectionBound S U₀ (p + t • q) r) (x : Site[S]) :
    AnalyticAt ℂ (fun z : ℂ => divergenceRemainder S U₀ A (p + z • q) x) t := by
  have hLine (X Y : Mat) : AnalyticAt ℂ (fun z : ℂ => X + z • Y) t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hD μ y : AnalyticAt ℂ (fun z : ℂ => D0 (aC S) U₀ (p + z • q) μ y) t := by
    refine (hLine (D0 (aC S) U₀ p μ y) (D0 (aC S) U₀ q μ y)).congr ?_
    apply Filter.Eventually.of_forall
    intro z
    symm
    change (D0L (aC S) U₀ (p + z • q)) μ y = _
    rw [map_add, map_smul]
    rfl
  have hField μ y :
      AnalyticAt ℂ (fun z : ℂ => correctedField S U₀ A (p + z • q) μ y) t := by
    have hF := correctionLog_analytic_at (hLine (p y) (q y))
      (analyticAt_const (v := aC S • A μ y)) ((hD μ y).const_smul (c := aC S))
      ((ht.1 y).trans (hrs.trans (by norm_num)))
      (correctionLocalArgument_bound S y (hA μ y) hKs)
      (correctionLocalArgument_bound S y (ht.2.1 μ y) hrs)
    exact hF.const_smul (c := (aC S)⁻¹)
  have hSum : AnalyticAt ℂ (fun z : ℂ => Ds1 (aC S) U₀ (correctedField S U₀ A (p + z • q)) x) t := by
    simp only [Ds1, Dbw]
    refine Finset.analyticAt_fun_sum _ fun μ _ => ?_
    let V := U₀.val ⟨x, μ, false⟩
    let y := x - unit (SequenceAverages.N0 S) μ
    have hAd : AnalyticAt ℂ (fun z : ℂ => Ad V (correctedField S U₀ A (p + z • q) μ y)) t :=
      ((RelativeAverage.AdL V).analyticAt _).comp (hField μ y)
    exact (hAd.sub (hField μ x)).const_smul (c := (aC S)⁻¹)
  have hLap : AnalyticAt ℂ (fun z : ℂ => Lap (aC S) U₀ (p + z • q) x) t := by
    refine (hLine (Lap (aC S) U₀ p x) (Lap (aC S) U₀ q x)).congr ?_
    apply Filter.Eventually.of_forall
    intro z
    symm
    change (Ds1L (aC S) U₀ ∘ₗ D0L (aC S) U₀) (p + z • q) x = _
    rw [map_add, map_smul]
    rfl
  exact (hSum.sub analyticAt_const).sub hLap

/-- The weighted Lipschitz estimate for the physical divergence remainder. -/
theorem divergenceRemainder_lip (S : SeqDom) (U₀ : Cfg[S]) (A : Form[S])
    (lam lam' : Scalar[S])
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : ∀ μ x, ((U₀ μ x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {β r d : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14) (hrs : 2 * r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ (S.L : ℝ) * β)
    (hDA : ∀ x, vectorBlockSpacing S x ^ 2 * ‖Ds1 (aC S) U₀ A x‖ ≤ 4 * (S.L : ℝ)^4 * β)
    (hLam : GaugeCorrectionBound S U₀ lam r) (hLam' : GaugeCorrectionBound S U₀ lam' r)
    (hDiff : GaugeCorrectionBound S U₀ (lam - lam') d) (x : Site[S]) :
    vectorBlockSpacing S x ^ 2 *
      ‖divergenceRemainder S U₀ A lam x - divergenceRemainder S U₀ A lam' x‖ ≤
      8 * (32 * 2 ^ 12 * (S.L : ℝ)^2) * ((S.L : ℝ)^4 * β + 2 * r) * d := by
  let s := vectorBlockSpacing S x
  let C : ℝ := 32 * 2 ^ 12 * (S.L : ℝ)^2
  let B : ℝ := (S.L : ℝ)^4 * β
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hEq (he : lam = lam') :
      s ^ 2 * ‖divergenceRemainder S U₀ A lam x - divergenceRemainder S U₀ A lam' x‖ ≤
        8 * C * (B + 2 * r) * d := by
    rw [he, sub_self, norm_zero, mul_zero]
    positivity
  by_cases hr0 : r = 0
  · apply hEq
    funext y
    have hz := hLam.1 y
    have hz' := hLam'.1 y
    simp only [hr0, norm_le_zero_iff] at hz hz'
    rw [hz, hz']
  by_cases hd0 : d = 0
  · apply hEq
    funext y
    have hz := hDiff.1 y
    simp only [hd0, Pi.sub_apply, norm_le_zero_iff, sub_eq_zero] at hz
    exact hz
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  by_cases hLarge : r ≤ 2 * d
  · have h₁ := divergenceRemainder_bound S U₀ A lam hRM hU hβ hr hβs (by linarith) hA hDA hLam x
    have h₂ := divergenceRemainder_bound S U₀ A lam' hRM hU hβ hr hβs (by linarith) hA hDA hLam' x
    calc
      _ ≤ s ^ 2 * (‖divergenceRemainder S U₀ A lam x‖ +
          ‖divergenceRemainder S U₀ A lam' x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)
      _ ≤ 2 * C * (B + r) * r := by
        rw [mul_add]
        exact (add_le_add h₁ h₂).trans_eq (by change C * (B + r) * r + C * (B + r) * r = _; ring)
      _ ≤ 2 * C * (B + 2 * r) * (2 * d) := by gcongr <;> linarith
      _ ≤ 8 * C * (B + 2 * r) * d := by
        nlinarith [mul_nonneg (mul_nonneg hC (show 0 ≤ B + 2 * r by positivity)) hd]
  have hSmall : 2 * d < r := lt_of_not_ge hLarge
  let R := r / d
  have hRp : 0 < R := div_pos hrp hdp
  have hR₂ : 2 < R := by
    dsimp only [R]
    exact (lt_div_iff₀ hdp).mpr hSmall
  let F := fun z : ℂ => ((s ^ 2 : ℝ) : ℂ) •
    divergenceRemainder S U₀ A (lam + z • (lam - lam')) x
  have hPath z (hz : z ∈ ball (0 : ℂ) R) :
      GaugeCorrectionBound S U₀ (lam + z • (lam - lam')) (2 * r) := by
    have hm := (lt_div_iff₀ hdp).mp (mem_ball_zero_iff.mp hz)
    exact (hLam.affine hDiff z).mono (by linarith)
  have hFd : DifferentiableOn ℂ F (ball 0 R) := by
    intro z hz
    have h := divergenceRemainder_analytic_line S U₀ A lam (lam - lam') hβs hrs hA z (hPath z hz) x
    exact (h.const_smul (c := ((s ^ 2 : ℝ) : ℂ))).differentiableAt.differentiableWithinAt
  have hFBound : ∀ z ∈ ball (0 : ℂ) R, ‖F z‖ ≤ C * (B + 2 * r) * (2 * r) := by
    intro z hz
    have h := divergenceRemainder_bound S U₀ A (lam + z • (lam - lam')) hRM hU hβ
      (by positivity) hβs hrs hA hDA (hPath z hz) x
    simpa only [F, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)] using h
  have hLip := RelativeAverage.lip_half_ball hRp hFd hFBound
    (x := (0 : ℂ)) (y := -1) (by rw [norm_zero]; linarith)
    (by rw [norm_neg, norm_one]; linarith)
  have hPathEnd : lam + (-1 : ℂ) • (lam - lam') = lam' := by rw [neg_one_smul]; abel
  simp only [F, zero_smul, add_zero, hPathEnd, ← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg s), sub_neg_eq_add, zero_add, norm_one, mul_one] at hLip
  have hRate : 2 * (C * (B + 2 * r) * (2 * r)) / R = 4 * C * (B + 2 * r) * d := by
    dsimp only [R]
    field_simp [hr0, hd0]
    <;> ring
  rw [hRate] at hLip
  exact hLip.trans (by
    change 4 * C * (B + 2 * r) * d ≤ 8 * C * (B + 2 * r) * d
    nlinarith [mul_nonneg (mul_nonneg hC (show 0 ≤ B + 2 * r by positivity)) hd])

theorem correctionInputDivergence_bound (S : SeqDom) (U₀ : Cfg[S]) (A : Form[S])
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : ∀ μ x, ((U₀ μ x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {β : ℝ} (hD : ∀ μ ν x,
      vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U₀ ν (A μ) x‖ ≤ (S.L : ℝ)^2 * β)
    (x : Site[S]) :
    vectorBlockSpacing S x ^ 2 * ‖Ds1 (aC S) U₀ A x‖ ≤ 4 * (S.L : ℝ)^4 * β := by
  let s := vectorBlockSpacing S x
  have hDir (μ : Fin 4) :
      s ^ 2 * ‖Dbw (aC S) U₀ μ (A μ) x‖ ≤ (S.L : ℝ)^4 * β := by
    let y := x - unit (SequenceAverages.N0 S) μ
    let T := U₀.val ⟨x, μ, false⟩
    have hTu : (T : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      change ((U₀.val ⟨x, μ, false⟩ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
      simp only [Config.val, Bool.false_eq_true, ite_false]
      exact SupportCont.unitary_inv (hU μ y)
    rw [Dbw_eq_neg_Ad_Dfw, norm_neg, SupportCont.opNorm_Ad_unitary hTu]
    calc
      _ ≤ ((S.L : ℝ) * vectorBlockSpacing S y) ^ 2 * ‖Dfw (aC S) U₀ μ (A μ) y‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le
          (correctionSpacing_neighbor S hRM μ x) 2) (norm_nonneg _)
      _ = (S.L : ℝ)^2 * (vectorBlockSpacing S y ^ 2 * ‖Dfw (aC S) U₀ μ (A μ) y‖) := by ring
      _ ≤ (S.L : ℝ)^2 * ((S.L : ℝ)^2 * β) :=
        mul_le_mul_of_nonneg_left (hD μ μ y) (sq_nonneg _)
      _ = _ := by ring
  change s ^ 2 * ‖∑ μ, Dbw (aC S) U₀ μ (A μ) x‖ ≤ _
  calc
    _ ≤ s ^ 2 * ∑ μ, ‖Dbw (aC S) U₀ μ (A μ) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)
    _ = ∑ μ, s ^ 2 * ‖Dbw (aC S) U₀ μ (A μ) x‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ _ : Fin 4, (S.L : ℝ)^4 * β := Finset.sum_le_sum fun μ _ => hDir μ
    _ = _ := by simp; ring

/-- Both divergence estimates from the weighted value and first differences of the input field. -/
theorem gaugeDivergenceEstimates (S : SeqDom) (U₀ : Cfg[S]) (A : Form[S])
    (hRM : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : ∀ μ x, ((U₀ μ x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {β : ℝ} (hβ : 0 ≤ β) (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ (S.L : ℝ) * β)
    (hD : ∀ μ ν x,
      vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U₀ ν (A μ) x‖ ≤ (S.L : ℝ)^2 * β) :
    GaugeDivergenceEstimates S U₀ A β := by
  have hDA := correctionInputDivergence_bound S U₀ A hRM hU hD
  constructor
  · exact fun lam r hr hrs hLam => divergenceRemainder_bound S U₀ A lam hRM hU hβ hr hβs hrs hA hDA hLam
  · exact fun lam lam' r d hr hrs hd hLam hLam' hDiff =>
      divergenceRemainder_lip S U₀ A lam lam' hRM hU hβ hr hd hβs hrs hA hDA hLam hLam' hDiff

/-- The same local chart decomposition controls the value of the corrected field. -/
theorem correctionLog_chart {l a d : Mat} (hl : ‖l‖ ≤ (2 : ℝ)⁻¹ ^ 14)
    (ha : ‖a‖ ≤ (2 : ℝ)⁻¹ ^ 14) (hd : ‖d‖ ≤ (2 : ℝ)⁻¹ ^ 14) :
    ‖exp (-(Complex.I • l)) * exp (Complex.I • a) * exp (Complex.I • (l + d)) - 1‖ ≤ 1 / 4 ∧
      ‖correctionLog l a d‖ ≤ 2 * ‖a‖ + 2 * ‖d‖ := by
  constructor
  · exact correctionProduct_near (hl.trans (by norm_num)) (ha.trans (by norm_num))
      (hd.trans (by norm_num))
  have hAdj : ‖correctionAdjoint l a‖ ≤ 2 * ‖a‖ := by
    have h := norm_Ad_exp_sub_le (X := -l) (by simpa using hl.trans (by norm_num : (2 : ℝ)⁻¹ ^ 14 ≤ 1 / 32)) a
    rw [norm_neg] at h
    change ‖Ad (expU (Complex.I • (-l))) a‖ ≤ _
    have hAdd := norm_add_le (Ad (expU (Complex.I • (-l))) a - a) a
    rw [sub_add_cancel] at hAdd
    have hSix : 6 * ‖l‖ ≤ 1 := by norm_num at hl ⊢; linarith
    have hDiff := h.trans (by simpa using mul_le_mul_of_nonneg_right hSix (norm_nonneg a))
    linarith
  have hLinear : ‖correctionLinear l d‖ ≤ (3 / 2) * ‖d‖ := by
    have h := correctionLinear_lip (l := l) (l' := 0) (hl.trans (by norm_num)) (by norm_num)
    rw [correctionLinear_zero, sub_zero] at h
    have hApp := (correctionLinear l - ContinuousLinearMap.id ℂ Mat).le_opNorm d
    change ‖correctionLinear l d - d‖ ≤ _ at hApp
    have hAdd := norm_add_le (correctionLinear l d - d) d
    rw [sub_add_cancel] at hAdd
    have hOp : ‖correctionLinear l - ContinuousLinearMap.id ℂ Mat‖ ≤ 1 / 2 :=
      h.trans (by norm_num at hl ⊢; linarith)
    have hMul := hApp.trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg d))
    linarith
  have hNonlinear : ‖correctionNonlinear l a d‖ ≤ (1 / 2) * ‖d‖ := by
    have h := correctionNonlinear_bound (hl.trans (by norm_num)) (ha.trans_lt (by norm_num))
      (hd.trans_lt (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right (add_le_add ha hd) (norm_nonneg d)]
  rw [correctionLog_split]
  exact (norm_add_le _ _).trans (by
    have h := norm_add_le (correctionAdjoint l a) (correctionLinear l d)
    linarith)

end

end CoreLean.RetainedGauge
