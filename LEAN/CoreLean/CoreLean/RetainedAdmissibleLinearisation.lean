module

public import CoreLean.RetainedAdmissibleIdentity
public import CoreLean.RelativeAverageParts

@[expose] public section

/-! The derivative of the averaged gauge transformation at the identity. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
open MultiscaleAverages RelativeAverage LatticePaths BlockPaths
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Source[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- The logarithm of the averaged exponential gauge transformation, in the
units of the gauge parameter. -/
def averagedGaugeLog (S : SeqDom) (U₀ : Cfg[S]) (lam : Source[S]) (y : BPt S) : Mat :=
  (1 / Complex.I : ℂ) • logUnit
    (averagedGauge S .mean U₀ (fun x => expU (Complex.I • lam x)) y.val.1 (crd S y.val.1 y.val.2))

lemma averagedGauge_exp_zero (S : SeqDom) (U₀ : Cfg[S]) (j : ℕ) (y : Level[S,j]) :
    averagedGauge S .mean U₀ (fun x => expU (Complex.I • (0 : Source[S]) x)) j y = 1 := by
  induction j with
  | zero => simp [averagedGauge]
  | succ j ih =>
    simp only [averagedGauge, ih, _root_.inv_one, one_mul, mul_one, mul_inv_cancel]
    simp [expMeanLog, CoreLean.LogM_one]

private lemma hasFDerivAt_expU_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Mat} {D : E →L[ℂ] Mat} (h₀ : f 0 = 0) (hf : HasFDerivAt f D 0) :
    HasFDerivAt (fun x => ((expU (f x) : GLN) : Mat)) D 0 := by
  have he : HasFDerivAt (NormedSpace.exp : Mat → Mat) (ContinuousLinearMap.id ℂ Mat) (f 0) := by
    rw [h₀]
    exact hasFDerivAt_exp_zero
  simpa only [Function.comp_def, expU_val, ContinuousLinearMap.id_comp] using he.comp 0 hf

private lemma hasFDerivAt_admissibleRatio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g k : E → GLN} {Dg Dk : E →L[ℂ] Mat} (T : GLN) (hg₀ : g 0 = 1) (hk₀ : k 0 = 1)
    (hg : HasFDerivAt (fun x => (g x : Mat)) Dg 0)
    (hk : HasFDerivAt (fun x => (k x : Mat)) Dk 0) :
    HasFDerivAt (fun x => (((g x)⁻¹ * T * k x * T⁻¹ : GLN) : Mat))
      ((AdL T).comp Dk - Dg) 0 := by
  have hInv := RelativeAverage.inv_one hg hg₀
  have hAd := (AdL T).hasFDerivAt.comp 0 hk
  have hMul := hInv.fun_mul' hAd
  convert hMul using 1
  · funext x
    simp [Ad, Units.val_mul, Matrix.mul_assoc]
  · ext1 x
    simp [hg₀, hk₀, Ad, sub_eq_add_neg]

local notation "coarseGauge[" S "," U "," j "]" =>
  Qpcomp (hS S) (SeqDom.mT S) (SeqDom.k S) (fun _ => True) logUnit U j

theorem hasFDerivAt_coe_averagedGauge (S : SeqDom) (U₀ : Cfg[S]) (j : ℕ) (y : Level[S,j]) :
    HasFDerivAt
      (fun lam : Source[S] =>
        (averagedGauge S .mean U₀ (fun x => expU (Complex.I • lam x)) j y : Mat))
      (Complex.I • (ContinuousLinearMap.proj y).comp (coarseGauge[S,U₀,j]).toContinuousLinearMap)
      (0 : Source[S]) := by
  induction j with
  | zero =>
    apply hasFDerivAt_expU_of_zero
    · simp
    · have h := ContinuousLinearMap.hasFDerivAt
        (x := (0 : Source[S])) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Level[S,0] => Mat) y)
      exact h.const_smul Complex.I
  | succ j ih =>
    let z := up (hS S) S.mT S.k j y
    let w (x : Pts (hS S)) := ofs z (offP (hS S) x)
    let T := blockTransport .mean (averaged S U₀ j) z (hS S)
    let v (lam : Source[S]) := averagedGauge S .mean U₀ (fun x => expU (Complex.I • lam x)) j
    let D (p : Level[S,j]) : Source[S] →L[ℂ] Mat :=
      Complex.I • (ContinuousLinearMap.proj p).comp (coarseGauge[S,U₀,j]).toContinuousLinearMap
    let ratio (x : Pts (hS S)) (lam : Source[S]) : GLN := (v lam z)⁻¹ * T x * v lam (w x) * (T x)⁻¹
    have v₀ (p : Level[S,j]) : v 0 p = 1 := averagedGauge_exp_zero S U₀ j p
    have ratio₀ (x : Pts (hS S)) : ratio x 0 = 1 := by simp [ratio, v₀]
    have hR (x : Pts (hS S)) :
        HasFDerivAt (fun lam => logUnit (ratio x lam)) ((AdL (T x)).comp (D (w x)) - D z) 0 := by
      apply LogM_comp_one
      · exact hasFDerivAt_admissibleRatio (T x) (v₀ z) (v₀ (w x)) (ih z) (ih (w x))
      · exact congrArg Units.val (ratio₀ x)
    let c : ℂ := ((S.L : ℂ) ^ 4)⁻¹
    have hSum : HasFDerivAt (fun lam => c • ∑ x, logUnit (ratio x lam))
        (c • ∑ x, ((AdL (T x)).comp (D (w x)) - D z)) 0 :=
      (HasFDerivAt.fun_sum (u := Finset.univ) (fun x _ => hR x)).const_smul c
    have hZero : (c • ∑ x, logUnit (ratio x (0 : Source[S]))) = 0 := by
      simp [ratio₀, CoreLean.LogM_one]
    have hExp := hasFDerivAt_expU_of_zero hZero hSum
    have hzeroMat : (v 0 z : Mat) = 1 := congrArg Units.val (v₀ z)
    have hexp0 : (expU (c • ∑ x, logUnit (ratio x (0 : Source[S]))) : Mat) = 1 := by
      rw [hZero]
      simp
    have hProd : HasFDerivAt (fun lam => (v lam z : Mat) *
        (expU (c • ∑ x, logUnit (ratio x lam)) : Mat))
        (D z + c • ∑ x, ((AdL (T x)).comp (D (w x)) - D z)) 0 := by
      have h := prod3_one (ih z) hExp (hasFDerivAt_const (1 : Mat) (0 : Source[S]))
        hzeroMat hexp0 rfl
      simpa only [mul_one, add_zero] using h
    change HasFDerivAt (fun lam => ((v lam z * expMeanLog S (fun x => ratio x lam) : GLN) : Mat)) _ _
    simp only [Units.val_mul, expMeanLog]
    convert hProd using 1
    ext1 lam
    change Complex.I • (coarseGauge[S,U₀,j + 1] lam y) = _
    rw [Qpcomp_succ, LinearMap.comp_apply, QpStep_apply, blockAvg]
    have hc : ((((2 * hS S + 1 : ℕ) : ℂ) ^ 4)⁻¹) = c := by
      rw [← SequenceAverages.L_eq S]
    rw [hc]
    have hD (p : Level[S,j]) : D p lam = Complex.I • coarseGauge[S,U₀,j] lam p := rfl
    simp only [add_apply, smul_apply, sum_apply, sub_apply,
      ContinuousLinearMap.comp_apply, AdL_apply, hD, Ad_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    have hCard : ((Finset.univ : Finset (Pts (hS S))).card : ℂ) = (S.L : ℂ) ^ 4 := by
      rw [Finset.card_univ, card_pts, ← SequenceAverages.L_eq S, Nat.cast_pow]
    have hNonzero : (S.L : ℂ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
    have hcL : c * (S.L : ℂ) ^ 4 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hNonzero)
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, hCard, smul_sub]
    simp only [smul_comm c Complex.I, smul_smul c ((S.L : ℂ) ^ 4), hcL, one_smul]
    abel

/-- The differential of the logarithm of the averaged gauge transformation is
the scalar average \(Q'\) of Section 6. -/
theorem hasFDerivAt_averagedGaugeLog (S : SeqDom) (U₀ : Cfg[S]) :
    HasFDerivAt (averagedGaugeLog S U₀)
      (Qpseq S (fun _ => True) logUnit U₀).toContinuousLinearMap (0 : Source[S]) := by
  refine hasFDerivAt_pi'' fun y => ?_
  let j := y.val.1
  let x := crd S j y.val.2
  have hz : ((averagedGauge S .mean U₀ (fun w => expU (Complex.I • (0 : Source[S]) w)) j x : GLN) : Mat) = 1 :=
    congrArg Units.val (averagedGauge_exp_zero S U₀ j x)
  have h := (LogM_comp_one (hasFDerivAt_coe_averagedGauge S U₀ j x) hz).const_smul
    (1 / Complex.I : ℂ)
  have hD : (1 / Complex.I : ℂ) •
      (Complex.I • (ContinuousLinearMap.proj x).comp (coarseGauge[S,U₀,j]).toContinuousLinearMap) =
      (ContinuousLinearMap.proj y).comp
        (Qpseq S (fun _ => True) logUnit U₀).toContinuousLinearMap := by
    rw [smul_smul, show (1 / Complex.I : ℂ) * Complex.I = 1 by field_simp, one_smul]
    ext1 lam
    rfl
  rw [hD] at h
  exact h

end

end CoreLean.RetainedGauge
