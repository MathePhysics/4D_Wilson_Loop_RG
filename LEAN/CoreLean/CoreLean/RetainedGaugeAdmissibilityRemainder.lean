module

public import CoreLean.RetainedAdmissibleLinearisation
public import CoreLean.RetainedAdmissibleSiteFactor
public import CoreLean.RetainedLandauGaugeField
public import CoreLean.AxialGaugeHolo

@[expose] public section

/-! The admissibility equation for the corrected field in Section 8. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
open MultiscaleAverages PairConcrete
open WalkLocal NormedSpace
open scoped Matrix.Norms.L2Operator Topology

noncomputable section
variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- The site factor at the centre of a block of the determining set. -/
def determiningSiteFactor (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (y : BPt S) : GLN :=
  (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A)) y.val.1).2
    (crd S y.val.1 y.val.2)

/-- The matrix product whose logarithm is the admissibility equation. -/
def admissibilityProduct (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (lam : Scalars[S])
    (y : BPt S) : GLN :=
  (determiningSiteFactor S U₀ A y)⁻¹ *
    expU (Complex.I • lam (crd S 0 y.val.2)) *
    determiningSiteFactor S U₀ (correctedField S U₀ A lam) y

/-- The logarithm \(\Upsilon(A_1,\lambda)\) on the determining set. -/
def admissibilityLog (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (lam : Scalars[S])
    (y : BPt S) : Mat :=
  (1 / Complex.I : ℂ) • logUnit (admissibilityProduct S U₀ A lam y)

/-- The remainder after subtracting \(Q'\lambda\) from the equation. -/
def admissibilityRemainder (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (lam : Scalars[S]) :
    BPt S → Mat :=
  admissibilityLog S U₀ A lam - Qpseq S (fun _ => True) logUnit U₀ lam

/-- The covariance domain of the two mean transports used along the chains
of one determining block. -/
def AdmissibilityBlockDomain (S : SeqDom) (U₀ W : Cfg[S]) (u : Fine[S] → GLN)
    (y : BPt S) : Prop :=
  ∀ j, j < y.val.1 → ∀ z : Level[S,j + 1], levelPoint S (j + 1) z ∈ S.Δy y.val →
    AdmissibleTransportDomain S .mean U₀ W u j z

private lemma gauge_correction_comp (S : SeqDom) (W : Cfg[S]) (lam : Scalars[S])
    (u₁ : Fine[S] → GLN) :
    (W.gauge (fun x => (expU (Complex.I • lam x))⁻¹)).gauge
      (fun x => u₁ x * expU (Complex.I • lam x)) = W.gauge u₁ := by
  funext μ x
  simp only [Config.gauge]
  group

/-- The product in the admissibility equation is the actual averaged
transformation after correcting the field. -/
theorem admissibilityProduct_eq_averagedGauge (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) (u₁ : Fine[S] → GLN) (y : BPt S)
    (hGauge : (AverageHolo.moveC U₀ (aC S • A)).gauge
        (fun x => (expU (Complex.I • lam x))⁻¹) =
      AverageHolo.moveC U₀ (aC S • correctedField S U₀ A lam))
    (hAdmissible : Admissible S .mean U₀ u₁)
    (hAx : InAxialGauge S .mean U₀ ((AverageHolo.moveC U₀ (aC S • A)).gauge u₁))
    (hDomain : AdmissibilityBlockDomain S U₀ (AverageHolo.moveC U₀ (aC S • A)) u₁ y)
    (hDomain' : AdmissibilityBlockDomain S U₀
      (AverageHolo.moveC U₀ (aC S • correctedField S U₀ A lam))
      (fun x => u₁ x * expU (Complex.I • lam x)) y) :
    admissibilityProduct S U₀ A lam y =
      averagedGauge S .mean U₀ (fun x => u₁ x * expU (Complex.I • lam x)) y.val.1
        (crd S y.val.1 y.val.2) := by
  have hAx' : InAxialGauge S .mean U₀
      ((AverageHolo.moveC U₀ (aC S • correctedField S U₀ A lam)).gauge
        (fun x => u₁ x * expU (Complex.I • lam x))) := by
    rw [← hGauge, gauge_correction_comp]
    exact hAx
  have hu := averagedGauge_eq_siteFactor S .mean U₀ (AverageHolo.moveC U₀ (aC S • A))
    u₁ y hAx hDomain
  rw [hAdmissible y, ups_crd S y.property.1 y.property.2.1.2] at hu
  have hu' : u₁ (crd S 0 y.val.2) = (determiningSiteFactor S U₀ A y)⁻¹ :=
    eq_inv_of_mul_eq_one_left hu.symm
  have hResult := averagedGauge_eq_siteFactor S .mean U₀
    (AverageHolo.moveC U₀ (aC S • correctedField S U₀ A lam))
    (fun x => u₁ x * expU (Complex.I • lam x)) y hAx' hDomain'
  rw [ups_crd S y.property.1 y.property.2.1.2, hu'] at hResult
  exact hResult.symm

/-- The exponential recovers the admissibility product in the logarithm chart. -/
theorem exp_admissibilityLog (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) (y : BPt S)
    (hNear : ‖(admissibilityProduct S U₀ A lam y : Mat) - 1‖ < 1) :
    expU (Complex.I • admissibilityLog S U₀ A lam y) = admissibilityProduct S U₀ A lam y := by
  ext1
  simp only [admissibilityLog, smul_smul, expU_val]
  rw [show Complex.I * (1 / Complex.I : ℂ) = 1 by field_simp, one_smul, exp_LogM hNear]

/-- With no correction the two factors of the unchanged field cancel. -/
theorem admissibilityLog_zeroRight (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (hZero : correctedField S U₀ A 0 = A) : admissibilityLog S U₀ A 0 = 0 := by
  funext y
  simp [admissibilityLog, admissibilityProduct, hZero, CoreLean.LogM_one]

private lemma admissibleFactorData_self (S : SeqDom) (t : TransportRule) (U₀ : Cfg[S]) (j : ℕ) :
    admissibleFactorData S t U₀ U₀ j = (averaged S U₀ j, fun _ => 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hStep : admissibleStepFactor S t U₀ j (averaged S U₀ j) = fun _ => 1 := by
      funext y
      simp [admissibleStepFactor, expMeanLog, CoreLean.LogM_one]
    simp only [admissibleFactorData, ih, hStep, inv_one, one_mul]
    refine Prod.ext ?_ rfl
    funext μ x
    simp [Config.gauge, averaged, Mpow]

lemma determiningSiteFactor_zero (S : SeqDom) (U₀ : Cfg[S]) (y : BPt S) :
    determiningSiteFactor S U₀ 0 y = 1 := by
  simp [determiningSiteFactor, RelativeAverage.moveC_zero, admissibleFactorData_self]

/-- A chart neighbourhood on which the pure correction of the base is
represented by its admissible averaged transformation. -/
def AdmissibilityChartAtZero (S : SeqDom) (U₀ : Cfg[S]) : Prop :=
  ∀ᶠ lam : Scalars[S] in 𝓝 0,
    let u : Fine[S] → GLN := fun x => expU (Complex.I • lam x)
    let W := AverageHolo.moveC U₀ (aC S • correctedField S U₀ 0 lam)
    U₀.gauge (fun x => (u x)⁻¹) = W ∧ ∀ y, AdmissibilityBlockDomain S U₀ W u y

/-- At a zero input field the linear part of the admissibility equation is
the scalar average \(Q'\). -/
theorem hasFDerivAt_admissibilityLog_zeroLeft (S : SeqDom) (U₀ : Cfg[S])
    (hChart : AdmissibilityChartAtZero S U₀) :
    HasFDerivAt (admissibilityLog S U₀ 0)
      (Qpseq S (fun _ => True) logUnit U₀).toContinuousLinearMap 0 := by
  apply (hasFDerivAt_averagedGaugeLog S U₀).congr_of_eventuallyEq
  filter_upwards [hChart] with lam hLam
  funext y
  let u : Fine[S] → GLN := fun x => expU (Complex.I • lam x)
  let W := AverageHolo.moveC U₀ (aC S • correctedField S U₀ 0 lam)
  have hAx : InAxialGauge S .mean U₀ (W.gauge u) := by
    have hEq : W.gauge u = U₀ := by
      have hg : U₀.gauge (fun x => (u x)⁻¹) = W := hLam.1
      rw [← hg]
      funext μ x
      simp only [Config.gauge]
      group
    rw [hEq]
    intro _ _ _ _ _ _
    rfl
  have hAvg := averagedGauge_eq_siteFactor S .mean U₀ W u y hAx (hLam.2 y)
  rw [ups_crd S y.property.1 y.property.2.1.2] at hAvg
  unfold admissibilityLog averagedGaugeLog admissibilityProduct
  rw [determiningSiteFactor_zero, inv_one, one_mul]
  congr 2
  exact hAvg.symm

/-- The linearisation vanishes after subtracting \(Q'\lambda\). -/
theorem hasFDerivAt_admissibilityRemainder_zeroLeft (S : SeqDom) (U₀ : Cfg[S])
    (hChart : AdmissibilityChartAtZero S U₀) :
    HasFDerivAt (admissibilityRemainder S U₀ 0) (0 : Scalars[S] →L[ℂ] (BPt S → Mat)) 0 := by
  change HasFDerivAt (admissibilityLog S U₀ 0 -
    ⇑(Qpseq S (fun _ => True) logUnit U₀).toContinuousLinearMap)
    (0 : Scalars[S] →L[ℂ] (BPt S → Mat)) 0
  simpa only [sub_self] using
    (hasFDerivAt_admissibilityLog_zeroLeft S U₀ hChart).sub
      (Qpseq S (fun _ => True) logUnit U₀).toContinuousLinearMap.hasFDerivAt

section WeightedChart

variable [NeZero N]

private lemma scale_move_norm_le (S : SeqDom) (x : Fine[S]) (X : Mat) :
    ‖aC S • X‖ ≤ vectorBlockSpacing S x * ‖X‖ := by
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast (by have := S.three_le_L; omega : 1 ≤ S.L)
  rw [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold vectorBlockSpacing
  exact le_mul_of_one_le_right (a0_pos S).le (one_le_pow₀ hL)

private def bondProjection (S : SeqDom) (μ : Fin 4) (x : Fine[S]) : Forms[S] →L[ℂ] Mat :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine[S] => Mat) x).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fine[S] → Mat) μ)

private theorem correctedField_differentiableAt_pair (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) {r : ℝ} (hr : r ≤ 1 / 32)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ r)
    (hLam : GaugeCorrectionBound S U₀ lam r) :
    DifferentiableAt ℂ
      (fun p : Forms[S] × Scalars[S] => correctedField S U₀ p.1 p.2) (A, lam) := by
  refine differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun x => ?_
  let L : Forms[S] × Scalars[S] →L[ℂ] Mat :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine[S] => Mat) x).comp
      (ContinuousLinearMap.snd ℂ (Forms[S]) (Scalars[S]))
  let F : Forms[S] × Scalars[S] →L[ℂ] Mat :=
    (aC S • bondProjection (N := N) S μ x).comp
      (ContinuousLinearMap.fst ℂ (Forms[S]) (Scalars[S]))
  let D : Forms[S] × Scalars[S] →L[ℂ] Mat :=
    (aC S • (bondProjection (N := N) S μ x).comp (D0L (aC S) U₀).toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℂ (Forms[S]) (Scalars[S]))
  have hl : ‖L (A, lam)‖ ≤ 1 / 32 := (hLam.1 x).trans hr
  have hf : ‖F (A, lam)‖ ≤ 1 / 32 := (scale_move_norm_le S x _).trans ((hA μ x).trans hr)
  have hd : ‖D (A, lam)‖ ≤ 1 / 32 := (scale_move_norm_le S x _).trans ((hLam.2.1 μ x).trans hr)
  exact (correctionLog_analytic_at (L.analyticAt (A, lam)) (F.analyticAt (A, lam))
    (D.analyticAt (A, lam)) hl hf hd).differentiableAt.const_smul ((aC S)⁻¹)

/-- On a uniform weighted neighbourhood the admissibility logarithm is
defined, bounded by one, and holomorphic in the two input fields. -/
theorem admissibilityLog_weighted_chart_of_local_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r ≤ (2 : ℝ)⁻¹ ^ 14 ∧
      ∀ (S : SeqDom), hS S = h →
      (∀ j, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k j) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      LatticeKappa.IsGField G U₀ → ∀ W : Set (Site (SequenceAverages.N0 S)),
        AdmissibilityPlaquettesOn S U₀ W α →
      ∀ (A : Forms[S]) (lam : Scalars[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ r) →
      GaugeCorrectionBound S U₀ lam r →
      ∀ y : BPt S,
        ‖(admissibilityProduct S U₀ A lam y : Mat) - 1‖ < 1 ∧
        ‖admissibilityLog S U₀ A lam y‖ ≤ 1 ∧
        DifferentiableAt ℂ (fun p : Forms[S] × Scalars[S] => admissibilityLog S U₀ p.1 p.2 y)
          (A, lam) := by
  obtain ⟨δ, C₁, hδ, hC₁, hChart⟩ := admissibleFactorData_determining_chart_of_local_plaquettes G hGc h hh
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  let r := min ((2 : ℝ)⁻¹ ^ 14) (min (δ / (5 * L)) (1 / (16 * (7 * C₁ * L + 1))))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrSmall : r ≤ (2 : ℝ)⁻¹ ^ 14 := min_le_left _ _
  have hrFactor : 5 * L * r ≤ δ := by
    have hr' : r ≤ δ / (5 * L) := (min_le_right _ _).trans (min_le_left _ _)
    have h := (le_div_iff₀ (show 0 < 5 * L by positivity)).1 (show r ≤ δ / (5 * L) from hr')
    linarith only [h]
  have hrSum : (7 * C₁ * L + 1) * r ≤ 1 / 16 := by
    have hr' : r ≤ 1 / (16 * (7 * C₁ * L + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (show 0 < 16 * (7 * C₁ * L + 1) by positivity)).1 hr'
    nlinarith only [h]
  refine ⟨δ, r, hδ, hr, hrSmall, ?_⟩
  intro S hEq hSize hRM U₀ α hα hαδ hU W hLocal A lam hA hLam y
  have hL' : (S.L : ℝ) = L := by dsimp [L]; exact_mod_cast (L_eq S).trans (by rw [hEq])
  have hL₀ : 0 < (S.L : ℝ) := by rw [hL']; exact hL
  have hA' : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < 2 * r :=
    fun μ x => (hA μ x).trans_lt (by linarith)
  have hCorrected : ∀ μ x, vectorBlockSpacing S x * ‖correctedField S U₀ A lam μ x‖ < 5 * r :=
    fun μ x => (correctedField_weighted_bound S U₀ A lam hrSmall hrSmall hA hLam μ x).trans_lt
      (by linarith)
  have hrFactorA : (S.L : ℝ) * (2 * r) ≤ δ := by
    rw [hL']
    nlinarith only [hrFactor, mul_nonneg hL.le hr.le]
  have hrFactorC : (S.L : ℝ) * (5 * r) ≤ δ := by rw [hL']; linarith only [hrFactor]
  obtain ⟨⟨Z, hZ, hZn⟩, hzD⟩ := hChart S hEq hSize hRM U₀ α (2 * r) hα hαδ hU W hLocal
    (by positivity) hrFactorA A hA' y
  obtain ⟨⟨Z', hZ', hZ'n⟩, hzD'⟩ := hChart S hEq hSize hRM U₀ α (5 * r) hα hαδ hU W hLocal
    (by positivity) hrFactorC (correctedField S U₀ A lam) hCorrected y
  let w := crd S 0 y.val.2
  have hExp : (admissibilityProduct S U₀ A lam y : Mat) =
      exp (-(Complex.I • Z)) * exp (Complex.I • lam w) * exp (Complex.I • Z') := by
    unfold admissibilityProduct
    change (((determiningSiteFactor S U₀ A y)⁻¹ * expU (Complex.I • lam w) *
      determiningSiteFactor S U₀ (correctedField S U₀ A lam) y : GLN) : Mat) = _
    change determiningSiteFactor S U₀ A y = _ at hZ
    change determiningSiteFactor S U₀ (correctedField S U₀ A lam) y = _ at hZ'
    rw [hZ, hZ', expU_inv]
    simp only [Units.val_mul, expU_val]
  have hSum : ‖Z‖ + ‖lam w‖ + ‖Z'‖ ≤ 1 / 16 := by
    rw [hL'] at hZn hZ'n
    nlinarith only [hZn, hZ'n, hLam.1 w, hrSum]
  have hNear : ‖(admissibilityProduct S U₀ A lam y : Mat) - 1‖ ≤ 1 / 8 := by
    have hProd := (RegularAverages.prod_exp_small
      [-(Complex.I • Z), Complex.I • lam w, Complex.I • Z'] (T := 1 / 16)
      (by simpa [norm_smul, add_assoc] using hSum) (by norm_num)).2
    rw [hExp, mul_assoc]
    norm_num at hProd ⊢
    exact hProd
  refine ⟨hNear.trans_lt (by norm_num), ?_, ?_⟩
  · have hLog := RegularAverages.norm_LogM_le (hNear.trans (by norm_num))
    simp only [admissibilityLog, norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
    linarith
  · let f (p : Forms[S] × Scalars[S]) := determiningSiteFactor S U₀ p.1 y
    let f' (p : Forms[S] × Scalars[S]) :=
      determiningSiteFactor S U₀ (correctedField S U₀ p.1 p.2) y
    have hZdiff : DifferentiableAt ℂ (fun B : Forms[S] => (determiningSiteFactor S U₀ B y : Mat)) A :=
      hzD
    have hZdiff' : DifferentiableAt ℂ (fun B : Forms[S] => (determiningSiteFactor S U₀ B y : Mat))
        (correctedField S U₀ A lam) := hzD'
    have hFst : DifferentiableAt ℂ (Prod.fst : Forms[S] × Scalars[S] → Forms[S]) (A, lam) :=
      differentiableAt_fst
    have hComp := hZdiff.comp (A, lam) hFst
    have hf : DifferentiableAt ℂ (fun p => (f p : Mat)) (A, lam) := hComp
    have hMove := correctedField_differentiableAt_pair S U₀ A lam
      (by linarith [hrSmall]) hA hLam
    have hComp' := hZdiff'.comp (A, lam) hMove
    have hf' : DifferentiableAt ℂ (fun p => (f' p : Mat)) (A, lam) := hComp'
    have hInv := Axial.units_inv_differentiableAt hf
    have hMid : DifferentiableAt ℂ (fun p : Forms[S] × Scalars[S] =>
        (expU (Complex.I • p.2 w) : Mat)) (A, lam) := by
      let Q : Forms[S] × Scalars[S] →L[ℂ] Mat :=
        (Complex.I • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine[S] => Mat) w).comp
          (ContinuousLinearMap.snd ℂ (Forms[S]) (Scalars[S]))
      exact ((exp_analytic _).comp_of_eq (Q.analyticAt (A, lam)) rfl).differentiableAt
    have hProduct : DifferentiableAt ℂ (fun p : Forms[S] × Scalars[S] =>
        (admissibilityProduct S U₀ p.1 p.2 y : Mat)) (A, lam) := by
      apply ((hInv.mul hMid).mul hf').congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun p => by
        simp [admissibilityProduct, Units.val_mul, f, f', w]
    have hLogD := analyticOnNhd_LogM (admissibilityProduct S U₀ A lam y : Mat)
      (hNear.trans_lt (by norm_num : (1 / 8 : ℝ) < 1))
    exact (hLogD.differentiableAt.comp (A, lam) hProduct).const_smul (1 / Complex.I : ℂ)

/-- The weighted admissibility logarithm on the whole-torus chart. -/
theorem admissibilityLog_weighted_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r ≤ (2 : ℝ)⁻¹ ^ 14 ∧
      ∀ (S : SeqDom), hS S = h →
      (∀ j, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k j) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ → RegularField S hG U₀ α →
      ∀ (A : Forms[S]) (lam : Scalars[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ r) →
      GaugeCorrectionBound S U₀ lam r →
      ∀ y : BPt S,
        ‖(admissibilityProduct S U₀ A lam y : Mat) - 1‖ < 1 ∧
        ‖admissibilityLog S U₀ A lam y‖ ≤ 1 ∧
        DifferentiableAt ℂ (fun p : Forms[S] × Scalars[S] => admissibilityLog S U₀ p.1 p.2 y)
          (A, lam) := by
  obtain ⟨δ,r,hδ,hr,hrSmall,hChart⟩ := admissibilityLog_weighted_chart_of_local_plaquettes G hGc h hh
  refine ⟨δ,r,hδ,hr,hrSmall,?_⟩
  intro S hS hSize hRM U₀ α hα hαδ hU
  exact hChart S hS hSize hRM U₀ α hα hαδ hU.1 Set.univ (AdmissibilityPlaquettesOn.of_regular hG S U₀ α hU)

end WeightedChart

end

end CoreLean.RetainedGauge
