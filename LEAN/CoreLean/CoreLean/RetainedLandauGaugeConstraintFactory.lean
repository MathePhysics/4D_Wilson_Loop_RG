module

public import CoreLean.RetainedAdmissibleCorrectionCertificate
public import CoreLean.RetainedAdmissibleChartDomain
public import CoreLean.RetainedAdmissibleReal
public import CoreLean.RetainedLandauGaugeCorrectionStep
public import CoreLean.RetainedLandauGaugePrefixAdmissible

@[expose] public section

/-! The admissibility remainder used by the retained Landau correction. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SFBounds SmallFieldBlocks WalkLocal BlockFormDirichlet RelativeAverage MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => fun W : GLN => LogM (W : Mat)

/-- A supported real scalar has a real determining-set average. -/
theorem Qpseq_mem_real_of_supported (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ S.ef ⁻¹' ΩD)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U₀ y x ∈ G.complexified)
    (hUnit : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (lam : Scalars[S]) (hLam : CorrectionRealSupported S hG ΩD lam) (y : BPt S) :
    Qpseq S (fun _ => True) logUnit U₀ lam y ∈ G.lie := by
  let D := S.ef ⁻¹' ΩD
  let Q := Qpseq S (fun _ => True) logUnit U₀
  let d : Data S N := ⟨fun _ => True, logUnit, U₀, 0, 1, D⟩
  have hFix : piB S hG D (Q lam) = Q lam :=
    scalar_average_retained S hG U₀ D hD hW lam hLam.1
  have hC : Q lam y ∈ G.lieC := by
    rw [← hFix, piB_apply]
    split_ifs
    · exact proj_mem hG _
    · exact (G.lieCSubmodule hG).zero_mem
  have hQ := Qpseq_commutes_of_unitary_transports S d rfl rfl hUnit lam
  change Q (fun x => (lam x).conjTranspose) = (fun y => (Q lam y).conjTranspose) at hQ
  rw [show (fun x => (lam x).conjTranspose) = lam from funext fun x => (hLam.2 x).1] at hQ
  exact retained_lie_of_hermitian hC (congrFun hQ y).symm

/-- The concrete product approaches the identity at the radius of the fixed-point ball.
This allows the real logarithm chart to be enforced by one further smallness inequality. -/
theorem admissibilityProduct_near_of_estimates (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) {ρ K r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hKρ : K ≤ ρ) (hrρ : r ≤ ρ)
    (hUnit : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hLam : GaugeCorrectionBound S U₀ lam r)
    (y : BPt S) (hNear : ‖(admissibilityProduct S U₀ A lam y : Mat) - 1‖ < 1)
    (hLog : ‖admissibilityLog S U₀ A lam y‖ ≤ 1)
    (hY₂ : ‖admissibilityRemainder S U₀ A lam y‖ ≤ C * (K + r) * r) :
    ‖(admissibilityProduct S U₀ A lam y : Mat) - 1‖ ≤ 2 * (2 + 2 * C * ρ) * r := by
  let Q := Qpseq S (fun _ => True) logUnit U₀
  have hQ : ‖Q lam y‖ ≤ 2 * r := by
    obtain ⟨hp, _⟩ := ptOfBP_spec S y
    let p : Bp S := ⟨ptOfBP S y, hp⟩
    change ‖Qpseq S (fun _ => True) logUnit U₀ lam y‖ ≤ _
    rw [Qpseq_eq]
    refine (avgW_norm_le S (Wf S U₀) p ?_ lam).trans ?_
    · intro x hx Z
      rw [SupportCont.opNorm_Ad_unitary (hUnit _ p.2 x hx)]
      linarith [norm_nonneg Z]
    · exact mul_le_mul_of_nonneg_left (nrmB_le_of hr (fun x _ => hLam.1 x)) (by norm_num)
  let Y := admissibilityLog S U₀ A lam y
  have hSum : Y = Q lam y + admissibilityRemainder S U₀ A lam y := by
    change Y = Q lam y + (Y - Q lam y)
    abel
  have hBound : ‖Y‖ ≤ (2 + 2 * C * ρ) * r := calc
    ‖Y‖ ≤ 2 * r + C * (K + r) * r := by
      rw [hSum]
      exact (norm_add_le _ _).trans (add_le_add hQ hY₂)
    _ ≤ 2 * r + C * (2 * ρ) * r := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hC) hr)
    _ = _ := by ring
  rw [← exp_admissibilityLog S U₀ A lam y hNear, expU_val]
  have hExp := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • Y)
  rw [norm_smul, Complex.norm_I, one_mul] at hExp
  have hTwo := mul_le_mul_of_nonneg_left hBound (show (0 : ℝ) ≤ 2 by norm_num)
  exact hExp.trans ((exp_sub_one_le_two_mul' (norm_nonneg Y) hLog).trans
    (by simpa only [mul_assoc] using hTwo))

/-- The inputs for the concrete admissibility remainder at a prescribed group chart radius. -/
def ConcreteCorrectionConstraintFactory (S : SeqDom) {G : GaugeGroup N}
    (hG : G.LieInput) (δ : ℝ) : Prop :=
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (A : Forms[S])
        (u₁ : Fine[S] → GLN) (ρ K r : ℝ),
      0 < ρ → ρ ≤ (2 : ℝ)⁻¹ ^ 14 → 0 ≤ K → K < ρ → 0 ≤ r → 2 * r ≤ ρ →
      (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ K) →
      (∀ x, S.ef x ∈ S.Ω 1 → x ∈ S.ef ⁻¹' ΩD) →
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
        Wf S U₀ y x ∈ G.complexified) →
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
        (Wf S U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      AdmissibilityChartAtZero S U₀ →
      (∀ (A' : Forms[S]) (lam : Scalars[S]),
        (∀ μ x, vectorBlockSpacing S x * ‖A' μ x‖ ≤ ρ) → GaugeCorrectionBound S U₀ lam ρ →
        ∀ y : BPt S, ‖(admissibilityProduct S U₀ A' lam y : Mat) - 1‖ < 1 ∧
          ‖admissibilityLog S U₀ A' lam y‖ ≤ 1 ∧
          DifferentiableAt ℂ
            (fun p : Forms[S] × Scalars[S] => admissibilityLog S U₀ p.1 p.2 y) (A', lam)) →
      Admissible S .mean U₀ u₁ →
      InAxialGauge S .mean U₀ ((AverageHolo.moveC U₀ (aC S • A)).gauge u₁) →
      (∀ y, AdmissibilityBlockDomain S U₀ (AverageHolo.moveC U₀ (aC S • A)) u₁ y) →
      (∀ (lam : Scalars[S]), CorrectionRealSupported S hG ΩD lam →
        GaugeCorrectionBound S U₀ lam r →
        (∀ y, ‖(admissibilityProduct S U₀ A lam y : Mat) - 1‖ ≤ δ) ∧
        (∀ y, admissibilityProduct S U₀ A lam y ∈ G.carrier) ∧
        ∀ y, AdmissibilityBlockDomain S U₀
          (AverageHolo.moveC U₀ (aC S • correctedField S U₀ A lam))
          (fun x => u₁ x * expU (Complex.I • lam x)) y) →
      CorrectionConstraintRemainder S hG ΩD U₀ u₁ r K (4 / ρ ^ 2) (admissibilityRemainder S U₀ A)

/-- The fixed-point remainder on a group chart chosen independently of the sequence. -/
theorem concreteCorrectionConstraintRemainder_of_logChart (S : SeqDom) {G : GaugeGroup N}
    (hG : G.LieInput) {δ : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ δ →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie) :
    ConcreteCorrectionConstraintFactory S hG δ := by
  intro ΩD U₀ A u₁ ρ K r hρ hρs hK hKρ hr hrρ hA hD hW hUnit
    hDer hChart hAdm hAx hDomain hProducts
  have hBounds := admissibilityRemainder_weighted_estimates S U₀ hρ hρs
    (fun A' lam hA' hLam y => (hChart A' lam hA' hLam y).2) hDer A hK hKρ hr hrρ hA
  have hChartA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ ρ :=
    fun μ x => (hA μ x).trans hKρ.le
  have hChartL (lam : Scalars[S]) (hLam : GaugeCorrectionBound S U₀ lam r) :
      GaugeCorrectionBound S U₀ lam ρ :=
    ⟨fun x => (hLam.1 x).trans (by linarith),
      fun μ x => (hLam.2.1 μ x).trans (by linarith),
      fun x => (hLam.2.2 x).trans (by linarith)⟩
  constructor
  · intro lam hLamReal hLamBound
    obtain ⟨hNear, hMem, -⟩ := hProducts lam hLamReal hLamBound
    exact admissibilityRemainder_supported_real_of_logChart S hG hLog
      (S.ef ⁻¹' ΩD) hD U₀ A lam hLamReal.1 hNear hMem
      (Qpseq_mem_real_of_supported S hG ΩD U₀ hD hW hUnit lam hLamReal)
  · intro lam _ hLam
    exact hBounds.1 lam hLam
  · intro lam lam' d hd _ _ hLam hLam' hDiff
    exact hBounds.2 lam lam' d hd hLam hLam' hDiff
  · intro lam hLamReal hLamBound hEq
    have hGauge := correctedField_move_eq_gauge S U₀ A lam (hKρ.le.trans hρs)
      ((show r ≤ ρ by linarith).trans hρs) hA hLamBound
    exact admissible_of_admissibilityRemainder_eq S U₀ A lam u₁ hGauge hAdm hAx hDomain
      (hProducts lam hLamReal hLamBound).2.2
      (fun y => (hChart A lam hChartA (hChartL lam hLamBound) y).1) hEq

/-- The concrete remainder satisfies the complete fixed-point input specification whenever
the site factors lie in the group chart and the two mean-transport domains are available. -/
theorem concreteCorrectionConstraintRemainder (S : SeqDom) {G : GaugeGroup N}
    (hG : G.LieInput) (hGc : IsClosed G.mats) :
    ∃ δ : ℝ, 0 < δ ∧ ConcreteCorrectionConstraintFactory S hG δ := by
  obtain ⟨δ, hδ, _, hLog⟩ := log_mem_lie G hGc
  exact ⟨δ, hδ, concreteCorrectionConstraintRemainder_of_logChart S hG
    (fun W hW hNear => (hLog W hW δ hNear le_rfl).1)⟩
-- Keep the fine-lattice types of the two prefixes aligned through the concrete chart.
/-- The retained correction with the concrete admissibility remainder. Its uniform threshold
also puts the admissibility product inside the real group chart. -/
theorem retainedLandauCorrectionAt_with_residual_of_siteFactorDomains_at (S : SeqDom) {m : ℕ}
    (hm : 0 < m) (hmk : m ≤ S.k) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    {ρ ρ' δ B_R C_H C_ap c_ap : ℝ}
    (hρ : 0 < ρ) (hρs : ρ ≤ (2 : ℝ)⁻¹ ^ 14) (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
    (hCap : 2 * (S.L : ℝ) + 16 * (S.L : ℝ) ^ 4 * B_R ≤ C_ap)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : LatticeKappa.IsGField G U₀)
    (hD : let T := S.truncate m
      ∀ x, T.ef x ∈ T.Ω 1 → x ∈ T.ef ⁻¹' ΩD)
    (hW : let T := S.truncate m
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        Wf T U₀ y x ∈ G.complexified)
    (hUnit : let T := S.truncate m
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : let T := S.truncate m
      SequenceSymmetry.UnitG' T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hKD : let T := S.truncate m
      UnitMD T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hOps : GaugeStepOperatorProperties (S.truncate m) hG ΩD U₀ B_R C_H)
    (hDer : AdmissibilityChartAtZero (S.truncate m) U₀)
    (hChart : let T := S.truncate m
      ∀ (A' : Forms[S]) (lam : Scalars[S]),
        (∀ μ x, vectorBlockSpacing T x * ‖A' μ x‖ ≤ ρ) → GaugeCorrectionBound T U₀ lam ρ →
        ∀ y : BPt T, ‖(admissibilityProduct T U₀ A' lam y : Mat) - 1‖ < 1 ∧
          ‖admissibilityLog T U₀ A' lam y‖ ≤ 1 ∧
          DifferentiableAt ℂ
            (fun p : Forms[S] × Scalars[S] => admissibilityLog T U₀ p.1 p.2 y) (A', lam))
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ δ →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hRadiusChart : ρ' ≤ ρ)
    (hRadiusReal : ρ' ≤ δ / (2 * (2 + 2 * (4 / ρ ^ 2) * ρ)))
    (hRadius : CorrectionRadiusControl S.L ρ' B_R C_H (4 / ρ ^ 2) c_ap)
    (hSiteDomains : let T := S.truncate m
      ∀ (A : Forms[S]) (u₁ : Fine[S] → GLN),
        (∀ μ x, A μ x ∈ G.lie) → (∀ x, u₁ x ∈ G.carrier) →
        (∀ μ x, vectorBlockSpacing T x * ‖A μ x‖ ≤ ρ) →
        Admissible T .mean U₀ u₁ →
        InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A)).gauge u₁) →
        (∀ y, AdmissibilityBlockDomain T U₀ (AverageHolo.moveC U₀ (aC S • A)) u₁ y) ∧
        ∀ (lam : Scalars[S]), CorrectionRealSupported T hG ΩD lam →
          GaugeCorrectionBound T U₀ lam ρ →
          (∀ y, admissibilityProduct T U₀ A lam y ∈ G.carrier) ∧
          ∀ y, AdmissibilityBlockDomain T U₀
            (AverageHolo.moveC U₀ (aC S • correctedField T U₀ A lam))
            (fun x => u₁ x * expU (Complex.I • lam x)) y) :
    RetainedLandauCorrectionWithResidualAt S hG ΩD U₀ m c_ap C_ap (admissibilityRemainder (S.truncate m) U₀)
      (Admissible (S.truncate m) .mean U₀) := by
  let T := S.truncate m
  have hFactory := concreteCorrectionConstraintRemainder_of_logChart T hG hLog
  let C := 4 / ρ ^ 2
  let q := 2 * (2 + 2 * C * ρ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  refine retainedLandauCorrectionAt_with_residual_of_admissibilityRemainder_at S m hG ΩD U₀
    (admissibilityRemainder T U₀) (Admissible T .mean U₀) (hRadiusChart.trans hρs) hBR hCH hC hCap hRM hU hUnit
    hK0 hKD hOps hRadius ?_
  intro T₀ A u₁ β K r hβ hK' hr' hLieA hu hAdm hAx hA
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKρ : K < ρ := hK'.trans_le hRadiusChart
  have hrρ : 2 * r ≤ ρ := hr'.trans hRadiusChart
  have hrLeρ : r ≤ ρ := by linarith
  have hrδ : q * r ≤ δ := by
    have h := (le_div_iff₀ hq).1 (hr'.trans hRadiusReal)
    nlinarith [mul_nonneg hq.le hr]
  have hAρ : ∀ μ x, vectorBlockSpacing T x * ‖A μ x‖ ≤ ρ :=
    fun μ x => (hA μ x).trans hKρ.le
  obtain ⟨hD₀, hD₁⟩ := hSiteDomains A u₁ hLieA hu hAρ hAdm hAx
  have hEst := admissibilityRemainder_weighted_estimates T U₀ hρ hρs
    (fun A' lam hA' hlam y => (hChart A' lam hA' hlam y).2) hDer A hK hKρ hr hrρ hA
  refine hFactory ΩD U₀ A u₁ ρ K r hρ hρs hK hKρ hr hrρ hA hD hW hUnit
    hDer hChart hAdm hAx hD₀ ?_
  intro lam hLam hLamR
  have hLamρ : GaugeCorrectionBound T U₀ lam ρ :=
    ⟨fun x => (hLamR.1 x).trans hrLeρ, fun μ x => (hLamR.2.1 μ x).trans hrLeρ,
      fun x => (hLamR.2.2 x).trans hrLeρ⟩
  refine ⟨?_, hD₁ lam hLam hLamρ⟩
  intro y
  have hCharts := hChart A lam hAρ hLamρ y
  exact (admissibilityProduct_near_of_estimates T U₀ A lam hr hC hKρ.le hrLeρ hUnit hLamR
    y hCharts.1 hCharts.2.1 (hEst.1 lam hLamR y)).trans hrδ

/-- The original correction conclusion with the concrete site-factor chart. -/
theorem retainedLandauCorrectionAt_of_siteFactorDomains_at (S : SeqDom) {m : ℕ}
    (hm : 0 < m) (hmk : m ≤ S.k) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    {ρ ρ' δ B_R C_H C_ap c_ap : ℝ}
    (hρ : 0 < ρ) (hρs : ρ ≤ (2 : ℝ)⁻¹ ^ 14) (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
    (hCap : 2 * (S.L : ℝ) + 16 * (S.L : ℝ) ^ 4 * B_R ≤ C_ap)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : LatticeKappa.IsGField G U₀)
    (hD : let T := S.truncate m
      ∀ x, T.ef x ∈ T.Ω 1 → x ∈ T.ef ⁻¹' ΩD)
    (hW : let T := S.truncate m
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        Wf T U₀ y x ∈ G.complexified)
    (hUnit : let T := S.truncate m
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : let T := S.truncate m
      SequenceSymmetry.UnitG' T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hKD : let T := S.truncate m
      UnitMD T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hOps : GaugeStepOperatorProperties (S.truncate m) hG ΩD U₀ B_R C_H)
    (hDer : AdmissibilityChartAtZero (S.truncate m) U₀)
    (hChart : let T := S.truncate m
      ∀ (A' : Forms[S]) (lam : Scalars[S]),
        (∀ μ x, vectorBlockSpacing T x * ‖A' μ x‖ ≤ ρ) → GaugeCorrectionBound T U₀ lam ρ →
        ∀ y : BPt T, ‖(admissibilityProduct T U₀ A' lam y : Mat) - 1‖ < 1 ∧
          ‖admissibilityLog T U₀ A' lam y‖ ≤ 1 ∧
          DifferentiableAt ℂ
            (fun p : Forms[S] × Scalars[S] => admissibilityLog T U₀ p.1 p.2 y) (A', lam))
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ δ →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hRadiusChart : ρ' ≤ ρ)
    (hRadiusReal : ρ' ≤ δ / (2 * (2 + 2 * (4 / ρ ^ 2) * ρ)))
    (hRadius : CorrectionRadiusControl S.L ρ' B_R C_H (4 / ρ ^ 2) c_ap)
    (hSiteDomains : let T := S.truncate m
      ∀ (A : Forms[S]) (u₁ : Fine[S] → GLN),
        (∀ μ x, A μ x ∈ G.lie) → (∀ x, u₁ x ∈ G.carrier) →
        (∀ μ x, vectorBlockSpacing T x * ‖A μ x‖ ≤ ρ) →
        Admissible T .mean U₀ u₁ →
        InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A)).gauge u₁) →
        (∀ y, AdmissibilityBlockDomain T U₀ (AverageHolo.moveC U₀ (aC S • A)) u₁ y) ∧
        ∀ (lam : Scalars[S]), CorrectionRealSupported T hG ΩD lam →
          GaugeCorrectionBound T U₀ lam ρ →
          (∀ y, admissibilityProduct T U₀ A lam y ∈ G.carrier) ∧
          ∀ y, AdmissibilityBlockDomain T U₀
            (AverageHolo.moveC U₀ (aC S • correctedField T U₀ A lam))
            (fun x => u₁ x * expU (Complex.I • lam x)) y) :
    RetainedLandauCorrectionAt S hG ΩD U₀ m c_ap C_ap := by
  refine RetainedLandauCorrectionWithResidualAt.toCorrection S hG ΩD U₀ m c_ap C_ap
    (admissibilityRemainder (S.truncate m) U₀) (Admissible (S.truncate m) .mean U₀) ?_
    (retainedLandauCorrectionAt_with_residual_of_siteFactorDomains_at S hm hmk hG ΩD U₀
      hρ hρs hBR hCH hCap hRM hU hD hW hUnit hK0 hKD hOps hDer hChart
      hLog hRadiusChart hRadiusReal hRadius hSiteDomains)
  intro u hu
  have h := admissible_truncate_succ S (n := m - 1) (by omega) .mean U₀ u hu
  rwa [show m - 1 + 1 = m by omega] at h

/-- Choose a positive contraction threshold from the chart and the physical operator bounds. -/
theorem retainedLandauCorrectionAt_of_siteFactorDomains (S : SeqDom) {m : ℕ}
    (hm : 0 < m) (hmk : m ≤ S.k) {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    {ρ B_R C_H C_ap : ℝ}
    (hρ : 0 < ρ) (hρs : ρ ≤ (2 : ℝ)⁻¹ ^ 14) (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
    (hCap : 2 * (S.L : ℝ) + 16 * (S.L : ℝ) ^ 4 * B_R ≤ C_ap)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hU : LatticeKappa.IsGField G U₀)
    (hD : let T := S.truncate m
      ∀ x, T.ef x ∈ T.Ω 1 → x ∈ T.ef ⁻¹' ΩD)
    (hW : let T := S.truncate m
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        Wf T U₀ y x ∈ G.complexified)
    (hUnit : let T := S.truncate m
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : let T := S.truncate m
      SequenceSymmetry.UnitG' T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hKD : let T := S.truncate m
      UnitMD T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N))
    (hOps : GaugeStepOperatorProperties (S.truncate m) hG ΩD U₀ B_R C_H)
    (hDer : AdmissibilityChartAtZero (S.truncate m) U₀)
    (hChart : let T := S.truncate m
      ∀ (A' : Forms[S]) (lam : Scalars[S]),
        (∀ μ x, vectorBlockSpacing T x * ‖A' μ x‖ ≤ ρ) → GaugeCorrectionBound T U₀ lam ρ →
        ∀ y : BPt T, ‖(admissibilityProduct T U₀ A' lam y : Mat) - 1‖ < 1 ∧
          ‖admissibilityLog T U₀ A' lam y‖ ≤ 1 ∧
          DifferentiableAt ℂ
            (fun p : Forms[S] × Scalars[S] => admissibilityLog T U₀ p.1 p.2 y) (A', lam))
    (hSiteDomains : let T := S.truncate m
      ∀ (A : Forms[S]) (u₁ : Fine[S] → GLN),
        (∀ μ x, A μ x ∈ G.lie) → (∀ x, u₁ x ∈ G.carrier) →
        (∀ μ x, vectorBlockSpacing T x * ‖A μ x‖ ≤ ρ) →
        Admissible T .mean U₀ u₁ →
        InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A)).gauge u₁) →
        (∀ y, AdmissibilityBlockDomain T U₀ (AverageHolo.moveC U₀ (aC S • A)) u₁ y) ∧
        ∀ (lam : Scalars[S]), CorrectionRealSupported T hG ΩD lam →
          GaugeCorrectionBound T U₀ lam ρ →
          (∀ y, admissibilityProduct T U₀ A lam y ∈ G.carrier) ∧
          ∀ y, AdmissibilityBlockDomain T U₀
            (AverageHolo.moveC U₀ (aC S • correctedField T U₀ A lam))
            (fun x => u₁ x * expU (Complex.I • lam x)) y) :
    ∃ c_ap : ℝ, 0 < c_ap ∧ RetainedLandauCorrectionAt S hG ΩD U₀ m c_ap C_ap := by
  obtain ⟨δ, hδ, _, hLog⟩ := log_mem_lie G hGc
  let C := 4 / ρ ^ 2
  let q := 2 * (2 + 2 * C * ρ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  let ρ' := min ρ (δ / q)
  have hρ' : 0 < ρ' := lt_min hρ (div_pos hδ hq)
  obtain ⟨c_ap, hc, hChoose⟩ := correctionRadius_choose S.L hρ' hBR hCH hC
  exact ⟨c_ap, hc, retainedLandauCorrectionAt_of_siteFactorDomains_at S hm hmk hG ΩD U₀
    hρ hρs hBR hCH hCap hRM hU hD hW hUnit hK0 hKD hOps hDer hChart
    (fun W hW hNear => (hLog W hW δ hNear le_rfl).1)
    (min_le_left _ _) (min_le_right _ _) hChoose hSiteDomains⟩

/-- The concrete correction theorem with uniform constants and no site-factor or
holomorphy hypotheses, using the reference plaquettes of the positive averaging regions. -/
theorem retainedLandauCorrectionAt_with_residual_uniform_of_local_plaquettes
    (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h)
    {B_R C_H C_ap : ℝ} (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
    (hCap : 2 * (↑(2 * h + 1 : ℕ) : ℝ) + 16 * (↑(2 * h + 1 : ℕ) : ℝ) ^ 4 * B_R ≤ C_ap) :
    ∃ δ c_ap : ℝ, 0 < δ ∧ 0 < c_ap ∧
      ∀ (S : SeqDom), hS S = h → ∀ m : ℕ, 0 < m → m ≤ S.k →
      (∀ n, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n) →
      8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (α : ℝ),
      let T := S.truncate m
      0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ → LatticeKappa.IsGField G U₀ →
      ∀ W : Set Fine[S], AdmissibilityPlaquettesOn T U₀ W α →
      (∀ x, T.ef x ∈ T.Ω 1 → x ∈ T.ef ⁻¹' ΩD) →
      (∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        Wf T U₀ y x ∈ G.complexified) →
      (∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      SequenceSymmetry.UnitG' T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N) →
      UnitMD T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N) →
      GaugeStepOperatorProperties T hG ΩD U₀ B_R C_H →
      RetainedLandauCorrectionWithResidualAt S hG ΩD U₀ m c_ap C_ap (admissibilityRemainder T U₀)
        (Admissible T .mean U₀) := by
  obtain ⟨δDer, hδDer, hDer⟩ := admissibilityChartAtZero_of_local_plaquettes G hGc h hh
  obtain ⟨δHol, ρHol, hδHol, hρHol, hρHolSmall, hHol⟩ :=
    admissibilityLog_weighted_chart_of_local_plaquettes G hGc h hh
  obtain ⟨δReal, hδReal, hReal⟩ := admissibleFactors_and_domains_of_real_of_local_plaquettes G hGc h hh
  obtain ⟨δLog, hδLog, _, hLog⟩ := log_mem_lie G hGc
  let L : ℕ := 2 * h + 1
  have hL : 0 < L := by dsimp only [L]; omega
  let δ := min δDer (min δHol δReal)
  have hδ : 0 < δ := lt_min hδDer (lt_min hδHol hδReal)
  let ρ := min ρHol (δReal / (5 * (L : ℝ)))
  have hρ : 0 < ρ := lt_min hρHol (div_pos hδReal (by positivity))
  have hρHol' : ρ ≤ ρHol := min_le_left _ _
  have hρReal : 5 * (L : ℝ) * ρ ≤ δReal := by
    have h := (le_div_iff₀ (show 0 < 5 * (L : ℝ) by positivity)).1 (min_le_right ρHol (δReal / (5 * (L : ℝ))))
    dsimp only [ρ]
    linarith only [h]
  let C := 4 / ρ ^ 2
  let q := 2 * (2 + 2 * C * ρ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  let ρ' := min ρ (δLog / q)
  have hρ' : 0 < ρ' := lt_min hρ (div_pos hδLog hq)
  obtain ⟨c_ap, hc_ap, hChoose⟩ := correctionRadius_choose L hρ' hBR hCH hC
  refine ⟨δ, c_ap, hδ, hc_ap, ?_⟩
  intro S hS' m hm hmk hSize hRM ΩD U₀ α T hα hαδ hU W hLocal hD hW hUnit hK0 hKD hOps
  have hSL : S.L = L := (L_eq S).trans (by rw [hS'])
  have hRM₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hOne : (1 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L.trans' (by decide)
    change 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    exact (show 2 * (S.L : ℝ) ≤ 8 * (S.L : ℝ) ^ 2 by nlinarith [sq_nonneg ((S.L : ℝ) - 1)]).trans hRM
  have hαDer : (T.L : ℝ) ^ 2 * α ≤ δDer := hαδ.trans (min_le_left _ _)
  have hαHol : (T.L : ℝ) ^ 2 * α ≤ δHol := hαδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαReal : (T.L : ℝ) ^ 2 * α ≤ δReal := hαδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hDerT := hDer T hS' (fun l _ => hSize l) hRM₂ U₀ α hα hαDer hU W hLocal
  have hChooseS : CorrectionRadiusControl S.L ρ' B_R C_H C c_ap := by rw [hSL]; exact hChoose
  have hCapS : 2 * (S.L : ℝ) + 16 * (S.L : ℝ) ^ 4 * B_R ≤ C_ap := by rw [hSL]; exact hCap
  have hρSmall : ρ ≤ (2 : ℝ)⁻¹ ^ 14 := hρHol'.trans hρHolSmall
  refine retainedLandauCorrectionAt_with_residual_of_siteFactorDomains_at S hm hmk hG ΩD U₀
    hρ hρSmall hBR hCH hCapS hRM hU hD hW hUnit hK0 hKD hOps hDerT ?_
    (fun W hW hNear => (hLog W hW δLog hNear le_rfl).1)
    (min_le_left _ _) (min_le_right _ _) hChooseS ?_
  · intro T' A lam hA hLam y
    exact hHol T hS' hSize hRM₂ U₀ α hα hαHol hU W hLocal A lam
      (fun μ x => (hA μ x).trans hρHol')
      ⟨fun x => (hLam.1 x).trans hρHol',
        fun μ x => (hLam.2.1 μ x).trans hρHol',
        fun x => (hLam.2.2 x).trans hρHol'⟩ y
  · intro T' A u₁ hLieA hu₁ hA hAdm hAx
    have htr : (T.L : ℝ) * (2 * ρ) ≤ δReal := by
      change (S.L : ℝ) * (2 * ρ) ≤ _
      rw [hSL]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hρ.le]
    have htr' : (T.L : ℝ) * (5 * ρ) ≤ δReal := by
      change (S.L : ℝ) * (5 * ρ) ≤ _
      rw [hSL]
      linarith only [hρReal]
    obtain ⟨hFactor, hDomain⟩ := hReal T hS' hSize hRM₂ U₀ α (2 * ρ) hα hαReal hU W hLocal
      (by positivity) htr A (fun μ x => (hA μ x).trans_lt (by linarith)) hLieA
    refine ⟨hDomain u₁ hu₁, ?_⟩
    intro lam hLamReal hLam
    have hLieA' := correctedField_mem_lie T U₀ A lam hρSmall hρSmall hA hLam hG hU hLieA hLamReal.2
    have hA' := correctedField_weighted_bound T U₀ A lam hρSmall hρSmall hA hLam
    obtain ⟨hFactor', hDomain'⟩ := hReal T hS' hSize hRM₂ U₀ α (5 * ρ) hα hαReal hU W hLocal
      (by positivity) htr' (correctedField T U₀ A lam) (fun μ x => (hA' μ x).trans_lt (by linarith))
      hLieA'
    have hExp (x : Fine[S]) : expU (Complex.I • lam x) ∈ G.carrier :=
      RelativeAverage.exp_mem_of_lie G (hLamReal.2 x)
    constructor
    · intro y
      unfold admissibilityProduct
      exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hFactor y)) (hExp _)) (hFactor' y)
    · exact hDomain' (fun x => u₁ x * expU (Complex.I • lam x))
        (fun x => G.carrier.mul_mem (hu₁ x) (hExp x))

/-- The original uniform correction with residual for a whole-torus regular reference. -/
theorem retainedLandauCorrectionAt_with_residual_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h)
    {B_R C_H C_ap : ℝ} (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
    (hCap : 2 * (↑(2 * h + 1 : ℕ) : ℝ) + 16 * (↑(2 * h + 1 : ℕ) : ℝ) ^ 4 * B_R ≤ C_ap) :
    ∃ δ c_ap : ℝ, 0 < δ ∧ 0 < c_ap ∧
      ∀ (S : SeqDom), hS S = h → ∀ m : ℕ, 0 < m → m ≤ S.k →
      (∀ n, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n) →
      8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (α : ℝ),
      let T := S.truncate m
      0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ → RegularField T hG U₀ α →
      (∀ x, T.ef x ∈ T.Ω 1 → x ∈ T.ef ⁻¹' ΩD) →
      (∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        Wf T U₀ y x ∈ G.complexified) →
      (∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      SequenceSymmetry.UnitG' T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N) →
      UnitMD T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N) →
      GaugeStepOperatorProperties T hG ΩD U₀ B_R C_H →
      RetainedLandauCorrectionWithResidualAt S hG ΩD U₀ m c_ap C_ap (admissibilityRemainder T U₀)
        (Admissible T .mean U₀) := by
  obtain ⟨δ,c_ap,hδ,hc_ap,hChart⟩ :=
    retainedLandauCorrectionAt_with_residual_uniform_of_local_plaquettes G hGc hG h hh hBR hCH hCap
  refine ⟨δ,c_ap,hδ,hc_ap,?_⟩
  intro S hS m hm hmk hSize hRM ΩD U₀ α T hα hαδ hU
  exact hChart S hS m hm hmk hSize hRM ΩD U₀ α hα hαδ hU.1 Set.univ
    (AdmissibilityPlaquettesOn.of_regular hG T U₀ α hU)

/-- The original uniform correction conclusion follows from the same physical chart. -/
theorem retainedLandauCorrectionAt_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h)
    {B_R C_H C_ap : ℝ} (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
    (hCap : 2 * (↑(2 * h + 1 : ℕ) : ℝ) + 16 * (↑(2 * h + 1 : ℕ) : ℝ) ^ 4 * B_R ≤ C_ap) :
    ∃ δ c_ap : ℝ, 0 < δ ∧ 0 < c_ap ∧
      ∀ (S : SeqDom), hS S = h → ∀ m : ℕ, 0 < m → m ≤ S.k →
      (∀ n, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n) →
      8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (α : ℝ),
      let T := S.truncate m
      0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ → RegularField T hG U₀ α →
      (∀ x, T.ef x ∈ T.Ω 1 → x ∈ T.ef ⁻¹' ΩD) →
      (∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        Wf T U₀ y x ∈ G.complexified) →
      (∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      SequenceSymmetry.UnitG' T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N) →
      UnitMD T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N) →
      GaugeStepOperatorProperties T hG ΩD U₀ B_R C_H →
      RetainedLandauCorrectionAt S hG ΩD U₀ m c_ap C_ap := by
  obtain ⟨δ, c_ap, hδ, hc_ap, h⟩ := retainedLandauCorrectionAt_with_residual_uniform G hGc hG h hh hBR hCH hCap
  refine ⟨δ, c_ap, hδ, hc_ap, ?_⟩
  intro S hS m hm hmk hSize hRM ΩD U₀ α T hα hαδ hU hD hW hUnit hK0 hKD hOps
  refine RetainedLandauCorrectionWithResidualAt.toCorrection S hG ΩD U₀ m c_ap C_ap
    (admissibilityRemainder T U₀) (Admissible T .mean U₀) ?_
    (h S hS m hm hmk hSize hRM ΩD U₀ α hα hαδ hU hD hW hUnit hK0 hKD hOps)
  intro u hu
  have h' := admissible_truncate_succ S (n := m - 1) (by omega) .mean U₀ u hu
  rwa [show m - 1 + 1 = m by omega] at h'

end

end CoreLean.RetainedGauge
