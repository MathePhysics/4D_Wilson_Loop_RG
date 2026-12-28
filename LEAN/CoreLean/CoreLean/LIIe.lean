module

public import CoreLean.RetainedLandauGaugeConstraintFactory
public import CoreLean.LIId

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIe: the uniqueness of the Landau correction at the concrete remainder

The uniqueness counterpart of `retainedLandauCorrectionAt_with_residual_of_siteFactorDomains_at`, for a ball of any
radius `r` with the smallness conditions of the assembly: for `A₁`, `u₁` as in `RetainedLandauCorrectionWithResidualAt`,
two real supported corrections `λ, λ'` in the ball for which `u₁e^{iλ}` is admissible and the corrected field is in the
Landau gauge coincide. The remainder `Y₂ = Υ(A₁, ·) − Q'` satisfies the hypotheses of the assembly
(`concreteCorrectionConstraintRemainder_of_logChart`, as in the existence proof), the admissibility equation holds by
`admissibilityRemainder_eq_of_admissible`, and `correction_solution_unique` applies.
* `correction_unique_of_siteFactorDomains_at`. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  PairConcrete SFBounds SmallFieldBlocks WalkBridge WalkLocal CompressedInverse ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Coarse[" S "]" => BPt S → Mat
local notation "logUnit" => fun W : Matˣ => LogM (W : Mat)

/-- **The uniqueness of the Landau correction at the concrete remainder** (see the module documentation). -/
theorem correction_unique_of_siteFactorDomains_at (S : SeqDom) {m : ℕ}
    (hm : 0 < m) (hmk : m ≤ S.k) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S])
    {ρ δ B_R C_H : ℝ}
    (hρ : 0 < ρ) (hρs : ρ ≤ (2 : ℝ)⁻¹ ^ 14) (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H)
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
            (fun x => u₁ x * expU (Complex.I • lam x)) y)
    (A₁ : Forms[S]) (u₁ : Fine[S] → GLN) {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hLieA : ∀ μ x, A₁ μ x ∈ G.lie) (hu : ∀ x, u₁ x ∈ G.carrier)
    (hInput : ∀ j ≤ m, ∀ μ x, S.ef x ∈ S.Ω j →
      let a := sp S.L S.k (min j (m - 1))
      a * ‖A₁ μ x‖ ≤ β ∧ ∀ ν : Fin 4, a ^ 2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ β)
    (hAdm : Admissible (S.truncate m) .mean U₀ u₁)
    (hAx : InAxialGauge (S.truncate m) .mean U₀ ((AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁))
    (hKρ : (S.L : ℝ) * β < ρ) (hrρ : 2 * r ≤ ρ) (hrδ : 2 * (2 + 2 * (4 / ρ ^ 2) * ρ) * r ≤ δ)
    (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14) (hrs : 2 * r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hRad : 4 * (S.L : ℝ) ^ 4 * B_R * β ≤ r / 2)
    (hSmall : 16 * (B_R * (32 * 2 ^ 12 * (S.L : ℝ) ^ 2) + (1 + B_R) * C_H * (4 / ρ ^ 2)) *
      ((S.L : ℝ) ^ 4 * β + 2 * r) ≤ 1)
    (lam lam' : Scalars[S])
    (hv : CorrectionRealSupported (S.truncate m) hG ΩD lam)
    (hw : CorrectionRealSupported (S.truncate m) hG ΩD lam')
    (hvb : GaugeCorrectionBound (S.truncate m) U₀ lam r) (hwb : GaugeCorrectionBound (S.truncate m) U₀ lam' r)
    (hAv : Admissible (S.truncate m) .mean U₀ (fun x => u₁ x * expU (Complex.I • lam x)))
    (hAw : Admissible (S.truncate m) .mean U₀ (fun x => u₁ x * expU (Complex.I • lam' x)))
    (hL : InLandauGauge (S.truncate m) hG ΩD U₀ (correctedField (S.truncate m) U₀ A₁ lam))
    (hL' : InLandauGauge (S.truncate m) hG ΩD U₀ (correctedField (S.truncate m) U₀ A₁ lam')) :
    lam = lam' := by
  let T := S.truncate m
  have hFactory := concreteCorrectionConstraintRemainder_of_logChart T hG hLog
  let C := 4 / ρ ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  set K : ℝ := (S.L : ℝ) * β with hKdef
  have hK : 0 ≤ K := by rw [hKdef]; exact mul_nonneg (Nat.cast_nonneg _) hβ
  obtain ⟨hA, hDA⟩ := correctionPrefixInput_bounds S m U₀ A₁ hInput
  have hrLeρ : r ≤ ρ := by linarith only [hrρ, hr]
  have hAρ : ∀ μ x, vectorBlockSpacing T x * ‖A₁ μ x‖ ≤ ρ := fun μ x => (hA μ x).trans hKρ.le
  obtain ⟨hD₀, hD₁⟩ := hSiteDomains A₁ u₁ hLieA hu hAρ hAdm hAx
  have hEst := admissibilityRemainder_weighted_estimates T U₀ hρ hρs
    (fun A' lam hA' hlam y => (hChart A' lam hA' hlam y).2) hDer A₁ hK hKρ hr hrρ hA
  have hY : CorrectionConstraintRemainder T hG ΩD U₀ u₁ r K C (admissibilityRemainder T U₀ A₁) := by
    refine hFactory ΩD U₀ A₁ u₁ ρ K r hρ hρs hK hKρ hr hrρ hA hD hW hUnit hDer hChart hAdm hAx hD₀ ?_
    intro lam hLam hLamR
    have hLamρ : GaugeCorrectionBound T U₀ lam ρ :=
      ⟨fun x => (hLamR.1 x).trans hrLeρ, fun μ x => (hLamR.2.1 μ x).trans hrLeρ,
        fun x => (hLamR.2.2 x).trans hrLeρ⟩
    refine ⟨?_, hD₁ lam hLam hLamρ⟩
    intro y
    have hCharts := hChart A₁ lam hAρ hLamρ y
    exact (admissibilityProduct_near_of_estimates T U₀ A₁ lam hr hC hKρ.le hrLeρ hUnit hLamR
      y hCharts.1 hCharts.2.1 (hEst.1 lam hLamR y)).trans hrδ
  have hrs' : r ≤ (2 : ℝ)⁻¹ ^ 14 := by linarith only [hrs, hr]
  have hEqOf : ∀ l : Scalars[S], CorrectionRealSupported T hG ΩD l → GaugeCorrectionBound T U₀ l r →
      Admissible T .mean U₀ (fun x => u₁ x * expU (Complex.I • l x)) →
      Qpseq T (fun _ => True) logUnit U₀ l + admissibilityRemainder T U₀ A₁ l = 0 := by
    intro l hl hlb hla
    have hlρ : GaugeCorrectionBound T U₀ l ρ :=
      ⟨fun x => (hlb.1 x).trans hrLeρ, fun μ x => (hlb.2.1 μ x).trans hrLeρ, fun x => (hlb.2.2 x).trans hrLeρ⟩
    exact admissibilityRemainder_eq_of_admissible T U₀ A₁ l u₁
      (correctedField_move_eq_gauge T U₀ A₁ l hβs hrs' hA hlb) hAdm hAx hD₀ ((hD₁ l hl hlρ).2) hla
  exact correction_solution_unique T hG ΩD U₀ A₁ u₁ (admissibilityRemainder T U₀ A₁) hβ hr hC hBR hCH hRM hU
    hUnit hK0 hKD hLieA hA hDA hβs hrs hRad hSmall hOps hY lam lam' hv hw hvb hwb (hEqOf lam hv hvb hAv)
    (hEqOf lam' hw hwb hAw) hL hL'

end

end CoreLean.RetainedGauge
