import CoreLean.RetainedLandauGaugeField
import CoreLean.RetainedLandauGaugeStepOperators
import CoreLean.RetainedLandauGaugeDiamond
import CoreLean.RetainedFluctuationPropagatorReal
import CoreLean.FixedPointBall

/-! The fixed point that restores the Landau equation and averaged admissibility. -/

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

/-- The real supported fine fields used in the correction. -/
def CorrectionRealSupported (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (lam : Scalars[S]) : Prop :=
  piF0 hG (S.ef ⁻¹' ΩD) lam = lam ∧ ∀ x, lam x ∈ G.lie

/-- The quantitative and algebraic properties of the admissibility remainder needed by the
fixed-point argument. The coarse values are supported on the same determining blocks as H′. -/
structure CorrectionConstraintRemainder (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (u₁ : Fine[S] → GLN)
    (r K C : ℝ) (Y₂ : Scalars[S] → Coarse[S]) : Prop where
  supported_real : ∀ lam, CorrectionRealSupported S hG ΩD lam →
    GaugeCorrectionBound S U₀ lam r →
    piB S hG (S.ef ⁻¹' ΩD) (Y₂ lam) = Y₂ lam ∧ ∀ y, Y₂ lam y ∈ G.lie
  value : ∀ lam, CorrectionRealSupported S hG ΩD lam →
    GaugeCorrectionBound S U₀ lam r → ∀ y, ‖Y₂ lam y‖ ≤ C * (K + r) * r
  lipschitz : ∀ lam lam' δ, 0 ≤ δ → CorrectionRealSupported S hG ΩD lam →
    CorrectionRealSupported S hG ΩD lam' → GaugeCorrectionBound S U₀ lam r →
    GaugeCorrectionBound S U₀ lam' r → GaugeCorrectionBound S U₀ (lam - lam') δ →
    ∀ y, ‖Y₂ lam y - Y₂ lam' y‖ ≤ 8 * C * (K + 2 * r) * δ
  admissible_of_eq : ∀ lam, CorrectionRealSupported S hG ΩD lam →
    GaugeCorrectionBound S U₀ lam r →
    Qpseq S (fun _ => True) logUnit U₀ lam + Y₂ lam = 0 →
    Admissible S .mean U₀ (fun x => u₁ x * expU (Complex.I • lam x))

/-- The actual fixed-point map of the Landau correction. -/
def correctionFixedPointMap (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (A₁ : Forms[S])
    (Y₂ : Scalars[S] → Coarse[S]) (lam : Scalars[S]) : Scalars[S] :=
  let H := correctionLift S hG ΩD U₀ (Y₂ lam)
  (-H) - correctionGreen S hG ΩD U₀
    (Ds1 (aC S) U₀ A₁ + divergenceRemainder S U₀ A₁ lam - Lap (aC S) U₀ H)

/-- The supported solution of the two correction equations with the quantitative field bound. -/
def GaugeCorrectionSolutionAt (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (A₁ : Forms[S])
    (u₁ : Fine[S] → GLN) (r K : ℝ) (lam : Scalars[S]) : Prop :=
    CorrectionRealSupported S hG ΩD lam ∧ GaugeCorrectionBound S U₀ lam r ∧
    Admissible S .mean U₀ (fun x => u₁ x * expU (Complex.I • lam x)) ∧
    InLandauGauge S hG ΩD U₀ (correctedField S U₀ A₁ lam) ∧
    (∀ μ x, correctedField S U₀ A₁ lam μ x ∈ G.lie) ∧
    (AverageHolo.moveC U₀ (aC S • A₁)).gauge (fun x => (expU (Complex.I • lam x))⁻¹) =
      AverageHolo.moveC U₀ (aC S • correctedField S U₀ A₁ lam) ∧
    (∀ μ x, vectorBlockSpacing S x * ‖correctedField S U₀ A₁ lam μ x‖ ≤ 2 * K + 2 * r)

/-- The supported solution of the two correction equations with the quantitative field bound. -/
def GaugeCorrectionAssemblyAt (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (A₁ : Forms[S])
    (u₁ : Fine[S] → GLN) (r K : ℝ) : Prop :=
  ∃ lam : Scalars[S], GaugeCorrectionSolutionAt S hG ΩD U₀ A₁ u₁ r K lam

def correctionRealSubspace (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) : Submodule ℝ (Scalars[S]) where
  carrier := {v | CorrectionRealSupported S hG ΩD v}
  zero_mem' := ⟨map_zero _, fun _ => G.zero_mem_lie⟩
  add_mem' := by
    intro v w hv hw
    change CorrectionRealSupported S hG ΩD v at hv
    change CorrectionRealSupported S hG ΩD w at hw
    exact ⟨by rw [map_add, hv.1, hw.1], fun x => hG.add_mem _ (hv.2 x) _ (hw.2 x)⟩
  smul_mem' := by
    intro t v hv
    change CorrectionRealSupported S hG ΩD v at hv
    exact ⟨by
      change piF0 hG (S.ef ⁻¹' ΩD) ((t : ℂ) • v) = (t : ℂ) • v
      rw [map_smul, hv.1],
      fun x => G.smul_mem_lie (hv.2 x) t⟩

set_option maxHeartbeats 600000 in
-- The linear equivalence transports the diamond ball through two finite-dimensional subspaces.
theorem correction_fixed_point_exists (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (Φ : Scalars[S] → Scalars[S])
    {r : ℝ} (hr : 0 ≤ r)
    (hMaps : ∀ v, CorrectionRealSupported S hG ΩD v → GaugeCorrectionBound S U₀ v r →
      CorrectionRealSupported S hG ΩD (Φ v) ∧ GaugeCorrectionBound S U₀ (Φ v) r)
    (hLip : ∀ v w δ, 0 ≤ δ → CorrectionRealSupported S hG ΩD v →
      CorrectionRealSupported S hG ΩD w → GaugeCorrectionBound S U₀ v r →
      GaugeCorrectionBound S U₀ w r → GaugeCorrectionBound S U₀ (v - w) δ →
      GaugeCorrectionBound S U₀ (Φ v - Φ w) (1 / 2 * δ)) :
    ∃ v, CorrectionRealSupported S hG ΩD v ∧ GaugeCorrectionBound S U₀ v r ∧ Φ v = v := by
  classical
  let E := correctionRealSubspace S hG ΩD
  let F := ((correctionDiamondMap S U₀).restrictScalars ℝ).comp E.subtype
  have hF : Function.Injective F :=
    fun v w h => Subtype.ext (correctionDiamondMap_injective S U₀ h)
  let X := LinearMap.range F
  let J : E ≃ₗ[ℝ] X := LinearEquiv.ofInjective F hF
  letI : CompleteSpace X := (Submodule.closed_of_finiteDimensional X).completeSpace_coe
  have hBound (v : E) {q : ℝ} (hq : 0 ≤ q) :
      ‖J v‖ ≤ q ↔ GaugeCorrectionBound S U₀ v.val q :=
    correctionDiamondMap_norm_le_iff S U₀ v.val hq
  have hOriginal (x : X) (hx : ‖x‖ ≤ r) : GaugeCorrectionBound S U₀ (J.symm x).val r :=
    (hBound (J.symm x) hr).mp (by rwa [J.apply_symm_apply])
  let lift (x : X) (hx : ‖x‖ ≤ r) : E :=
    ⟨Φ (J.symm x).val, (hMaps (J.symm x).val (J.symm x).property (hOriginal x hx)).1⟩
  let T : X → X := fun x => if hx : ‖x‖ ≤ r then J (lift x hx) else 0
  have hT (x : X) (hx : ‖x‖ ≤ r) : ‖T x‖ ≤ r := by
    rw [show T x = J (lift x hx) from dif_pos hx]
    apply (hBound (lift x hx) hr).mpr
    exact (hMaps (J.symm x).val (J.symm x).property (hOriginal x hx)).2
  have hTlip (x y : X) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖T x - T y‖ ≤ 1 / 2 * ‖x - y‖ := by
    rw [show T x = J (lift x hx) from dif_pos hx, show T y = J (lift y hy) from dif_pos hy]
    have hj : J (lift x hx - lift y hy) = J (lift x hx) - J (lift y hy) :=
      J.map_sub (lift x hx) (lift y hy)
    rw [← hj]
    apply (hBound (lift x hx - lift y hy) (by positivity)).mpr
    have hJXY : J (J.symm x - J.symm y) = x - y := calc
      _ = J (J.symm x) - J (J.symm y) := J.map_sub _ _
      _ = _ := by rw [J.apply_symm_apply, J.apply_symm_apply]
    have hXY := (hBound (J.symm x - J.symm y) (norm_nonneg (x - y))).mp
      (by rw [hJXY])
    exact hLip (J.symm x).val (J.symm y).val ‖x - y‖ (norm_nonneg _)
      (J.symm x).property (J.symm y).property (hOriginal x hx) (hOriginal y hy) hXY
  obtain ⟨x, ⟨hx, hFixed⟩, -⟩ := FixedPointBall.fixed_point_ball T hr hT hTlip
  have hLift : J (lift x hx) = x := (show T x = J (lift x hx) from dif_pos hx).symm.trans hFixed
  have he : lift x hx = J.symm x :=
    J.injective (hLift.trans (J.apply_symm_apply x).symm)
  have hVal : Φ (J.symm x).val = (J.symm x).val :=
    congrArg (fun v : E => v.val) he
  exact ⟨(J.symm x).val, (J.symm x).property, hOriginal x hx, hVal⟩

set_option maxHeartbeats 1600000 in
/-- A fixed point of the correction map solves both retained equations. -/
theorem correctionFixedPoint_solves (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (A₁ : Forms[S])
    (u₁ : Fine[S] → GLN) (Y₂ : Scalars[S] → Coarse[S])
    {r K C B_R C_H : ℝ}
    (hK0 : SequenceSymmetry.UnitG' S hG
      (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N))
    (hKD : UnitMD S hG (⟨fun _ => True, logUnit, U₀, 0, 1, S.ef ⁻¹' ΩD⟩ : Data S N))
    (hOps : GaugeStepOperatorProperties S hG ΩD U₀ B_R C_H)
    (hY : CorrectionConstraintRemainder S hG ΩD U₀ u₁ r K C Y₂)
    (lam : Scalars[S]) (hReal : CorrectionRealSupported S hG ΩD lam)
    (hBound : GaugeCorrectionBound S U₀ lam r)
    (hFixed : correctionFixedPointMap S hG ΩD U₀ A₁ Y₂ lam = lam) :
    Admissible S .mean U₀ (fun x => u₁ x * expU (Complex.I • lam x)) ∧
      InLandauGauge S hG ΩD U₀ (correctedField S U₀ A₁ lam) := by
  let D := S.ef ⁻¹' ΩD
  let P₀ := piF0 hG D
  let Dp := DeltaP S (fun _ => True) logUnit U₀ 1
  let F := Gp S hG (fun _ => True) logUnit U₀ 1 D
  let R := RsD S hG (fun _ => True) logUnit U₀ 1 D
  let Q := Qpseq S (fun _ => True) logUnit U₀
  let Qs := QpseqStar S (fun _ => True) logUnit U₀
  let Lop := Ds1L (aC S) U₀ ∘ₗ D0L (aC S) U₀
  let H := correctionLift S hG ΩD U₀ (Y₂ lam)
  let W := Ds1 (aC S) U₀ A₁ + divergenceRemainder S U₀ A₁ lam - Lop H
  have hFix : -H - F (R W) = lam := hFixed
  have hQH : Q H = Y₂ lam := (hOps.1 (Y₂ lam)).trans (hY.supported_real lam hReal hBound).1
  have hQF : Q (F (R W)) = 0 := hOps.2.1 W
  have hQzero : Q lam + Y₂ lam = 0 := by
    have h := congrArg Q hFix
    change Q (-H - F (R W)) = Q lam at h
    rw [map_sub, map_neg, hQH, hQF, sub_zero] at h
    rw [← h, neg_add_cancel]
  refine ⟨hY.admissible_of_eq lam hReal hBound hQzero, ?_⟩
  have hProjected : P₀ (Dp (F (R W))) = R W :=
    (P_T_cinv (T := Dp) (piF0_idem hG D) hK0 (R W)).trans
      (retainedFluctuation_RsD_supported hG ΩD U₀ W)
  have hDp : Dp (F (R W)) = Lop (F (R W)) := by
    change Lop (F (R W)) +
      Qs (mulW (fun y : BPt S => ((aseq 1 S.L y.1.1 : ℝ) : ℂ) *
        (((y.ay : ℝ) : ℂ) ^ 2)⁻¹) (Q (F (R W)))) = _
    rw [hQF, map_zero, map_zero, add_zero]
  rw [hDp] at hProjected
  have hR_idem : R (R W) = R W :=
    Rop_idem (piF0_idem hG D) (P_cinv (piF0_idem hG D))
      (cinv_P (piF0_idem hG D)) (piB_idem S hG D) hKD W
  have hLap : R (Lop (F (R W))) = R W := calc
    _ = R (P₀ (Lop (F (R W)))) :=
      (retainedFluctuation_RsD_piF0 hG ΩD U₀ (Lop (F (R W)))).symm
    _ = R (R W) := congrArg R hProjected
    _ = _ := hR_idem
  have hDs : Ds1 (aC S) U₀ (correctedField S U₀ A₁ lam) =
      W - Lop (F (R W)) := by
    have helim : Ds1 (aC S) U₀ (correctedField S U₀ A₁ lam) =
        Ds1 (aC S) U₀ A₁ + divergenceRemainder S U₀ A₁ lam + Lop lam := by
      dsimp only [divergenceRemainder, Lop]
      change _ = Ds1 (aC S) U₀ A₁ +
        (Ds1 (aC S) U₀ (correctedField S U₀ A₁ lam) - Ds1 (aC S) U₀ A₁ -
          Lap (aC S) U₀ lam) + Lap (aC S) U₀ lam
      abel
    rw [helim]
    have hlap := congrArg Lop hFix
    rw [map_sub, map_neg] at hlap
    rw [← hlap]
    dsimp only [W]
    abel
  change R (Ds1 (aC S) U₀ (correctedField S U₀ A₁ lam)) = 0
  rw [hDs, map_sub, hLap, sub_self]

end

end CoreLean.RetainedGauge
