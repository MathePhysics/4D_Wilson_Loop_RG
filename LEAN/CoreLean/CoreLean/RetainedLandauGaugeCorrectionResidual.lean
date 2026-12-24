module

public import CoreLean.RetainedLandauGaugeFixedPoint

@[expose] public section

/-! A correction fixed point is controlled by the residual at zero. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The fixed correction tends to zero whenever its actual residual
at zero tends to zero. Only the contraction with zero as comparator is needed. -/
theorem correction_fixed_point_residual_bound (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg[S]) (Φ : Scalars[S] → Scalars[S])
    {r : ℝ} (hr : 0 ≤ r) (lam : Scalars[S])
    (hReal : CorrectionRealSupported S hG ΩD lam) (hBall : GaugeCorrectionBound S U lam r)
    (hFixed : Φ lam = lam)
    (hLip : ∀ v w δ, 0 ≤ δ → CorrectionRealSupported S hG ΩD v →
      CorrectionRealSupported S hG ΩD w → GaugeCorrectionBound S U v r → GaugeCorrectionBound S U w r →
      GaugeCorrectionBound S U (v - w) δ → GaugeCorrectionBound S U (Φ v - Φ w) (1 / 2 * δ)) :
    ‖correctionDiamondMap S U lam‖ ≤ 2 * ‖correctionDiamondMap S U (Φ 0)‖ := by
  let X := correctionDiamondMap S U
  have hReal₀ : CorrectionRealSupported S hG ΩD 0 := (correctionRealSubspace S hG ΩD).zero_mem
  have hBall₀ : GaugeCorrectionBound S U 0 r :=
    (correctionDiamondMap_norm_le_iff S U 0 hr).mp (by rw [map_zero, norm_zero]; exact hr)
  let δ := ‖X lam‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hDiff : GaugeCorrectionBound S U (lam - 0) δ := by
    rw [sub_zero]
    exact (correctionDiamondMap_norm_le_iff S U lam hδ).mp le_rfl
  have hCon := (correctionDiamondMap_norm_le_iff S U (Φ lam - Φ 0) (by positivity)).mpr
    (hLip lam 0 δ hδ hReal hReal₀ hBall hBall₀ hDiff)
  change ‖X (Φ lam - Φ 0)‖ ≤ _ at hCon
  rw [map_sub, hFixed] at hCon
  have hTri := norm_add_le (X lam - X (Φ 0)) (X (Φ 0))
  rw [sub_add_cancel] at hTri
  linarith only [hTri, hCon]

end

end CoreLean.RetainedGauge