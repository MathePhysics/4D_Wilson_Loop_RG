module

public import CoreLean.RetainedMinimalOrbitInduction
public import CoreLean.RetainedMinimalOrbitUniqueness

@[expose] public section

/-! The action comparison and uniqueness at the last ascent. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal RetainedAxialRepresentative
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- Assemble the first two conclusions at the field furnished by the
actual truncated induction, including the fine initial case. -/
theorem retained_minimal_orbit_final_fields (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified)
    (V : LBond S → Matˣ) (U : Cfg) {α αlc Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ δ aV0 B₂ : ℝ}
    (hFibre : U ∈ DataFibre S G V) (hCrit : CriticalField S hG U)
    (hReg : RegularField S hG U αlc) (hRegBudget : αlc ≤ aV0) (hPrior : α ≤ aV0)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hGauge : RetainedMinimalOrbitGaugeAt hG S aV0)
    (hImprove : ∀ W ∈ DataFibre S G V, RegularField S hG W aV0 → CriticalField S hG W →
      RegularField S hG W αlc)
    (hUniquePair : RetainedNearbyCriticalPairAt hG S U αlc Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    (hLast : S.k = 0 ∨ MinimalOrbitLastMove hG S V α Cpf a₄ B_H C₆ a₅ B₅ CJ δ U)
    (hInitial : S.k = 0 → ∀ W ∈ DataFibre S G V, W = U)
    (hB₂ : 0 ≤ B₂) (hδ : 0 ≤ δ) (ha₄ : 0 ≤ a₄) (hBH : 0 ≤ B_H)
    (hLift : B_H * (480 * (S.L : ℝ) * δ) ≤ a₄ / 4)
    (hSmall : B₂ * (Cpf * aV0 + δ) ≤ min a₅ (a₄ / 4))
    (hLandau : ∀ (U W : Cfg) (ε : ℝ), 0 ≤ ε → ε ≤ δ →
      RegularField S hG U aV0 → RegularField S hG W aV0 → InAxialGauge S .mean U W →
      (∀ c, ‖((layerData S W c * (layerData S U c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ ε) →
      RetainedLandauGaugeAt S hG Ω U W (Cpf * aV0 + ε) B₂) :
    MinimalField S hG aV0 V U ∧
    ∀ W : Cfg, (W ∈ DataFibre S G V ∧ RegularField S hG W aV0 ∧ CriticalField S hG W) ↔
      ∃ u : Fine → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ W = U.gauge u := by
  have hUReg := retained_regularField_mono hG S U hRegBudget hReg
  constructor
  · rcases hLast with hZero | hMove
    · refine ⟨hFibre, hUReg, fun W hW _ => ?_⟩
      rw [hInitial hZero W hW]
    obtain ⟨U₀, v, hReg₀, hv, d, hMin, hPre, hDataBound, hReal, hB, hNear, hEq⟩ := hMove
    have hLandau' (W : Cfg) (hWF : W ∈ DataFibre S G (gaugeLayerData S V v))
        (hWR : RegularField S hG W aV0) (hWA : InAxialGauge S .mean U₀ W) :=
      hLandau U₀ W δ hδ le_rfl (retained_regularField_mono hG S U₀ hPrior hReg₀) hWR hWA
        (fun c => by rw [hWF.2]; exact hDataBound c)
    have hLift' := (mul_le_mul_of_nonneg_left hB hBH).trans hLift
    have hMinCand := retained_minimal_orbit_global_comparison hG hComplex d V v hv hRM ha₄ hGauge
      (retained_regularField_mono hG S U₀ hPrior hReg₀) hPre hMin hNear hLift'
      (hSmall.trans (min_le_left _ _)) (hSmall.trans (min_le_right _ _)) hLandau' hReal
    have hCandReg : RegularField S hG (retainedMinimalOrbitCandidate d V v) aV0 := hEq ▸ hUReg
    exact hEq.symm ▸ hMinCand hCandReg
  · obtain ⟨d, hSol, _, hPre, _⟩ := hUniquePair
    have hSmall' : B₂ * (Cpf * aV0) ≤ a₅ :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ) hB₂).trans
        (hSmall.trans (min_le_left _ _))
    have hLandau' (W : Cfg) (hWF : W ∈ DataFibre S G V)
        (hWR : RegularField S hG W αlc) (hWA : InAxialGauge S .mean U W) :
        RetainedLandauGaugeAt S hG Ω U W (Cpf * aV0) B₂ := by
      have hRows (c : LBond S) : ‖((layerData S W c * (layerData S U c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ 0 := by
        rw [hWF.2, hFibre.2, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
      simpa only [add_zero] using hLandau U W 0 le_rfl hδ hUReg
        (retained_regularField_mono hG S W hRegBudget hWR) hWA hRows
    exact retained_minimal_orbit_global_uniqueness hG hComplex d V hRM hGauge hUReg hFibre hCrit
      hSol hPre hLandau' hSmall' hImprove

end

end CoreLean.RetainedVariational