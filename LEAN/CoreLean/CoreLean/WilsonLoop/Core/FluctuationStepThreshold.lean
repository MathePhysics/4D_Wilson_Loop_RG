module

public import CoreLean.StepActFluct
public import CoreLean.WilsonLoop.Core.FluctuationConstants

/-!
# The block size `M'(κ)` of the fluctuation integral is linear in `κ`

This file proves Core `thm:fluctuation-integral` (with `eq:activity-conditions`) in the form of
upstream's `WalkFamilies.exists_fluctStep`, with a block size `M'(κ) ≤ K (1 + κ)` for a number `K`
chosen before `κ`.

Upstream's `WalkFamilies.fluctStepsExist_of_blockThr` gives the settings of the theorem above the
block size `max M_f (M₂ κ)`, where `M_f` is chosen before `κ` and `M₂` is any threshold of the two
conditions `δ_I M ≥ 2¹⁷ (4κ + 1)` and `C_A e^{32 (4κ + 1)} e^{-c_A M} ≤ c_A M⁻⁴`.  In the Core (the
proof of the theorem, "The numbers"), `M'(κ)` is the least power of `L` with these conditions and
others which do not depend on `κ`.  The threshold `K₂ (1 + κ)` of
`WalkFamilies.exists_blockThr_affine` gives the bound `K (1 + κ)`.

## Main statements

* `fluctStepsExist_affine`: `WalkFamilies.FluctStepsExist` with a threshold
  `Θ κ γ ≤ K (1 + κ)` for `κ ≥ 0`.

## References

* Core `thm:fluctuation-integral` and its proof ("The numbers"), `eq:activity-conditions`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open WalkFamilies
open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages
  RetainedUnit RetainedGauge RetainedSmallField ActStep

variable {N : ℕ} [NeZero N]

/-- **The settings of Core `thm:fluctuation-integral` exist above a block size linear in `κ`**:
upstream's `WalkFamilies.exists_fluctStep` (in the form `WalkFamilies.FluctStepsExist`) with a
threshold `M'(κ) ≤ K (1 + κ)` of the block size, for a number `K` chosen after the numbers `ν` of
the walks and before `κ` and `γ`.  In the Core (the proof of the theorem, "The numbers"), `M'(κ)`
is the least power of `L` with `δ_I M ≥ 2¹⁷ (4κ + 1)`, `C_A e^{32 (4κ + 1)} e^{-c_A M} ≤ c_A M⁻⁴`
(`exists_blockThr_affine`) and conditions which do not depend on `κ`. -/
theorem fluctStepsExist_affine (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hsimple : SimpleLie hG) (R₀ : SeqDom) (h49 : 49 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀)
    (ρ : RefNumbers) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct)
    (hρs : 1 ≤ ρ.Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct)
    (βd : ℝ) (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) (cJ : ℝ) (hcJ : 0 < cJ) :
    FluctStepsExist G hG R₀ P₀ ρ βd cJ fun Θ =>
      ∃ K : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∀ γ : ℝ, Θ κ γ ≤ K * (1 + κ) := by
  -- the threshold `K₂ (1 + κ)` of the two conditions, for the numbers `c_A, δ > 0`
  let K₂ (cA δ CA : ℝ) : ℝ :=
    if h : 0 < cA ∧ 0 < δ then (exists_blockThr_affine h.1 h.2 CA).choose else 0
  refine (fluctStepsExist_of_blockThr G hG hGc hconn hsimple R₀ h49 P₀ hP₀ hh hPG ρ hρ₆ hρC hρδ hρt
    hρs hPol βd hβ0 hβb cJ hcJ (fun cA δ CA κ ↦ K₂ cA δ CA * (1 + κ))
    fun cA δ hcA hδ CA κ hκ M hM ↦ ?_).imp ?_
  · have hκ0 : 0 ≤ κ := (by unfold kappaL; positivity : (0 : ℝ) ≤ kappaL).trans hκ
    have h : 0 < cA ∧ 0 < δ := ⟨hcA, hδ⟩
    simp only [K₂, h] at hM
    exact (exists_blockThr_affine hcA hδ CA).choose_spec.2 hκ0 hM
  · rintro Θ ⟨Mf, cA, δ, CA, hcA, hδ, rfl⟩
    have hK : 0 ≤ K₂ cA δ CA := by
      have h : 0 < cA ∧ 0 < δ := ⟨hcA, hδ⟩
      simp only [K₂, h]
      exact zero_le_one.trans (exists_blockThr_affine hcA hδ CA).choose_spec.1
    refine ⟨max Mf 0 + K₂ cA δ CA, fun κ hκ _ ↦ max_le ?_ ?_⟩ <;>
      nlinarith [le_max_left Mf 0, le_max_right Mf 0]

end CoreLean.WilsonLoop
