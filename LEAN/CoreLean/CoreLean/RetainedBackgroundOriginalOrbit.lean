module

public import CoreLean.RetainedBackgroundReblock
public import CoreLean.RetainedMinimalOrbitComplete

@[expose] public section

/-! The original-grid minimum and orbit used by the background theorem. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedAxialRepresentative WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The uniform orbit and axial chart on the original sequence, obtained
by restricting the regularity class of the checked common-grid orbit. -/
theorem retained_background_original_orbit_uniform (T : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ (mOld RMin : ℕ) (aV0 aV1 B₃ : ℝ),
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧
      ∀ S : SeqDom, S.L = T.L → mOld ≤ S.mM → RMin ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      RetainedMinimalOrbitGaugeAt hG S aV0 ∧
      ∀ (V : LBond S → Matˣ) (ε : ℝ), (∀ c, V c ∈ G.carrier) → 0 ≤ ε → ε ≤ aV1 → RegularData S V ε →
      ∃ U : Cfg[S], MinimalField S hG aV0 V U ∧
        ∀ W : Cfg[S], W ∈ DataFibre S G V → RegularField S hG W aV0 → CriticalField S hG W →
          ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ W = U.gauge u := by
  obtain ⟨mOld, _, _, _, _, _, _, _, _, _, _, _, hOrbit⟩ := retained_minimal_orbit T hG hGc hconn
  obtain ⟨R₂, aLarge, aLargeV1, B₃, _, _, haLarge, haLargeV1, hB₃, _, _, _, _, _, _, _, _, _, hMin⟩ := hOrbit
  have hh : 1 ≤ hS T := by unfold hS; have := T.three_le_L; omega
  obtain ⟨cGauge, hcGauge, hGauge⟩ := retained_minimal_orbit_gauge_chart hG hGc hconn (hS T) hh
  have hL : 0 < (T.L : ℝ) := by exact_mod_cast T.Lpos
  let aV0 := min aLarge (cGauge / (T.L : ℝ)^2)
  let aV1 := min aLargeV1 (aV0 / B₃)
  let RMin := max R₂ (2 * T.L)
  have haV0 : 0 < aV0 := lt_min haLarge (div_pos hcGauge (pow_pos hL _))
  have hB₃' : 0 < B₃ := zero_lt_one.trans_le hB₃
  have haV1 : 0 < aV1 := lt_min haLargeV1 (div_pos haV0 hB₃')
  refine ⟨mOld, RMin, aV0, aV1, B₃, haV0, haV1, hB₃, ?_⟩
  intro S hSL hm hR hTor
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    rw [hSL] at ⊢
    exact ((le_max_right R₂ (2 * T.L)).trans hR).trans (Nat.le_mul_of_pos_right S.R (pow_pos T.Lpos _))
  have hSmallGauge : (S.L : ℝ)^2 * aV0 ≤ cGauge := by
    have h := (le_div_iff₀ (pow_pos hL 2)).mp
      (min_le_right aLarge (cGauge / (T.L : ℝ)^2))
    simpa only [hSL, mul_comm] using h
  have hS : hS S = hS T := by simp only [hS, hSL]
  refine ⟨hGauge S hS hRM aV0 haV0.le hSmallGauge, ?_⟩
  intro V ε hV hε hεsmall hReg
  let S' := retainedBaseReblock S mOld hm (retained_base_cells hm)
  have hR' : R₂ ≤ S'.R := ((le_max_left _ _).trans hR).trans
    (Nat.le_mul_of_pos_right S.R (pow_pos S.Lpos _))
  have hTor' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hTor
  have hReg' : RegularData S' V ε := hReg
  have hAt := hMin S' hSL rfl hR' hTor' V hV ε hε
    (hεsmall.trans (min_le_left aLargeV1 (aV0 / B₃))) hReg'
  have hAtS : RetainedMinimalOrbitAt hG S' S.L mOld R₂ aLarge aLargeV1 B₃ ε V InteriorSchauder.CI := by
    rw [hSL]
    exact hAt
  have hεV : B₃ * ε ≤ aV0 := by
    have he := (le_div_iff₀ hB₃').mp (hεsmall.trans (min_le_right aLargeV1 (aV0 / B₃)))
    rwa [mul_comm] at he
  exact retained_background_reblocked_minimal_orbit hm hG V
    (min_le_left aLarge (cGauge / (T.L : ℝ)^2)) hεV hAtS

end

end CoreLean.RetainedVariational
