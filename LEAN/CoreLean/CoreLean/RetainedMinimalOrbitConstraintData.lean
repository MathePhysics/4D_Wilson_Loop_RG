module

public import CoreLean.RetainedNearbyCriticalDataChart
public import CoreLean.RetainedNearbyCriticalCommonGrid

@[expose] public section

/-! The actual nearby data and their constraint norm in one ascent. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  MultiscaleAverages RelativeAverage LatticePaths BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- The old and new layer ratios have the same discrepancy. Applying
the physical layer chart also verifies the slit-plane logarithm and its norm. -/
theorem retained_minimal_orbit_constraint_data (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cData : ℝ, 0 < cData ∧
    ∀ (S : SeqDom), S.L = L → 2 ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ cData → RegularField S hG U α →
    ∀ (V : LBond S → Matˣ) (δ : ℝ), 0 ≤ δ → δ ≤ cData → (∀ c, V c ∈ G.carrier) →
      (∀ c, ‖((layerData S U c * (V c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) →
      (∀ c, ‖((V c * (layerData S U c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) ∧
      RetainedNearbyConstraintDefined S V (layerData S U) ∧
      nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U)) ≤ 480 * (S.L : ℝ) * δ := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨cLayer, hcLayer, hLayer⟩ := retained_layerConstraintChart_regular G hGc hG h hh
  obtain ⟨cRep, r, hcRep, _, _, hData⟩ := retained_layerConstraintData_bound G hGc h hh
  refine ⟨min cLayer cRep, lt_min hcLayer hcRep, ?_⟩
  intro S hSL hm hWalk hRM U α hα hCut hReg V δ hδ hδCut hV hRatios
  have hS : hS S = h := by simp only [hS, h, hSL]
  have hSize := nearby_level_size S hm hWalk
  let t := cLayer / (2 * (S.L : ℝ))
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ht : 0 < t := div_pos hcLayer (by positivity)
  have hLt : (S.L : ℝ) * t ≤ cLayer := by
    have he : (S.L : ℝ) * t = cLayer / 2 := by dsimp only [t]; field_simp
    rw [he]
    linarith only [hcLayer]
  have hV₀ (c : LBond S) : layerData S U c ∈ G.carrier := by
    obtain ⟨z, hz, hAt⟩ := hLayer S hS hSize hRM U α t hα (hCut.trans (min_le_left _ _))
      hReg ht.le hLt (0 : Forms[S]) (fun _ _ => by simpa using ht) c
    exact layerData_mem_of_chart S G hGc U hReg.1 c z _ _ _ hz hAt
  have hRatios' (c : LBond S) :
      ‖((V c * (layerData S U c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ := by
    have hU₀ : IsU (layerData S U c) := G.unitary _ (hV₀ c)
    have hVc : IsU (V c) := G.unitary _ (hV c)
    have hU := hU₀.mul hVc.inv
    simpa only [mul_inv_rev, inv_inv] using
      ((norm_inv_sub_one' hU).trans_le (hRatios c))
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hαCut : α ≤ cRep := (le_mul_of_one_le_left hα (one_le_pow₀ hL₁)).trans
    (hCut.trans (min_le_right _ _))
  have hBound := hData S hS hSize hRM U V α δ hα hαCut hδ (hδCut.trans (min_le_right _ _))
    hReg.1 (fun j hj => (hReg.2 j hj).1) hV hRatios'
  refine ⟨hRatios', fun c => (hBound c).2.2.2.1, ?_⟩
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨c, rfl⟩
  have hb := (hBound c).2.1
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le] using hb

end

end CoreLean.RetainedVariational