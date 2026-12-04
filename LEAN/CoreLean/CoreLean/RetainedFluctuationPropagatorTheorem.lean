import CoreLean.RetainedFluctuationPropagatorUniform
import CoreLean.RetainedLandauOperatorsWeightedWide

/-! The propagator of the fluctuation on the retained Dirichlet domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxRecDepth 5600 in
set_option maxHeartbeats 5300000 in
-- Use the common weighted Landau data at the fixed exponents of the pointwise proof.
/-- The fluctuation propagator theorem, with uniform constants and the
three conclusions at every admissible wide pair. -/
theorem retained_fluctuation_propagator_theorem
    (S₀ : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {a_sf δ_base c_f : ℝ} (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) (hc_f : 0 < c_f) :
    ∃ M₁ R₁ : ℕ, ∃ ϱ a₂ B₁ δ₁ : ℝ,
      21 * S₀.L ≤ R₁ ∧ 0 < ϱ ∧ 0 < a₂ ∧ a₂ ≤ a_sf ∧ 0 ≤ B₁ ∧ 0 < δ₁ ∧
      RetainedFluctuationTheorem hG S₀.L M₁ R₁ ϱ a₂ B₁ δ₁ := by
  obtain ⟨m, a, r, ρ, θ, ϱ₀, B₀, Bfine, Clayer, Bh, CQ, ha, ha_sf', hr, _, hρ, hρr,
      hθ, hθρ, hB₀, hBfine, _, hBh, hCQ, hϱ₀, hWeighted⟩ :=
    retained_landau_weighted_pair_of_global_wide S₀ G hGc hG hconn ha_sf hδ_base hc_f
  obtain ⟨Bβ, B'₀, B'β, hBβ, hB'₀, hB'β, hWeighted⟩ :=
    hWeighted (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hθρ' : θ / 2 ≤ ρ := by linarith
  have hθr : θ / 2 ≤ (r / 2) / 8 := by linarith
  obtain ⟨m₁, R₁, ϱ, a₂, B₁, _, hR₁, hϱ, ha₂, ha₂a, hB₁, hTheorem⟩ :=
    retainedFluctuation_theorem_of_uniform_landau_pairs G hGc hG hconn S₀.L m (21 * S₀.L)
      S₀.three_le_L ha hr hθ hθρ' hθr hB₀ hBβ hB'₀ hB'β hBfine hBh hCQ
      (show (0 : ℝ) ≤ 2 by norm_num)
      (fun S hSL hm _ hϱ hR hT hn ΩD hGrid hWide U α₀ hα₀ hU hReg
        X J α γ hα hγ hXc hX hJc hJ hSmall => by
        let D := S.ef ⁻¹' ΩD
        let Y := truncD S D X
        have hYc (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : Y i x ∈ G.lieC := by
          by_cases hx : x ∈ nearD S D
          · change truncD S D X i x ∈ G.lieC
            rw [truncD_of_mem hx]
            exact hXc i x hx
          · change truncD S D X i x ∈ G.lieC
            rw [truncD_of_not_mem hx]
            exact (GaugeGroup.lieCSubmodule hG).zero_mem
        have hY : RegCovFieldOn S Set.univ U Y α :=
          regCovField_truncD G hU hα (retainedFluctuation_wideDom_of_isWide hWide) hX
        have hTrunc : truncD S D Y = truncD S D X := by
          funext i x
          by_cases hx : x ∈ nearD S D
          · change truncD S D Y i x = Y i x
            exact truncD_of_mem hx
          · rw [truncD_of_not_mem hx, truncD_of_not_mem hx]
        have h := hWeighted S hSL hm hR hT hϱ hn ΩD hGrid hWide U α₀ hα₀ hU hReg
          Y J α γ hα hγ hYc hJc hY hJ hSmall
        simpa only [D, hTrunc] using h)
  have hL : 0 < (S₀.L : ℝ) := by exact_mod_cast S₀.Lpos
  have hϱpos : 0 < ϱ :=
    (show 0 < 8 * (S₀.L : ℝ)^2 by positivity).trans_le
      (((le_max_left _ _).trans hϱ₀).trans hϱ)
  exact ⟨S₀.L ^ m₁, R₁, ϱ, a₂, B₁, θ / 4, hR₁, hϱpos, ha₂, ha₂a.trans ha_sf', hB₁,
    by positivity, hTheorem⟩

end

end CoreLean.WalkLocal
