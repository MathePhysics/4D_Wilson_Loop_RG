module

public import CoreLean.WilsonLoop.Core.StepMomentRate
public import CoreLean.WilsonLoop.Proof.ConstructionSystem

/-!
# The small-step regime on histories of a tube

## Main statement

* `PreCouplingConstants.exists_isStepRegime_history` gives one bound on `γ` for all
  tubes and histories, for any positive small-step constants and `1/2 < p₀`.

## Implementation notes

Freeze the couplings and thresholds at the last entry of the history. This extends
the estimates through that step to the whole sequences required by
`ZeroCouplingSetting.IsStepRegime`.

## References

* [WL] `def:tube-parameters`, `eq:tube-coupling-ratio`, `prop:construction-admissible`.
* Core `thm:small-field-step`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {L : ℕ}

/-- **The couplings and thresholds of the histories of the tubes are those of a small step** for
small `γ` ([WL] `prop:construction-admissible`, the conditions of Core `thm:small-field-step` on a
step at the threshold `ε^f = ϑ_j`), if `p₀ > 1/2`: for constants `C` chosen before `γ` and all
`γ_s, C_s > 0` there is `γ₁ > 0` such that for every `γ ≤ γ₁`, every tube setting and every history
`h` of its tube, the couplings `g_j = x_j^{-1/2}` and the thresholds `ϑ_j = A₁ ĝ_j (log ĝ_j⁻²)^{p₀}`
of the scales `j ≤ k`, frozen beyond `k`, satisfy `IsStepRegime γ_s C_s`.  The couplings are at most
`γ` and at most `ρ^{1/2} ĝ_j ≤ (3/2)^{1/2} ĝ_j` ([WL] `eq:tube-coupling-ratio`), the thresholds tend
to `0` with `ĝ_j ≤ γ` (`tendsto_couplingThreshold`), and the bound `e^{-(ϑ_j/g_j)²/C_s} ≤ ϑ_j` is
`eventually_exp_le_couplingThreshold`, which needs `2 p₀ > 1`; [WL] (`app:constants`, stage 0)
takes `p₀ > 37/2` (`ConstructionExponents.IsStageZero.thirtySeven_div_two_lt_p₀`). -/
theorem PreCouplingConstants.exists_isStepRegime_history (C : PreCouplingConstants L)
    (hp₀ : 1 / 2 < C.p₀) {γs Cs : ℝ} (hγs : 0 < γs) (hCs : 0 < Cs) :
    ∃ γ₁ > (0 : ℝ), ∀ ⦃PC : ParameterConstants L⦄, PC.toPreCouplingConstants = C → PC.γ ≤ γ₁ →
      ∀ (S : PC.TubeSetting) ⦃x : ℕ → ℝ⦄, S.tube.IsHistory S.K S.k x →
        ZeroCouplingSetting.IsStepRegime γs Cs (fun j ↦ (S.parameterSystem x).ϑ (min j S.k))
          (fun j ↦ (S.parameterSystem x).coupling (min j S.k)) := by
  have hev := ((tendsto_couplingThreshold C.A₁ C.p₀).eventually (gt_mem_nhds hγs)).and
    (eventually_exp_le_couplingThreshold C.A₁_pos hp₀ hCs (c := √(3 / 2)) (by positivity))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨min (δ / 2) γs, lt_min (half_pos hδ) hγs, fun PC hPC hγ S x hx ↦ ?_⟩
  subst hPC
  refine ZeroCouplingSetting.isStepRegime_comp_min fun j hj ↦ ?_
  have hlow := hx.lower_le j hj
  have hg0 : 0 < (√(x j))⁻¹ := hx.coupling_pos hj
  have hgγ : (√(x j))⁻¹ ≤ PC.γ := Tube.coupling_le_gamma hlow
  have hĝ0 : 0 < S.ref j := S.ref_pos j
  have hĝδ : S.ref j < δ := ((S.tube.ref_le_gamma _).trans hγ).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hϑ : (S.parameterSystem x).ϑ j = couplingThreshold PC.A₁ PC.p₀ (S.ref j) := by
    rw [ParameterConstants.TubeSetting.parameterSystem_ϑ, couplingThreshold, couplingThreshold]
    field_simp [PC.A₀_pos.ne']
  obtain ⟨hϑγ, hexp⟩ := hsub ⟨hĝ0, hĝδ⟩
  refine ⟨hg0, hgγ.trans (hγ.trans (min_le_right _ _)), ?_, ?_, ?_⟩
  · rw [hϑ]; exact couplingThreshold_pos PC.A₁_pos hĝ0 (S.ref_lt_one j)
  · rw [hϑ]; exact hϑγ.le
  · rw [ParameterConstants.TubeSetting.parameterSystem_coupling, hϑ]
    refine hexp _ hg0 ((Tube.coupling_le_ref hlow).trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt S.tube.ratio_le) hĝ0.le

end CoreLean.WilsonLoop
