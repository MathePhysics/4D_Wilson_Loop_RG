module

public import CoreLean.RetainedSupportNearbyData

@[expose] public section

/-!
# Gauge covariance of the critical condition on a support — `lem:problem-covariance`

The critical clause of `lem:problem-covariance` of the Core (`Continuum Limit
Drafts/BALABAN_CORE.tex`), on a support by `thm:support` (the paragraph "Lemma
problem-covariance on `W`"): the gauge transform of a critical configuration on a set `W` with the
collar of the constraints is critical, for `2L ≤ RM`.

## Main statements

* `CoreLean.RetainedVariational.SupportedCriticalField.gauge_of_qGood1`: on a set with the collar
  and for `2L ≤ RM`, the gauge transform `gaugeSupportedConfig S W u U` of a critical
  configuration whose continuation by `1` satisfies the cone condition at every layer bond is
  critical.
* `CoreLean.RetainedVariational.exists_supportedCriticalField_gaugeSupportedConfig`: the same below
  a threshold `δ > 0`, for every configuration regular with `0 ≤ α ≤ δ`.

## Implementation notes

The proof is the Core's: `J(U^u) = Ad_u J(U)` (`eq:current-covariance`) and
`Q(U^u) Ad_u = Ad_u Q(U)` (`prop:relative-average-order`(v)), so that `δA ↦ Ad_u δA` maps the
kernel of `Q(U)` onto that of `Q(U^u)` and preserves the pairing
(`CoreLean.RetainedVariational.CriticalField.gauge_of_qGood1`).  On a support the configuration is
continued by `1` off `W`: the critical condition on `W` is that of the continuation on the torus
(`CoreLean.RetainedVariational.retained_support_critical_iff`, through the masked current and the
collar), and the covariance of `Q` needs only the plaquettes read by the positive rows
(`CoreLean.RetainedVariational.variationalRowCharts_of_rowPlaquettes`), which lie in `W`
(`CoreLean.RetainedVariational.retained_support_nearby_chart_row_plaquettes`).  No data fibre and
no `lem:critical` enter, so `2L ≤ RM` suffices; the threshold `δ` stands for the Core's
`L⁻² c'₄` (`def:minimal`), which is not formalised.

## References

* Core, `lem:problem-covariance` and its proof, `def:minimal`, `thm:support` (the paragraph on
  `lem:problem-covariance`), `eq:current-covariance`, `prop:relative-average-order`(v).
-/

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RetainedVariational

open Lattices SequenceAverages SequenceIndex

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **The critical condition on a support is gauge covariant under the cone condition** (Core,
`lem:problem-covariance`, the critical clause, on a support by `thm:support`): on a set `W` with
the collar of the constraints and for `2L ≤ RM`, if the configuration `U` on `W`, continued by `1`
off `W`, satisfies the cone condition `SFCov.QGood1` at every layer bond, then for every `G`-valued
`u` the gauge transform `gaugeSupportedConfig S W u U` of a critical `U` is critical.

The continuation of `U` is critical on the torus (`retained_support_critical_iff`, which uses the
masked current and the collar), so is its gauge transform (`CriticalField.gauge_of_qGood1`), and
the restriction of that transform to `W` is `gaugeSupportedConfig S W u U`. -/
theorem SupportedCriticalField.gauge_of_qGood1 {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))}
    (hW : SupportCollar S W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {U : SupportedConfig S W N}
    (h : SupportedCriticalField S hG W U) (hComplex : G.carrier ≤ G.complexified)
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k (supportedConfigValue S W U) c.scale
      c.val.2.2 (crd S c.scale c.val.2.1))
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, u x ∈ G.carrier) :
    SupportedCriticalField S hG W (gaugeSupportedConfig S W u U) := by
  rw [← support_config_restrict S W U] at h
  exact (retained_support_critical_iff S hG W hW hRM _).1
    (((retained_support_critical_iff S hG W hW hRM _).2 h).gauge_of_qGood1 hComplex hg u hu)

/-- **The critical condition on a support is gauge covariant** (Core, `lem:problem-covariance`,
the critical clause, on a support by `thm:support`): for a closed connected gauge group with a Lie
input and `L ≥ 3` there is `δ > 0` such that, for every sequence with the scale factor `L` and
`2L ≤ RM`, every set `W` of fine sites with the collar of the constraints, every `0 ≤ α ≤ δ` and
every `G`-valued `u`, the gauge transform `gaugeSupportedConfig S W u U` of a critical
configuration `U` on `W`, regular with `α`, is critical.

This is the Core's proof: `Q(U^u) Ad_u = Ad_u Q(U)` and `J(U^u) = Ad_u J(U)`.  The first holds
below the threshold of the logarithm charts of the rows (`variationalRowCharts_of_rowPlaquettes`),
which read only the plaquettes of the support with the collar
(`retained_support_nearby_chart_row_plaquettes`), so the continuation of `U` by `1` is harmless;
`δ = δ_rows / L²` stands for `L⁻² c'₄`.  No data fibre enters.  It gives the critical clause of
`retained_support_problem_covariance`. -/
theorem exists_supportedCriticalField_gaugeSupportedConfig (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃S : SeqDom⦄, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ ⦃W : Set (Site (SequenceAverages.N0 S))⦄, SupportCollar S W → ∀ ⦃α : ℝ⦄, 0 ≤ α → α ≤ δ →
      ∀ ⦃U : SupportedConfig S W N⦄, SupportedRegularField S hG W U α →
      SupportedCriticalField S hG W U →
      ∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) →
        SupportedCriticalField S hG W (gaugeSupportedConfig S W u U) := by
  obtain ⟨δ, hδ, hCharts⟩ := variationalRowCharts_of_rowPlaquettes G hGc ((L - 1) / 2) (by omega)
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : 0 < L := by omega
    positivity
  refine ⟨δ / (L : ℝ) ^ 2, div_pos hδ hL2, fun S hSL hRM W hW α hα hαδ U hU h u hu ↦ ?_⟩
  have hSmall : (S.L : ℝ) ^ 2 * α ≤ δ := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ hL2).1 hαδ
  exact h.gauge_of_qGood1 hW hRM (AverageHolo.carrier_le_complexified G hGc hconn)
    (hCharts S (by rw [hS, hSL]) hRM _ α hα hSmall (supportedConfigValue_isGField S G W U hU.1)
      (retained_support_nearby_chart_row_plaquettes hG S W hW hRM _ α hU.2)) u hu

end RetainedVariational

end CoreLean
