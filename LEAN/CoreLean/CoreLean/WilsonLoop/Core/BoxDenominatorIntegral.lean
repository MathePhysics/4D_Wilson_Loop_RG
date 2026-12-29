module

public import CoreLean.WilsonLoop.Core.BoxNormaliserChart

/-!
# The denominator estimate as an estimate on the rescaled integral

## Main statements

Under `Label.DenominatorHyp` at an exterior with a background and cut-offs inside the chart,
`boxNormaliser_eq_mul_boxChartIntegral` and `boxRemainder_eq_neg_log_boxChartIntegral` give
the identities of Core `prop:box-denominator`. Then `boxDenominatorProperty_iff` reduces
the estimate to positivity and a bound on the logarithm of the rescaled integral.

## Implementation notes

`Core.BoxDenominatorDefs` supplies the named quantities used in the chart and here.
Admissibility supplies the sign conditions at the parameters of the system.

## References

* Core, `prop:box-denominator`, `eq:box-denominator`, `def:admissible`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.Label.DenominatorHyp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {a : AdmissibleConstants} {γ₀ : ℝ} {S : ParameterSystem} {ĝ : ℕ → ℝ}
  {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ} {ℓ : Label S.toCubeSystem n}
  {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx} {V : GField G (S.cellNum n)}
  {R : SignedPerm (Fin 4)} {s : ℝ}
  (h : ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V)
  (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
  (hρ : GaugeGroup.CoversLogBall hG ((1 + S.κs) * (P.M₀ * S.ε n)))

include h

/-- The coupling of `prop:box-denominator` is positive by `def:admissible`. -/
theorem coupling_pos : 0 < 𝔫.g n := h.g_eq.symm ▸ h.isAdmissible.coupling_pos ℓ.ord_le

include hV hρ

/-- The conditions of “The variable” in `prop:box-denominator` at the parameters of
the system. -/
theorem boxChartHyp : ℓ.BoxChartHyp P X 𝔫 R s V where
  background := hV
  κs_pos := h.κs_eq.symm ▸ S.κs_pos
  ε_pos := by
    rw [h.ε_eq, ENNReal.toReal_ofReal (S.ε_pos n ℓ.ord_le).le]
    exact S.ε_pos n ℓ.ord_le
  radius := by
    rw [h.κs_eq, h.ε_eq, ENNReal.toReal_ofReal (S.ε_pos n ℓ.ord_le).le]
    exact hρ

/-- The first display of “The integral” in Core `prop:box-denominator`. -/
theorem boxNormaliser_eq_mul_boxChartIntegral :
    ℓ.boxNormaliser P X 𝔫 R s V = ENNReal.ofReal
      (Real.exp (-ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) / 𝔫.g n ^ 2 -
        ℓ.boxGaussianLog P X 𝔫 R hG) * ℓ.boxChartIntegral P X 𝔫 R s hG V) :=
  Label.boxNormaliser_eq_mul_boxChartIntegral h.minimiserSetting (h.boxChartHyp hV hρ)
    h.coupling_pos

/-- The remainder of `eq:box-denominator` where the integral is positive. -/
theorem boxRemainder_eq_neg_log_boxChartIntegral
    (hJ : 0 < ℓ.boxChartIntegral P X 𝔫 R s hG V) :
    ℓ.boxRemainder P X 𝔫 R s hG V = -Real.log (ℓ.boxChartIntegral P X 𝔫 R s hG V) :=
  Label.boxRemainder_eq_neg_log_boxChartIntegral h.minimiserSetting (h.boxChartHyp hV hρ)
    h.coupling_pos hJ

/-- The positivity and remainder bound of `prop:box-denominator` are equivalent to
positivity and the same bound on `|log 𝒥₀|`. -/
theorem boxDenominatorProperty_iff (c : ℝ) :
    ℓ.BoxDenominatorProperty P X 𝔫 R s hG V c ↔
      0 < ℓ.boxChartIntegral P X 𝔫 R s hG V ∧
        |Real.log (ℓ.boxChartIntegral P X 𝔫 R s hG V)| ≤ c := by
  have hp := Label.boxNormaliser_pos_iff_boxChartIntegral_pos h.minimiserSetting
    (h.boxChartHyp hV hρ) h.coupling_pos
  constructor
  · intro H
    have hJ := hp.mp (pos_iff_ne_zero.mpr H.boxNormaliser_ne_zero)
    exact ⟨hJ, by simpa only [h.boxRemainder_eq_neg_log_boxChartIntegral hV hρ hJ, abs_neg]
      using H.abs_boxRemainder_le⟩
  · rintro ⟨hJ, hlog⟩
    refine ⟨(hp.mpr hJ).ne', ?_⟩
    rwa [h.boxRemainder_eq_neg_log_boxChartIntegral hV hρ hJ, abs_neg]

end CoreLean.WilsonLoop.Label.DenominatorHyp
