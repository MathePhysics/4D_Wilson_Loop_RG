module

public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.Minimiser

@[expose] public section

/-!
# The minimiser is continuous in the data — `thm:background-field`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`(iii)) parametrises
the minimiser near regular data: for data `V₀` regular with `ε₁`, `C'_d ε₁ ≤ a^v_1`, with minimiser
`U₀`, the minimiser for the moved data `e^{iB} V₀` is `(e^{i a₀ 𝓗(𝔟_B)} U₀)^{w_B}`, holomorphic in
`B` for `‖B‖_∞ ≤ C_d ε₁`, and in the axial gauge for the mean transports.  This file states the
consequence which the case of a step of `thm:fluctuation-coordinates` reads: the minimiser in the
axial gauge of the mean transports is a continuous function of the data regular with a small
constant, on every support of every sequence which fits the numbers of `thm:minimiser`.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`: the continuity; a named
  theorem with a `sorry`.

## Implementation notes

* **A debt.**  The statement is a corollary of `thm:background-field`(iii) in full (the
  holomorphic parametrisation, which later sections read as well), with `thm:support` and
  `lem:support-moved-minimiser` (the parametrisation on a support) and the uniqueness of the
  minimal orbit (`thm:minimiser`(ii)) and of its axial representative
  (`lem:axial-representative`, `lem:admissible-explicit`(iii); `eq_axialMinimiser`).
  The objects of (iii) (`𝓗`, `𝔟_B`, `w_B`, the complex gauge transformations) are not defined
  here yet; once (iii) is formalised, this theorem becomes its corollary.
* **The upstream route.**  Upstream proves `thm:background-field` on its own encoding (the
  reblocked sequences `SeqDom`, ledger #258): `RetainedVariational.retained_background_field`
  (`CoreLean/RetainedBackgroundField.lean`), and `RetainedUnit.step_coordFamily`
  (`CoreLean/RetainedStepFamilyFinal.lean`) proves the continuity of the reference field of a step
  at the bonds of `𝖻(Ω_{n+1})`.  A bridge from that encoding to `DomainSeq` and `axialMinimiser`
  would discharge the `sorry`.

## References

* Core, `thm:background-field`(iii), `thm:support`, `lem:support-moved-minimiser`,
  `thm:minimiser`(ii), `lem:axial-representative`, `lem:admissible-explicit`(iii).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The minimiser in the axial gauge is continuous in the data** (Core,
`thm:background-field`(iii), carried to supports by `thm:support` and
`lem:support-moved-minimiser`, with the uniqueness of `thm:minimiser`(ii) and of the axial
representative, `lem:axial-representative`, `lem:admissible-explicit`(iii)): for a connected `G`,
at numbers `K` at which `thm:minimiser` holds, there is a number `c > 0` (the Core's
`a^v_1 / C'_d`, with `C'_d` depending on `L` and `G` only) such that on every support of every
sequence of domains which fits `K`, the minimiser in the axial gauge of the mean transports is
continuous on the data which are regular with the constant `c`.

The Core's statement is stronger: near data `V₀` regular with `ε₁`, `C'_d ε₁ ≤ a^v_1`, the
minimiser for the data `e^{iB} V₀` is `(e^{i a₀ 𝓗(𝔟_B)} U₀)^{w_B}`, holomorphic in `B` for
`‖B‖_∞ ≤ C_d ε₁`.  A debt: this theorem is to be derived from (iii) in full once it is
formalised; upstream's `RetainedVariational.retained_background_field` and
`RetainedUnit.step_coordFamily`, on another encoding (ledger #258), are the bridge route. -/
theorem IsMinimalOrbit.exists_continuousOn_axialMinimiser (h : K.IsMinimalOrbit hr hG)
    [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
      (D : DomainSeq S e he R), K.Fits D → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}
      (W : D.Support K.eM₁ heM₁ K.R₂),
      ContinuousOn (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v)
        {V | IsRegularData hr D W.sites V c} := by
  sorry

end MinimiserConstants

end WilsonLoop

end CoreLean
