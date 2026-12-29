module

public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.StepSupport
public import CoreLean.WilsonLoop.Core.SupportRestrictAverages

/-!
# `prop:comparison`(i) at a step: the new background is critical for the old sequence

The proof of `prop:history-regular`(ii) (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "a step
from an order `n ≥ 1`") compares the background `U_n` of a label with the background `U_{n+1}` of
the label of a step from it, by `lem:step-plaquettes`, which rests on `lem:two-minimisers`(ii) for
two configurations critical for one sequence.  The sequence is the old one: its domains `Ω_j`,
`j ≤ n`, are those of the new sequence, which adds `Ω_{n+1}`, and by `prop:comparison`(i) the new
background, restricted to the support `W⁺` of the old label, is critical for the old sequence, for
its averages on the layers of the old sequence.  For `n ≥ 1` the two labels have the same support
`W⁺ = Ω₁^{∼2}`, since a step keeps `Ω₁`.

This file states these facts for the sequences of the labels, from the forms of `prop:comparison`(i)
on supports (`IsCritical.restrict_averages_of_Ω_subset`, upstream's
`RetainedVariational.retained_comparison_restrict_critical`), and the collar of `W⁺`
(`Label.hasCollar_supportPlus`).

## Main statements

* `Label.supportPlus_step_of_one_le`: a step from an order `n ≥ 1` keeps `W⁺`.
* `Label.toDomainSeq_Ω_subset_step`: the domains of a label lie in those of a step from it.
* `Label.isMinimal_background`, `Label.isCritical_background`: the background of a label of an
  order `n ≥ 1` is minimal, hence critical, on `W⁺`.
* `Label.isCritical_restrict_of_step`: `prop:comparison`(i) for the new and the old sequence of a
  step.
* `Label.isCritical_restrict_backgroundField_step`: the background of the label of a step from an
  order `n ≥ 1`, restricted to `W⁺`, is critical for the old sequence for its averages.

## References

* Core, `prop:comparison`(i), `prop:history-regular`(ii) and its proof, `lem:step-plaquettes`,
  `def:density`(i), `def:support`, `def:label`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {n : ℕ} (ℓ : Label C n)

variable {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- **A step from an order `n ≥ 1` keeps `W⁺`**: it keeps the domain `Ω₁`, from which
`W⁺ = Ω₁^{∼2}` is formed. -/
theorem supportPlus_step_of_one_le (hn : 1 ≤ n) : (ℓ.step σ hLR).supportPlus = ℓ.supportPlus := by
  rw [supportPlus_of_one_le _ (by omega), supportPlus_of_one_le _ hn, step_Ω_of_ne _ _ (by omega)]

/-- **The domains of a label lie in those of a step from it** (Core, `def:step-setting`): the step
keeps the domains `Ω_j`, `j ≠ n + 1`, and the label has no domain of the order `n + 1`. -/
theorem toDomainSeq_Ω_subset_step (j : ℕ) :
    ℓ.toDomainSeq.Ω j ⊆ (ℓ.step σ hLR).toDomainSeq.Ω j := by
  change ℓ.Ω j ⊆ (ℓ.step σ hLR).Ω j
  rcases eq_or_ne j (n + 1) with rfl | h
  · rw [ℓ.Ω_of_lt _ (by omega)]
    exact empty_subset _
  · rw [step_Ω_of_ne _ _ h]

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The background of a label is minimal** (Core, `def:density`(i), `thm:minimiser`(ii)): at an
order `n ≥ 1`, under the hypotheses of `thm:minimiser` on `W⁺` (`DomainSeq.MinimiserUniquenessHyp`)
and for data regular on `W⁺` with a constant `ε₁ ≤ a^v_1`, the background of the label
(`Label.background`) is minimal in `𝔘_{W⁺}(a^v_0) ∩ 𝔙_{W⁺}(V)`: it is the axial minimiser
(`background_of_ord_ne_zero`). -/
theorem isMinimal_background [NeZero N] (hn : n ≠ 0) (P : CubeTestParams C G)
    (𝔱 : TransportRule G C.toScales) {B₃ ε₁ : ℝ}
    (H : ℓ.toDomainSeq.MinimiserUniquenessHyp P.hr ℓ.supportPlus P.hG P.a₀v P.a₁v B₃)
    (hε₁ : ε₁ ≤ P.a₁v) {V : Data G C.toScales}
    (hV : IsRegularData P.hr ℓ.toDomainSeq ℓ.supportPlus V ε₁) :
    IsMinimal P.hr ℓ.toDomainSeq ℓ.supportPlus P.hG P.a₀v V (ℓ.background P 𝔱 V) := by
  rw [background_of_ord_ne_zero P 𝔱 hn V, H.measurableAxialMinimiser_eq]
  exact H.isMinimal_axialMinimiser 𝔱 (hV.mono hε₁)

/-- **The background of a label is critical** (Core, `thm:minimiser`(i), `thm:support`): at an
order `n ≥ 1`, under the hypotheses of `isMinimal_background` with `0 ≤ ε₁`, the background is
critical in `𝔘_{W⁺}(a^v_0)` for the data (`MinimalOrbit.isCritical_of_isMinimal`). -/
theorem isCritical_background [NeZero N] (hn : n ≠ 0) (P : CubeTestParams C G)
    (𝔱 : TransportRule G C.toScales) {B₃ ε₁ : ℝ}
    (H : ℓ.toDomainSeq.MinimiserUniquenessHyp P.hr ℓ.supportPlus P.hG P.a₀v P.a₁v B₃)
    (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ P.a₁v) {V : Data G C.toScales}
    (hV : IsRegularData P.hr ℓ.toDomainSeq ℓ.supportPlus V ε₁) :
    IsCritical P.hr ℓ.toDomainSeq ℓ.supportPlus P.hG P.a₀v V (ℓ.background P 𝔱 V) :=
  H.minimalOrbit.isCritical_of_isMinimal hε₁₀ hε₁ hV (ℓ.isMinimal_background hn P 𝔱 H hε₁ hV)

/-- **`prop:comparison`(i) at a step** (Core, the proof of `prop:history-regular`(ii)): for sets
`W ⊆ W₁` with the collars of `def:support` for the old and the new sequence, the restriction to `W`
of a field critical on `W₁` for the new sequence is critical on `W` for the old sequence, for its
averages on the layers of the old sequence (`IsCritical.restrict_averages_of_Ω_subset`, with
`toDomainSeq_Ω_subset_step`). -/
theorem isCritical_restrict_of_step [NeZero N] {α : ℝ} {V : Data G C.toScales}
    {W₁ W : Finset (Site C.size)} {U : GField G C.size}
    (hW₁ : (ℓ.step σ hLR).toDomainSeq.HasCollar W₁) (hW : ℓ.toDomainSeq.HasCollar W)
    (hWW : W ⊆ W₁) (h : IsCritical hr (ℓ.step σ hLR).toDomainSeq W₁ hG α V (restrict W₁ U)) :
    IsCritical hr ℓ.toDomainSeq W hG α (Data.averages hr U) (restrict W U) :=
  h.restrict_averages_of_Ω_subset (ℓ.toDomainSeq_Ω_subset_step σ hLR) C.two_mul_L_le_mul_pow_eM
    C.two_mul_L_le_mul_pow_eM hW₁ hW hWW

/-- **The new background is critical for the old sequence** (Core, the proof of
`prop:history-regular`(ii), "a step from an order `n ≥ 1`": the configurations `U_n` and `U_{n+1}`
of `lem:step-plaquettes`): at a step from an order `n ≥ 1`, under the hypotheses of `thm:minimiser`
for the new sequence on `W⁺` (`DomainSeq.MinimiserUniquenessHyp`) and for data regular on `W⁺` for
the new sequence with a constant `0 ≤ ε₁ ≤ a^v_1`, the background `U_{n+1}` of the new label
(`Label.backgroundField`) restricted to `W⁺` is critical in `𝔘_{W⁺}(a^v_0)` for the old sequence,
for its averages on the layers of the old sequence.  It is minimal, hence critical, for the new
sequence (`Label.background_of_ord_ne_zero`, `thm:minimiser`(ii)), and the step keeps `W⁺`
(`supportPlus_step_of_one_le`). -/
theorem isCritical_restrict_backgroundField_step [NeZero N] (hn : 1 ≤ n)
    (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) {B₃ ε₁ : ℝ}
    (H : (ℓ.step σ hLR).toDomainSeq.MinimiserUniquenessHyp P.hr (ℓ.step σ hLR).supportPlus P.hG
      P.a₀v P.a₁v B₃) (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ P.a₁v) {V : Data G C.toScales}
    (hV : IsRegularData P.hr (ℓ.step σ hLR).toDomainSeq (ℓ.step σ hLR).supportPlus V ε₁) :
    IsCritical P.hr ℓ.toDomainSeq ℓ.supportPlus P.hG P.a₀v
      (Data.averages P.hr ((ℓ.step σ hLR).backgroundField P 𝔱 V))
      (restrict ℓ.supportPlus ((ℓ.step σ hLR).backgroundField P 𝔱 V)) := by
  refine ℓ.isCritical_restrict_of_step σ hLR (V := V) (ℓ.step σ hLR).hasCollar_supportPlus
    ℓ.hasCollar_supportPlus (ℓ.supportPlus_step_of_one_le σ hLR hn).ge ?_
  rw [backgroundField, restrict_extend]
  exact (ℓ.step σ hLR).isCritical_background n.succ_ne_zero P 𝔱 H hε₁₀ hε₁ hV

end Label

end CoreLean.WilsonLoop
