module

public import CoreLean.WilsonLoop.Core.DensityComplexIntegral

/-!
# The hypotheses of `lem:r-integrals` with a carried factor

The numerator `N_n` of [WL] `eq:numerator-integral`
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:two-integrals`) has the terms
of the density `ϱ_n` with one more factor in their integrands (`def:dressed-loop`).  The
`𝐑`-operation preserves its integral "for complex measures as well", by `lem:r-integrals` of the
Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), whose hypotheses have to be checked again with the
factor.  A bounded factor keeps all of them (`CoreTerm.IsRIntegralsSetting`) except the stage
invariance (`lem:stage-invariance`(ii), `CoreTerm.IsStagesGaugeInvariant`), which has to be known
for the term with the factor.  The fresh density `F T (W ϱ)` is `F T ϱ` with the bounded factor
which the step carries (`RunData.fresh_mulIntegrand`), so this applies to its terms.

## Main statements

* `CoreTerm.IsRIntegralsSetting.mulIntegrand`, `Density.IsRIntegralsSetting.mulIntegrand`: the
  hypotheses of `lem:r-integrals` for a term, and for the terms of a density, times a bounded
  factor.

## References

* [WL] `sec:two-integrals`, `prop:step-identity`, `eq:carried-step`, `def:dressed-loop`.
* Core `lem:r-integrals`, `lem:stage-invariance`(ii).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {P : ROperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}

/-- **The hypotheses of `lem:r-integrals` for a term with a further factor** (Core,
`lem:r-integrals`; [WL] `sec:two-integrals`, the `𝐑`-operation preserves the integral "for complex
measures as well"): if they hold for a term, they hold for the term with its integrand multiplied by
a bounded Borel `g`, provided that the term with the factor is invariant under the groups of its
stages (`lem:stage-invariance`(ii)).  The other hypotheses read the label, or the integrand where it
does not vanish, and the factor keeps the integrability. -/
theorem CoreTerm.IsRIntegralsSetting.mulIntegrand {t : CoreTerm C G n}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {B₃ : ℝ}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (h : t.IsRIntegralsSetting P S hL 𝔫 r s B₃)
    {g : t.Field → ℂ} (hg : Measurable g)
    (hgb : ∃ B, ∀ x, ‖g x‖ ≤ B) (hgi : (t.mulIntegrand g hg).IsStagesGaugeInvariant P S) :
    (t.mulIntegrand g hg).IsRIntegralsSetting P S hL 𝔫 r s B₃ where
  rDecompositionSetting := h.rDecompositionSetting
  isStagesGaugeInvariant := hgi
  isBoxWeightMeasurable := h.isBoxWeightMeasurable
  integrable :=
    have ⟨_, hB⟩ := hgb
    h.integrable.mul_bdd hg.aestronglyMeasurable (.of_forall hB)
  boxNormalisersNeZero X hXS hX := (h.boxNormalisersNeZero X hXS hX).mono fun _ hx h0 ↦
    hx (left_ne_zero_of_mul h0)

namespace Density.IsRIntegralsSetting

variable {ϱ : Density C G n} {S : ϱ.ComponentSets} {W : ∀ i, (ϱ.term i).Field → ℂ}

/-- **The hypotheses of `lem:r-integrals` for the terms of a density with a further factor**
(`CoreTerm.IsRIntegralsSetting.mulIntegrand` at every term), for bounded Borel factors `W`, provided
that the terms with the factor are invariant under the groups of their stages. -/
theorem mulIntegrand (h : ϱ.IsRIntegralsSetting P S hL 𝔫 s) (hW : ∀ i, Measurable (W i))
    (hWb : ∀ i, ∃ B, ∀ x, ‖W i x‖ ≤ B)
    (hinv : ∀ i, ((ϱ.mulIntegrand W hW).term i).IsStagesGaugeInvariant P (S i)) :
    (ϱ.mulIntegrand W hW).IsRIntegralsSetting P S hL 𝔫 s := fun i ↦
  (h i).imp fun _ h r ↦ (h r).mulIntegrand (hW i) (hWb i) (hinv i)

end Density.IsRIntegralsSetting

end WilsonLoop

end CoreLean
