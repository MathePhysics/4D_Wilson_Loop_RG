module

public import CoreLean.WilsonLoop.Proof.JointLawMasses
public import CoreLean.WilsonLoop.Proof.SmallFieldTermRun
import CoreLean.WilsonLoop.Proof.RetainedMarksFlat
import CoreLean.WilsonLoop.Proof.StoppingTermsOfRun
import CoreLean.WilsonLoop.Proof.TrivialTermValue

/-!
# The term of small fields on a run with the joint laws of a history — Core `lem:numbers-form`

A step of a run of the Core lists only some of the pairs of an old term and its new regions, so the
term of small fields cannot be followed from order to order on the run itself.  It is found here
from the joint laws.  The concrete history has a term with the label of `ℓ₀` whose mass is positive,
and the retained marks of this term are trivial.  The masses with this label and these marks agree
on the two sides, so the run has such a term too.

## Main statements

* `Density.HasContinuousPositiveTopTerm.exists_mass_ne_zero`: a term continuous and positive at a
  block field has positive mass.
* `MarkedDensity.SameJointLaw.exists_key_eq`: a key of positive mass occurs on the other side.
* `ParameterConstants.TubeSetting.HasJointLaws.hasTrivialTopTerm`: the run has a term of the trivial
  index without large fields at every order, given the joint laws.

## References

* Core `lem:numbers-form`, `def:local-density`, `eq:r-exponentiation`.
* [WL] `thm:densities`, `sec:reference-gas`, `prop:large-field-weight`.
-/

public section

open MeasureTheory

open scoped ENNReal Topology

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-- A term with the label of `ℓ₀` which is continuous and positive at a block field has positive
mass: its integrand is positive near that field, and the Haar measure charges open sets
([WL] `sec:reference-gas`). -/
theorem Density.HasContinuousPositiveTopTerm.exists_mass_ne_zero [CompactSpace G.carrier]
    {ϱ : Density C G n} {hn : n ≤ C.k} {U : Set (GField G (C.cellNum n))}
    {V : GField G (C.cellNum n)} (h : ϱ.HasContinuousPositiveTopTerm hn U V) (hV : V ∈ U) :
    ∃ i, (ϱ.term i).label = Label.top C n hn ∧ (ϱ.term i).mass ≠ 0 := by
  obtain ⟨i, hi, hf, hc, hpos⟩ := h
  refine ⟨i, hi, fun h0 ↦ ?_⟩
  set e := (ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top hi) hf
  have he : MeasurePreserving e.symm (haarField G (C.cellNum n)) (ϱ.term i).measure :=
    (DensityTerm.measurePreserving_blockEquiv _ _).symm
  have h0 : ∀ᵐ y ∂(ϱ.term i).measure, ((ϱ.term i).posPart y : ℝ≥0∞) = 0 :=
    (lintegral_eq_zero_iff (ϱ.term i).measurable_posPart.coe_nnreal_ennreal).1 h0
  have hev : ∀ᶠ W in 𝓝 V, 0 < ((ϱ.term i).integrand (e.symm W)).re :=
    (Complex.continuous_re.continuousAt.comp (hc V hV)).eventually
      (lt_mem_nhds (Complex.pos_iff.1 hpos).1)
  have hfr := frequently_ae_iff.2
    (Measure.measure_pos_of_mem_nhds (haarField G (C.cellNum n)) hev).ne'
  obtain ⟨W, hW, hW0⟩ := (hfr.and_eventually (he.quasiMeasurePreserving.ae h0)).exists
  exact (Real.toNNReal_pos.2 hW).ne' (ENNReal.coe_eq_zero.1 hW0)

/-- A label with marks which carries mass in one density occurs among the terms of any density with
the same joint law (Core `thm:r-operation`(i), `eq:r-exponentiation`). -/
theorem MarkedDensity.SameJointLaw.exists_key_eq {hn : n ≤ C.k}
    {s s' : MarkedDensity C G n hn} [Finite s.density.Index] [Finite s'.density.Index]
    (h : s.SameJointLaw (fun _ _ ↦ 1) s' (fun _ _ ↦ 1))
    (hs : s.density.totalMass ≠ ∞) (hs' : s'.density.totalMass ≠ ∞)
    (i : s.density.Index) (hi : (s.density.term i).mass ≠ 0) :
    ∃ i', s'.key i' = s.key i := by
  by_contra! hne
  have h0 := TermExpansion.SameKeyLaw.tsum_mass_eq h hs hs' (· = s.key i)
  exact hi (tsum_eq_zero_iff.1 (h0.trans (tsum_eq_zero_iff.2 fun j ↦ (hne j.1 j.2).elim)) ⟨i, rfl⟩)

namespace ParameterConstants.TubeSetting

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ} {PC : ParameterConstants L}
  {S : PC.TubeSetting}

/-- **A run with the joint laws of a history has the term of small fields** (Core
`lem:numbers-form`, `def:local-density`; [WL] the proof of `prop:large-field-weight`): at every
order a term of the trivial index with the label `top`.

The term of the history with the label of `ℓ₀` has positive mass
(`hasContinuousPositiveTopTerm_historyDensity`) and trivial retained marks.  The joint laws are
assumed here (expected from Core `thm:step-density`, `eq:r-exponentiation`). -/
theorem HasJointLaws.hasTrivialTopTerm [ConnectedSpace G.carrier] {𝔇 : RunData S.cubeSystem G}
    {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {R : S.HistoryRun G} (h : S.HasJointLaws 𝔇 β x R)
    (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    {n : ℕ} (hn : n ≤ S.k) (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    (R.density n hn).density.HasTrivialTopTerm .trivial (R.density n hn).index := by
  obtain ⟨i, hi, hm⟩ := (S.hasContinuousPositiveTopTerm_historyDensity 𝔇 β x hR hop hx hn
    hnum).exists_mass_ne_zero (S.one_mem_topReach 𝔇 β x hn)
  obtain ⟨i', hi'⟩ := (h n hn).exists_key_eq
    (S.totalMass_historyDensity_ne_top 𝔇 β x hR hop hx hn hnum) (R.totalMass_ne_top n hn) i hm
  exact ⟨i', (congrArg Prod.snd hi').trans
    (𝔇.retainedMarks_eq_trivial_of_label_eq_top _ _ n hn i hi), (congrArg Prod.fst hi').trans hi⟩

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
