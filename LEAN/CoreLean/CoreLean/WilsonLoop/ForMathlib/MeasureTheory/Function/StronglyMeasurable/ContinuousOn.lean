module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

@[expose] public section

/-!
# A function continuous on a set, composed with an almost everywhere measurable map

If `g` is continuous on a set `t` of a second countable, pseudo-metrizable space, and `f` is
almost everywhere strongly measurable with values almost everywhere in `t`, then `g ∘ f` is almost
everywhere strongly measurable.  This is the analogue of `Continuous.comp_aestronglyMeasurable`
for functions defined only on a part of the space, such as holomorphic functions on a domain.
It needs no measurable structure on the spaces of `g`: the Borel σ-algebra of the domain is
introduced in the proof.  Its forms for measurable maps and restricted measures are
`ContinuousOn.measurable_domRestrict_comp` and `ContinuousOn.aemeasurable_comp`
(`ForMathlib/MeasureTheory/Constructions/BorelSpace/ContinuousOn.lean`).

## Main statements

* `ContinuousOn.comp_aestronglyMeasurable`.
-/

open MeasureTheory Set

variable {α β γ : Type*} {m : MeasurableSpace α} {μ : Measure α} [TopologicalSpace β]
  [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β] [TopologicalSpace γ]
  {g : β → γ} {t : Set β} {f : α → β}

/-- **A function continuous on a set, composed with an almost everywhere strongly measurable map
with values almost everywhere in the set, is almost everywhere strongly measurable.**  The map is
replaced, off a measurable null set, by a measurable one with values in the set, and `g`
restricted to the set is continuous. -/
theorem ContinuousOn.comp_aestronglyMeasurable (hg : ContinuousOn g t)
    (hf : AEStronglyMeasurable f μ) (hft : ∀ᵐ x ∂μ, f x ∈ t) :
    AEStronglyMeasurable (fun x ↦ g (f x)) μ := by
  borelize β
  rcases t.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · have : μ = 0 := by simpa using hft
    subst this
    exact aestronglyMeasurable_zero_measure _
  classical
  -- a measurable conull set on which `f` agrees with its measurable version and lies in `t`
  set A : Set α := (toMeasurable μ {x | ¬(f x = hf.mk f x ∧ f x ∈ t)})ᶜ with hA_def
  have hA : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have hAae : ∀ᵐ x ∂μ, x ∈ A := by
    rw [ae_iff]
    simp only [hA_def, mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable]
    rw [← ae_iff]
    exact hf.ae_eq_mk.and hft
  have hAgood {x : α} (hx : x ∈ A) : f x = hf.mk f x ∧ f x ∈ t := by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  set F₀ : α → β := fun x ↦ if x ∈ A then hf.mk f x else b₀ with hF₀_def
  have hF₀ : Measurable F₀ :=
    Measurable.ite hA hf.stronglyMeasurable_mk.measurable measurable_const
  have hF₀t (x : α) : F₀ x ∈ t := by
    simp only [hF₀_def]
    split_ifs with h
    · exact (hAgood h).1 ▸ (hAgood h).2
    · exact hb₀
  have hF : StronglyMeasurable fun x ↦ (⟨F₀ x, hF₀t x⟩ : t) :=
    (hF₀.subtype_mk).stronglyMeasurable
  refine ⟨fun x ↦ t.domRestrict g ⟨F₀ x, hF₀t x⟩, hg.domRestrict.comp_stronglyMeasurable hF, ?_⟩
  filter_upwards [hAae] with x hx
  simp [hF₀_def, hx, Set.domRestrict, (hAgood hx).1]
