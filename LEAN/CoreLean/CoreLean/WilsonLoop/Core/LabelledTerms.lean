module

public import CoreLean.WilsonLoop.Core.LabelValue
public import CoreLean.WilsonLoop.Core.TermRegroup

/-!
# The labelled terms of a density

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:identity`): "A
*labelled term* `ℓ` of `ϱ_{K'}` is a term of the expansion `eq:density-expansion` at `k = K'` with
given labels … The term `ℓ₀` is the one whose large-field region `Z_{K'} = Λ_{K'}^c` is empty; by
the nesting `eq:domain-sequences` it has `Ω_j = Λ_j = 𝕋` for every `j ≤ K'`, and it collects all the
histories whose large-field components have been treated by the operations."

The terms of a density of the Core are indexed more finely than by their labels (the choices of a
step, the orientations of the `𝐑`-operation; `Core/LabelValue.lean`), so the labelled terms are the
sums of the terms with a given label (`TermExpansion.regroup`); the complex measure of a labelled
term is the part of the density with its label (`Density.labelPart`,
`Density.labelPart_eq_complexMeasure_labelledTerms`).  The index of the labelled terms is the set
of the labels of the terms together with the label `Label.top` of `ℓ₀` (the labels without large
fields, `Label.noLargeFields_iff_eq_top`), which is then a labelled term also when no term carries
its label (a term of mass `0`).

## Main definitions

* `CoreLean.WilsonLoop.DensityExpansion.totalMass ϱ`: the total mass `∑_ℓ Z_ℓ` of a density.
* `CoreLean.WilsonLoop.DensityExpansion.labels ϱ`: the labels of the terms of `ϱ` and the label of
  `ℓ₀`, a countable set.
* `CoreLean.WilsonLoop.DensityExpansion.labelledTerms ϱ`: the expansion of the measure of `ϱ`
  into its labelled terms; `DensityExpansion.trivialTerm ϱ hn`: the term `ℓ₀`.
* `Density.totalMass`, `Density.labels`, `Density.labelOf`, `Density.labelledTerms`,
  `Density.trivialTerm`: the same for a density of the Core, by dot notation.

## Main statements

* `DensityExpansion.Z_eq_empty_iff_eq_trivialTerm`: `Z(ℓ) = ∅` iff `ℓ = ℓ₀` for the labelled
  terms.
* `DensityExpansion.totalMass_labelledTerms`, `DensityExpansion.toMeasure_labelledTerms`: the
  labelled terms have the total mass and the measure of `ϱ`.
* `DensityExpansion.confinedRelics_labelledTerms`: the labels of the labelled terms are confined
  if those of the terms are.
* `Density.labelPart_eq_complexMeasure_labelledTerms`: the part of a density with a label is the
  complex measure of its labelled term.

## References

* [WL] `sec:identity`, `eq:density-expansion`, `eq:domain-sequences`, `eq:term-integral`.
* Core `def:label`, `lem:relic-reach`; Supplement `S-prop:flat-values`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem}

namespace DensityExpansion

variable {G : GaugeGroup N} {n : ℕ} (ϱ : DensityExpansion C G n)

/-- **The labels of the terms of a density, and the label of `ℓ₀`**: the labels of the terms and the
labels without large fields, which are `Label.top` (`Label.noLargeFields_iff_eq_top`). -/
def labels : Set (Label C n) :=
  {ℓ | ℓ.NoLargeFields} ∪ Set.range fun i ↦ (ϱ.term i).label

instance : Countable ϱ.labels := by
  refine Set.Countable.to_subtype (Set.Countable.union (Set.Subsingleton.countable ?_)
    (Set.countable_range _))
  intro ℓ (hℓ : ℓ.NoLargeFields) ℓ' (hℓ' : ℓ'.NoLargeFields)
  rw [Label.noLargeFields_iff_eq_top] at hℓ hℓ'
  rw [hℓ, hℓ']

-- The index types of a density and of its expansion into terms agree by definition; instance
-- search does not unfold `toTermExpansion`.  (Stated here, not next to `toTermExpansion`, because
-- `Core/DensityExpansion.lean` is imported by many modules.)
instance [Finite ϱ.Index] : Finite ϱ.toTermExpansion.Index :=
  ‹Finite ϱ.Index›

/-- **The total mass `∑_ℓ Z_ℓ` of a density** ([WL] `thm:stopping-identity`): the total mass of
its expansion into terms.  (Stated here, not next to `toTermExpansion`, for the same reason as the
instance above.) -/
abbrev totalMass : ℝ≥0∞ :=
  ϱ.toTermExpansion.totalMass

theorem totalMass_eq_tsum : ϱ.totalMass = ∑' i, (ϱ.term i).mass :=
  rfl

/-- The measure of a density has the total mass of its terms. -/
theorem toMeasure_apply_univ_eq_totalMass : ϱ.toMeasure Set.univ = ϱ.totalMass :=
  ϱ.toTermExpansion.toMeasure_apply_univ

/-- The label of a term, as an element of the labels of the density. -/
def labelOf (i : ϱ.toTermExpansion.Index) : ϱ.labels :=
  ⟨(ϱ.term i).label, Or.inr (Set.mem_range_self i)⟩

@[simp]
theorem coe_labelOf (i : ϱ.toTermExpansion.Index) : (ϱ.labelOf i : Label C n) = (ϱ.term i).label :=
  rfl

/-- **The labelled terms of a density** ([WL] `sec:identity`): the terms of the expansion with a
given label, each the sum of the terms of `ϱ` which carry it (`TermExpansion.regroup`), indexed by
the labels of the terms and the label of `ℓ₀`. -/
def labelledTerms : TermExpansion.{0, 0, 0} (GField G (C.cellNum n)) :=
  ϱ.toTermExpansion.regroup ϱ.labelOf

@[simp]
theorem labelledTerms_Index : ϱ.labelledTerms.Index = ϱ.labels :=
  rfl

/-- The labelled term `ℓ` is the sum of the terms with the label `ℓ`. -/
theorem labelledTerms_term (ℓ : ϱ.labelledTerms.Index) :
    ϱ.labelledTerms.term ℓ =
      ExpansionTerm.sigma fun i : {i // ϱ.labelOf i = ℓ} ↦ ϱ.toTermExpansion.term i :=
  rfl

/-- The mass `Z_ℓ` of a labelled term ([WL] `eq:term-integral`) is the sum of the masses of the
terms with its label. -/
theorem mass_labelledTerms (ℓ : ϱ.labelledTerms.Index) :
    ϱ.labelledTerms.mass ℓ = ∑' i : {i // ϱ.labelOf i = ℓ}, ϱ.toTermExpansion.mass i :=
  TermExpansion.mass_regroup _ _ ℓ

/-- **The term `ℓ₀`** of the labelled terms: the one with the label `Label.top`. -/
def trivialTerm (hn : n ≤ C.k) : ϱ.labelledTerms.Index :=
  ⟨Label.top C n hn, Or.inl (Label.noLargeFields_iff_eq_top.2 rfl)⟩

@[simp]
theorem coe_trivialTerm (hn : n ≤ C.k) : (ϱ.trivialTerm hn).1 = Label.top C n hn :=
  rfl

variable {ϱ}

/-- **`Z(ℓ) = ∅` iff `ℓ = ℓ₀`** for the labelled terms ([WL] `sec:identity`: "the term `ℓ₀` is the
one whose large-field region `Z_{K'}` is empty"). -/
theorem Z_eq_empty_iff_eq_trivialTerm (hn : n ≤ C.k) (ℓ : ϱ.labelledTerms.Index) :
    ℓ.1.Z n = ∅ ↔ ℓ = ϱ.trivialTerm hn := by
  rw [← Label.noLargeFields_iff_Z_eq_empty, Label.noLargeFields_iff_eq_top]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- **The labels of the labelled terms are confined** if those of the terms are (the label of `ℓ₀`
is, `Label.confinedRelics_top`). -/
theorem confinedRelics_labelledTerms (h : ∀ i, (ϱ.term i).label.ConfinedRelics)
    (ℓ : ϱ.labelledTerms.Index) : ℓ.1.ConfinedRelics := by
  obtain ⟨ℓ, hℓ | ⟨i, rfl⟩⟩ := ℓ
  · change ℓ.ConfinedRelics
    rw [Label.noLargeFields_iff_eq_top.1 hℓ]
    exact Label.confinedRelics_top
  · exact h i

variable (ϱ)

/-- The labelled terms have the total mass of the density. -/
@[simp]
theorem totalMass_labelledTerms : ϱ.labelledTerms.totalMass = ϱ.totalMass :=
  TermExpansion.totalMass_regroup _ _

/-- The labelled terms have the measure of the density. -/
@[simp]
theorem toMeasure_labelledTerms : ϱ.labelledTerms.toMeasure = ϱ.toMeasure :=
  TermExpansion.toMeasure_regroup _ _

variable {ϱ}

/-- The labelled terms of a positive density are positive. -/
theorem IsPositive.labelledTerms (h : ϱ.IsPositive) : ϱ.labelledTerms.IsPositive :=
  TermExpansion.IsPositive.regroup _ h

end DensityExpansion

namespace Density

variable {G : GaugeGroup N} {n : ℕ}

-- As for `DensityExpansion.toTermExpansion`: instance search does not unfold
-- `toDensityExpansion`, and `Core/Density.lean` is imported by many modules.
instance {ϱ : Density C G n} [Finite ϱ.Index] : Finite ϱ.toDensityExpansion.Index :=
  ‹Finite ϱ.Index›

variable (ϱ : Density C G n)

/-! The objects of the expansion of a density, reached from the density by dot notation. -/

/-- The total mass `∑_ℓ Z_ℓ` of a density (`DensityExpansion.totalMass`). -/
abbrev totalMass : ℝ≥0∞ :=
  ϱ.toDensityExpansion.totalMass

/-- The measure of a density has the total mass of its terms. -/
theorem toMeasure_apply_univ_eq_totalMass : ϱ.toMeasure Set.univ = ϱ.totalMass :=
  ϱ.toDensityExpansion.toMeasure_apply_univ_eq_totalMass

/-- The labels of the terms of a density and the label of `ℓ₀` (`DensityExpansion.labels`). -/
abbrev labels : Set (Label C n) :=
  ϱ.toDensityExpansion.labels

/-- The label of a term of a density (`DensityExpansion.labelOf`). -/
abbrev labelOf (i : ϱ.Index) : ϱ.labels :=
  ϱ.toDensityExpansion.labelOf i

/-- The labelled terms of a density ([WL] `sec:identity`; `DensityExpansion.labelledTerms`). -/
abbrev labelledTerms : TermExpansion.{0, 0, 0} (GField G (C.cellNum n)) :=
  ϱ.toDensityExpansion.labelledTerms

/-- The labelled term `ℓ₀` of a density (`DensityExpansion.trivialTerm`). -/
abbrev trivialTerm (hn : n ≤ C.k) : ϱ.labelledTerms.Index :=
  ϱ.toDensityExpansion.trivialTerm hn

/-- **The part of a density with a label is the complex measure of its labelled term**
(Supplement `S-prop:flat-values`, "the part of it which carries the label"; `labelPart`), on a
measurable set, when the integrand of the labelled term is integrable. -/
theorem labelPart_eq_complexMeasure_labelledTerms (ℓ : ϱ.labelledTerms.Index)
    (hF : Integrable (ϱ.labelledTerms.term ℓ).integrand (ϱ.labelledTerms.term ℓ).measure)
    {s : Set (GField G (C.cellNum n))} (hs : MeasurableSet s) :
    ϱ.labelPart ℓ.1 s = (ϱ.labelledTerms.term ℓ).complexMeasure s := by
  rw [DensityExpansion.labelledTerms_term, ExpansionTerm.complexMeasure_sigma _ hF hs, labelPart]
  exact ((Equiv.subtypeEquivRight (p := fun i ↦ ϱ.labelOf i = ℓ)
    (q := fun i : ϱ.Index ↦ (ϱ.term i).label = ℓ.1) fun _ ↦ Subtype.ext_iff).tsum_eq
      fun i ↦ (ϱ.term i.1).complexMeasure s).symm

end Density

end WilsonLoop

end CoreLean
