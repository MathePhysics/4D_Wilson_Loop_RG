module

public import CoreLean.WilsonLoop.Core.ComponentCredit
public import CoreLean.WilsonLoop.Core.LabelledTerms
public import CoreLean.WilsonLoop.Proof.HistoryVolume

/-!
# The majorants of the terms and the payment of their histories — [WL] `eq:term-majorant`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, the proof of
`prop:large-field-weight`) bounds the sum over the labelled terms `ℓ` with a given region `U` of
large fields of `Z_ℓ ∏_{X ∈ Z(ℓ)} ω(X)` in two steps:

* **the majorant of a term** (`eq:term-majorant`, with the comparison of the constants
  `eq:constant-difference`): `Z_t ≤ s e^{C_K} ∏_X 𝔗^rel(X) e^{C_V P(X)}`, where `s = e^{-E^{ℓ₀}}` is
  the normalisation of all terms, so that with `ω(X) ≤ e^{B_h P(X)}` and the numbers
  `V^ω(X; t) = 𝔗^rel(X) e^{credit(X) + (C_V + B_h) P(X)}` of the history payment
  `Z_t ∏_X ω(X) ≤ s e^{C_K} ∏_X a(X) V^ω(X; t)`, with `a(X) = e^{-(ι + μ D(X) 1_big(X))}`;
* **the payment of the histories** (`eq:history-payment`, by the proof of Core
  `prop:summed-factors`): `∑_{t : Z(t) = U} ∏_X V^ω(X; t) ≤ 1`.

Summed over the terms with the region `U`, these give the bound
`∑_{Z(ℓ) = U} Z_ℓ ∏_X e^{B_h P(X)} ≤ s e^{C_K} ∏_X a(X)` of the masses of the labelled terms
(`DensityExpansion.HasLargeFieldMassBound.tsum_le`).  This file states the two steps for a density
with given numbers `V(X; t)` (`DensityExpansion.HasHistoryMajorants`) and proves the sum.

## Main definitions

* `DensityExpansion.labelMass` and `DensityExpansion.SameLabelMasses` give the mass at any label
  and compare these masses across expansions.
* `DensityExpansion.HasHistoryMajorants`: the majorants of the terms and the payment of their
  histories, with numbers `V(X; t)` for the terms `t` and the components `X` of their regions.

## Main statements

* `TermExpansion.mass_le_mass_regroup`, `TermExpansion.tsum_mass_regroup_mul`: the masses of the
  terms and of their groups.
* `DensityExpansion.tsum_mass_mul_eq_tsum_labelMass` sums weighted term masses over all labels.
* `DensityExpansion.HasHistoryMajorants.tsum_le`: the bound of the sum over the labelled terms with
  a given region.
* `DensityExpansion.mass_le_mass_trivialTerm`: the mass of a term without large fields is at most
  the mass of `ℓ₀`.

## Implementation notes

* **The terms, not the labelled terms.**  The majorants and the payment are for the terms of the
  density, as in the Core, where `V_n(Z; t)` is a number of a term; the labelled terms of [WL] are
  the sums of the terms with a given label (`DensityExpansion.labelledTerms`), and the weights
  `e^{B_h P(X)}` read the label only, so the sum over the labelled terms is the sum over the terms.
* **The numbers `V` are free, so the two steps are a presentation of the sum, not a reduction of
  it.**  With `V` free, the majorants and the payment together are equivalent to the bound of the
  sum which `HasHistoryMajorants.tsum_le` derives from them: given that bound, the ratio
  `V(X₀; t) = Z_t ∏_X e^{B_h P(X)} / (s e^A ∏_X a(X))` at one component `X₀` of the region of `t`,
  and `V = 1` at the others, satisfies both (`tsum_mass_labelledTerms_mul`).  They become the two
  steps of [WL] only once `V` is fixed to the numbers `V^ω` of [WL], which are formed with the
  relative factors `𝔗^rel` of Core `def:relative-factor` (`CoreTerm.relativeFactor`); see
  `Proof/HistoryReduction.lean`.  The credits of `V^ω` contain the part `ω_n (N*_n - b_n(Z))_+` of
  the clock in addition, which is nonnegative and which the bound of the majorants by
  `a(X) V^ω(X; t)` drops.
* **The components** of the region `Z_n(t) = U` are the components of `U` for the chains of touching
  cubes of `𝗋_n` (`Cubes.touchComponents`), as for the credits (`Core/ComponentCredit.lean`).

## References

* [WL] `prop:large-field-weight` and its proof, `eq:term-majorant`, `eq:constant-difference`,
  `eq:history-payment`, `eq:history-quantities`; Core `def:relative-factor`,
  `prop:large-field-factors`, `prop:summed-factors`.
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Sums over regrouped terms

These belong with `TermExpansion.regroup` in `Core/TermRegroup.lean`; they are stated here, for the
labelled terms, because that module is imported by most of the library. -/

namespace TermExpansion

universe u v w

variable {V : Type v} [MeasurableSpace V] (𝔈 : TermExpansion.{u, v, u} V) {κ : Type w}
  [Countable κ] (f : 𝔈.Index → κ)

/-- **The mass of a term is at most that of its group** (`mass_regroup`). -/
theorem mass_le_mass_regroup (i : 𝔈.Index) : 𝔈.mass i ≤ (𝔈.regroup f).mass (f i) := by
  rw [mass_regroup]
  exact le_tsum (fun j : {j // f j = f i} ↦ 𝔈.mass j) ⟨i, rfl⟩

/-- **The sum over the groups with a property `p`, weighted by a function `w` of the groups, is the
sum over the terms whose group has `p`** (`mass_regroup`,
`Equiv.sigmaSubtypeFiberEquivSubtype`). -/
theorem tsum_mass_regroup_mul (p : κ → Prop) (w : κ → ℝ≥0∞) :
    ∑' k : {k // p k}, (𝔈.regroup f).mass k.1 * w k.1 =
      ∑' i : {i // p (f i)}, 𝔈.mass i.1 * w (f i.1) := by
  calc ∑' k : {k // p k}, (𝔈.regroup f).mass k.1 * w k.1
      = ∑' x : (Σ k : {k // p k}, {i // f i = k.1}), 𝔈.mass x.2.1 * w (f x.2.1) := by
        rw [tsum_sigma']
        refine tsum_congr fun k ↦ ?_
        rw [mass_regroup, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun i ↦ by rw [i.2]
    _ = _ := (Equiv.sigmaSubtypeFiberEquivSubtype f (p := fun i ↦ p (f i))
          fun _ ↦ Iff.rfl).tsum_eq fun i ↦ 𝔈.mass i.1 * w (f i.1)

end TermExpansion

namespace DensityExpansion

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (ϱ : DensityExpansion C G n) (hn : n ≤ C.k)

/-- **The majorants of the terms of a density and the payment of their histories** ([WL] the proof
of `prop:large-field-weight`: `eq:term-majorant` with `eq:constant-difference`, and
`eq:history-payment`), with the coefficient `B_h` of the history volumes, the exponent `A` of the
comparison of the constants (`C_K` in [WL]), the credit `ι + μ D_n(X) 1_big(X)` of a component
(`CubeSystem.componentCredit`), the normalisation `s` (`e^{-E^{ℓ₀}}` in [WL]) and numbers
`V(X; t) ∈ [0, ∞]` of the terms `t` and the components `X` of their regions (`V^ω_n(X; t)` in
[WL]).

With `V` free the two fields together are equivalent to the bound of the sum which `tsum_le` derives
from them (take for `V` the ratio of the two sides at one component of each region; module
docstring).  They are the two steps of [WL] once `V` is fixed to `V^ω`
(`StepFrame.Run.HasTermMajorants.hasHistoryMajorants`). -/
structure HasHistoryMajorants (Bh A ι μ : ℝ) (s : ℝ≥0)
    (V : ϱ.Index → Finset (C.r n hn).Idx → ℝ≥0∞) : Prop where
  /-- **The majorant of a term** ([WL] `eq:term-majorant`, with `ω(X) = e^{B_h P(X)}` and the
  definition of `V^ω`): a term `t` with the region `Z_n(t) = U ≠ ∅` of large fields has
  `Z_t ∏_{X ∈ Z(t)} e^{B_h P(X)} ≤ s e^A ∏_X e^{-(ι + μ D_n(X) 1_big(X))} ∏_X V(X; t)`, the last two
  products over the components of `U`. -/
  mass_mul_le : ∀ U : Finset (C.r n hn).Idx, U.Nonempty → ∀ i : ϱ.Index,
    (ϱ.term i).label.Z n = (C.r n hn).unionSites U →
      (ϱ.term i).mass * ENNReal.ofReal (∏ X : (ϱ.term i).label.largeComponents,
          Real.exp (Bh * (ϱ.term i).label.historyVolume
            ((C.pi n (ϱ.term i).label.ord_le).unionSites X.1))) ≤
        s * ENNReal.ofReal (Real.exp A *
            ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X)) *
          ∏ X ∈ Cubes.touchComponents U, V i X
  /-- **The payment of the histories** ([WL] `eq:history-payment`, the proof of Core
  `prop:summed-factors`): `∑_{t : Z_n(t) = U} ∏_X V(X; t) ≤ 1` for every region `U ≠ ∅`. -/
  tsum_prod_le_one : ∀ U : Finset (C.r n hn).Idx, U.Nonempty →
    ∑' i : {i : ϱ.Index // (ϱ.term i).label.Z n = (C.r n hn).unionSites U},
      ∏ X ∈ Cubes.touchComponents U, V i.1 X ≤ 1

variable {ϱ hn}

/-- **The sum over the labelled terms with a property, weighted by their labels, is the sum over
the terms whose label has it** (`TermExpansion.tsum_mass_regroup_mul`). -/
theorem tsum_mass_labelledTerms_mul (p : Label C n → Prop) (w : Label C n → ℝ≥0∞) :
    ∑' ℓ : {ℓ : ϱ.labels // p ℓ.1}, ϱ.labelledTerms.mass ℓ.1 * w ℓ.1.1 =
      ∑' i : {i : ϱ.Index // p (ϱ.term i).label}, (ϱ.term i.1).mass * w (ϱ.term i.1).label :=
  ϱ.toTermExpansion.tsum_mass_regroup_mul ϱ.labelOf (fun ℓ ↦ p ℓ.1) fun ℓ ↦ w ℓ.1

/-- The mass `Z_ℓ` of a label ([WL] `eq:term-integral`), summed over all terms with that label.
A label absent from the expansion has mass zero. -/
def labelMass (ϱ : DensityExpansion C G n) (ℓ : Label C n) : ℝ≥0∞ :=
  ∑' i : {i : ϱ.Index // (ϱ.term i).label = ℓ}, (ϱ.term i).mass

/-- Two expansions give the same mass to each label ([WL] `eq:term-integral`).
Their index types and sets of labels may differ. -/
def SameLabelMasses (ϱ ϱ' : DensityExpansion C G n) : Prop :=
  ∀ ℓ, ϱ.labelMass ℓ = ϱ'.labelMass ℓ

/-- On the labels of the expansion, `labelMass` is the mass of the corresponding labelled
term ([WL] `sec:identity`, `eq:term-integral`). -/
theorem mass_labelledTerms_eq_labelMass (ϱ : DensityExpansion C G n)
    (ℓ : ϱ.labelledTerms.Index) : ϱ.labelledTerms.mass ℓ = ϱ.labelMass ℓ.1 := by
  rw [mass_labelledTerms, labelMass]
  exact (Equiv.subtypeEquivRight (p := fun i ↦ ϱ.labelOf i = ℓ)
    (q := fun i : ϱ.Index ↦ (ϱ.term i).label = ℓ.1) fun _ ↦ Subtype.ext_iff).tsum_eq
      fun i ↦ (ϱ.term i.1).mass

/-- Sum the masses with a weight and a restriction depending only on the label, as in
[WL] `prop:large-field-weight`. The sum on the right ranges over all labels satisfying `p`,
independently of the expansion. -/
theorem tsum_mass_mul_eq_tsum_labelMass (ϱ : DensityExpansion C G n) (p : Label C n → Prop)
    (w : Label C n → ℝ≥0∞) :
    ∑' i : {i : ϱ.Index // p (ϱ.term i).label}, (ϱ.term i.1).mass * w (ϱ.term i.1).label =
      ∑' ℓ : {ℓ : Label C n // p ℓ}, ϱ.labelMass ℓ.1 * w ℓ.1 := by
  rw [← tsum_mass_labelledTerms_mul p w]
  let f : {ℓ : ϱ.labels // p ℓ.1} → {ℓ : Label C n // p ℓ} := fun ℓ ↦ ⟨ℓ.1.1, ℓ.2⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) h))
  refine Eq.trans ?_ (hf.tsum_eq (f := fun ℓ ↦ ϱ.labelMass ℓ.1 * w ℓ.1) ?_)
  · exact tsum_congr fun ℓ ↦ congrArg (· * w ℓ.1.1) (ϱ.mass_labelledTerms_eq_labelMass ℓ.1)
  intro ℓ h
  by_cases hℓ : ℓ.1 ∈ ϱ.labels
  · exact ⟨⟨⟨ℓ.1, hℓ⟩, ℓ.2⟩, rfl⟩
  have hempty : IsEmpty {i : ϱ.Index // (ϱ.term i).label = ℓ.1} :=
    ⟨fun i ↦ hℓ (Or.inr ⟨i.1, i.2⟩)⟩
  have hz : ϱ.labelMass ℓ.1 = 0 := tsum_empty
  exact (h (by simp only [hz, zero_mul])).elim

/-- **The mass of a term is at most that of its labelled term**
(`TermExpansion.mass_le_mass_regroup`). -/
theorem mass_le_mass_labelledTerms (i : ϱ.Index) :
    (ϱ.term i).mass ≤ ϱ.labelledTerms.mass (ϱ.labelOf i) :=
  ϱ.toTermExpansion.mass_le_mass_regroup ϱ.labelOf i

/-- **The mass of a term without large fields is at most the mass of `ℓ₀`** ([WL] the proof of
`prop:large-field-weight`, "The lower bound": the mass of `ℓ₀` is at least the integral of the term
of small fields). -/
theorem mass_le_mass_trivialTerm {i : ϱ.Index} (hi : (ϱ.term i).label = Label.top C n hn) :
    (ϱ.term i).mass ≤ ϱ.labelledTerms.mass (ϱ.trivialTerm hn) := by
  have : ϱ.labelOf i = ϱ.trivialTerm hn := Subtype.ext hi
  exact this ▸ ϱ.mass_le_mass_labelledTerms i

/-- **The bound of the masses of the labelled terms with a given region** ([WL], the proof of
`prop:large-field-weight`, "The sum over the terms"): by the majorants and the payment of the
histories, `∑_{Z(ℓ) = U} Z_ℓ ∏_X e^{B_h P(X)} ≤ s e^A ∏_X e^{-(ι + μ D_n(X) 1_big(X))}` for every
region `U ≠ ∅`.  This is `DensityExpansion.HasLargeFieldMassBound.tsum_le`. -/
theorem HasHistoryMajorants.tsum_le {Bh A ι μ : ℝ} {s : ℝ≥0}
    {V : ϱ.Index → Finset (C.r n hn).Idx → ℝ≥0∞} (h : ϱ.HasHistoryMajorants hn Bh A ι μ s V)
    (U : Finset (C.r n hn).Idx) (hU : U.Nonempty) :
    ∑' ℓ : {ℓ : ϱ.labels // ℓ.1.Z n = (C.r n hn).unionSites U},
        ϱ.labelledTerms.mass ℓ.1 * ENNReal.ofReal (∏ X : ℓ.1.1.largeComponents,
          Real.exp (Bh * ℓ.1.1.historyVolume ((C.pi n ℓ.1.1.ord_le).unionSites X.1))) ≤
      s * ENNReal.ofReal (Real.exp A *
        ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X)) := by
  set B := s * ENNReal.ofReal (Real.exp A *
    ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X))
  rw [tsum_mass_labelledTerms_mul (fun ℓ : Label C n ↦ ℓ.Z n = (C.r n hn).unionSites U)
    fun ℓ ↦ ENNReal.ofReal (∏ X : ℓ.largeComponents,
      Real.exp (Bh * ℓ.historyVolume ((C.pi n ℓ.ord_le).unionSites X.1)))]
  calc _ ≤ ∑' i : {i : ϱ.Index // (ϱ.term i).label.Z n = (C.r n hn).unionSites U},
          B * ∏ X ∈ Cubes.touchComponents U, V i.1 X :=
        tsum_le_tsum fun i ↦ h.mass_mul_le U hU i.1 i.2
    _ = B * ∑' i : {i : ϱ.Index // (ϱ.term i).label.Z n = (C.r n hn).unionSites U},
          ∏ X ∈ Cubes.touchComponents U, V i.1 X := ENNReal.tsum_mul_left
    _ ≤ B * 1 := by gcongr; exact h.tsum_prod_le_one U hU
    _ = B := mul_one B

/-- The majorants hold with every larger exponent `A`. -/
theorem HasHistoryMajorants.mono {Bh A A' ι μ : ℝ} {s : ℝ≥0}
    {V : ϱ.Index → Finset (C.r n hn).Idx → ℝ≥0∞} (h : ϱ.HasHistoryMajorants hn Bh A ι μ s V)
    (hA : A ≤ A') : ϱ.HasHistoryMajorants hn Bh A' ι μ s V where
  mass_mul_le U hU i hi := (h.mass_mul_le U hU i hi).trans <| by
    gcongr
  tsum_prod_le_one := h.tsum_prod_le_one

/-- The majorants hold with every smaller reserve `ι` and every smaller credit `μ` of a box, with
the same numbers `V`. -/
theorem HasHistoryMajorants.anti_credit {Bh A ι ι' μ μ' : ℝ} {s : ℝ≥0}
    {V : ϱ.Index → Finset (C.r n hn).Idx → ℝ≥0∞} (h : ϱ.HasHistoryMajorants hn Bh A ι' μ' s V)
    (hι : ι ≤ ι') (hμ : μ ≤ μ') : ϱ.HasHistoryMajorants hn Bh A ι μ s V where
  mass_mul_le U hU i hi := (h.mass_mul_le U hU i hi).trans <| by
    gcongr
    exact C.componentCredit_mono hn hι hμ _
  tsum_prod_le_one := h.tsum_prod_le_one

end DensityExpansion

end WilsonLoop

end CoreLean
