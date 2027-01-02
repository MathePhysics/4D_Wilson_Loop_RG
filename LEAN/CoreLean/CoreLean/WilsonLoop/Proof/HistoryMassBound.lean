module

public import CoreLean.WilsonLoop.Core.ComponentCredit
public import CoreLean.WilsonLoop.GaugeGroup.HaarChartVolume
public import CoreLean.WilsonLoop.Proof.HistoryMajorants

/-!
# The bounds of the masses with the volumes of a history

[WL] `prop:large-field-weight` weights the mass of a term by `∏_X e^{B_h P(X)}`, where the volume
`P(X)` of `eq:history-quantities` continues through the components of the second class.  It is a
function of the term and its history, not of its label.  This file states the bounds of the masses
of a density whose terms carry arbitrary histories of regions, compares them with the bounds for the
volumes read from the labels, and transfers them between densities.

## Main definitions

* `DensityExpansion.HasHistoryMassBound`: the sums of the masses with a given region of large
  fields, with the volumes of given histories, and the mass of `ℓ₀`, against one normalisation.
* `DensityExpansion.HasLargeFieldMassBound`: the same with the volumes read from the labels.
* `DensityExpansion.HasHistoryWeightBound`: the weighted sum of the masses of the terms with large
  fields is at most `δ` times the mass of `ℓ₀`, which is positive.
* `DensityExpansion.SameHistoryMasses`: two densities have the same mass for every label and
  history of regions.

## Main statements

* `DensityExpansion.hasHistoryMassBound_label_iff`: the bounds for the labels are those for the
  histories read from the labels.
* `DensityExpansion.HasHistoryMassBound.hasLargeFieldMassBound`: histories which contain the
  regions of the labels give the bounds for the labels.
* `DensityExpansion.HasHistoryMassBound.of_sameHistoryMasses`,
  `DensityExpansion.HasLargeFieldMassBound.of_sameLabelMasses`: the transfers, which keep the
  normalisation.
* `DensityExpansion.sameHistoryMasses_of_fibres`: a map of terms which keeps the labels and the
  histories and sums the masses over its fibres gives equal masses.

## References

[WL] `eq:history-quantities`, `prop:large-field-weight`, `eq:term-majorant`, `eq:history-payment`,
`eq:trivial-term-lower`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop.DensityExpansion

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-! ### Equal masses for labels with histories -/

/-- **Two expansions give the same mass to each label with a history of regions** ([WL]
`eq:term-integral`, `eq:history-quantities`), for the histories `R` and `R'` of their terms.  Their
index types may differ. -/
def SameHistoryMasses (ϱ ϱ' : DensityExpansion C G n) (R : ϱ.Index → RegionHistory C n)
    (R' : ϱ'.Index → RegionHistory C n) : Prop :=
  ∀ (ℓ : Label C n) (r : RegionHistory C n),
    ∑' i : {i : ϱ.Index // ((ϱ.term i).label, R i) = (ℓ, r)}, (ϱ.term i.1).mass =
      ∑' i : {i : ϱ'.Index // ((ϱ'.term i).label, R' i) = (ℓ, r)}, (ϱ'.term i.1).mass

variable {ϱ ϱ' : DensityExpansion C G n} {R : ϱ.Index → RegionHistory C n}
  {R' : ϱ'.Index → RegionHistory C n}

/-- Equal masses for labels with histories give equal sums of the masses with a weight and a
restriction which read the label and the history only ([WL] `prop:large-field-weight`). -/
theorem SameHistoryMasses.tsum_mass_mul_eq (h : ϱ.SameHistoryMasses ϱ' R R')
    (p : Label C n × RegionHistory C n → Prop) (w : Label C n × RegionHistory C n → ℝ≥0∞) :
    ∑' i : {i : ϱ.Index // p ((ϱ.term i).label, R i)},
        (ϱ.term i.1).mass * w ((ϱ.term i.1).label, R i.1) =
      ∑' i : {i : ϱ'.Index // p ((ϱ'.term i).label, R' i)},
        (ϱ'.term i.1).mass * w ((ϱ'.term i.1).label, R' i.1) := by
  rw [← ENNReal.tsum_subtype_tsum_fiber_mul (fun i ↦ ((ϱ.term i).label, R i))
      (fun i ↦ (ϱ.term i).mass),
    ← ENNReal.tsum_subtype_tsum_fiber_mul (fun i ↦ ((ϱ'.term i).label, R' i))
      (fun i ↦ (ϱ'.term i).mass)]
  exact tsum_congr fun k ↦ congrArg (· * w k.1) (h k.1.1 k.1.2)

/-- Equal masses for labels with histories give equal masses of the labels ([WL]
`eq:term-integral`). -/
theorem SameHistoryMasses.sameLabelMasses (h : ϱ.SameHistoryMasses ϱ' R R') :
    ϱ.SameLabelMasses ϱ' := fun ℓ ↦ by
  simpa only [labelMass, mul_one] using h.tsum_mass_mul_eq (·.1 = ℓ) fun _ ↦ 1

/-- Equal label masses give equal masses with histories read from the labels
([WL] `prop:large-field-weight`). -/
theorem SameLabelMasses.sameHistoryMasses (h : ϱ.SameLabelMasses ϱ') :
    ϱ.SameHistoryMasses ϱ' (fun i ↦ (ϱ.term i).label.toRegionHistory)
      (fun i ↦ (ϱ'.term i).label.toRegionHistory) := by
  intro ℓ r
  let p := fun l : Label C n ↦ (l, l.toRegionHistory) = (ℓ, r)
  have e := ϱ.tsum_mass_mul_eq_tsum_labelMass p (fun _ ↦ 1)
  simp only [h _] at e
  simpa only [mul_one] using e.trans (ϱ'.tsum_mass_mul_eq_tsum_labelMass p (fun _ ↦ 1)).symm

/-- **Equal masses along a map of terms** which keeps the labels and the histories and whose fibres
sum to the masses of the target ([WL] `eq:term-integral`).  Both are assumed here; for one
`𝐑`-operation the sums are expected from Core `eq:r-exponentiation`. -/
theorem sameHistoryMasses_of_fibres (π : ϱ.Index → ϱ'.Index)
    (hl : ∀ i, (ϱ'.term (π i)).label = (ϱ.term i).label) (hR : ∀ i, R' (π i) = R i)
    (hm : ∀ j, (ϱ'.term j).mass = ∑' i : {i // π i = j}, (ϱ.term i.1).mass) :
    ϱ.SameHistoryMasses ϱ' R R' := by
  intro ℓ r
  have hk (i : ϱ.Index) : ((ϱ'.term (π i)).label, R' (π i)) = ((ϱ.term i).label, R i) :=
    Prod.ext (hl i) (hR i)
  have h := ENNReal.tsum_subtype_tsum_fiber_mul π (fun i ↦ (ϱ.term i).mass)
    (fun j ↦ ((ϱ'.term j).label, R' j) = (ℓ, r)) fun _ ↦ 1
  simp only [mul_one, ← hm] at h
  exact ((Equiv.subtypeEquivRight fun i ↦ by rw [hk]).tsum_eq
    fun i : {i // ((ϱ'.term (π i)).label, R' (π i)) = (ℓ, r)} ↦ (ϱ.term i.1).mass).trans h.symm

/-! ### The bounds of the masses -/

variable [CompactSpace G.carrier]

/-- **The bounds of the masses with the volumes of histories** ([WL] `prop:large-field-weight`,
`eq:history-quantities`), for a history of regions `R i` of every term `i`, with the coefficient
`B_h` of the volumes, the exponent `A` of the two comparisons, the credit `ι + μ D_n(X) 1_big(X)` of
a component `X` (`CubeSystem.componentCredit`), the radius `r` of the ball of configurations and a
common normalisation `s > 0`.  In [WL] `R i` is the history by descent through the relics and `s` is
`e^{-E^{ℓ₀}}` of the summed density. -/
structure HasHistoryMassBound (ϱ : DensityExpansion C G n) (hn : n ≤ C.k)
    (R : ϱ.Index → RegionHistory C n) (Bh A ι μ r : ℝ) (s : ℝ≥0) : Prop where
  /-- The normalisation is positive. -/
  ne_zero : s ≠ 0
  /-- **The sum over the histories** with the region `U ≠ ∅` of large fields ([WL]
  `eq:term-majorant`, `eq:history-payment`):
  `∑_{Z_n(t) = U} Z_t ∏_{X ∈ Z(t)} e^{B_h P_t(X)} ≤ s e^A ∏_X e^{-(ι + μ D_n(X) 1_big(X))}`, the
  last product over the components of `U`. -/
  tsum_le : ∀ U : Finset (C.r n hn).Idx, U.Nonempty →
    ∑' i : {i : ϱ.Index // (ϱ.term i).label.Z n = (C.r n hn).unionSites U},
        (ϱ.term i.1).mass * ENNReal.ofReal (∏ X : (ϱ.term i.1).label.largeComponents,
          Real.exp (Bh * (R i.1).historyVolume ((C.pi n hn).unionSites X.1))) ≤
      s * ENNReal.ofReal (Real.exp A *
        ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X))
  /-- **The mass of `ℓ₀` from below** ([WL] `eq:trivial-term-action` and the first inequality of
  `eq:trivial-term-lower`, before the Haar volume is inserted), as in `HasLargeFieldMassBound`. -/
  le_mass_trivialTerm : s * ENNReal.ofReal (Real.exp (-A)) *
      haarField G (C.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r} ≤
    ϱ.labelledTerms.mass (ϱ.trivialTerm hn)

/-- **The bounds of the masses of the labelled terms of a density** ([WL], the proof of
`prop:large-field-weight`), with the coefficient `B_h` of the history volumes, the exponent `A` of
the two comparisons, the credit `ι + μ D_n(X) 1_big(X)` of a component `X`
(`CubeSystem.componentCredit`), the radius `r` of the ball of configurations and a common
normalisation `s > 0` (in [WL], `e^{-E^{ℓ₀}}` of the summed density). -/
structure HasLargeFieldMassBound (ϱ : DensityExpansion C G n) (hn : n ≤ C.k)
    (Bh A ι μ r : ℝ) (s : ℝ≥0) : Prop where
  /-- The normalisation is positive. -/
  ne_zero : s ≠ 0
  /-- **The sum over the histories** with the region `U ≠ ∅` of large fields ([WL]
  `eq:term-majorant`, `eq:history-payment`):
  `∑_{Z_n(ℓ) = U} Z_ℓ ∏_{X ∈ Z(ℓ)} e^{B_h P(X)} ≤ s e^A ∏_X e^{-(ι + μ D_n(X) 1_big(X))}`, the last
  product over the components of `U`. -/
  tsum_le : ∀ U : Finset (C.r n hn).Idx, U.Nonempty →
    ∑' ℓ : {ℓ : ϱ.labels // ℓ.1.Z n = (C.r n hn).unionSites U},
        ϱ.labelledTerms.mass ℓ.1 * ENNReal.ofReal (∏ X : ℓ.1.1.largeComponents,
          Real.exp (Bh * ℓ.1.1.historyVolume ((C.pi n ℓ.1.1.ord_le).unionSites X.1))) ≤
      s * ENNReal.ofReal (Real.exp A *
        ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X))
  /-- **The mass of `ℓ₀` from below** ([WL] `eq:trivial-term-action` and the first inequality of
  `eq:trivial-term-lower`, before the Haar volume is inserted): `Z_{ℓ₀}` is at least `s e^{-A}`
  times the Haar volume of the ball of the configurations `V` with `‖V(b) - 1‖ < r` on every
  bond. -/
  le_mass_trivialTerm : s * ENNReal.ofReal (Real.exp (-A)) *
      haarField G (C.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r} ≤
    ϱ.labelledTerms.mass (ϱ.trivialTerm hn)

/-- **The weight of the terms with large fields, with the volumes of histories** ([WL]
`eq:large-field-weight`), for a history of regions `R i` of every term `i` and the weights
`∏_X e^{B_h P(X)}`.  The terms are those of the density, and the large fields are read from the
label: it is not the label of `ℓ₀`. -/
structure HasHistoryWeightBound (ϱ : DensityExpansion C G n) (hn : n ≤ C.k)
    (R : ϱ.Index → RegionHistory C n) (Bh δ : ℝ) : Prop where
  /-- `Z_{ℓ₀} > 0`. -/
  mass_trivialTerm_ne_zero : ϱ.labelledTerms.mass (ϱ.trivialTerm hn) ≠ 0
  /-- `∑_t Z_t ∏_{X ∈ Z(t)} e^{B_h P_t(X)} ≤ δ Z_{ℓ₀}`, the sum over the terms with large fields. -/
  tsum_le : ∑' i : {i : ϱ.Index // (ϱ.term i).label ≠ Label.top C n hn},
      (ϱ.term i.1).mass * ENNReal.ofReal (∏ X : (ϱ.term i.1).label.largeComponents,
        Real.exp (Bh * (R i.1).historyVolume ((C.pi n hn).unionSites X.1))) ≤
    ENNReal.ofReal δ * ϱ.labelledTerms.mass (ϱ.trivialTerm hn)

variable {hn : n ≤ C.k} {Bh A ι μ r : ℝ} {s : ℝ≥0}

/-- The bounds for the volumes read from the labels are the bounds for the histories read from the
labels ([WL] `prop:large-field-weight`). -/
theorem hasHistoryMassBound_label_iff :
    ϱ.HasHistoryMassBound hn (fun i ↦ (ϱ.term i).label.toRegionHistory) Bh A ι μ r s ↔
      ϱ.HasLargeFieldMassBound hn Bh A ι μ r s := by
  have e (U : Finset (C.r n hn).Idx) := tsum_mass_labelledTerms_mul (ϱ := ϱ)
    (fun ℓ : Label C n ↦ ℓ.Z n = (C.r n hn).unionSites U) fun ℓ ↦ ENNReal.ofReal
      (∏ X : ℓ.largeComponents, Real.exp (Bh * ℓ.historyVolume ((C.pi n ℓ.ord_le).unionSites X.1)))
  exact ⟨fun h ↦ ⟨h.1, fun U hU ↦ (e U).trans_le (h.2 U hU), h.3⟩,
    fun h ↦ ⟨h.1, fun U hU ↦ (e U).symm.trans_le (h.2 U hU), h.3⟩⟩

/-- **The bounds hold for smaller histories**, if `B_h ≥ 0`: the volumes of [WL]
`eq:history-quantities` increase with the regions. -/
theorem HasHistoryMassBound.of_dominates {R₁ R₂ : ϱ.Index → RegionHistory C n}
    (h : ϱ.HasHistoryMassBound hn R₂ Bh A ι μ r s) (hBh : 0 ≤ Bh)
    (hR : ∀ i, (R₁ i).Dominates (R₂ i)) : ϱ.HasHistoryMassBound hn R₁ Bh A ι μ r s where
  ne_zero := h.ne_zero
  tsum_le U hU := by
    refine (tsum_le_tsum fun i ↦ ?_).trans (h.tsum_le U hU)
    gcongr
    exact RegionHistory.historyVolume_le_of_dominates (hR _) _
  le_mass_trivialTerm := h.le_mass_trivialTerm

/-- **The bounds with the volumes of histories give those with the volumes of the labels** ([WL]
`prop:large-field-weight`), if `B_h ≥ 0` and every history contains the regions of the label of its
term, as the history by descent does. -/
theorem HasHistoryMassBound.hasLargeFieldMassBound (h : ϱ.HasHistoryMassBound hn R Bh A ι μ r s)
    (hBh : 0 ≤ Bh) (hR : ∀ i, (ϱ.term i).label.toRegionHistory.Dominates (R i)) :
    ϱ.HasLargeFieldMassBound hn Bh A ι μ r s :=
  hasHistoryMassBound_label_iff.1 (h.of_dominates hBh hR)

/-- **Transfer of both bounds of [WL] `prop:large-field-weight` with the same normalisation** `s`
between expansions with equal masses for every label with its history, which is assumed here.  The
weight `∏_X e^{B_h P(X)}` reads the history, so equal masses of the labels do not suffice. -/
theorem HasHistoryMassBound.of_sameHistoryMasses (h : ϱ'.HasHistoryMassBound hn R' Bh A ι μ r s)
    (hm : ϱ.SameHistoryMasses ϱ' R R') : ϱ.HasHistoryMassBound hn R Bh A ι μ r s where
  ne_zero := h.ne_zero
  tsum_le U hU := (hm.tsum_mass_mul_eq (fun k ↦ k.1.Z n = (C.r n hn).unionSites U) fun k ↦
    ENNReal.ofReal (∏ X : k.1.largeComponents,
      Real.exp (Bh * k.2.historyVolume ((C.pi n hn).unionSites X.1)))).trans_le (h.tsum_le U hU)
  le_mass_trivialTerm := by
    simpa only [mass_labelledTerms_eq_labelMass, coe_trivialTerm, hm.sameLabelMasses _] using
      h.le_mass_trivialTerm

/-- Transfer both bounds of [WL] `prop:large-field-weight` with the same normalisation `s`.
Equality of the label masses is assumed here. The weight in the upper bound depends only on the
label, and the lower bound uses just the mass at `Label.top`. -/
theorem HasLargeFieldMassBound.of_sameLabelMasses
    (h : ϱ'.HasLargeFieldMassBound hn Bh A ι μ r s) (hm : ϱ.SameLabelMasses ϱ') :
    ϱ.HasLargeFieldMassBound hn Bh A ι μ r s :=
  hasHistoryMassBound_label_iff.1
    ((hasHistoryMassBound_label_iff.2 h).of_sameHistoryMasses hm.sameHistoryMasses)

/-- **The bounds of the masses from the majorants of the terms** ([WL], the proof of
`prop:large-field-weight`): the majorants and the payment of the histories
(`HasHistoryMajorants`), with a normalisation `s ≠ 0` with which the mass of `ℓ₀` is bounded from
below, give the bounds. -/
theorem HasLargeFieldMassBound.of_hasHistoryMajorants
    {V : ϱ.Index → Finset (C.r n hn).Idx → ℝ≥0∞}
    (h : ϱ.HasHistoryMajorants hn Bh A ι μ s V) (hs : s ≠ 0)
    (hlow : s * ENNReal.ofReal (Real.exp (-A)) *
        haarField G (C.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r} ≤
      ϱ.labelledTerms.mass (ϱ.trivialTerm hn)) :
    ϱ.HasLargeFieldMassBound hn Bh A ι μ r s where
  ne_zero := hs
  tsum_le := h.tsum_le
  le_mass_trivialTerm := hlow

end CoreLean.WilsonLoop.DensityExpansion
