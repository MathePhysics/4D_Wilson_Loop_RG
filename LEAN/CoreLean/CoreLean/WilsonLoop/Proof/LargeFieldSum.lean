module

public import CoreLean.WilsonLoop.Proof.HistoryWeight
public import CoreLean.WilsonLoop.Proof.LargeFieldMass

/-!
# The sum over the large-field terms — [WL] `eq:pattern-sum`

The last step of the proof of [WL] `prop:large-field-weight`
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`): the bounds of the masses of the
terms, with the volumes of their histories (`DensityExpansion.HasHistoryMassBound`), are summed over
the regions of large fields, and compared with the mass of `ℓ₀`.

## Main statements

* `DensityExpansion.HasHistoryMassBound.hasHistoryWeightBound`: the sum over the terms with a label
  other than that of `ℓ₀`, with the weights `e^{B_h P(X)}`, is at most `e^{2A} (e^S - 1) / v` times
  the mass of `ℓ₀`, where `S` bounds the sum of `e^{-credit}` over the connected regions and `v` is
  a lower bound of the Haar volume of the ball of configurations (`eq:pattern-sum`,
  `eq:large-field-weight`).
* `DensityExpansion.HasLargeFieldMassBound.tsum_indicator_le`: the same for the labelled terms
  `ℓ ≠ ℓ₀`, with the volumes read from the labels.
* `StoppingTerms.largeFieldWeightWith_of_tsum_indicator_le`,
  `StoppingTerms.largeFieldWeight_of_tsum_indicator_le`: the bound for the weights `e^{B_h P(X)}`
  gives `StoppingTerms.LargeFieldWeightWith` and `StoppingTerms.LargeFieldWeight`, for all weights
  between `1` and `e^{B_h P(X)}`.

## References

* [WL] `prop:large-field-weight`, `eq:pattern-sum`, `eq:large-field-weight`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

open scoped ENNReal NNReal

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace DensityExpansion

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}
  {ϱ : DensityExpansion C G n} {hn : n ≤ C.k} {Bh A ι μ r v S : ℝ} {s : ℝ≥0}

open Classical in
/-- **The sum over the terms with large fields**, with the weights `e^{B_h P(X)}` of their
histories `R` ([WL] `eq:pattern-sum`, `eq:large-field-weight`): `Z_{ℓ₀} ≠ 0`, and the sum over the
terms whose label is not that of `ℓ₀` is at most `e^{2A} (e^S - 1) / v · Z_{ℓ₀}`, for a bound `S` of
the sum of `e^{-credit}` over the connected regions and a lower bound `v > 0` of the Haar volume of
the ball of configurations. -/
theorem HasHistoryMassBound.hasHistoryWeightBound {R : ϱ.Index → RegionHistory C n}
    (h : ϱ.HasHistoryMassBound hn R Bh A ι μ r s) (h1 : 1 ≤ n)
    (hconf : ∀ i, (ϱ.term i).label.ConfinedRelics)
    (hS : ∑ X with Cubes.IsTouchConn X, Real.exp (-C.componentCredit hn ι μ X) ≤ S)
    (hv₀ : 0 < v)
    (hv : ENNReal.ofReal v ≤ haarField G (C.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r}) :
    ϱ.HasHistoryWeightBound hn R Bh (Real.exp (2 * A) * (Real.exp S - 1) / v) := by
  set F : ϱ.Index → ℝ≥0∞ := fun i ↦
    (ϱ.term i).mass * ENNReal.ofReal (∏ X : (ϱ.term i).label.largeComponents,
      Real.exp (Bh * (R i).historyVolume ((C.pi n hn).unionSites X.1))) with hF
  have hm := (mul_le_mul_right hv _).trans h.le_mass_trivialTerm
  have hs : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 h.ne_zero
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [h0, nonpos_iff_eq_zero, mul_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero,
      ENNReal.ofReal_eq_zero] at hm
    exact hm.elim (fun h ↦ h.elim hs (Real.exp_pos _).not_ge) hv₀.not_ge
  have hS₀ : 0 ≤ S := (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans hS
  -- every term with a label `≠ ℓ₀` has a nonempty region, a union of cubes of `𝗋_n`
  have hterm : ∀ i, {i | (ϱ.term i).label ≠ Label.top C n hn}.indicator F i ≤
      ∑ U ∈ (univ : Finset (Finset (C.r n hn).Idx)).erase ∅,
        {i | (ϱ.term i).label.Z n = (C.r n hn).unionSites U}.indicator F i := fun i ↦ by
    by_cases hi : (ϱ.term i).label = Label.top C n hn
    · rw [Set.indicator_of_notMem fun h : (ϱ.term i).label ≠ _ ↦ h hi]
      exact zero_le
    have hU := ((hconf i).isUnion_r_Z le_rfl h1).unionSites_inner
    have hne : (C.r n hn).inner ((ϱ.term i).label.Z n) ≠ ∅ := fun h' ↦
      hi (Label.noLargeFields_iff_eq_top.1 (Label.noLargeFields_iff_Z_eq_empty.2
        (by rw [← hU, h', CubeGrid.unionSites_empty])))
    rw [Set.indicator_of_mem (by exact hi)]
    refine le_trans ?_ (single_le_sum (fun _ _ ↦ zero_le) (mem_erase.2 ⟨hne, mem_univ _⟩))
    exact (Set.indicator_of_mem (s := {i | (ϱ.term i).label.Z n = _}) hU.symm F).ge
  calc ∑' i : {i : ϱ.Index // (ϱ.term i).label ≠ Label.top C n hn}, F i.1
      = ∑' i, {i | (ϱ.term i).label ≠ Label.top C n hn}.indicator F i :=
        _root_.tsum_subtype {i | (ϱ.term i).label ≠ Label.top C n hn} F
    _ ≤ ∑' i, ∑ U ∈ (univ : Finset (Finset (C.r n hn).Idx)).erase ∅,
          {i | (ϱ.term i).label.Z n = (C.r n hn).unionSites U}.indicator F i :=
        tsum_le_tsum hterm
    _ = ∑ U ∈ (univ : Finset (Finset (C.r n hn).Idx)).erase ∅,
          ∑' i : {i : ϱ.Index // (ϱ.term i).label.Z n = (C.r n hn).unionSites U}, F i.1 := by
        rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        exact sum_congr rfl fun U _ ↦ (_root_.tsum_subtype _ F).symm
    _ ≤ ∑ U ∈ (univ : Finset (Finset (C.r n hn).Idx)).erase ∅, s * ENNReal.ofReal (Real.exp A *
          ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X)) :=
        sum_le_sum fun U hU ↦ h.tsum_le U (nonempty_iff_ne_empty.2 (ne_of_mem_erase hU))
    _ = s * ENNReal.ofReal (Real.exp A *
          ∑ U ∈ (univ : Finset (Finset (C.r n hn).Idx)).erase ∅,
            ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X)) := by
        rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← mul_sum]
    _ ≤ s * ENNReal.ofReal (Real.exp A * (Real.exp S - 1)) := by
        gcongr
        exact (Cubes.sum_prod_touchComponents_le fun _ ↦ (Real.exp_pos _).le).trans
          (sub_le_sub_right (Real.exp_le_exp.2 hS) 1)
    _ = ENNReal.ofReal (Real.exp (2 * A) * (Real.exp S - 1) / v) *
          (s * ENNReal.ofReal (Real.exp (-A)) * ENNReal.ofReal v) := by
        have hS1 : 0 ≤ Real.exp S - 1 := sub_nonneg.2 (Real.one_le_exp hS₀)
        have he : Real.exp A * (Real.exp S - 1) =
            Real.exp (2 * A) * (Real.exp S - 1) / v * (Real.exp (-A) * v) := by
          rw [show Real.exp A = Real.exp (2 * A) * Real.exp (-A) by rw [← Real.exp_add]; ring_nf]
          field_simp
        rw [he, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring
    _ ≤ _ := by gcongr

omit [CompactSpace G.carrier] in
/-- The sum over the labelled terms `ℓ ≠ ℓ₀` with weights which read the label is the sum over the
terms whose label is not that of `ℓ₀` ([WL] `sec:identity`). -/
theorem tsum_indicator_mass_labelledTerms_mul (w : Label C n → ℝ≥0∞) :
    ∑' ℓ : ϱ.labels, ({ϱ.trivialTerm hn}ᶜ : Set ϱ.labels).indicator
        (fun ℓ ↦ ϱ.labelledTerms.mass ℓ * w ℓ.1) ℓ =
      ∑' i : {i : ϱ.Index // (ϱ.term i).label ≠ Label.top C n hn},
        (ϱ.term i.1).mass * w (ϱ.term i.1).label := by
  rw [← tsum_mass_labelledTerms_mul (· ≠ Label.top C n hn) w, ← _root_.tsum_subtype]
  exact (Equiv.subtypeEquivRight (p := (· ∈ ({ϱ.trivialTerm hn}ᶜ : Set ϱ.labels)))
    (q := fun ℓ ↦ ℓ.1 ≠ Label.top C n hn) fun ℓ ↦ not_congr Subtype.ext_iff).tsum_eq
      fun ℓ ↦ ϱ.labelledTerms.mass ℓ.1 * w ℓ.1.1

omit [CompactSpace G.carrier] in
/-- The weight of the terms with large fields, with the histories read from the labels, as a sum
over the labelled terms `ℓ ≠ ℓ₀` ([WL] `eq:large-field-weight`). -/
theorem HasHistoryWeightBound.tsum_indicator_labelledTerms_le {δ : ℝ}
    (h : ϱ.HasHistoryWeightBound hn (fun i ↦ (ϱ.term i).label.toRegionHistory) Bh δ) :
    ϱ.labelledTerms.mass (ϱ.trivialTerm hn) ≠ 0 ∧
      ∑' ℓ : ϱ.labels, ({ϱ.trivialTerm hn}ᶜ : Set ϱ.labels).indicator (fun ℓ ↦
          ϱ.labelledTerms.mass ℓ * ENNReal.ofReal (∏ X : ℓ.1.largeComponents,
            Real.exp (Bh * ℓ.1.historyVolume ((C.pi n ℓ.1.ord_le).unionSites X.1)))) ℓ ≤
        ENNReal.ofReal δ * ϱ.labelledTerms.mass (ϱ.trivialTerm hn) :=
  ⟨h.1, (tsum_indicator_mass_labelledTerms_mul fun ℓ ↦ ENNReal.ofReal (∏ X : ℓ.largeComponents,
    Real.exp (Bh * ℓ.historyVolume ((C.pi n ℓ.ord_le).unionSites X.1)))).trans_le h.2⟩

open Classical in
/-- **The sum over the terms `ℓ ≠ ℓ₀`** with the weights `e^{B_h P(X)}` and the volumes read from
the labels ([WL] `eq:pattern-sum`, `eq:large-field-weight`), from
`HasHistoryMassBound.hasHistoryWeightBound`. -/
theorem HasLargeFieldMassBound.tsum_indicator_le (h : ϱ.HasLargeFieldMassBound hn Bh A ι μ r s)
    (h1 : 1 ≤ n) (hconf : ∀ ℓ : ϱ.labels, ℓ.1.ConfinedRelics)
    (hS : ∑ X with Cubes.IsTouchConn X, Real.exp (-C.componentCredit hn ι μ X) ≤ S)
    (hv₀ : 0 < v)
    (hv : ENNReal.ofReal v ≤ haarField G (C.cellNum n) {V | ∀ ν x, V ν x ∈ gaugeBall G r}) :
    ϱ.labelledTerms.mass (ϱ.trivialTerm hn) ≠ 0 ∧
      ∑' ℓ : ϱ.labels, ({ϱ.trivialTerm hn}ᶜ : Set ϱ.labels).indicator (fun ℓ ↦
          ϱ.labelledTerms.mass ℓ * ENNReal.ofReal (∏ X : ℓ.1.largeComponents,
            Real.exp (Bh * ℓ.1.historyVolume ((C.pi n ℓ.1.ord_le).unionSites X.1)))) ℓ ≤
        ENNReal.ofReal (Real.exp (2 * A) * (Real.exp S - 1) / v) *
          ϱ.labelledTerms.mass (ϱ.trivialTerm hn) := by
  exact ((hasHistoryMassBound_label_iff.2 h).hasHistoryWeightBound h1
    (fun i ↦ hconf (ϱ.labelOf i)) hS hv₀ hv).tsum_indicator_labelledTerms_le

end DensityExpansion

namespace StoppingTerms

variable {W : ℂ} {L K' : ℕ} {T : StoppingTerms W L K'}

/-- **The weight of the large-field terms from the largest weights** ([WL]
`prop:large-field-weight`), for volumes `P(X)` of the components of the terms: the bound of the sum
over `ℓ ≠ ℓ₀` with the weights `e^{B_h P(X)}` gives it for all weights between `1` and
`e^{B_h P(X)}`. -/
theorem largeFieldWeightWith_of_tsum_indicator_le {V : ∀ ℓ, T.Component ℓ → ℕ} {Bh δ : ℝ}
    (hδ : 0 ≤ δ) (h₀ : T.expansion.mass T.trivialTerm ≠ 0)
    (h : ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator (fun ℓ ↦
        T.expansion.mass ℓ * ENNReal.ofReal (∏ X, Real.exp (Bh * V ℓ X))) ℓ ≤
      ENNReal.ofReal δ * T.expansion.mass T.trivialTerm) :
    T.LargeFieldWeightWith V Bh δ where
  mass_trivialTerm_ne_zero := h₀
  summable_and_tsum_le ω hω₁ hω := by
    have hfin : ∀ ℓ, T.expansion.mass ℓ ≠ ∞ := ne_top_of_tsum_ne_top T.totalMass_ne_top
    set f : T.expansion.Index → ℝ := fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X with hf
    have hf₀ : ∀ ℓ, 0 ≤ f ℓ := fun ℓ ↦
      mul_nonneg (mass_nonneg ℓ) (prod_nonneg fun X _ ↦ zero_le_one.trans (hω₁ ℓ X))
    set g := ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator f with hg
    have hg₀ : ∀ ℓ, 0 ≤ g ℓ := Set.indicator_nonneg fun ℓ _ ↦ hf₀ ℓ
    have hle : ∑' ℓ, ENNReal.ofReal (g ℓ) ≤ ENNReal.ofReal (δ * T.mass T.trivialTerm) := by
      rw [ENNReal.ofReal_mul hδ, ENNReal.ofReal_toReal (hfin _)]
      refine (tsum_le_tsum fun ℓ ↦ ?_).trans h
      by_cases hℓ : ℓ ∈ ({T.trivialTerm}ᶜ : Set T.expansion.Index)
      · rw [hg, Set.indicator_of_mem hℓ, Set.indicator_of_mem hℓ, hf,
          ENNReal.ofReal_mul (mass_nonneg ℓ), ENNReal.ofReal_toReal (hfin ℓ)]
        gcongr with X
        · exact fun X _ ↦ zero_le_one.trans (hω₁ ℓ X)
        · exact hω ℓ X
      · rw [hg, Set.indicator_of_notMem hℓ, Set.indicator_of_notMem hℓ, ENNReal.ofReal_zero]
    have hsum : Summable g := by
      refine (ENNReal.summable_toReal (hle.trans_lt ENNReal.ofReal_lt_top).ne).congr fun ℓ ↦ ?_
      exact ENNReal.toReal_ofReal (hg₀ ℓ)
    refine ⟨?_, ?_⟩
    · exact ((Set.finite_singleton T.trivialTerm).summable_compl_iff).1
        (summable_subtype_iff_indicator.2 hsum)
    · rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ (mass_nonneg _)),
        ENNReal.ofReal_tsum_of_nonneg hg₀ hsum]
      exact hle

/-- **The weight of the large-field terms from the largest weights** ([WL]
`prop:large-field-weight`) with the volumes read from the labels: the bound of the sum over
`ℓ ≠ ℓ₀` with the weights `e^{B_h P(X)}` gives it for all weights between `1` and `e^{B_h P(X)}`. -/
theorem largeFieldWeight_of_tsum_indicator_le {Bh δ : ℝ} (hδ : 0 ≤ δ)
    (h₀ : T.expansion.mass T.trivialTerm ≠ 0)
    (h : ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator (fun ℓ ↦
        T.expansion.mass ℓ * ENNReal.ofReal (T.historyWeight Bh ℓ)) ℓ ≤
      ENNReal.ofReal δ * T.expansion.mass T.trivialTerm) :
    T.LargeFieldWeight Bh δ :=
  largeFieldWeightWith_iff.1 (largeFieldWeightWith_of_tsum_indicator_le hδ h₀ h)

end StoppingTerms

end WilsonLoop

end CoreLean
