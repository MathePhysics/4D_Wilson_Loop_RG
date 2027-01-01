module

public import CoreLean.WilsonLoop.Core.EnlargeSites
public import CoreLean.WilsonLoop.Proof.HistoryMajorants

/-!
# The payment of the histories under a refinement of the terms — [WL] `eq:history-payment`

[WL] (`prop:large-field-weight`) bounds the masses of the terms of one density, weighted by
`∏_X e^{B_h P(X)}`, by majorants whose histories are paid (`DensityExpansion.HasHistoryMajorants`).
This file transfers such majorants from a density `𝔉` to a density `𝔈` along a map `f` of the
indices of `𝔈` to those of `𝔉` which keeps the regions of large fields.  The two densities may have
different normalisations `s`, `s'`, and the terms of a fibre of `f` may have other history volumes
than their image.  What is used is one comparison for each fibre: the weighted masses of the fibre,
divided by `s'`, sum to at most the weighted mass of the image, divided by `s`.

## Main statements

* `DensityExpansion.exists_prod_touchComponents_eq`: every number of a term is the product of
  numbers of the components of its region.
* `DensityExpansion.HasHistoryMajorants.tsum_fibre_le`: the weighted masses of a fibre are at most
  the majorant of the image, with the new normalisation.
* `DensityExpansion.HasHistoryMajorants.of_weighted_refinement`: the transfer, with numbers `V'`
  whose products sum over each fibre to at most the product of the old numbers.

## Implementation notes

* **The comparison of the fibres is assumed here.**  It is not a statement of [WL], and it is not
  proved for the densities of the construction.  It has to be shown for the normalisations of the
  two densities at hand.
* **The numbers `V'` are shares of the mass**, `V' = w / (s' e^A ∏_X a(X))` at one component of the
  region and `1` at the others, where `w` is the weighted mass of the term.  They are not the
  numbers `V^ω` of [WL].
* No positivity of `s'` or of the numbers `V`, and no finiteness of the masses, is needed: the
  comparison makes the weighted masses vanish where the denominator does.

## References

* [WL] `prop:large-field-weight` and its proof, `eq:term-majorant`, `eq:constant-difference`,
  `eq:history-payment`.
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace CoreLean

namespace WilsonLoop

namespace DensityExpansion

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {𝔈 𝔉 : DensityExpansion C G n}
  {hn : n ≤ C.k}

/-- **Every number of a term is a product over the components of its region**: for numbers `c(t)` of
the terms there are numbers `V(X; t)` with `∏_X V(X; t) = c(t)` for every term `t` with a region
`Z_n(t) = U ≠ ∅` of large fields, the product over the components of `U`. -/
theorem exists_prod_touchComponents_eq (𝔈 : DensityExpansion C G n) (hn : n ≤ C.k)
    (c : 𝔈.Index → ℝ≥0∞) :
    ∃ V : 𝔈.Index → Finset (C.r n hn).Idx → ℝ≥0∞,
      ∀ U : Finset (C.r n hn).Idx, U.Nonempty → ∀ i : 𝔈.Index,
        (𝔈.term i).label.Z n = (C.r n hn).unionSites U →
          ∏ X ∈ Cubes.touchComponents U, V i X = c i := by
  have hterm (i : 𝔈.Index) : ∃ V : Finset (C.r n hn).Idx → ℝ≥0∞,
      ∀ U : Finset (C.r n hn).Idx, U.Nonempty →
        (𝔈.term i).label.Z n = (C.r n hn).unionSites U →
          ∏ X ∈ Cubes.touchComponents U, V X = c i := by
    -- The region determines `U`.
    have hmeet {U : Finset (C.r n hn).Idx}
        (hU : (𝔈.term i).label.Z n = (C.r n hn).unionSites U) :
        (C.r n hn).meeting ((𝔈.term i).label.Z n) = U := by
      rw [hU, CubeGrid.meeting_unionSites]
    obtain h | ⟨a, ha⟩ := ((C.r n hn).meeting ((𝔈.term i).label.Z n)).eq_empty_or_nonempty
    · exact ⟨1, fun U hU hi ↦ absurd ((hmeet hi).symm.trans h) hU.ne_empty⟩
    obtain ⟨X₀, hX₀, -⟩ := Cubes.exists_mem_touchComponents ha
    refine ⟨Function.update 1 X₀ (c i), fun U _ hi ↦ ?_⟩
    rw [hmeet hi] at hX₀
    rw [prod_eq_single X₀ (fun X _ hX ↦ Function.update_of_ne hX _ _) fun h ↦ absurd hX₀ h,
      Function.update_self]
  choose V hV using hterm
  exact ⟨V, fun U hU i hi ↦ hV i U hU hi⟩

/-- **The weighted masses of a fibre are at most the majorant of its image, with the new
normalisation**: if `𝔉` has the majorants of `HasHistoryMajorants` with the normalisation `s > 0`,
and numbers `w` with `s ∑ w ≤ s' Z_t ∏_X e^{B_h P(X)}` are given for a term `t` of `𝔉` with the
region `U ≠ ∅`, then `∑ w ≤ s' e^A ∏_X e^{-(ι + μ D_n(X) 1_big(X))} ∏_X V(X; t)`. -/
theorem HasHistoryMajorants.tsum_fibre_le {Bh A ι μ : ℝ} {s s' : ℝ≥0}
    {V : 𝔉.Index → Finset (C.r n hn).Idx → ℝ≥0∞} (h : 𝔉.HasHistoryMajorants hn Bh A ι μ s V)
    (hs : 0 < s) {U : Finset (C.r n hn).Idx} (hU : U.Nonempty) {j : 𝔉.Index}
    (hj : (𝔉.term j).label.Z n = (C.r n hn).unionSites U) {κ : Type*} {w : κ → ℝ≥0∞}
    (hw : (s : ℝ≥0∞) * ∑' i, w i ≤ s' * ((𝔉.term j).mass *
      ENNReal.ofReal (∏ X : (𝔉.term j).label.largeComponents,
        Real.exp (Bh * (𝔉.term j).label.historyVolume
          ((C.pi n (𝔉.term j).label.ord_le).unionSites X.1))))) :
    ∑' i, w i ≤ s' * ENNReal.ofReal (Real.exp A *
        ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X)) *
      ∏ X ∈ Cubes.touchComponents U, V j X := by
  have hs₀ : (s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.ne'
  refine (ENNReal.mul_le_mul_iff_right hs₀ ENNReal.coe_ne_top).1 (hw.trans ?_)
  calc _ ≤ (s' : ℝ≥0∞) * (s * ENNReal.ofReal (Real.exp A *
            ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X)) *
          ∏ X ∈ Cubes.touchComponents U, V j X) :=
        mul_le_mul' le_rfl (h.mass_mul_le U hU j hj)
    _ = _ := by ring

/-- **The transfer of the payment of the histories through a weighted refinement** (an auxiliary
reduction for [WL] `prop:large-field-weight`, `eq:term-majorant` and `eq:history-payment`).  Let `f`
map the terms of `𝔈` to those of `𝔉` with the same region of large fields, and let `𝔉` have the
majorants and the payment with the normalisation `s > 0` and the numbers `V`.  Assume for every term
`j` of `𝔉` with large fields the comparison of the weighted masses
`s ∑_{f(i) = j} Z_i ∏_X e^{B_h P(X)} ≤ s' Z_j ∏_X e^{B_h P(X)}`, each product over the components
and with the history volumes of its own term.  Then `𝔈` has the majorants and the payment with the
normalisation `s'`, the same constants, and numbers `V'` with
`∑_{f(i) = j} ∏_X V'(X; i) ≤ ∏_X V(X; j)` for every such `j`.

The comparison is a hypothesis here; [WL] does not state it. -/
theorem HasHistoryMajorants.of_weighted_refinement {Bh A ι μ : ℝ} {s s' : ℝ≥0}
    {V : 𝔉.Index → Finset (C.r n hn).Idx → ℝ≥0∞} (f : 𝔈.Index → 𝔉.Index) (hs : 0 < s)
    (h : 𝔉.HasHistoryMajorants hn Bh A ι μ s V)
    (hZ : ∀ i, (𝔈.term i).label.Z n = (𝔉.term (f i)).label.Z n)
    (hfibre : ∀ j : 𝔉.Index, (𝔉.term j).label.Z n ≠ ∅ →
      (s : ℝ≥0∞) * (∑' i : {i // f i = j}, (𝔈.term i.1).mass *
        ENNReal.ofReal (∏ X : (𝔈.term i.1).label.largeComponents,
          Real.exp (Bh * (𝔈.term i.1).label.historyVolume
            ((C.pi n (𝔈.term i.1).label.ord_le).unionSites X.1)))) ≤
      (s' : ℝ≥0∞) * ((𝔉.term j).mass *
        ENNReal.ofReal (∏ X : (𝔉.term j).label.largeComponents,
          Real.exp (Bh * (𝔉.term j).label.historyVolume
            ((C.pi n (𝔉.term j).label.ord_le).unionSites X.1))))) :
    ∃ V' : 𝔈.Index → Finset (C.r n hn).Idx → ℝ≥0∞, 𝔈.HasHistoryMajorants hn Bh A ι μ s' V' ∧
      ∀ U : Finset (C.r n hn).Idx, U.Nonempty → ∀ j : 𝔉.Index,
        (𝔉.term j).label.Z n = (C.r n hn).unionSites U →
        (∑' i : {i // f i = j}, ∏ X ∈ Cubes.touchComponents U, V' i.1 X) ≤
          ∏ X ∈ Cubes.touchComponents U, V j X := by
  -- The weighted mass `w` of a term of `𝔈`, and the majorant `d` of a region without the `V`.
  set w : 𝔈.Index → ℝ≥0∞ := fun i ↦ (𝔈.term i).mass *
    ENNReal.ofReal (∏ X : (𝔈.term i).label.largeComponents,
      Real.exp (Bh * (𝔈.term i).label.historyVolume
        ((C.pi n (𝔈.term i).label.ord_le).unionSites X.1)))
  set d : Finset (C.r n hn).Idx → ℝ≥0∞ := fun U ↦ s' * ENNReal.ofReal (Real.exp A *
    ∏ X ∈ Cubes.touchComponents U, Real.exp (-C.componentCredit hn ι μ X))
  have hd (U) : d U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hsum {U : Finset (C.r n hn).Idx} (hU : U.Nonempty) {j : 𝔉.Index}
      (hj : (𝔉.term j).label.Z n = (C.r n hn).unionSites U) :
      ∑' i : {i // f i = j}, w i.1 ≤ d U * ∏ X ∈ Cubes.touchComponents U, V j X :=
    h.tsum_fibre_le hs hU hj <| hfibre j <| by
      rw [hj]
      exact (CubeGrid.unionSites_nonempty.2 hU).ne_empty
  -- The share of a term, written as a product over the components of its region.
  obtain ⟨V', hV'⟩ := 𝔈.exists_prod_touchComponents_eq hn
    fun i ↦ w i / d ((C.r n hn).meeting ((𝔈.term i).label.Z n))
  have hshare {U : Finset (C.r n hn).Idx} (hU : U.Nonempty) {i : 𝔈.Index}
      (hi : (𝔈.term i).label.Z n = (C.r n hn).unionSites U) :
      ∏ X ∈ Cubes.touchComponents U, V' i X = w i / d U := by
    rw [hV' U hU i hi, hi, CubeGrid.meeting_unionSites]
  have hpay (U : Finset (C.r n hn).Idx) (hU : U.Nonempty) (j : 𝔉.Index)
      (hj : (𝔉.term j).label.Z n = (C.r n hn).unionSites U) :
      ∑' i : {i // f i = j}, ∏ X ∈ Cubes.touchComponents U, V' i.1 X ≤
        ∏ X ∈ Cubes.touchComponents U, V j X := by
    calc _ = (∑' i : {i // f i = j}, w i.1) / d U := by
          rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun i ↦ ?_
          rw [hshare hU (by rw [hZ, i.2, hj]), div_eq_mul_inv]
      _ ≤ _ := ENNReal.div_le_of_le_mul' (hsum hU hj)
  refine ⟨V', ⟨fun U hU i hi ↦ ?_, fun U hU ↦ ?_⟩, hpay⟩
  · -- The majorant of a term: its weighted mass vanishes where `d U` does.
    have hw : w i ≤ d U * ∏ X ∈ Cubes.touchComponents U, V (f i) X :=
      (le_tsum (fun i' : {i' // f i' = f i} ↦ w i'.1) ⟨i, rfl⟩).trans
        (hsum hU ((hZ i).symm.trans hi))
    rw [hshare hU hi]
    refine (ENNReal.mul_div_cancel' (fun h₀ ↦ ?_) fun h₁ ↦ absurd h₁ (hd U)).ge
    exact le_zero_iff.1 (hw.trans_eq (by rw [h₀, zero_mul]))
  · -- The payment: sum over the fibres of the terms of `𝔉` with the region `U`.
    calc _ = ∑' x : (Σ j : {j : 𝔉.Index // (𝔉.term j).label.Z n = (C.r n hn).unionSites U},
              {i // f i = j.1}), ∏ X ∈ Cubes.touchComponents U, V' x.2.1 X :=
          ((Equiv.sigmaSubtypeFiberEquivSubtype f
            (p := fun i ↦ (𝔈.term i).label.Z n = (C.r n hn).unionSites U)
            (q := fun j ↦ (𝔉.term j).label.Z n = (C.r n hn).unionSites U)
            fun i ↦ by rw [hZ]).tsum_eq fun i ↦ ∏ X ∈ Cubes.touchComponents U, V' i.1 X).symm
      _ = ∑' j : {j : 𝔉.Index // (𝔉.term j).label.Z n = (C.r n hn).unionSites U},
            ∑' i : {i // f i = j.1}, ∏ X ∈ Cubes.touchComponents U, V' i.1 X :=
          tsum_sigma' _
      _ ≤ ∑' j : {j : 𝔉.Index // (𝔉.term j).label.Z n = (C.r n hn).unionSites U},
            ∏ X ∈ Cubes.touchComponents U, V j.1 X :=
          tsum_le_tsum fun j ↦ hpay U hU j.1 j.2
      _ ≤ 1 := h.tsum_prod_le_one U hU

end DensityExpansion

end WilsonLoop

end CoreLean
