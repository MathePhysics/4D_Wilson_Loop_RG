module

public import CoreLean.WilsonLoop.Core.StageTests
import CoreLean.WilsonLoop.Proof.TwoRunGaugeWeight

/-!
# The normalised gauge densities of two runs on paired sites

At a shared scale the two runs have different lattices, different transport rules and different
couplings.  The normalised weight of the gauge fixing (Core, `def:gauge-fixing`,
`eq:preparatory-gauge`) reads the field through the transports `V(y, x)`, `x ∈ 𝖯'`, only.  So a
bijection `e : 𝖯'_A ≃ 𝖯'_B` along which the transports of the two fields agree identifies the
cutoffs, the gauge-fixing functions and the powers of the normalisation, and what remains is the
change of the coupling.  This is the bound `|g_B - g_A| ≤ C D_j g_A` of the normalised gauge
densities in the proof of `eq:excess-tests` of the Supplement
(`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `sec:two-run-density-operation`), for the
matched terms of `def:matched-terms`.

## Main statements

* `CoreLean.WilsonLoop.TransportRule.gaugeFixingWeight_eq_of_transport_equiv`: at the same coupling
  and threshold the weights of two rules on two grids agree if the transports agree along `e`.
* `CoreLean.WilsonLoop.TransportRule.abs_gaugeFixingWeight_sub_le_of_transport_equiv`: at two
  couplings they differ by at most `e^D - 1` times the first, `D = #𝖯' ε² |g'^{-2} - g^{-2}|`.
* `CoreLean.WilsonLoop.Label.gaugeFixingWeight_eq_of_transport_equiv`,
  `CoreLean.WilsonLoop.Label.abs_stageGaugeFixing_sub_le`: the same for the gauge fixings `𝗀_j` of
  the stages of two labels, with the bound `2 D 𝗀_j` for `D ≤ 1`.

## Implementation notes

* The hypothesis is the equality of the values of the transports, not of the transport rules or
  of the fields.  The two grids may have different block sizes: only `#𝖯'` enters.
* The cutoffs are compared as products of indicators, with no logarithm, so the statements hold
  where they vanish.
* `D` counts the sites of `𝖯'`, that is `(L⁴ - 1)#𝖯` (`Scales.card_offCentrePoints`).
-/

public section

open Finset

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Two transport rules on two grids -/

namespace TransportRule

variable {S S' : Scales} {t : TransportRule G S} {t' : TransportRule G S'} {i j : ℕ}
  {hi : i + 1 ≤ S.k} {hj : j + 1 ≤ S'.k} {P : Finset (S.cells (i + 1) hi).Idx}
  {P' : Finset (S'.cells (j + 1) hj).Idx} {V : GField G (S.cellNum i)}
  {V' : GField G (S'.cellNum j)}

/-- **The cutoffs `χ_Ax` of two transport rules agree** if their transports agree along a bijection
of the sites `𝖯'` (Core, `eq:gauge-fixing-function`). -/
theorem axialCutoff_eq_of_transport_equiv
    (e : S.offCentrePoints i hi P ≃ S'.offCentrePoints j hj P')
    (h : ∀ z, t'.transport j hj V' (e z) = t.transport i hi V z) (ε : ℝ) :
    t'.axialCutoff j hj ε P' V' = t.axialCutoff i hi ε P V := by
  simp only [axialCutoff, ← prod_coe_sort (S.offCentrePoints i hi P),
    ← prod_coe_sort (S'.offCentrePoints j hj P'), ← e.prod_comp, h]

/-- **The gauge-fixing functions `𝐆` of two transport rules agree** if their transports agree along
a bijection of the sites `𝖯'` (Core, `eq:gauge-fixing-function`). -/
theorem gaugeFixingFunction_eq_of_transport_equiv
    (e : S.offCentrePoints i hi P ≃ S'.offCentrePoints j hj P')
    (h : ∀ z, t'.transport j hj V' (e z) = t.transport i hi V z) :
    t'.gaugeFixingFunction j hj P' V' = t.gaugeFixingFunction i hi P V := by
  simp only [gaugeFixingFunction, ← sum_coe_sort (S.offCentrePoints i hi P),
    ← sum_coe_sort (S'.offCentrePoints j hj P'), ← e.sum_comp, h]

variable [CompactSpace G.carrier]

/-- **The normalised weights of the gauge fixing of two transport rules agree** at the same
coupling and threshold if their transports agree along a bijection of the sites `𝖯'` (Core,
`def:gauge-fixing`, `eq:preparatory-gauge`).  The bijection also gives the equality of the
exponents `(L⁴ - 1)#𝖯 = #𝖯'` of the normalisations. -/
theorem gaugeFixingWeight_eq_of_transport_equiv
    (e : S.offCentrePoints i hi P ≃ S'.offCentrePoints j hj P')
    (h : ∀ z, t'.transport j hj V' (e z) = t.transport i hi V z) (g ε : ℝ) :
    t'.gaugeFixingWeight j hj g ε P' V' = t.gaugeFixingWeight i hi g ε P V := by
  rw [gaugeFixingWeight, gaugeFixingWeight, axialCutoff_eq_of_transport_equiv e h,
    gaugeFixingFunction_eq_of_transport_equiv e h, ← Scales.card_offCentrePoints,
    ← Scales.card_offCentrePoints, Finset.card_eq_of_equiv e]

variable [NeZero N]

/-- **The change of the normalised weight of the gauge fixing between two runs** (Supplement, the
proof of `eq:excess-tests`): if the transports agree along a bijection of the sites `𝖯'`, the
weights at the couplings `g'` and `g` differ by at most `e^D - 1` times the weight at `g`, for
`D = #𝖯' ε² |g'^{-2} - g^{-2}|`. -/
theorem abs_gaugeFixingWeight_sub_le_of_transport_equiv
    (e : S.offCentrePoints i hi P ≃ S'.offCentrePoints j hj P')
    (h : ∀ z, t'.transport j hj V' (e z) = t.transport i hi V z) (g g' : ℝ) {ε D : ℝ}
    (hε : 0 < ε)
    (hD : D = (#(S.offCentrePoints i hi P) : ℝ) * ε ^ 2 * |1 / g' ^ 2 - 1 / g ^ 2|) :
    |t'.gaugeFixingWeight j hj g' ε P' V' - t.gaugeFixingWeight i hi g ε P V| ≤
      (Real.exp D - 1) * t.gaugeFixingWeight i hi g ε P V := by
  rw [gaugeFixingWeight_eq_of_transport_equiv e h]
  exact t.abs_gaugeFixingWeight_sub_le i hi P V g g' ε D hε (by rwa [← S.card_offCentrePoints])

/-- **The change of the normalised weight of the gauge fixing between two runs at a small cost**
(Supplement, the proof of `eq:excess-tests`: `|g_B - g_A| ≤ C D_j g_A`): the bound `2 D` times the
weight at `g`, if `D = #𝖯' ε² |g'^{-2} - g^{-2}| ≤ 1`. -/
theorem abs_gaugeFixingWeight_sub_le_two_mul_of_transport_equiv
    (e : S.offCentrePoints i hi P ≃ S'.offCentrePoints j hj P')
    (h : ∀ z, t'.transport j hj V' (e z) = t.transport i hi V z) (g g' : ℝ) {ε D : ℝ}
    (hε : 0 < ε)
    (hD : D = (#(S.offCentrePoints i hi P) : ℝ) * ε ^ 2 * |1 / g' ^ 2 - 1 / g ^ 2|)
    (hD₁ : D ≤ 1) :
    |t'.gaugeFixingWeight j hj g' ε P' V' - t.gaugeFixingWeight i hi g ε P V| ≤
      2 * D * t.gaugeFixingWeight i hi g ε P V := by
  rw [gaugeFixingWeight_eq_of_transport_equiv e h]
  exact t.abs_gaugeFixingWeight_sub_le_two_mul i hi P V g g' ε D hε
    (by rwa [← S.card_offCentrePoints]) hD₁

end TransportRule

/-! ### The stages of two labels -/

namespace Label

variable [CompactSpace G.carrier] {C C' : CubeSystem} {n n' : ℕ} {ℓ : Label C n}
  {ℓ' : Label C' n'} {P P' : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {X' : Finset (C'.pi n' ℓ'.ord_le).Idx} {i j : ℕ} {hi : i < n} {hj : j < n'}
  {p : StageNumbers C G} {q : StageNumbers C' G} {V : Data G C.toScales} {W : Data G C'.toScales}

/-- **The normalised gauge densities of two stages agree at the same coupling and threshold** if
the transports of the two fields, each with the rule of its own run, agree along a bijection of the
sites `𝖯'` of the stages (Supplement, `def:matched-terms`; Core, `eq:preparatory-gauge`). -/
theorem gaugeFixingWeight_eq_of_transport_equiv
    (e : ℓ.stageGaugeSites P X i hi ≃ ℓ'.stageGaugeSites P' X' j hj)
    (h : ∀ z, q.𝔱.transport j (hj.trans_le ℓ'.ord_le) (W j) (e z) =
      p.𝔱.transport i (hi.trans_le ℓ.ord_le) (V i) z) (g ε : ℝ) :
    q.𝔱.gaugeFixingWeight j (hj.trans_le ℓ'.ord_le) g ε (ℓ'.stageGaugePoints P' X' j hj) (W j) =
      p.𝔱.gaugeFixingWeight i (hi.trans_le ℓ.ord_le) g ε (ℓ.stageGaugePoints P X i hi) (V i) :=
  TransportRule.gaugeFixingWeight_eq_of_transport_equiv e h g ε

variable [NeZero N]

/-- **The relative change of the normalised gauge density of a stage between two runs**
(Supplement, the proof of `eq:excess-tests`: `|g_B - g_A| ≤ C D_j g_A`): if the thresholds `ε_j`
agree and the transports of the two fields agree along a bijection of the sites `𝖯'`, then
`|𝗀_B - 𝗀_A| ≤ 2 D 𝗀_A` for `D = #𝖯' ε_j² |g_B^{-2} - g_A^{-2}| ≤ 1`.  For larger `D` there is
`TransportRule.abs_gaugeFixingWeight_sub_le_of_transport_equiv`. -/
theorem abs_stageGaugeFixing_sub_le
    (e : ℓ.stageGaugeSites P X i hi ≃ ℓ'.stageGaugeSites P' X' j hj)
    (h : ∀ z, q.𝔱.transport j (hj.trans_le ℓ'.ord_le) (W j) (e z) =
      p.𝔱.transport i (hi.trans_le ℓ.ord_le) (V i) z)
    (hεq : (q.ε j).toReal = (p.ε i).toReal) (hε : 0 < (p.ε i).toReal) {D : ℝ}
    (hD : D = (#(ℓ.stageGaugeSites P X i hi) : ℝ) * (p.ε i).toReal ^ 2 *
      |1 / q.g j ^ 2 - 1 / p.g i ^ 2|)
    (hD₁ : D ≤ 1) :
    |ℓ'.stageGaugeFixing P' X' q j hj W - ℓ.stageGaugeFixing P X p i hi V| ≤
      2 * D * ℓ.stageGaugeFixing P X p i hi V := by
  rw [stageGaugeFixing, stageGaugeFixing, hεq]
  exact TransportRule.abs_gaugeFixingWeight_sub_le_two_mul_of_transport_equiv e h _ _ hε hD hD₁

end Label

end CoreLean.WilsonLoop
