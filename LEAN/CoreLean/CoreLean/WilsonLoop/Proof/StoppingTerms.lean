module

public import CoreLean.WilsonLoop.Core.TermExpansion
public import CoreLean.WilsonLoop.Proof.StoppingEstimates
public import CoreLean.WilsonLoop.Proof.HistoryVolume

/-!
# The labelled terms at the stopping step: the identity, the term bound, the large-field weight

[WL] §8 stops the induction at the step `K' = K - j_q`.  There the density `ϱ_{K'}` is a sum over
its *labelled terms* `ℓ` (`sec:identity`): positive measures on the variables of `ℓ`, of total mass
`Z_ℓ` (`eq:term-integral`), with the term expectations `⟨·⟩_ℓ` (`eq:term-expectation`), a term `ℓ₀`
without large fields, and for each term the set `Z(ℓ)` of the components of its large-field region
at the step `K'`, empty exactly for `ℓ₀`.  On each term the dressed loop of the step `K'` divided by
the normalisation is a function `Ŵ_ℓ` of the variables of the term, on `ℓ₀` of the form
`e^{E_const,K'} [∏ᵢ f^{(i)}_{K'} + ∑_{𝔅 ≠ ∅} Q_{K'}(𝔅) w_{K'}(𝔅)]`, and `thm:stopping-identity`
writes the renormalised expectation as `W_K(𝒞) = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`.  Three estimates bound the terms:

* `lem:term-bound`: `|Ŵ_ℓ| ≤ e^{B_E + I_*} ∏_{X ∈ Z(ℓ)} ω_A(X)` on the support of the term, with
  the weights `ω_A(X) = e^{C_w P(X)}` of `eq:attached-weight` (`C_w = C_fam + 1`), which bound the
  costs of the history (`eq:carry-product`, `eq:attached-condition`), and on `ℓ₀` the sum
  over the nonempty families is at most `e^{I_*} - 1`; the constant `E_const,K'` is at most `B_E`
  (`def:dressed-loop`(iv), `cor:remainder-sum`);
* `prop:large-field-weight`: `Z_{ℓ₀} > 0` and `∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_X ω(X) ≤ δ_LF Z_{ℓ₀}` for every
  choice of numbers `1 ≤ ω(X) ≤ e^{B_h P(X)}`, for a fixed `B_h ≥ C_P`;
* the bound of the leading words on `ℓ₀`, `|∏ᵢ f^{(i)}_{K'} - 1| ≤ ∑ᵢ y(Cᵢ)` (the proof of
  `prop:nonvanishing`, from `lem:flat-holonomy` at the background of `cor:background-stopping`).

This file states these for an expansion into terms (`TermExpansion`) and proves what [WL] reads off
from them: the convex combination with its bounds (`StoppingCombination`; the proof of
`thm:uniform-bound`) and the lower bound `eq:trivial-term-from-below` of the term `ℓ₀`.  The
estimates of a construction of [WL] with the labelled terms of its run
(`ZeroCouplingSetting.WLConstruction.StoppingTermEstimates`) are in
`Proof/StoppingTermEstimates.lean`.

## Main definitions

* `CoreLean.WilsonLoop.StoppingTerms W L K'`: the labelled terms at the stopping step `K'` of a
  number `W`, for the blocking factor `L`, with their labels, the normalised dressed loops and
  the identity `W = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ` ([WL] `thm:stopping-identity`).
* `StoppingTerms.Component`, `StoppingTerms.historyVolume`, `StoppingTerms.attachedWeight`: the
  components `Z(ℓ)` of the labels and their history volumes and weights ([WL]
  `eq:history-quantities`, `eq:attached-weight`).
* `StoppingTerms.TermBound`: [WL] `lem:term-bound`.
* `StoppingTerms.LargeFieldWeight`: [WL] `prop:large-field-weight`.
* `StoppingTerms.LeadingWordBound`: the bound of the leading words on `ℓ₀` (proof of
  [WL] `prop:nonvanishing`).
* `StoppingTerms.totalMass`, `StoppingTerms.numerator`: the mass `Z = ∑_ℓ Z_ℓ` and the numerator
  `N = ∑_ℓ Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms ([WL] `sec:large-field-comparison`).
* `StoppingTerms.oldComponentFactor`: the factor of the two bounds of [WL] `lem:old-component`.
* `StoppingTerms.castNumber`, `StoppingTerms.castStep`: the same terms for an equal number and an
  equal step.
* `CoreLean.WilsonLoop.LargeFieldConstants`: the constants `C_P`, `C_w`, `B_h` of the large-field
  weights with their inequalities ([WL] `eq:attached-weight`, `app:constants`), shared by the
  estimates at the stopping step and the bounds on two runs.

## Main statements

* `StoppingTerms.one_le_attachedWeight`, `StoppingTerms.attachedWeight_le_exp_mul`:
  `1 ≤ ω_A(X) ≤ e^{B_h P(X)}` for `0 ≤ C_w ≤ B_h` (the statement of [WL] `lem:term-bound`).
* `StoppingTerms.toStoppingCombination`: the terms with the bounds of `lem:term-bound` and
  `prop:large-field-weight` give a `StoppingCombination`.
* `StoppingTerms.le_norm_value_trivialTerm`: **[WL] `eq:trivial-term-from-below`**.
* `StoppingTerms.norm_le`: **[WL] `thm:uniform-bound`** for the terms, and
  `StoppingTerms.eq_numerator_div`: `W = N / Z` (`sec:large-field-comparison`).
* `StoppingTerms.LargeFieldWeight.summable_and_tsum_indicator_le`,
  `StoppingTerms.summable_and_tsum_indicator_norm_le`: **[WL] `lem:old-component`**
  (`eq:old-component`), the first with general weights.

## Implementation notes

* The structure does not tie the expansion to `ϱ_{K'}`: the labelled terms are data, as the
  presentation of `StoppingCombination` is.  The labelled terms of the run of a history are one
  instance (`TubeSetting.stoppingTerms`), and the estimates of a construction of [WL] are stated for
  them (`ZeroCouplingSetting.WLConstruction.StoppingTermEstimates`).  The labels of the terms are
  data of the structure, but the components `Z(ℓ)`, their history volumes `P(X)` and their weights
  `ω_A(X) = e^{C_w P(X)}` are *defined* from them (`Proof/HistoryVolume.lean`), so that
  `P(X) ≥ L⁴ M⁴ > 0` on every component.
  For an odd `L ≥ 3` a presentation by one term still exists for every number (see
  `StoppingTerms`; for other `L` there is no cube system of blocking factor `L`), so that the
  structure alone says, up to the phase of `ℓ₀`, no more than `StoppingCombination`.  What the
  structure adds to `StoppingCombination` is the form of the source: the term values are
  expectations of functions of the variables of the terms, the bounds are bounds of these functions
  on the supports of the terms, the weights of `prop:large-field-weight` are products over the
  components of the labels with their history volumes, and the lower bound of `ℓ₀` is derived from
  the form of its dressed loop.
* "On the support of the term" is read as: at the variables at which the integrand of the term
  (the indicators times the exponential of the effective action) does not vanish.
* `prop:large-field-weight` asks the numbers `ω(X)` to depend on `X` and its history only.  Since
  the sum is monotone in the `ω(X)`, the bound for arbitrary numbers `1 ≤ ω(X) ≤ e^{B_h P(X)}`
  is the bound at `ω(X) = e^{B_h P(X)}`, which is of that kind; `LargeFieldWeight` quantifies over
  all of them.
* **The attached weights.**  [WL] `eq:attached-weight` takes `ω_A(X) = e^{C_w P(X)}` with
  `C_w = C_fam + 1`: the attached sum costs at most `C_fam P(X)` (`eq:carry-product`), and the
  local scalar terms at most `C_□ Λ_* M R_n τ̂_n²` per block of side `M R_n`, which is at most
  `L⁴ (M R_n)⁴` by `eq:attached-condition`, hence at most `P(X)` in all.  This step, from costs
  `C_{A,n} ≤ w L⁴ (M R_n)⁴` per cube of side `M R_n` to the exponent `w P(X)`, is
  `Label.attachedExponent_le_mul_historyVolume`; the proof of `eq:term-bound` for `ℓ ≠ ℓ₀` uses it
  on the whole region of large fields, with the total history volume `V = Σ_X P(X)`
  (`DressedLoopForm.IsDressed.re_exponent_le_add_mul_historyVolume`).  `prop:large-field-weight`
  is used with the larger coefficient `B_h ≥ C_w` (`StoppingTerms.attachedWeight_le_exp_mul`), and
  `lem:old-component` with `C_P ≤ B_h` and `C_P + C_w ≤ B_h + 1`, which the source's
  `B_h - C_w ≥ C_P` implies.

## References

* [WL] `sec:identity`: `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`;
  `sec:large-field-weight`: `eq:history-quantities`, `prop:large-field-weight`;
  `sec:uniform-bound`: `eq:attached-weight`, `lem:term-bound`, `thm:uniform-bound`;
  `sec:nonvanishing`: `lem:flat-holonomy`, `eq:trivial-term-from-below`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

/-! ### Bounds on the support of a term -/

namespace ExpansionTerm

variable {V : Type*} [MeasurableSpace V] {t : ExpansionTerm V}

/-- A property of the variables at which the integrand of a term does not vanish holds almost
everywhere with respect to the measure `F τ` of the term. -/
theorem ae_weighted_of_integrand_ne_zero {p : t.Field → Prop}
    (h : ∀ x, t.integrand x ≠ 0 → p x) : ∀ᵐ x ∂t.weighted, p x := by
  rw [weighted, ae_withDensity_iff (by fun_prop)]
  refine Filter.Eventually.of_forall fun x hx ↦ h x fun h0 ↦ hx ?_
  simp [posPart, h0]

/-- **The expectation of a function close to a constant**: `‖⟨G⟩_ℓ - c‖ ≤ r` if `‖G - c‖ ≤ r`
almost everywhere with respect to `F τ`, for a measurable `G` on a term of positive finite mass. -/
theorem norm_expect_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h0 : t.mass ≠ 0) (h : t.mass ≠ ∞) {G : t.Field → E} (hG : AEStronglyMeasurable G t.weighted)
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hGc : ∀ᵐ x ∂t.weighted, ‖G x - c‖ ≤ r) :
    ‖t.expect G - c‖ ≤ r := by
  have := t.isFiniteMeasure_weighted h
  have hint : Integrable (fun x ↦ G x - c) t.weighted :=
    (integrable_const r).mono' (hG.sub aestronglyMeasurable_const) hGc
  have hsplit : G = (fun x ↦ G x - c) + fun _ ↦ c := by
    ext x
    simp
  rw [hsplit, t.expect_add _ _ hint (integrable_const c), t.expect_const h0 h, add_sub_cancel_right]
  exact t.norm_expect_le h hr hGc

end ExpansionTerm

/-! ### The labelled terms at the stopping step -/

/-- **The labelled terms at the stopping step** ([WL] `sec:identity`, `thm:stopping-identity`) of
a number `W` (the renormalised expectation `W_K(𝒞)`): an expansion into terms on the space `G^𝓑`
of the block fields on the positive bonds of `𝕋_{j_q}` (the labelled terms `ℓ` of `ϱ_{K'}`,
`eq:density-expansion`, with their integrals `Z_ℓ`, `eq:term-integral`, and expectations,
`eq:term-expectation`), the labels of the terms at the step `K'` (Core `def:label`), the term `ℓ₀`
without large fields, and the normalised dressed loops `Ŵ_ℓ` (`def:dressed-loop` divided by
`∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`), with the form of `Ŵ_{ℓ₀}` and the identity `W = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`
(`eq:stopping-identity`).  The components `Z(ℓ)` of the
large-field regions (`StoppingTerms.Component`), their history volumes `P(X)`
(`eq:history-quantities`, `StoppingTerms.historyVolume`) and their weights `ω_A(X)`
(`eq:attached-weight`, `StoppingTerms.attachedWeight`) are defined from the labels.

The Lean does not pin the terms down: they are existential, not tied to `ϱ_{K'}`, and their labels
(confined, as those of the construction are) and the grids of the scales are data, to be tied to
the construction together with the densities (module docstring).  Of the grids only the blocking
factor `L` is pinned; the exponents of `M`, `M₂`, `R_n` and of the torus are existential (ledger
debt #1556).  In particular, for an odd `L ≥ 3` (the blocking factors of the cube systems,
`Scales.odd_L`, `Scales.three_le_L`; for other `L` there are no `StoppingTerms`), every number `W`
has a presentation by one term: one Dirac term, whose
label is `Label.top` (`Ω_n = Λ_n = 𝕋` for `n ≤ K'`, no components), and `Ŵ_{ℓ₀}` the constant
`W` with `E_const = 0`, leading word `W` and family sum `0`.  With it, `TermBound B I` says
`|W| ≤ e^{B + I}` (for `B, I ≥ 0`) and `LeadingWordBound y` says `|W - 1| ≤ y`.  So the content
of these estimates for arbitrary `StoppingTerms` beyond `StoppingEstimates` is only the phase that
`LeadingWordBound` carries: `e^{-E_const} Ŵ_{ℓ₀}` is close to `1`, not only `|Ŵ_{ℓ₀}|` bounded
below.  The estimates of a construction of [WL]
(`ZeroCouplingSetting.WLConstruction.StoppingTermEstimates`) are stated for the labelled terms of
its run, `TubeSetting.stoppingTerms`, with the run's grids and labels. -/
structure StoppingTerms (W : ℂ) (L K' : ℕ) where
  /-- The space `G^𝓑` of the block fields on the positive bonds of `𝕋_{j_q}`. -/
  Space : Type
  [measurableSpace : MeasurableSpace Space]
  /-- The labelled terms of `ϱ_{K'}` ([WL] `eq:density-expansion` at `k = K'`). -/
  expansion : TermExpansion.{0, 0, 0} Space
  /-- The term `ℓ₀` whose large-field region `Z_{K'}` is empty. -/
  trivialTerm : expansion.Index
  /-- The grids of the scales `n ≤ K'` of the run (the cube system of the Core, with `K' ≤ k`). -/
  cubeSystem : CubeSystem
  /-- The blocking factor of the grids is that of the run. -/
  cubeSystem_L : cubeSystem.L = L
  /-- The label of a term at the step `K'`: its sequences of domains `Ω_n`, `Λ_n`, `S_n`, `n ≤ K'`,
  with its relic regions (Core `def:label`); the regions of large fields `Z_n = Λ_nᶜ` give the
  components `Z(ℓ)` and their histories. -/
  label : expansion.Index → Label cubeSystem K'
  /-- The term `ℓ₀` is the one whose large-field region `Z_{K'}` is empty ([WL] `sec:identity`). -/
  Z_eq_empty_iff : ∀ ℓ, (label ℓ).Z K' = ∅ ↔ ℓ = trivialTerm
  /-- The labels have confined relic regions (Core, the paragraphs after `def:label`): the labels
  of the construction do, since the steps and the operations keep the relic regions confined (Core
  `lem:relic-reach`(i); `Label.step_confinedRelics`, `Label.rLabel_confinedRelics`). -/
  confined : ∀ ℓ, (label ℓ).ConfinedRelics
  /-- The normalised dressed loop `Ŵ_ℓ` of the step `K'` on the term `ℓ`, a function of the
  variables of the term ([WL] `thm:stopping-identity`). -/
  dressedLoop : ∀ ℓ, (expansion.term ℓ).Field → ℂ
  measurable_dressedLoop : ∀ ℓ, Measurable (dressedLoop ℓ)
  /-- The constant `E_const,K'` of the dressed loops, the exponent `𝓔_{K'}(ℓ₀)` on `ℓ₀`. -/
  loopConstant : ℂ
  /-- The leading words `∏ᵢ f^{(i)}_{K'}` on `ℓ₀`. -/
  leadingWord : (expansion.term trivialTerm).Field → ℂ
  /-- The sum `∑_{𝔅 ≠ ∅} Q_{K'}(𝔅) w_{K'}(𝔅)` over the nonempty families on `ℓ₀`. -/
  familySum : (expansion.term trivialTerm).Field → ℂ
  /-- Every term is a positive measure ([WL] `thm:densities`(i), the proof of
  `thm:stopping-identity`). -/
  isPositive : expansion.IsPositive
  /-- The total mass `∑_ℓ Z_ℓ = Z_K` is finite. -/
  totalMass_ne_top : expansion.totalMass ≠ ∞
  /-- **The identity at the stopping scale** ([WL] `eq:stopping-identity`):
  `W = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`, the terms with `Z_ℓ = 0` having weight `0`. -/
  eq_tsum : W = ∑' ℓ, expansion.weight ℓ • (expansion.term ℓ).expect (dressedLoop ℓ)
  /-- The dressed loop on `ℓ₀` ([WL] `eq:stopping-identity`, with `𝓔_{K'}(ℓ₀) = E_const,K'`):
  `Ŵ_{ℓ₀} = e^{E_const,K'} [∏ᵢ f^{(i)}_{K'} + ∑_{𝔅 ≠ ∅} Q_{K'}(𝔅) w_{K'}(𝔅)]` on the support of
  the term. -/
  dressedLoop_trivialTerm : ∀ x, (expansion.term trivialTerm).integrand x ≠ 0 →
    dressedLoop trivialTerm x = Complex.exp loopConstant * (leadingWord x + familySum x)

namespace StoppingTerms

attribute [instance] measurableSpace

variable {W : ℂ} {L K' : ℕ} (T : StoppingTerms W L K')

/-- The components `Z(ℓ)` of the large-field region of a term at the step `K'`
(`Label.largeComponents`), unions of cubes of `π_{K'}`. -/
def Component (ℓ : T.expansion.Index) : Type :=
  (T.label ℓ).largeComponents

instance (ℓ : T.expansion.Index) : Fintype (T.Component ℓ) :=
  inferInstanceAs (Fintype (T.label ℓ).largeComponents)

variable {T} in
/-- The fine sites of a component, a nonempty union of cubes of `π_{K'}`. -/
def Component.sites {ℓ : T.expansion.Index} (X : T.Component ℓ) :
    Finset (Site T.cubeSystem.size) :=
  (T.cubeSystem.pi K' (T.label ℓ).ord_le).unionSites X.1

/-- The history volume `P(X) = ∑_{n ≤ K'} L⁴ |Z_n ∩ X|_n` of a component ([WL]
`eq:history-quantities`, `Label.historyVolume`).

This is the volume read from the label of the term. It is at most the volume of [WL], which
continues through the components of the second class (`Label.historyVolume`), so that for a term
with such a component the bound of the masses (`prop:large-field-weight`) asks less than [WL] and
the bound of the loop (`lem:term-bound`, `StoppingTerms.LargeFieldTermBound`) asks more. -/
def historyVolume (ℓ : T.expansion.Index) (X : T.Component ℓ) : ℝ :=
  (T.label ℓ).historyVolume X.sites

/-- `P(X) ≥ 0`: it is a weighted count of points. -/
theorem historyVolume_nonneg (ℓ : T.expansion.Index) (X : T.Component ℓ) :
    0 ≤ T.historyVolume ℓ X :=
  Nat.cast_nonneg _

/-- **The weight `ω_A(X) = e^{C_w P(X)}` of a component** ([WL] `eq:attached-weight`), for the
constant `C_w`, which bounds the costs of its history. -/
def attachedWeight (Cw : ℝ) (ℓ : T.expansion.Index) (X : T.Component ℓ) : ℝ :=
  Real.exp (Cw * T.historyVolume ℓ X)

/-- `ω_A(X) ≥ 1` for `C_w ≥ 0` ([WL], the end of the proof of `lem:term-bound`). -/
theorem one_le_attachedWeight {Cw : ℝ} (hCw : 0 ≤ Cw) (ℓ : T.expansion.Index)
    (X : T.Component ℓ) : 1 ≤ T.attachedWeight Cw ℓ X :=
  Real.one_le_exp (mul_nonneg hCw (T.historyVolume_nonneg ℓ X))

/-- `ω_A(X) ≤ e^{B_h P(X)}` for `B_h ≥ C_w`: the bound in the statement of [WL]
`lem:term-bound`. -/
theorem attachedWeight_le_exp_mul {Cw Bh : ℝ} (hCw : Cw ≤ Bh) (ℓ : T.expansion.Index)
    (X : T.Component ℓ) : T.attachedWeight Cw ℓ X ≤ Real.exp (Bh * T.historyVolume ℓ X) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCw (T.historyVolume_nonneg ℓ X))

/-- `Z(ℓ) = ∅` if and only if `ℓ = ℓ₀` ([WL] `sec:identity`). -/
theorem isEmpty_component_iff (ℓ : T.expansion.Index) :
    IsEmpty (T.Component ℓ) ↔ ℓ = T.trivialTerm := by
  rw [← T.Z_eq_empty_iff, ← Label.largeComponents_eq_empty_iff, Component,
    Finset.isEmpty_coe_sort]

/-- **A component born at the latest at the scale `j` has history volume at least `K' + 1 - j`**
([WL] `cor:unmatched-old`, `Label.sub_le_historyVolume_of_birthScale_le`): it meets the regions of
large fields at all the scales from its birth to the step `K'`. -/
theorem sub_le_historyVolume_of_birthScale_le {ℓ : T.expansion.Index} (X : T.Component ℓ)
    {j : ℕ} (hj : (T.label ℓ).birthScale X.sites ≤ j) :
    ((K' + 1 - j : ℕ) : ℝ) ≤ T.historyVolume ℓ X :=
  Nat.cast_le.2 (Label.sub_le_historyVolume_of_birthScale_le X.2 hj)

/-- **A term which is not young at the scale `j` has a component of history volume at least
`K' + 2 - j`** ([WL] `cor:unmatched-old`, `Label.exists_add_two_le_historyVolume`). -/
theorem exists_le_historyVolume_of_not_isYoung {ℓ : T.expansion.Index} {j : ℕ}
    (h : ¬ (T.label ℓ).IsYoung j) : ∃ X, ((K' + 2 - j : ℕ) : ℝ) ≤ T.historyVolume ℓ X :=
  let ⟨Y, hY, hle⟩ := Label.exists_add_two_le_historyVolume h
  ⟨⟨Y, hY⟩, Nat.cast_le.2 hle⟩

/-- The term `ℓ₀` has no components. -/
instance isEmpty_component_trivialTerm : IsEmpty (T.Component T.trivialTerm) :=
  (T.isEmpty_component_iff _).2 rfl

/-- The integral `Z_ℓ` of a term, as a real number. -/
abbrev mass (ℓ : T.expansion.Index) : ℝ := (T.expansion.mass ℓ).toReal

/-- The value `⟨Ŵ_ℓ⟩_ℓ` of a term. -/
abbrev value (ℓ : T.expansion.Index) : ℂ := (T.expansion.term ℓ).expect (T.dressedLoop ℓ)

/-- **[WL] `lem:term-bound`**, with the constants `B = B_E(𝒞)`, `I = I_*(𝒞)` and the constant
`C_w ≥ 0` of the attached weights `ω_A(X) = e^{C_w P(X)}` (`eq:attached-weight`): on the support of
every term `|Ŵ_ℓ| ≤ e^{B + I} ∏_{X ∈ Z(ℓ)} ω_A(X)` (`eq:term-bound`), on the support of `ℓ₀` the sum
over the nonempty families is at most `e^{I} - 1`; and the constant of the dressed loops is at most
`B` (`def:dressed-loop`(iv) with `cor:remainder-sum`, used in the proof).

The conclusion `1 ≤ ω_A(X) ≤ e^{B_h P(X)}` of [WL] is `one_le_attachedWeight` and
`attachedWeight_le_exp_mul` (for `C_w ≤ B_h`). The proof uses [WL] `eq:attached-condition`,
`C_□ Λ_* M R_n τ̂_n² ≤ L⁴ (M R_n)⁴`, with `C_□` a fixed multiple of `C_lt`. This holds for
small `γ_q` and bounds the contribution of local scalar terms on `ℓ ≠ ℓ₀` by `e^{P(X)}`
per component. This gives the `1` in `C_w = C_fam + 1`, with `C_fam` from `eq:carry-product`.
The condition enters the proof only. -/
structure TermBound (B I Cw : ℝ) : Prop where
  /-- `|E_const,K'| ≤ B_E(𝒞)` ([WL] `def:dressed-loop`(iv), `cor:remainder-sum`). -/
  norm_loopConstant_le : ‖T.loopConstant‖ ≤ B
  /-- [WL] `eq:term-bound`. -/
  norm_dressedLoop_le : ∀ ℓ x, (T.expansion.term ℓ).integrand x ≠ 0 →
    ‖T.dressedLoop ℓ x‖ ≤ Real.exp (B + I) * ∏ X, T.attachedWeight Cw ℓ X
  /-- The sum over the nonempty families on `ℓ₀` is at most `e^{I_*(𝒞)} - 1`. -/
  norm_familySum_le : ∀ x, (T.expansion.term T.trivialTerm).integrand x ≠ 0 →
    ‖T.familySum x‖ ≤ Real.exp I - 1
  /-- `C_w ≥ 0` ([WL] `eq:attached-weight`: `C_w = C_fam + 1`). -/
  weightConstant_nonneg : 0 ≤ Cw

/-- **[WL] `prop:large-field-weight`**, with the constants `B_h` and `δ = δ_LF`: `Z_{ℓ₀} > 0`, and
for every choice of numbers `1 ≤ ω(X) ≤ e^{B_h P(X)}`, one for each component of each term,
`∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_{X ∈ Z(ℓ)} ω(X) ≤ δ Z_{ℓ₀}` (`eq:large-field-weight`), the sum converging.
[WL] states it for a fixed `B_h ≥ C_P` ("for a fixed `B_h ≥ C_P` we may give the history this
larger coefficient by decreasing `γ_q`"). -/
structure LargeFieldWeight (Bh δ : ℝ) : Prop where
  /-- `Z_{ℓ₀} > 0`. -/
  mass_trivialTerm_ne_zero : T.expansion.mass T.trivialTerm ≠ 0
  /-- [WL] `eq:large-field-weight`. -/
  summable_and_tsum_le : ∀ ω : ∀ ℓ, T.Component ℓ → ℝ, (∀ ℓ X, 1 ≤ ω ℓ X) →
    (∀ ℓ X, ω ℓ X ≤ Real.exp (Bh * T.historyVolume ℓ X)) →
    Summable (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ∧
      ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
        (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤ δ * T.mass T.trivialTerm

/-! ### The bounds with the volumes of other histories

[WL] counts the history volume `P(X)` of a component through the relics of the second class
(`eq:history-quantities`), which the label of the term does not show (`historyVolume`).  The
bounds of `lem:term-bound` and `prop:large-field-weight` are stated here for any volumes
`P : ∀ ℓ, T.Component ℓ → ℕ` of the components: the volumes read from the labels are one case
(`termBoundWith_iff`, `largeFieldWeightWith_iff`), the volumes of a history of the components
another (`StoppingTerms.ComponentHistory`, `Proof/ComponentHistory.lean`). -/

/-- **[WL] `lem:term-bound` with the volumes `P`** of the components: `TermBound` with the attached
weights `ω_A(X) = e^{C_w P(X)}` (`eq:attached-weight`). -/
structure TermBoundWith (P : ∀ ℓ, T.Component ℓ → ℕ) (B I Cw : ℝ) : Prop where
  /-- `|E_const,K'| ≤ B_E(𝒞)` ([WL] `def:dressed-loop`(iv), `cor:remainder-sum`). -/
  norm_loopConstant_le : ‖T.loopConstant‖ ≤ B
  /-- [WL] `eq:term-bound`. -/
  norm_dressedLoop_le : ∀ ℓ x, (T.expansion.term ℓ).integrand x ≠ 0 →
    ‖T.dressedLoop ℓ x‖ ≤ Real.exp (B + I) * ∏ X, Real.exp (Cw * P ℓ X)
  /-- The sum over the nonempty families on `ℓ₀` is at most `e^{I_*(𝒞)} - 1`. -/
  norm_familySum_le : ∀ x, (T.expansion.term T.trivialTerm).integrand x ≠ 0 →
    ‖T.familySum x‖ ≤ Real.exp I - 1
  /-- `C_w ≥ 0` ([WL] `eq:attached-weight`: `C_w = C_fam + 1`). -/
  weightConstant_nonneg : 0 ≤ Cw

/-- **[WL] `prop:large-field-weight` with the volumes `P`** of the components: `Z_{ℓ₀} > 0`, and
`∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_X ω(X) ≤ δ Z_{ℓ₀}` for all numbers `1 ≤ ω(X) ≤ e^{B_h P(X)}`. -/
structure LargeFieldWeightWith (P : ∀ ℓ, T.Component ℓ → ℕ) (Bh δ : ℝ) : Prop where
  /-- `Z_{ℓ₀} > 0`. -/
  mass_trivialTerm_ne_zero : T.expansion.mass T.trivialTerm ≠ 0
  /-- [WL] `eq:large-field-weight`. -/
  summable_and_tsum_le : ∀ ω : ∀ ℓ, T.Component ℓ → ℝ, (∀ ℓ X, 1 ≤ ω ℓ X) →
    (∀ ℓ X, ω ℓ X ≤ Real.exp (Bh * P ℓ X)) →
    Summable (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ∧
      ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
        (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤ δ * T.mass T.trivialTerm

variable {T} in
/-- `lem:term-bound` with the volumes read from the labels is `TermBound`. -/
theorem termBoundWith_iff {B I Cw : ℝ} :
    T.TermBoundWith (fun ℓ X ↦ (T.label ℓ).historyVolume X.sites) B I Cw ↔ T.TermBound B I Cw :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

variable {T} in
/-- `prop:large-field-weight` with the volumes read from the labels is `LargeFieldWeight`. -/
theorem largeFieldWeightWith_iff {Bh δ : ℝ} :
    T.LargeFieldWeightWith (fun ℓ X ↦ (T.label ℓ).historyVolume X.sites) Bh δ ↔
      T.LargeFieldWeight Bh δ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable {T} in
/-- **The bound of the terms with larger volumes**: `lem:term-bound` with the volumes `P` gives it
with volumes `Q ≥ P`, the attached weights `e^{C_w P(X)}` increasing with the volumes. -/
theorem TermBoundWith.mono {P Q : ∀ ℓ, T.Component ℓ → ℕ} {B I Cw : ℝ}
    (h : T.TermBoundWith P B I Cw) (hPQ : ∀ ℓ X, P ℓ X ≤ Q ℓ X) : T.TermBoundWith Q B I Cw where
  norm_loopConstant_le := h.norm_loopConstant_le
  norm_dressedLoop_le ℓ x hx := (h.norm_dressedLoop_le ℓ x hx).trans <| by
    have := h.weightConstant_nonneg
    gcongr with X
    exact hPQ ℓ X
  norm_familySum_le := h.norm_familySum_le
  weightConstant_nonneg := h.weightConstant_nonneg

/-- **The bound of the leading words on `ℓ₀`** (the proof of [WL] `prop:nonvanishing`):
`|∏ᵢ f^{(i)}_{K'} - 1| ≤ y` on the support of `ℓ₀`.  In [WL] `y = ∑ᵢ y(Cᵢ)`
(`eq:flat-loop-constant`), from `lem:flat-holonomy` at the background, whose plaquettes are nearly
flat on the support of `ℓ₀` (`cor:background-stopping`). -/
def LeadingWordBound (y : ℝ) : Prop :=
  ∀ x, (T.expansion.term T.trivialTerm).integrand x ≠ 0 → ‖T.leadingWord x - 1‖ ≤ y

variable {T}

theorem mass_nonneg (ℓ : T.expansion.Index) : 0 ≤ T.mass ℓ :=
  ENNReal.toReal_nonneg

theorem LargeFieldWeightWith.mass_trivialTerm_pos {P : ∀ ℓ, T.Component ℓ → ℕ} {Bh δ : ℝ}
    (h : T.LargeFieldWeightWith P Bh δ) : 0 < T.mass T.trivialTerm :=
  ENNReal.toReal_pos h.mass_trivialTerm_ne_zero (T.expansion.mass_ne_top T.totalMass_ne_top _)

theorem LargeFieldWeight.mass_trivialTerm_pos {Bh δ : ℝ} (h : T.LargeFieldWeight Bh δ) :
    0 < T.mass T.trivialTerm :=
  (largeFieldWeightWith_iff.2 h).mass_trivialTerm_pos

/-- The product of the weights `ω_A(X)` over the components of `ℓ₀` is `1`. -/
@[simp]
theorem prod_attachedWeight_trivialTerm {Cw : ℝ} :
    ∏ X, T.attachedWeight Cw T.trivialTerm X = 1 := by
  simp [Finset.univ_eq_empty]

/-- The value bound of [WL] `lem:term-bound`: `|⟨Ŵ_ℓ⟩_ℓ| ≤ e^{B + I} ∏_X ω_A(X)`, the bound
`eq:term-bound` integrated against the term. -/
theorem TermBoundWith.norm_value_le {P : ∀ ℓ, T.Component ℓ → ℕ} {B I Cw : ℝ}
    (hT : T.TermBoundWith P B I Cw) (ℓ : T.expansion.Index) :
    ‖T.value ℓ‖ ≤ Real.exp (B + I) * ∏ X, Real.exp (Cw * P ℓ X) :=
  (T.expansion.term ℓ).norm_expect_le (T.expansion.mass_ne_top T.totalMass_ne_top ℓ)
    (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    (ExpansionTerm.ae_weighted_of_integrand_ne_zero (hT.norm_dressedLoop_le ℓ))

/-- The value bound of [WL] `lem:term-bound`: `|⟨Ŵ_ℓ⟩_ℓ| ≤ e^{B + I} ∏_X ω_A(X)`, the bound
`eq:term-bound` integrated against the term. -/
theorem TermBound.norm_value_le {B I Cw : ℝ} (hT : T.TermBound B I Cw)
    (ℓ : T.expansion.Index) :
    ‖T.value ℓ‖ ≤ Real.exp (B + I) * ∏ X, T.attachedWeight Cw ℓ X :=
  (termBoundWith_iff.2 hT).norm_value_le ℓ

/-- **The convex combination of [WL] `thm:stopping-identity`** with the bounds of `lem:term-bound`
and `prop:large-field-weight`: the masses `Z_ℓ`, the costs `∏_{X ∈ Z(ℓ)} ω_A(X)` and the values
`⟨Ŵ_ℓ⟩_ℓ` of the terms, with `A = e^{B + I}` and `δ = δ_LF`.  The value bound is the bound of
`eq:term-bound` integrated against the term (the proof of `thm:uniform-bound`), and the weight of
the large-field terms is `eq:large-field-weight` at `ω = ω_A`, admissible for `B_h ≥ C_w`. -/
def toStoppingCombination {B I Cw Bh δ : ℝ} (hT : T.TermBound B I Cw)
    (hLF : T.LargeFieldWeight Bh δ) (hCw : Cw ≤ Bh) :
    StoppingCombination W (Real.exp (B + I)) δ where
  Index := T.expansion.Index
  mass := T.mass
  cost ℓ := ∏ X, T.attachedWeight Cw ℓ X
  value := T.value
  trivialTerm := T.trivialTerm
  mass_nonneg := mass_nonneg
  mass_trivialTerm_pos := hLF.mass_trivialTerm_pos
  one_le_cost ℓ := Finset.one_le_prod₀ fun X _ ↦
    T.one_le_attachedWeight hT.weightConstant_nonneg ℓ X
  cost_trivialTerm := prod_attachedWeight_trivialTerm
  summable_mass_mul_cost :=
    (hLF.summable_and_tsum_le _ (T.one_le_attachedWeight hT.weightConstant_nonneg)
      (T.attachedWeight_le_exp_mul hCw)).1
  eq_tsum := by
    refine T.eq_tsum.trans (tsum_congr fun ℓ ↦ ?_)
    rw [TermExpansion.weight, ← (T.expansion.hasSum_mass_toReal T.totalMass_ne_top).tsum_eq]
  norm_value_le ℓ _ := hT.norm_value_le ℓ
  tsum_mass_mul_cost_le :=
    (hLF.summable_and_tsum_le _ (T.one_le_attachedWeight hT.weightConstant_nonneg)
      (T.attachedWeight_le_exp_mul hCw)).2

/-- **[WL] `eq:trivial-term-from-below`**: if the constant of the dressed loops is at most `B`,
the sum over the nonempty families on `ℓ₀` at most `e^I - 1` (`lem:term-bound`), and the leading
words within `y` of `1` (`LeadingWordBound`), then
`|⟨Ŵ_{ℓ₀}⟩_{ℓ₀}| ≥ e^{-B} (2 - e^I - y)`, for `Z_{ℓ₀} > 0`. -/
theorem le_norm_value_trivialTerm {B I Cw y : ℝ} (hT : T.TermBound B I Cw)
    (hy : T.LeadingWordBound y) (h0 : T.expansion.mass T.trivialTerm ≠ 0) :
    Real.exp (-B) * (2 - Real.exp I - y) ≤ ‖T.value T.trivialTerm‖ := by
  set t := T.expansion.term T.trivialTerm
  have hfin : t.mass ≠ ∞ := T.expansion.mass_ne_top T.totalMass_ne_top _
  -- the dressed loop divided by `e^{E_const}` is within `y + e^I - 1` of `1`
  set G : t.Field → ℂ := fun x ↦ Complex.exp (-T.loopConstant) * T.dressedLoop T.trivialTerm x
  have hG : ∀ x, t.integrand x ≠ 0 → ‖G x - 1‖ ≤ y + (Real.exp I - 1) := fun x hx ↦ by
    have hx' : G x = T.leadingWord x + T.familySum x := by
      simp only [G, T.dressedLoop_trivialTerm x hx, ← mul_assoc, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hx', add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (hy x hx) (hT.norm_familySum_le x hx))
  have hc : 0 ≤ y + (Real.exp I - 1) := by
    obtain ⟨x, hx⟩ : ∃ x, t.integrand x ≠ 0 := by
      by_contra! h
      exact h0 (by simp [ExpansionTerm.mass, ExpansionTerm.posPart,
        show ∀ x, (T.expansion.term T.trivialTerm).integrand x = 0 from h])
    exact (norm_nonneg _).trans (hG x hx)
  have hGm : AEStronglyMeasurable G t.weighted :=
    (measurable_const.mul (T.measurable_dressedLoop _)).aestronglyMeasurable
  have hexp : ‖t.expect G - 1‖ ≤ y + (Real.exp I - 1) :=
    t.norm_expect_sub_le h0 hfin hGm hc (ExpansionTerm.ae_weighted_of_integrand_ne_zero hG)
  -- `⟨Ŵ_{ℓ₀}⟩ = e^{E_const} ⟨G⟩`, and `|e^{E_const}| ≥ e^{-B}`
  have hval : T.value T.trivialTerm = Complex.exp T.loopConstant * t.expect G :=
    calc T.value T.trivialTerm
        = Complex.exp T.loopConstant * (Complex.exp (-T.loopConstant) * T.value T.trivialTerm) := by
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp T.loopConstant * t.expect G := by
          congr 1
          simp only [value, ExpansionTerm.expect, G, integral_const_mul, Complex.real_smul]
          ring
  have hE : Real.exp (-B) ≤ ‖Complex.exp T.loopConstant‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (by linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans
      hT.norm_loopConstant_le)])
  have hlow : 2 - Real.exp I - y ≤ ‖t.expect G‖ := by
    have := norm_sub_norm_le (1 : ℂ) (t.expect G)
    rw [norm_one, norm_sub_rev] at this
    linarith
  rw [hval, norm_mul]
  rcases le_or_gt (2 - Real.exp I - y) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg).trans (by positivity)
  · exact mul_le_mul hE hlow hpos.le (norm_nonneg _)

/-! ### The mass and the numerator of a run -/

variable (T)

/-- The numerator `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of a term. -/
abbrev termNumerator (ℓ : T.expansion.Index) : ℂ := (T.mass ℓ : ℂ) * T.value ℓ

/-- The total mass `Z = ∑_ℓ Z_ℓ` of the terms ([WL] `sec:large-field-comparison`). -/
def totalMass : ℝ := ∑' ℓ, T.mass ℓ

/-- The numerator `N = ∑_ℓ Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms ([WL] `sec:large-field-comparison`). -/
def numerator : ℂ := ∑' ℓ, T.termNumerator ℓ

theorem hasSum_mass : HasSum T.mass T.totalMass :=
  (T.expansion.hasSum_mass_toReal T.totalMass_ne_top).summable.hasSum

/-- **`W = N / Z`** ([WL] `sec:large-field-comparison`), from the identity at the stopping scale.
-/
theorem eq_numerator_div : W = T.numerator / T.totalMass := by
  refine T.eq_tsum.trans ?_
  rw [numerator, ← tsum_div_const]
  refine tsum_congr fun ℓ ↦ ?_
  rw [TermExpansion.weight, Complex.real_smul, totalMass,
    ← (T.expansion.hasSum_mass_toReal T.totalMass_ne_top).tsum_eq]
  push_cast
  ring

variable {T}

theorem totalMass_nonneg : 0 ≤ T.totalMass :=
  tsum_nonneg mass_nonneg

/-- The masses of the terms are absolutely summable. -/
theorem summable_norm_mass : Summable fun ℓ ↦ ‖T.mass ℓ‖ :=
  T.hasSum_mass.summable.congr fun ℓ ↦ (Real.norm_of_nonneg (mass_nonneg ℓ)).symm

theorem mass_le_totalMass (ℓ : T.expansion.Index) : T.mass ℓ ≤ T.totalMass :=
  T.hasSum_mass.summable.le_tsum ℓ fun ℓ' _ ↦ mass_nonneg ℓ'

theorem LargeFieldWeight.totalMass_pos {Bh δ : ℝ} (h : T.LargeFieldWeight Bh δ) :
    0 < T.totalMass :=
  h.mass_trivialTerm_pos.trans_le (mass_le_totalMass _)

/-- The number `δ_LF` of `prop:large-field-weight` with the volumes `P` is nonnegative, for
`B_h ≥ 0`. -/
theorem LargeFieldWeightWith.nonneg {P : ∀ ℓ, T.Component ℓ → ℕ} {Bh δ : ℝ}
    (h : T.LargeFieldWeightWith P Bh δ) (hBh : 0 ≤ Bh) : 0 ≤ δ := by
  have hle := (h.summable_and_tsum_le (fun _ _ ↦ 1) (fun _ _ ↦ le_rfl) fun _ _ ↦
    Real.one_le_exp (mul_nonneg hBh (Nat.cast_nonneg _))).2
  have h0 : 0 ≤ ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
      (fun ℓ ↦ T.mass ℓ * ∏ _ : T.Component ℓ, (1 : ℝ)) ℓ :=
    tsum_nonneg fun ℓ ↦ Set.indicator_nonneg (fun ℓ _ ↦ by simp) ℓ
  exact nonneg_of_mul_nonneg_left (h0.trans hle) h.mass_trivialTerm_pos

/-- The number `δ_LF` of `prop:large-field-weight` is nonnegative, for `B_h ≥ 0`. -/
theorem LargeFieldWeight.nonneg {Bh δ : ℝ} (h : T.LargeFieldWeight Bh δ) (hBh : 0 ≤ Bh) :
    0 ≤ δ :=
  (largeFieldWeightWith_iff.2 h).nonneg hBh

/-- **[WL] `thm:uniform-bound`** for the labelled terms: `|W| ≤ e^{B + I} (1 + δ_LF)`, the
convex-combination bound (`eq:uniform-bound-split`) of the identity at the stopping scale with the
bounds of `lem:term-bound` and `prop:large-field-weight`. -/
theorem norm_le {B I Cw Bh δ : ℝ} (hT : T.TermBound B I Cw) (hLF : T.LargeFieldWeight Bh δ)
    (hCw : Cw ≤ Bh) : ‖W‖ ≤ Real.exp (B + I) * (1 + δ) := by
  have hω := hLF.summable_and_tsum_le _ (T.one_le_attachedWeight hT.weightConstant_nonneg)
    (T.attachedWeight_le_exp_mul hCw)
  rw [T.eq_tsum]
  exact T.expansion.norm_tsum_weight_smul_le
    (fun h ↦ hLF.mass_trivialTerm_ne_zero
      (nonpos_iff_eq_zero.1 ((le_tsum T.expansion.mass T.trivialTerm).trans_eq h)))
    T.totalMass_ne_top
    (Real.exp_pos _).le (hLF.nonneg (hT.weightConstant_nonneg.trans hCw))
    prod_attachedWeight_trivialTerm
    (fun ℓ _ ↦ hT.norm_value_le ℓ) hω.1 hω.2

/-- The numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms are absolutely summable ([WL] `lem:term-bound`,
`prop:large-field-weight`, with the volumes `P`). -/
theorem TermBoundWith.summable_norm_termNumerator {P : ∀ ℓ, T.Component ℓ → ℕ}
    {B I Cw Bh δ : ℝ} (hT : T.TermBoundWith P B I Cw) (hLF : T.LargeFieldWeightWith P Bh δ)
    (hCw : Cw ≤ Bh) : Summable fun ℓ ↦ ‖T.termNumerator ℓ‖ := by
  refine (((hLF.summable_and_tsum_le _
    (fun _ _ ↦ Real.one_le_exp (mul_nonneg hT.weightConstant_nonneg (Nat.cast_nonneg _)))
    (fun _ _ ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCw (Nat.cast_nonneg _)))).1).mul_left
      (Real.exp (B + I))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ℓ ↦ ?_
  rw [termNumerator, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mass_nonneg ℓ),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hT.norm_value_le ℓ) (mass_nonneg ℓ)

/-- The numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms are absolutely summable ([WL] `lem:term-bound`,
`prop:large-field-weight`). -/
theorem summable_norm_termNumerator {B I Cw Bh δ : ℝ} (hT : T.TermBound B I Cw)
    (hLF : T.LargeFieldWeight Bh δ) (hCw : Cw ≤ Bh) :
    Summable fun ℓ ↦ ‖T.termNumerator ℓ‖ :=
  (termBoundWith_iff.2 hT).summable_norm_termNumerator (largeFieldWeightWith_iff.2 hLF) hCw

/-- The numerator is at most `e^{B + I} (1 + δ_LF)` times the mass ([WL] `lem:term-bound`,
`prop:large-field-weight`): `N = Z W` and the bound of `thm:uniform-bound`. -/
theorem norm_numerator_le {B I Cw Bh δ : ℝ} (hT : T.TermBound B I Cw)
    (hLF : T.LargeFieldWeight Bh δ) (hCw : Cw ≤ Bh) :
    ‖T.numerator‖ ≤ Real.exp (B + I) * (1 + δ) * T.totalMass := by
  have hZ := hLF.totalMass_pos
  have hN : T.numerator = T.totalMass * W := by
    rw [mul_comm]
    exact (div_eq_iff (Complex.ofReal_ne_zero.2 hZ.ne')).1 T.eq_numerator_div.symm
  rw [hN, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (T.norm_le hT hLF hCw) hZ.le

/-- **The sums of [WL] `lem:old-component`**, with general weights and the volumes `P`: for weights
`1 ≤ ω(X) ≤ e^{(B_h - c) P(X)}` with `c ≥ 0` and a set `S` of terms other than `ℓ₀`, each with a
component of history volume at least `p`,
`∑_{ℓ ∈ S} Z_ℓ ∏_X ω(X) ≤ e^{-c p} δ_LF Z_{ℓ₀}`: raise the weight of one component of history
volume at least `p` of each term of `S` by `e^{c P(X)}` and apply `prop:large-field-weight`
(`eq:old-component-proof`). -/
theorem LargeFieldWeightWith.summable_and_tsum_indicator_le {P : ∀ ℓ, T.Component ℓ → ℕ}
    {Bh δ c p : ℝ} (hLF : T.LargeFieldWeightWith P Bh δ) (hc : 0 ≤ c)
    (ω : ∀ ℓ, T.Component ℓ → ℝ) (hω₁ : ∀ ℓ X, 1 ≤ ω ℓ X)
    (hω : ∀ ℓ X, ω ℓ X ≤ Real.exp ((Bh - c) * P ℓ X)) {S : Set T.expansion.Index}
    (hS₀ : T.trivialTerm ∉ S) (hS : ∀ ℓ ∈ S, ∃ X, p ≤ P ℓ X) :
    Summable (S.indicator fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤
        Real.exp (-(c * p)) * (δ * T.mass T.trivialTerm) := by
  classical
  -- the raised weights
  let raise : ∀ ℓ, T.Component ℓ → ℝ := fun ℓ X ↦
    if h : ℓ ∈ S then (if X = (hS ℓ h).choose then Real.exp (c * P ℓ X) else 1)
    else 1
  have hraise₁ : ∀ ℓ X, 1 ≤ raise ℓ X := fun ℓ X ↦ by
    simp only [raise]
    split_ifs
    · exact Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg (P ℓ X)))
    all_goals exact le_rfl
  have hraise : ∀ ℓ X, raise ℓ X ≤ Real.exp (c * P ℓ X) := fun ℓ X ↦
    (by simp only [raise]; split_ifs <;> simp [mul_nonneg hc (Nat.cast_nonneg (P ℓ X))])
  have hprod : ∀ ℓ (h : ℓ ∈ S), ∏ X, raise ℓ X =
      Real.exp (c * P ℓ (hS ℓ h).choose) := fun ℓ h ↦ by
    simp [raise, h, Finset.prod_ite_eq']
  set ω' : ∀ ℓ, T.Component ℓ → ℝ := fun ℓ X ↦ ω ℓ X * raise ℓ X
  have hω'₁ : ∀ ℓ X, 1 ≤ ω' ℓ X := fun ℓ X ↦ one_le_mul_of_one_le_of_one_le (hω₁ ℓ X) (hraise₁ ℓ X)
  have hω' : ∀ ℓ X, ω' ℓ X ≤ Real.exp (Bh * P ℓ X) := fun ℓ X ↦ by
    calc ω' ℓ X ≤ Real.exp ((Bh - c) * P ℓ X) * Real.exp (c * P ℓ X) :=
          mul_le_mul (hω ℓ X) (hraise ℓ X) (zero_le_one.trans (hraise₁ ℓ X)) (Real.exp_pos _).le
      _ = Real.exp (Bh * P ℓ X) := by rw [← Real.exp_add]; ring_nf
  obtain ⟨hsum, hle⟩ := hLF.summable_and_tsum_le ω' hω'₁ hω'
  have hprod_nonneg : ∀ ℓ, 0 ≤ ∏ X, ω ℓ X := fun ℓ ↦
    Finset.prod_nonneg fun X _ ↦ zero_le_one.trans (hω₁ ℓ X)
  -- termwise comparison with the raised weights
  have hterm : ∀ ℓ, S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤
      Real.exp (-(c * p)) * ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
        (fun ℓ ↦ T.mass ℓ * ∏ X, ω' ℓ X) ℓ := fun ℓ ↦ by
    by_cases h : ℓ ∈ S
    · have hne : ℓ ∈ ({T.trivialTerm}ᶜ : Set T.expansion.Index) := fun h' ↦ hS₀ (h' ▸ h)
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hne]
      simp only [ω', Finset.prod_mul_distrib, hprod ℓ h]
      have hp : Real.exp (c * p) ≤ Real.exp (c * P ℓ (hS ℓ h).choose) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hS ℓ h).choose_spec hc)
      have hm := mul_nonneg (T.mass_nonneg ℓ) (hprod_nonneg ℓ)
      calc T.mass ℓ * ∏ X, ω ℓ X
          = Real.exp (-(c * p)) * (Real.exp (c * p) * (T.mass ℓ * ∏ X, ω ℓ X)) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(c * p)) * (Real.exp (c * P ℓ (hS ℓ h).choose) *
              (T.mass ℓ * ∏ X, ω ℓ X)) := by gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun ℓ _ ↦ mul_nonneg
        (T.mass_nonneg ℓ) (Finset.prod_nonneg fun X _ ↦ zero_le_one.trans (hω'₁ ℓ X))) ℓ)
  have hsum' : Summable fun ℓ ↦ Real.exp (-(c * p)) *
      ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω' ℓ X) ℓ :=
    (hsum.indicator _).mul_left _
  have hS' : Summable (S.indicator fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) :=
    hsum'.of_nonneg_of_le (Set.indicator_nonneg fun ℓ _ ↦
      mul_nonneg (T.mass_nonneg ℓ) (hprod_nonneg ℓ)) hterm
  refine ⟨hS', (hS'.tsum_le_tsum hterm hsum').trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- **The sums of [WL] `lem:old-component`**, with general weights: for weights
`1 ≤ ω(X) ≤ e^{(B_h - c) P(X)}` with `c ≥ 0` and a set `S` of terms other than `ℓ₀`, each with a
component of history volume at least `p`,
`∑_{ℓ ∈ S} Z_ℓ ∏_X ω(X) ≤ e^{-c p} δ_LF Z_{ℓ₀}`
(`LargeFieldWeightWith.summable_and_tsum_indicator_le` with the volumes read from the labels). -/
theorem LargeFieldWeight.summable_and_tsum_indicator_le {Bh δ c p : ℝ}
    (hLF : T.LargeFieldWeight Bh δ) (hc : 0 ≤ c) (ω : ∀ ℓ, T.Component ℓ → ℝ)
    (hω₁ : ∀ ℓ X, 1 ≤ ω ℓ X) (hω : ∀ ℓ X, ω ℓ X ≤ Real.exp ((Bh - c) * T.historyVolume ℓ X))
    {S : Set T.expansion.Index} (hS₀ : T.trivialTerm ∉ S)
    (hS : ∀ ℓ ∈ S, ∃ X, p ≤ T.historyVolume ℓ X) :
    Summable (S.indicator fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, ω ℓ X) ℓ ≤
        Real.exp (-(c * p)) * (δ * T.mass T.trivialTerm) :=
  (largeFieldWeightWith_iff.2 hLF).summable_and_tsum_indicator_le hc ω hω₁ hω hS₀ hS

/-- The number `e^{-C_P p} + e^{B + I} e^{-(C_P - 1) p}` of the two bounds of [WL]
`lem:old-component`, `eq:old-component`, for the history volume `p`. -/
def oldComponentFactor (B I CP p : ℝ) : ℝ :=
  Real.exp (-(CP * p)) + Real.exp (B + I) * Real.exp (-((CP - 1) * p))

theorem oldComponentFactor_nonneg (B I CP p : ℝ) : 0 ≤ oldComponentFactor B I CP p := by
  unfold oldComponentFactor
  positivity

/-- **[WL] `lem:old-component`** (`eq:old-component`), with the volumes `P`: for a set `S` of
terms other than `ℓ₀`, each with a component of history volume at least `p`,
`∑_{ℓ ∈ S} Z_ℓ ≤ e^{-C_P p} δ_LF Z_{ℓ₀}` and
`∑_{ℓ ∈ S} Z_ℓ |⟨Ŵ_ℓ⟩_ℓ| ≤ e^{B + I} e^{-(C_P - 1) p} δ_LF Z_{ℓ₀}`; here the two together, for the
masses and the numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms.

[WL] assumes `B_h - C_w ≥ C_P` (the proof: "Each weight is at most `e^{B_h P(X)}`, and
`B_h - C_w ≥ C_P`"), which gives the two hypotheses `C_P ≤ B_h` (for the first bound) and
`C_P + C_w ≤ B_h + 1` (for the second), since `C_w ≥ 0`. -/
theorem TermBoundWith.summable_and_tsum_indicator_norm_le {P : ∀ ℓ, T.Component ℓ → ℕ}
    {B I Cw Bh CP δ p : ℝ} (hT : T.TermBoundWith P B I Cw) (hLF : T.LargeFieldWeightWith P Bh δ)
    (hCP : 1 ≤ CP) (hBh : CP ≤ Bh) (hCw : CP + Cw ≤ Bh + 1) {S : Set T.expansion.Index}
    (hS₀ : T.trivialTerm ∉ S) (hS : ∀ ℓ ∈ S, ∃ X, p ≤ P ℓ X) :
    Summable (S.indicator fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ℓ ≤
        oldComponentFactor B I CP p * δ * T.mass T.trivialTerm := by
  obtain ⟨h₁, h₁'⟩ := hLF.summable_and_tsum_indicator_le (zero_le_one.trans hCP)
    (fun _ _ ↦ 1) (fun _ _ ↦ le_rfl) (fun ℓ X ↦ Real.one_le_exp
      (mul_nonneg (sub_nonneg.2 hBh) (Nat.cast_nonneg (P ℓ X)))) hS₀ hS
  obtain ⟨h₂, h₂'⟩ := hLF.summable_and_tsum_indicator_le (sub_nonneg.2 hCP)
    (fun ℓ X ↦ Real.exp (Cw * P ℓ X))
    (fun _ _ ↦ Real.one_le_exp (mul_nonneg hT.weightConstant_nonneg (Nat.cast_nonneg _)))
    (fun _ _ ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
    hS₀ hS
  simp only [Finset.prod_const_one, mul_one] at h₁ h₁'
  have hterm : ∀ ℓ, S.indicator (fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ℓ ≤
      S.indicator T.mass ℓ +
        Real.exp (B + I) * S.indicator (fun ℓ ↦ T.mass ℓ * ∏ X, Real.exp (Cw * P ℓ X)) ℓ :=
    fun ℓ ↦ by
      by_cases h : ℓ ∈ S
      · simp only [indicator_of_mem h, termNumerator, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mass_nonneg ℓ)]
        have := mul_le_mul_of_nonneg_left (hT.norm_value_le ℓ) (mass_nonneg ℓ)
        nlinarith
      · simp [indicator_of_notMem h]
  have hsum := h₁.add (h₂.mul_left (Real.exp (B + I)))
  refine ⟨hsum.of_nonneg_of_le (indicator_nonneg fun ℓ _ ↦ by positivity) hterm, ?_⟩
  refine ((hsum.of_nonneg_of_le (indicator_nonneg fun ℓ _ ↦ by positivity) hterm).tsum_le_tsum
    hterm hsum).trans ?_
  rw [h₁.tsum_add (h₂.mul_left _), tsum_mul_left, oldComponentFactor]
  have := mul_le_mul_of_nonneg_left h₂' (Real.exp_pos (B + I)).le
  nlinarith

/-- **[WL] `lem:old-component`** (`eq:old-component`): for a set `S` of terms other than `ℓ₀`, each
with a component of history volume at least `p`, `∑_{ℓ ∈ S} Z_ℓ ≤ e^{-C_P p} δ_LF Z_{ℓ₀}` and
`∑_{ℓ ∈ S} Z_ℓ |⟨Ŵ_ℓ⟩_ℓ| ≤ e^{B + I} e^{-(C_P - 1) p} δ_LF Z_{ℓ₀}`; here the two together, for the
masses and the numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the terms
(`TermBoundWith.summable_and_tsum_indicator_norm_le` with the volumes read from the labels).

[WL] assumes `B_h - C_w ≥ C_P` (the proof: "Each weight is at most `e^{B_h P(X)}`, and
`B_h - C_w ≥ C_P`"), which gives the two hypotheses `C_P ≤ B_h` (for the first bound) and
`C_P + C_w ≤ B_h + 1` (for the second), since `C_w ≥ 0`. -/
theorem summable_and_tsum_indicator_norm_le {B I Cw Bh CP δ p : ℝ} (hT : T.TermBound B I Cw)
    (hLF : T.LargeFieldWeight Bh δ) (hCP : 1 ≤ CP) (hBh : CP ≤ Bh) (hCw : CP + Cw ≤ Bh + 1)
    {S : Set T.expansion.Index} (hS₀ : T.trivialTerm ∉ S)
    (hS : ∀ ℓ ∈ S, ∃ X, p ≤ T.historyVolume ℓ X) :
    Summable (S.indicator fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ∧
      ∑' ℓ, S.indicator (fun ℓ ↦ ‖T.mass ℓ‖ + ‖T.termNumerator ℓ‖) ℓ ≤
        oldComponentFactor B I CP p * δ * T.mass T.trivialTerm :=
  (termBoundWith_iff.2 hT).summable_and_tsum_indicator_norm_le (largeFieldWeightWith_iff.2 hLF)
    hCP hBh hCw hS₀ hS

/-! ### The same terms for an equal number and an equal step

The labelled terms of a run are typed by their number `W` and their step `K'`; two runs whose
numbers or steps are equal, but not by definition, are compared through these casts. -/

variable (T) in
/-- The labelled terms `T` of the number `W`, as labelled terms of a number `W' = W`: the same
data, with the identity of `W'`. -/
def castNumber {W' : ℂ} (h : W = W') : StoppingTerms W' L K' :=
  { T with eq_tsum := h ▸ T.eq_tsum }

variable (T) in
/-- The labelled terms `T` at the step `K'`, as labelled terms at a step `K'' = K'`. -/
def castStep {K'' : ℕ} (h : K' = K'') : StoppingTerms W L K'' :=
  h ▸ T

@[simp]
theorem termBound_castNumber_iff {W' : ℂ} (h : W = W') {B I Cw : ℝ} :
    (T.castNumber h).TermBound B I Cw ↔ T.TermBound B I Cw := by
  subst h
  rfl

@[simp]
theorem largeFieldWeight_castNumber_iff {W' : ℂ} (h : W = W') {Bh δ : ℝ} :
    (T.castNumber h).LargeFieldWeight Bh δ ↔ T.LargeFieldWeight Bh δ := by
  subst h
  rfl

@[simp]
theorem injective_label_castNumber_iff {W' : ℂ} (h : W = W') :
    Function.Injective (T.castNumber h).label ↔ Function.Injective T.label := by
  subst h
  rfl

@[simp]
theorem castStep_rfl : T.castStep rfl = T :=
  rfl

@[simp]
theorem injective_label_castStep_iff {K'' : ℕ} (h : K' = K'') :
    Function.Injective (T.castStep h).label ↔ Function.Injective T.label := by
  subst h
  rfl

@[simp]
theorem cubeSystem_castStep {K'' : ℕ} (h : K' = K'') :
    (T.castStep h).cubeSystem = T.cubeSystem := by
  subst h
  rfl

@[simp]
theorem termBound_castStep_iff {K'' : ℕ} (h : K' = K'') {B I Cw : ℝ} :
    (T.castStep h).TermBound B I Cw ↔ T.TermBound B I Cw := by
  subst h
  rfl

@[simp]
theorem largeFieldWeight_castStep_iff {K'' : ℕ} (h : K' = K'') {Bh δ : ℝ} :
    (T.castStep h).LargeFieldWeight Bh δ ↔ T.LargeFieldWeight Bh δ := by
  subst h
  rfl

end StoppingTerms

/-! ### The constants of the large-field weights -/

/-- **The constants of the large-field weights** ([WL] `sec:large-field-weight`,
`eq:attached-weight`, Appendix `app:constants`): the constant `C_P ≥ 2` of the history volumes, the
constant `C_w = C_fam + 1 ≥ 1` of the attached weights `ω_A(X) = e^{C_w P(X)}`, and the coefficient
`B_h ≥ C_P + C_w + C_fam + 3` of the history volumes in `prop:large-field-weight`.  Both the
estimates at the stopping step (`ZeroCouplingSetting.WLConstruction.StoppingTermEstimates`) and the
bounds on two runs
(`TwoRunTermBounds`) carry them. -/
structure LargeFieldConstants where
  /-- The constant `C_P` of the history volumes ([WL] `prop:large-field-weight`,
  Appendix `app:constants`). -/
  historyConstant : ℝ
  /-- `C_P ≥ 2` ([WL] `sec:large-field-weight`). -/
  two_le_historyConstant : 2 ≤ historyConstant
  /-- The constant `C_w = C_fam + 1` of the attached weights `ω_A(X) = e^{C_w P(X)}` ([WL]
  `eq:attached-weight`). -/
  weightConstant : ℝ
  /-- `C_w ≥ 1`: `C_fam ≥ 0` ([WL] `eq:attached-weight`, `eq:carry-product`). -/
  one_le_weightConstant : 1 ≤ weightConstant
  /-- The coefficient `B_h` of the history volumes in [WL] `prop:large-field-weight`. -/
  historyCoefficient : ℝ
  /-- `B_h ≥ C_P + C_w + C_fam + 3` with `C_fam = C_w - 1` ([WL] `eq:attached-weight`: "We use
  `B_h ≥ C_P + C_w + C_fam + 3` in Proposition `prop:large-field-weight`"). -/
  add_le_historyCoefficient : historyConstant + 2 * weightConstant + 2 ≤ historyCoefficient

namespace LargeFieldConstants

variable (C : LargeFieldConstants)

/-- `C_P ≥ 1`, the form in which `lem:term-bound` and `lem:old-component` use it. -/
theorem one_le_historyConstant : 1 ≤ C.historyConstant :=
  one_le_two.trans C.two_le_historyConstant

/-- `C_w ≥ 0`. -/
theorem weightConstant_nonneg : 0 ≤ C.weightConstant :=
  zero_le_one.trans C.one_le_weightConstant

/-- `B_h - C_w ≥ C_P`, the inequality of [WL] `lem:old-component`. -/
theorem historyConstant_add_weightConstant_le_historyCoefficient :
    C.historyConstant + C.weightConstant ≤ C.historyCoefficient := by
  linarith [C.one_le_weightConstant, C.add_le_historyCoefficient]

/-- `C_w ≤ B_h`: the attached weights are admissible in [WL] `prop:large-field-weight`. -/
theorem weightConstant_le_historyCoefficient : C.weightConstant ≤ C.historyCoefficient := by
  linarith [C.historyConstant_add_weightConstant_le_historyCoefficient, C.two_le_historyConstant]

/-- `C_P ≤ B_h`, for the first bound of [WL] `lem:old-component`. -/
theorem historyConstant_le_historyCoefficient : C.historyConstant ≤ C.historyCoefficient := by
  linarith [C.historyConstant_add_weightConstant_le_historyCoefficient, C.weightConstant_nonneg]

/-- `C_P + C_w ≤ B_h + 1`, for the second bound of [WL] `lem:old-component`. -/
theorem historyConstant_add_weightConstant_le :
    C.historyConstant + C.weightConstant ≤ C.historyCoefficient + 1 := by
  linarith [C.historyConstant_add_weightConstant_le_historyCoefficient]

/-- `B_h ≥ 0`. -/
theorem historyCoefficient_nonneg : 0 ≤ C.historyCoefficient :=
  C.weightConstant_nonneg.trans C.weightConstant_le_historyCoefficient

/-- **The constants of the large-field weights of [WL] from the constant `C_w ≥ 1` of the attached
weights**: `C_P = 2` ([WL] `app:constants`) and `B_h = C_P + C_w + C_fam + 3 = 2 C_w + 4` with
`C_fam = C_w - 1` (`eq:attached-weight`: "We use `B_h ≥ C_P + C_w + C_fam + 3` in Proposition
`prop:large-field-weight`", here with equality). -/
@[simps]
def ofWeightConstant (Cw : ℝ) (hCw : 1 ≤ Cw) : LargeFieldConstants where
  historyConstant := 2
  two_le_historyConstant := le_rfl
  weightConstant := Cw
  one_le_weightConstant := hCw
  historyCoefficient := 2 * Cw + 4
  add_le_historyCoefficient := by linarith

end LargeFieldConstants

end WilsonLoop

end CoreLean
