module

public import CoreLean.WilsonLoop.Core.BoundaryGeometry
public import CoreLean.WilsonLoop.Core.Collection
public import CoreLean.WilsonLoop.Core.ComponentForm
public import CoreLean.WilsonLoop.Core.CubeTest
public import CoreLean.WilsonLoop.Core.DensityExpansion
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.EffectiveAction
public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.LayerPairSpace
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.LabelBoundaryField
public import CoreLean.WilsonLoop.Core.RegularSumCovariant
public import CoreLean.WilsonLoop.Core.TermState
public import CoreLean.WilsonLoop.Core.OpenClasses

@[expose] public section

/-!
# Densities of the order `n` — terms with their data, the density predicate

A density of the order `n` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:density`,
`eq:density`; [WL] `eq:density-expansion`) is a positive measure on the gauge fields `V_n` of
`T^{(n)}` which is a sum over terms of the measures

`𝐓[χ_n(Ω_n) exp(−A(g_n(·)⁻², U_n) + 𝐄_n + 𝐑_n + 𝐁_n − E)]`,

with the conditions (i)–(v) of `def:density`.  The step and the operation of the Core
(`def:step-operation`, `def:r-operation`) read the data of each term: its background `U_n`, its
cut-off functions `φ_j`, its families of terms, its relic terms and its fields.  So a density is
here **data**, a `Density`, whose terms carry all of these, together with a **predicate**,
`Density.IsDensity`, which states the conditions of `def:density`; it is not an existential
statement about a measure.  The density `ϱ₀` of the order `0` is in
`Core/InitialDensity.lean`.

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm`: a term of a density with its data: the effective-action data
  (`TermAction`), its state (`TermState`: the data of the label, the background on `W⁺`, the
  fluctuation fields, the pending variables and the boundary fields) as a measurable function of
  the fields, the formation of the label and its history set, a measurable set of fields with a
  history;
  `CoreTerm.data`, `CoreTerm.background`, `CoreTerm.fluct`, `CoreTerm.pending`,
  `CoreTerm.boundaryField`: the components of the state, measurable (`CoreTerm.measurable_data`,
  …); `CoreTerm.bFamily`, `CoreTerm.relicTerm`: its boundary families and relic terms.
* `CoreLean.WilsonLoop.Density`: a countable family of terms and the data shared by them
  (`DensityCouplings`); `Density.toDensityExpansion`.
* `CoreLean.WilsonLoop.DensityConstants`, `CoreLean.WilsonLoop.DensitySpaces`: the numbers of
  `def:density`, of the minimisers and of the test functions, and the spaces of pairs and classes
  of families on which the terms are defined.
* `CoreTerm.testFunction` (`χ_n(Ω_n)`, concrete), `CoreTerm.exponent`.
* `CoreTerm.IsDensityTerm`, `Density.IsDensity`: Core `def:density`.

## Main results

* `CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.integrand_ae_eq`: the integrand of a term is, up to
  a `τ`-null set, the Core's function under the operation (`eq:density`, `def:density`(iv)).
* `CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.integrand_eq_zero_of_not_hasHistory`: the integrand
  vanishes at every field whose data have no history.
* `CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.support_integrand`: the support of the integrand is
  the set of the fields of the term, the fields of the history set at which `χ_n(Ω_n)` does not
  vanish.
* `CoreLean.WilsonLoop.Density.IsDensity.isPositive`: a density is a positive measure
  (ledger #80: reality of the classes of terms gives positivity).

## Implementation notes

* **The state is measurable** (`CoreTerm.measurable_state`): the step and the operation of the
  Core multiply the integrand of a term by factors read off its state and integrate against it, and
  the integrand of a term must be measurable (`ExpansionTerm.measurable_integrand`; Mathlib's
  `Kernel.withDensity` is `0` for a density which is not jointly measurable, and the lemmas on
  `Measure.withDensity` ask for a measurable density).  With the state a measurable function of
  the fields, such factors are measurable by composition, and `CoreTerm.mulIntegrand`
  (`Core/TermConstruction.lean`) multiplies the integrand by them.  The Core leaves the
  measurability implicit; it is added here.  The constructions will take backgrounds which are
  measurable with no hypothesis (`CoreLean.WilsonLoop.measurableAxialMinimiser`), so that the
  background component of this field rests on no sorried theorem (see
  `Core/DensityAxialBackground.lean`).  So do the boundary fields:
  `IsDensityTerm.boundaryField_eq` pins them to `Label.Formation.boundaryFields` of the
  background, formed with the localised minimiser `DomainSeq.localisedMinimiser`, which is
  `measurableAxialMinimiser` for the localised sequence; they are a measurable function of the
  configuration with no hypothesis (`Label.Formation.measurable_boundaryFields`), and the Core's
  boundary fields under the hypotheses of `thm:minimiser` on `𝖸` and `0 ≤ a^v_0 ≤ c₂`, which the
  Core's numbers satisfy (`DomainSeq.localisedMinimiser_eq_axialMinimiser`).
* **The background is data with a predicate** (`IsDensityTerm.background_isMinimal`): the Core's
  `U_n` is the minimal configuration on `W⁺` for the data of the label at the field of the term,
  unique up to `𝒢_𝐁` (`thm:minimiser`(ii), `thm:support`); the Core does not fix the
  representative, but the representative is **part of the data of the term**: the action and the
  regular and `𝐑`-terms are gauge invariant, while the boundary and relic terms, read at the
  rotation `1` and at fixed fluctuation and boundary fields, are not invariant under a gauge
  transformation of the background alone.  The construction will take the axial minimiser,
  defined measurably (S3e); the predicate asks only that the background be minimal.  At the order
  `0` the background is the datum `V₀` itself (see the docstring of `IsDensityTerm`).
* **The fields with a history** are the fields at which the data of the label have a history
  for the formation of the label which the term carries (`Label.Formation.HasHistory`, Core
  `def:history`), with the tests of `c.historyTests`; the minimisers of the deviation tests are
  taken in the axial gauge of the transport rule `c.𝔱` (`CubeTestParams.deviationTest`, an
  abstract rule, ledger #117).
* **The history set of a term.**  The clauses (ii) and (iii) of `def:history` ask for the
  existence of fields which earlier steps and operations integrated, so the set of the fields with
  a history is a projection of a Borel set: it is analytic, and that it is Borel is not shown, so
  its indicator need not be measurable.  The Core asserts that it is Borel (the proof of
  `lem:step-term`: "the set of the fields with a history is a Borel set, the conditions of
  Definition `def:history` being conditions on Borel functions of the fields"); the existential
  clauses give only an analytic set, a suspected gap of the Core (tentative, ledger #499).  The
  design here holds either way.  A term carries a **Borel** set of fields, its *history set*
  `CoreTerm.history` (`CoreTerm.measurableSet_history`): its fields have a history
  (`IsDensityTerm.hasHistory_of_mem`), and it contains almost every field at which `χ_n(Ω_n)` does
  not vanish (`IsDensityTerm.ae_history`, the last sentence of `def:density`(iv)).  The integrand
  is `χ_n(Ω_n) exp(exponent)` on the history set and zero off it (`IsDensityTerm.integrand_eq`).
  The *fields of the term*, in the sense of the Core, are the fields of the history set at which
  `χ_n(Ω_n)` does not vanish: the support of the integrand (`IsDensityTerm.support_integrand`).
  Up to a `τ`-null set the integrand is the Core's function under the operation,
  `χ_n(Ω_n) exp(exponent)` at the fields with a history and zero elsewhere
  (`IsDensityTerm.integrand_ae_eq`), so that the measure `F τ` is the Core's; at every field
  without a history it vanishes (`IsDensityTerm.integrand_eq_zero_of_not_hasHistory`).  The step
  will build its history set as the fields whose fibre of good inner fields has positive measure
  (ledger #500; `lem:step-term`, Core l.15036).
* **The boundary fields** are those of the steps which formed the label, at the background
  (`IsDensityTerm.boundaryField_eq`, `Label.Formation.boundaryFields`, Core `def:other-terms`(ii),
  `eq:covariant-boundary-field`), formed with the numbers `c.boundaryParams`; the bonds `𝖲_i` which
  the boundary terms read are those of these steps (`Label.Formation.boundaryBonds`).
* **What is still data**: the spaces are a
  parameter `DensitySpaces` of the predicate; the Core's spaces are `DensitySpaces.core`, built
  from `pairSpace` and `layerPairSpace`, in which the sets `𝔓_j` and the classes of families are
  still parameters (ledger #89); the constructions must set them to the Core's objects before a
  statement about a constructed density is faithful.  The condition (iv) of `def:pair-space` is
  concrete (`CorePairSetting.Derived`: upstream's derived minimisers have charts and satisfy
  `eq:pair-space-derived`); the trivial pair satisfies it (`derivedCharts_one`,
  `derivedBounds_one`).  The independence of the chart picked upstream,
  of its base `U₀` (`def:derived-minimiser`, `thm:minimiser`(ii)) and of the real part `U`
  (`lem:derived-real-part`), is not proved.
* **The Haar factor** is required on the bonds with an end in `Ω_n` that meet no relic region of
  the scale `n` (`DensityTerm.haarBonds`), as in `def:density`(iv); the measures of the components have densities
  which read `V_n` within half a cube of `𝗋_n` of the component (`DensityTerm.ComponentForm`).
* **The domains of the boundary and relic terms** are read on `X^♮ ∩ W` (Core, `def:label`): the
  pairs of their domains restrict into the spaces of the pairs on `X^♮ ∩ W`
  (`DensitySpaces.layerPairsIn`, for the sequence of domains of the label and the radii
  `f_R α_{0,i}`, `f_R α_{1,i}`), the families of the relic terms restrict into their classes on `□^♮ ∩ W`
  (`DensitySpaces.relicFamiliesIn`), and the terms depend on the restriction only
  (`BoundaryFamily.ReadsOn`).
* **The classes of terms** (`IsRegular`, `IsRegularAlong`, `RTermFamily.IsBounded`,
  `BoundaryFamily.IsBounded`, `IsRelicTerm`) state every clause of `def:regular-terms`,
  `def:derived-terms` and `def:other-terms`. The covariance (iv) of the sums at the minimal configurations is the clauses
  `IsDensity.regular_sum` and `IsDensity.regularC_sum`. The pending variables of all the relic regions of a term form one argument of the type `Pending`, so that a term
  which depends on pending variables is asked to satisfy `eq:anchor-rotation` at the anchors of every region on whose pending variables it
  may depend (`CoreTerm.boundaryRotations`, `Label.nearRelics`).

  The boundary terms read the sets of the label (`Label.boundaryGeometry`: supports, the pieces
  in which the boundary field is read, the bound of the range).  A component of
  `X^♮ ∩ Ω₁^∼` meets `Ω_j` if it shares a site with it (#114): a component which only touches
  `Ω_j` counts as far, so the independence of the far components is asked on more components
  than under the wider reading, which strengthens the requirement.  The bonds `𝖲_i` of the
  boundary fields are those of the steps which formed the label (`Label.Formation.boundaryBonds`,
  the bonds `Label.boundaryBonds` of `def:boundary-field`(ii) of the label each step formed,
  `def:other-terms`(ii)), and the marked cube of a relic term is that of its region
  (`CubeSystem.IsMarkedCube`).  No sorried theorem takes `IsDensity` as a
  hypothesis while these remain.
-/

open MeasureTheory Finset

open scoped ENNReal NNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The terms of a density with their data -/

variable (C : CubeSystem) (G : GaugeGroup N) (n : ℕ)

/-- **A term of a density of the order `n` with its data** (Core, `def:density`): a term of an
expansion of a measure on the gauge fields of `T^{(n)}` with a label (`DensityTerm`), and

* the data of its effective action (`TermAction`: the cut-off functions `φ_j`, the families
  `𝐑^{(j)}` and `𝐁^{(j)}`, the constant `E`, the relic terms), whose boundary and relic terms may
  depend on pending variables of the measurable type `Pending`;
* its state (`TermState`), a measurable function of the fields: the data of the label (the fields
  `V_j` on the layers), the background `U_n` on the set `W⁺`, the fluctuation fields of the label,
  the pending variables of its relic regions, and the boundary fields `h_i` at the background, on
  the bonds `𝖲_i` of the steps which formed the label (Core, `def:other-terms`(ii),
  `def:boundary-field`(ii); `IsDensityTerm.boundaryField_eq` ties them to
  `Label.Formation.boundaryFields`);
* the formation of its label from the empty label by steps and operations, and its history set,
  a measurable set of fields whose data have a history for it (Core, `def:history`).

The components of the state are read through `CoreTerm.data`, `CoreTerm.background`,
`CoreTerm.fluct`, `CoreTerm.pending` and `CoreTerm.boundaryField`.  That the state is a
measurable function of the fields is implicit in the Core (its step and operation integrate
functions of it) and is added here as the field `measurable_state`; so is the measurability of the
history set (`measurableSet_history`).  The history set is a Borel set of fields with a history,
in place of the Core's set of these fields, which may be only analytic (see the implementation
note "The history set of a term" of the module).  What these data must satisfy is
`CoreTerm.IsDensityTerm`. -/
structure CoreTerm extends DensityTerm C G n where
  /-- The type of the pending variables of the relic regions. -/
  Pending : Type
  /-- The σ-algebra of the pending variables. -/
  [measurableSpacePending : MeasurableSpace Pending]
  /-- The data of the effective action. -/
  action : TermAction N C Pending
  /-- The state at a field: the data of the label, the background `U_n` on `W⁺`, the fluctuation
  fields, the pending variables and the boundary fields `h_i` of the background. -/
  state : Field → TermState G C.toScales label.supportPlus Pending
  /-- The state is a measurable function of the fields, so that the factors which the step and the
  operation read off it are measurable. -/
  measurable_state : Measurable state
  /-- The formation of the label by steps and operations (Core, `def:history`). -/
  formation : label.Formation
  /-- The history set of the term: a Borel set of fields whose data have a history for the
  formation, containing almost every field at which `χ_n(Ω_n)` does not vanish
  (`IsDensityTerm.hasHistory_of_mem`, `IsDensityTerm.ae_history`). -/
  history : Set Field
  /-- The history set is measurable.  The step needs this: the preimage of the history set under
  the map `(x′, A_in) ↦ V_n(x′, A_in)` from the new fields and the inner fields must be measurable
  in the product, for the measure of its fibres to be a measurable function of `x′`
  (`measurable_measure_prodMk_left`); and the restriction of the measure to the history set
  (`ae_restrict_iff'`) and the clauses `IsDensityTerm.fluct_mem`, `IsDensityTerm.boundaryField_mem`,
  which quantify over the history set, are used at a measurable set. -/
  measurableSet_history : MeasurableSet history

attribute [instance] CoreTerm.measurableSpacePending
attribute [fun_prop] CoreTerm.measurable_state
attribute [measurability] CoreTerm.measurableSet_history

namespace CoreTerm

variable {C G n} (t : CoreTerm C G n)

/-- The data of the label at a field: the fields `V_j` on the layers. -/
def data (x : t.Field) : Data G C.toScales := (t.state x).data

/-- The background `U_n` on `W⁺` at a field. -/
def background (x : t.Field) : SupportField G t.label.supportPlus := (t.state x).background

/-- The fluctuation fields of the label at a field. -/
def fluct (x : t.Field) : ScaleForms N C.size := (t.state x).fluct

/-- The pending variables of the relic regions at a field. -/
def pending (x : t.Field) : t.Pending := (t.state x).pending

/-- The boundary fields `h_i` of the background at a field. -/
def boundaryField (x : t.Field) : ScaleForms N C.size := (t.state x).boundaryField

/-- The background on the torus, as a gauge field: `U_n` on `W⁺`, continued by the datum `V₀` of
the layer `0`. -/
def backgroundField (x : t.Field) : GField G C.size :=
  (t.state x).backgroundField

/-- The background on the torus: `U_n` on `W⁺`, continued by the datum `V₀` of the layer `0`. -/
def backgroundConfig (x : t.Field) : Config N C.size :=
  (t.state x).backgroundConfig

/-- The background on the torus is `U_n` on `W⁺`, continued by the datum `V₀` of the layer `0`. -/
theorem backgroundField_eq (x : t.Field) :
    t.backgroundField x = (t.background x).extend (t.data x).background :=
  rfl

/-- The background configuration is the background on the torus, as a configuration. -/
theorem backgroundConfig_eq (x : t.Field) :
    t.backgroundConfig x = (t.backgroundField x).toConfig :=
  rfl

/-- The background of a term is a gauge field with values in `G`. -/
theorem isGField_backgroundConfig (x : t.Field) :
    LatticeKappa.IsGField G (t.backgroundConfig x) :=
  TermState.isGField_backgroundConfig _

/-! #### Measurability of the components of the state -/

/-- The data of the label are a measurable function of the fields. -/
@[fun_prop]
theorem measurable_data : Measurable t.data :=
  TermState.measurable_data.comp t.measurable_state

/-- The background on `W⁺` is a measurable function of the fields. -/
@[fun_prop]
theorem measurable_background : Measurable t.background :=
  TermState.measurable_background.comp t.measurable_state

/-- The fluctuation fields are a measurable function of the fields. -/
@[fun_prop]
theorem measurable_fluct : Measurable t.fluct :=
  TermState.measurable_fluct.comp t.measurable_state

/-- The pending variables are a measurable function of the fields. -/
@[fun_prop]
theorem measurable_pending : Measurable t.pending :=
  TermState.measurable_pending.comp t.measurable_state

/-- The boundary fields are a measurable function of the fields. -/
@[fun_prop]
theorem measurable_boundaryField : Measurable t.boundaryField :=
  TermState.measurable_boundaryField.comp t.measurable_state

/-- The background on the torus is a measurable function of the fields. -/
@[fun_prop]
theorem measurable_backgroundField : Measurable t.backgroundField :=
  TermState.measurable_backgroundField.comp t.measurable_state

/-- The background configuration is a measurable function of the fields. -/
@[fun_prop]
theorem measurable_backgroundConfig : Measurable t.backgroundConfig :=
  TermState.measurable_backgroundConfig.comp t.measurable_state

/-- The family `𝐑^{(j+1)}` of `𝐑`-terms of the scale `j + 1 ≤ n` of the term. -/
abbrev rFamily (j : Fin n) : RTermFamily N (C.pi (j + 1) (t.label.succ_le_k j)) :=
  t.action.R (j + 1) (t.label.succ_le_k j)

/-- The family `𝐁^{(j+1)}` of boundary terms of the scale `j + 1 ≤ n` of the term. -/
abbrev bFamily (j : Fin n) :
    BoundaryFamily N (C.pi (j + 1) (t.label.succ_le_k j)) (j + 1) t.Pending :=
  t.action.B (j + 1) (t.label.succ_le_k j)

/-- The relic term of a relic region `r = (m, X)` of the label of the term. -/
abbrev relicTerm (r : ℕ × Finset (Site C.size)) (hr : r ∈ t.label.relics) :
    RelicTerm N C t.Pending r.1 (t.label.relic_scale_le_k hr) :=
  t.action.relic r (t.label.relic_scale_le_k hr)

end CoreTerm

/-! ### The constants and the spaces of a density -/

variable (N) in
/-- **The spaces on which the terms of a density are defined**: the spaces of pairs
`𝔘^c_j(Y; α₀, α₁)` of Core `def:pair-space` on every set of sites `Y`, at the scale `j` and the
radii `α₀`, `α₁`; the spaces `𝔘̃^c_j(Y; α̃₀, α̃₁)` of `def:pair-space-layers` of the boundary and
relic terms, for a sequence of domains `Ω` and radii `α̃₀`, `α̃₁` (`def:other-terms`(ii)); the sets
`𝔓_j(X)` of `def:derived-terms`, with the gauge fields of the pairs; the classes of families of the relic
terms and the numbers `𝒩_X` of the relic regions (`def:other-terms`(iii)).

The Core's spaces are `DensitySpaces.core`, built from `pairSpace` and `layerPairSpace`; the sets
`𝔓_j` and the classes of the families of the relic terms are still parameters of it (ledger #89). -/
structure DensitySpaces where
  /-- `𝔘^c_j(Y; α₀, α₁)`. -/
  pairs : ℕ → (Y : Finset (Site C.size)) → ℝ → ℝ → Set (PairOn N Y)
  /-- `𝔘̃^c_j(Y; α̃₀, α̃₁)` for the sequence of domains `Ω`. -/
  layerPairs : ℕ → (ℕ → Finset (Site C.size)) → (Y : Finset (Site C.size)) → (ℕ → ℝ) →
    (ℕ → ℝ) → Set (PairOn N Y)
  /-- The pairs of `𝔓_j(X)` with their gauge fields. -/
  derivedOver : (j : ℕ) → (hj : j ≤ C.k) → PairSetsOver N (C.pi j hj)
  /-- The classes of families of the relic terms of the scale `m` with the support `S`. -/
  relicFamilies : (m : ℕ) → (S : Finset (Site C.size)) →
    Set (PolydiscFamily (PairOn N S × (Site C.size → GLN) × (Fin m → Form1 N C.size)))
  /-- The number `𝒩_X` of a relic region `(X, m)`, given as `(m, X)`. -/
  relicNumber : ℕ × Finset (Site C.size) → ℝ

namespace DensitySpaces

variable {C} (S : DensitySpaces N C)

/-- The sets `𝔓_j(X)` of the pairs of the constructions (Core, `def:derived-terms`). -/
def derived (j : ℕ) (hj : j ≤ C.k) : PairSets N (C.pi j hj) := overPairs (S.derivedOver j hj)

/-- The families of the pairs of the constructions: the pairs of a family have one gauge field. -/
def families (j : ℕ) (hj : j ≤ C.k) (X : Finset (C.pi j hj).Idx) : Set (PolydiscFamily (PairOn N ((C.pi j hj).unionSites X))) :=
  {φ | ∃ U, ∀ w ∈ φ.domain, (φ.toFun w, U) ∈ S.derivedOver j hj X}

/-- **The pairs on `Y` read on `Y ∩ W`** (Core, `def:label`: for a domain `X` of a term whose
label has the support `W`, a pair on `X` is a pair on the bonds of `X ∩ W`;
`def:pair-space-layers`: "when the sequence is that of a label, the pairs, the sets `X_n`, and the
cubes are those of the part of `X` in the support of the label"): the pairs on `Y` whose restriction
to `Y ∩ W` lies in the space `𝔘̃^c_j(Y ∩ W; α̃₀, α̃₁)` of the sequence `Ω`. -/
def layerPairsIn (j : ℕ) (Ω : ℕ → Finset (Site C.size)) (α₀ α₁ : ℕ → ℝ)
    (W Y : Finset (Site C.size)) : Set (PairOn N Y) :=
  PairOn.restrict (inter_subset_left (s₂ := W)) ⁻¹' S.layerPairs j Ω (Y ∩ W) α₀ α₁

/-- A pair on `Y` lies in the pairs read on `Y ∩ W` iff its restriction to `Y ∩ W` lies in the
space of several scales there. -/
theorem mem_layerPairsIn {j : ℕ} {Ω : ℕ → Finset (Site C.size)} {α₀ α₁ : ℕ → ℝ}
    {W Y : Finset (Site C.size)} {q : PairOn N Y} :
    q ∈ S.layerPairsIn j Ω α₀ α₁ W Y ↔
      q.restrict inter_subset_left ∈ S.layerPairs j Ω (Y ∩ W) α₀ α₁ :=
  Iff.rfl

/-- **The families of a relic term read on `Y ∩ W`** (Core, `def:label`, `def:other-terms`(iii)):
the families of triples on `Y` whose pairs, restricted to `Y ∩ W`, form a family of the class of
the relic terms of the scale `m` on `Y ∩ W`. -/
def relicFamiliesIn (m : ℕ) (W Y : Finset (Site C.size)) :
    Set (PolydiscFamily (PairOn N Y × (Site C.size → GLN) × (Fin m → Form1 N C.size))) :=
  PolydiscFamily.map (Prod.map (PairOn.restrict (inter_subset_left (s₂ := W))) id) ⁻¹'
    S.relicFamilies m (Y ∩ W)

/-- A family lies in the families read on `Y ∩ W` iff its restriction to `Y ∩ W` lies in the
class there. -/
theorem mem_relicFamiliesIn {m : ℕ} {W Y : Finset (Site C.size)}
    {φ : PolydiscFamily (PairOn N Y × (Site C.size → GLN) × (Fin m → Form1 N C.size))} :
    φ ∈ S.relicFamiliesIn m W Y ↔
      φ.map (Prod.map (PairOn.restrict inter_subset_left) id) ∈ S.relicFamilies m (Y ∩ W) :=
  Iff.rfl

end DensitySpaces

/-- **The number `𝒩_X = 2 c_dom (104 R_m)⁴ ℓ_m²` of a relic region `(X, m)`**, with
`ℓ_m = log ĝ_m⁻²` (Core, `def:other-terms`(iii)): the bound of the oscillation of a relic term
along the families of the constructions, in units of `B₀`; `c_dom` is `PolymerGrid.D7`.  It
depends on the scale `m` only. -/
def relicCount (C : CubeSystem) (ĝ : ℕ → ℝ) (m : ℕ) : ℝ :=
  2 * PolymerGrid.D7 * (104 * C.R m) ^ 4 * Real.log ((ĝ m ^ 2)⁻¹) ^ 2

variable {C G} in
/-- **The spaces of the Core** (Core, `def:pair-space`, `def:pair-space-layers`,
`def:other-terms`(iii)): `pairs` are the spaces `𝔘^c_j(Y; α₀, α₁) = 𝔘^c_j(Y; α₀, α₁, α₀)` of
`pairSpace`, `layerPairs` the spaces `𝔘̃^c_j` of `layerPairSpace`, both with the numbers
`β_d ∈ (0, 1)`, `B_r ≥ 1`, `β ∈ (0, 1)` and the fixed data `P.setting` of the condition (iv)
(`CorePairSetting.Derived`), and `relicNumber` the number `𝒩_X` of `relicCount`, with the
couplings `ĝ`.  Still parameters, each a recorded debt (ledger #89): the sets `𝔓_j(X)` of `def:derived-terms`, the classes of families of the relic terms, and the
couplings `ĝ`. -/
def DensitySpaces.core [NeZero N] (P : PairSpaceParams N C G) (ĝ : ℕ → ℝ)
    (derivedOver : (j : ℕ) → (hj : j ≤ C.k) → PairSetsOver N (C.pi j hj))
    (relicFamilies : (m : ℕ) → (S : Finset (Site C.size)) →
      Set (PolydiscFamily (PairOn N S × (Site C.size → GLN) × (Fin m → Form1 N C.size)))) :
    DensitySpaces N C where
  pairs j Y α₀ α₁ := pairSpace P j Y α₀ α₁ α₀
  layerPairs j Ω Y α₀ α₁ := layerPairSpace P Ω j Y α₀ α₁
  derivedOver := derivedOver
  relicFamilies := relicFamilies
  relicNumber r := relicCount C ĝ r.1

/-! ### Densities -/

/-- **A density of the order `n`, as data** (Core, `def:density`): a countable family of terms
with their data and the data shared by the terms: the couplings `g_j`, the coefficients `β_j`,
`β^c_j` and the families of regular terms `𝐄^{(j)}`, `𝐄^{(j)}_c`.  That it is a density is
`Density.IsDensity`. -/
structure Density where
  /-- The index type of the terms. -/
  Index : Type
  [countable : Countable Index]
  /-- The terms. -/
  term : Index → CoreTerm C G n
  /-- The data shared by the terms. -/
  couplings : DensityCouplings N C

attribute [instance] Density.countable

namespace Density

variable {C G n} (ϱ : Density C G n)

/-- The density as an expansion of a measure into labelled terms (`Core/DensityExpansion.lean`):
its measure, masses, weights and term expectations. -/
def toDensityExpansion : DensityExpansion C G n where
  Index := ϱ.Index
  term ℓ := (ϱ.term ℓ).toDensityTerm

@[simp] theorem toDensityExpansion_Index : ϱ.toDensityExpansion.Index = ϱ.Index := rfl

@[simp] theorem toDensityExpansion_term (ℓ : ϱ.Index) :
    ϱ.toDensityExpansion.term ℓ = (ϱ.term ℓ).toDensityTerm := rfl

/-- The measure `ϱ = ∑_ℓ 𝐓_ℓ[F_ℓ]` of a density (Core, `eq:density`). -/
abbrev toMeasure : Measure (GField G (C.cellNum n)) := ϱ.toDensityExpansion.toMeasure

end Density

variable [CompactSpace G.carrier] [NeZero N]

/-- **The numbers of a density** (Core, `def:density`, `def:parameters`, `def:soft-test`,
`thm:minimiser`) (the fine spacing is that of the lattices, `a₀ = C.spacing 0`): a log radius
`r_G` of the gauge group (`hr`, Core
`lem:logarithm`(ii)) and the closure of `𝔤` under sums and `i[·, ·]` (`hG`, Core
`lem:lie-algebra`); the numbers `M₁ = L^{eM₁}`, `R₂`, `a^v_0`, `a^v_1`, `B₃` of `thm:minimiser`
(`MinimiserConstants`), at which the backgrounds are minimal and the plaquette tests are formed;
the exponent of the block size `M_c = L^{eMc}` of the minimal sequences of the cubes, with
`eMc ≤ m_𝕋` (`heMc`); the softness `κ_s` and the thresholds `ε_j` of the test functions, the
numbers `ϑ_j` and the transport rule `𝔱` of the deviation tests of the histories; and the
constants of the families of terms: the rate `κ`, the bound `E₀` and the radii `ᾱ₀`, `ᾱ₁` of the
regular terms, the bounds `E^c_j` of the regular terms on the pairs of the constructions, the
radii `α_{0,j}`, `α_{1,j}` of the system of parameters, the bounds `ϱ_j` of the `𝐑`-terms and the
bound `B₀` of the boundary terms; and the radii `ρ`, the number `θ` and the numbers `ρ̄` of
`def:collection`, which fix the depths `D_j` of the collection (`CollectionRadii`); and the radii of rotation `θ_i` and of the boundary fields `𝔡_i`
of the boundary and relic terms, which are the same for the families of all the scales (`prop:boundary-potentials`).  The numbers
`ρ̄`, `ᾱ^c_0`, `ᾱ^c_1` enter also through the sets `𝔓_j` of `DensitySpaces`.

As in the Core ("here they are independent data, and the relations which the theorems need are
stated where they are used", after `def:parameters`), the relations among the numbers are not
recorded here: neither the bounds on `ᾱ₀`, `ᾱ₁` nor any positivity (`κ_s ∈ (0, 1]`, `ε_j > 0`),
besides the relations which `MinimiserConstants` carries and two standing conditions of the Core
on the block sizes, which fix the objects of the density: `M ≥ L² M_c` (`eq:block-size`) and
`M_c ≥ L R₂ M₁` (the first condition of `eq:layer-condition`).  Under them the boundary fields
`h_i` of a term (`IsDensityTerm.boundaryField_eq`) are formed with sequences localised to sets
which reach the boundaries of the new domains (`Label.distGE_step_Ω_sdiff_boundarySeq`), as the
Core's are. -/
structure DensityConstants where
  /-- The log radius `r_G` of the gauge group. -/
  r : ℝ
  /-- `r_G` is a log radius of the group (Core, `lem:logarithm`(ii)). -/
  hr : G.IsLogRadius r
  /-- `𝔤` is closed under sums and `i[·, ·]` (Core, `lem:lie-algebra`). -/
  hG : G.LieInput
  /-- The numbers of `thm:minimiser`. -/
  minimiser : MinimiserConstants G r C.L
  /-- The exponent of the block size `M_c = L^{eMc}` of the minimal sequences of the cubes. -/
  eMc : ℕ
  /-- `eMc ≤ m_𝕋`, the bound on the block exponent of a sequence of domains. -/
  heMc : eMc ≤ C.mT
  /-- `M ≥ L² M_c` for the block size `M = L^{eM}` of the labels (Core, `eq:block-size`), so that
  the sequences of a label localised to a set are sequences of domains with the block size `M_c`
  (`def:localised-sequence`, the boundary fields of `def:boundary-field`). -/
  eMc_add_two_le : eMc + 2 ≤ C.eM
  /-- `M_c ≥ L R₂ M₁` (Core, the first condition of `eq:layer-condition`, which defines `M_c` as
  the least power of `L` with it and the other conditions there). -/
  L_mul_R₂_mul_M₁_le : C.L * minimiser.R₂ * minimiser.M₁ ≤ C.L ^ eMc
  /-- The softness `κ_s` of the test functions. -/
  κs : ℝ
  /-- The thresholds `ε_j` of the plaquette tests. -/
  ε : ℕ → ℝ≥0∞
  /-- The numbers `ϑ_j`: `2 ϑ_j` is the threshold of the deviation tests of the step `j + 1`
  (Core, `def:step-regions`(iii)). -/
  ϑ : ℕ → ℝ≥0∞
  /-- The transport rule of the axial gauge in which the minimisers of the deviation tests are
  taken (Core, `eq:deviation-test`; the Core takes the mean transports, ledger #117). -/
  𝔱 : TransportRule G C.toScales
  /-- The rate `κ`. -/
  κ : ℝ
  /-- The bound `E₀` of the regular terms. -/
  E₀ : ℝ
  /-- The radius `ᾱ₀` of the regular terms. -/
  ᾱ₀ : ℝ
  /-- The radius `ᾱ₁` of the regular terms. -/
  ᾱ₁ : ℝ
  /-- The bounds `E^c_j` of the regular terms on the pairs of the constructions. -/
  Ec : ℕ → ℝ
  /-- The radii `α_{0,j}` of the system of parameters. -/
  α₀ : ℕ → ℝ
  /-- The radii `α_{1,j}` of the system of parameters. -/
  α₁ : ℕ → ℝ
  /-- The factor `f_R > 1` by which the terms which a step creates are defined beyond the radii `α_{0,j}`, `α_{1,j}` (Core, `sec:labels`): the
  domains of the `𝐑`-terms, the boundary terms, and the relic terms lie in the spaces with the radii `f_R α_{0,j}`, `f_R α_{1,j}`. -/
  fR : ℝ
  /-- The bounds `ϱ_j` of the `𝐑`-terms. -/
  ϱ : ℕ → ℝ
  /-- The bound `B₀` of the boundary terms. -/
  B₀ : ℝ
  /-- The radii of rotation `θ_i` of the boundary and relic terms, the same for the families of all the scales (Core, `prop:boundary-potentials`). -/
  rotationRadius : ℕ → ℝ
  /-- The radii `𝔡_i` of the boundary fields of these terms, the same for the families of all the scales (Core, `prop:boundary-potentials`). -/
  boundaryFieldRadius : ℕ → ℝ
  /-- The radii `ρ`, the number `θ` and the numbers `ρ̄` of the collection (Core,
  `def:collection`). -/
  collection : CollectionRadii

namespace DensityConstants

variable {C G} (c : DensityConstants C G)

/-- The number `a^v_0` of `thm:minimiser`: the backgrounds are minimal in `𝔘(a^v_0)`. -/
abbrev a₀v : ℝ := c.minimiser.a₀v

/-- The number `a^v_1` of `thm:minimiser`. -/
abbrev a₁v : ℝ := c.minimiser.a₁v

/-- `M₁ ≤ M_c`, from `M_c ≥ L R₂ M₁` (`eq:layer-condition`). -/
theorem M₁_le : c.minimiser.M₁ ≤ C.L ^ c.eMc :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos C.L_pos c.minimiser.R₂_pos)).trans c.L_mul_R₂_mul_M₁_le

/-- The numbers of the plaquette tests of a density: those of `thm:minimiser` and the block size
`M_c` of the minimal sequences of the cubes. -/
@[simps]
def cubeTest : CubeTestParams C G where
  r := c.r
  hr := c.hr
  hG := c.hG
  eMc := c.eMc
  heMc := c.heMc
  M₁ := c.minimiser.M₁
  a₀v := c.a₀v
  a₁v := c.a₁v

/-- The numbers of the plaquette tests of a density are those of its numbers of
`thm:minimiser`. -/
theorem cubeTest_eq_cubeTestParams :
    c.cubeTest = c.minimiser.cubeTestParams c.hr c.hG C c.eMc c.heMc :=
  rfl

/-- The numbers of the boundary fields of the terms (`def:boundary-field`, `def:other-terms`(ii)):
those of the plaquette tests, the transport rule `𝔱`, and the conditions `M ≥ L² M_c` and
`M₁ ≤ M_c` (`eMc_add_two_le`, `M₁_le`). -/
@[simps toCubeTestParams 𝔱]
def boundaryParams : BoundaryParams C G where
  toCubeTestParams := c.cubeTest
  𝔱 := c.𝔱
  eMc_add_two_le := c.eMc_add_two_le
  M₁_le := c.M₁_le

/-- The numbers and functions of the tests which the histories of the terms record (Core,
`def:history`). -/
@[simps]
def historyTests : HistoryTests C G where
  cubeTest := c.cubeTest
  κs := c.κs
  ε := c.ε
  ϑ := c.ϑ
  𝔱 := c.𝔱

end DensityConstants

variable {C G} in
/-- The spaces `𝔘^c_j(X; ᾱ₀, ᾱ₁)` of the regular terms on the unions of cubes of `π_j`. -/
def DensitySpaces.regularPairs (S : DensitySpaces N C) (c : DensityConstants C G) (j : ℕ)
    (hj : j ≤ C.k) : PairSets N (C.pi j hj) :=
  fun X ↦ S.pairs j ((C.pi j hj).unionSites X) c.ᾱ₀ c.ᾱ₁

/-! ### The test function and the exponent of a term -/

namespace CoreTerm

variable {C G n} (t : CoreTerm C G n) (c : DensityConstants C G)

/-- **The test function `χ_n(Ω_n)` of a term** (Core, `def:density`, `eq:density`,
`def:soft-test`; [WL] `eq:test-function`): the product of `χ̄(f_□(V_n)/ε_n)` over the cubes `□` of
`𝗌_n` in `Ω_n` which lie in none of the sets `Y^{∼-6}` of the relic regions `(Y, n)` of the label
(`HistoryTests.labelTest`), at the block field `V_n` of the field; `χ₀ = 1`. -/
def testFunction (x : t.Field) : ℝ :=
  c.historyTests.labelTest t.label (t.toBlock x)

/-- The test function of a term of the order `0` is `1`. -/
@[simp]
theorem testFunction_of_ord_zero (t : CoreTerm C G 0) (x : t.Field) :
    t.testFunction c x = 1 :=
  HistoryTests.labelTest_of_ord_zero ..

/-- The test function takes its values in `[0, 1]`. -/
theorem testFunction_mem_Icc (x : t.Field) : t.testFunction c x ∈ Set.Icc (0 : ℝ) 1 :=
  HistoryTests.labelTest_mem_Icc ..

/-- The test function is nonnegative. -/
theorem testFunction_nonneg (x : t.Field) : 0 ≤ t.testFunction c x :=
  (t.testFunction_mem_Icc c x).1

/-- The test function is a measurable function of the fields (`def:soft-test`). -/
theorem measurable_testFunction : Measurable (t.testFunction c) :=
  (c.historyTests.measurable_labelTest t.label).comp t.measurable_toBlock

/-- **The exponent of a term** (Core, `eq:density`; [WL] `eq:effective-action`): the effective
action `−A(g_n(·)⁻², U_n) + 𝐄_n + 𝐑_n + 𝐁_n − E` at the background, the fluctuation fields, the
pending variables and the boundary fields of the field, plus the relic terms of the measures
`τ_X` (`TermAction.relicPart`, carried by the integrand, `Core/DensityExpansion.lean`). -/
def exponent (D : DensityCouplings N C) (x : t.Field) : ℂ :=
  t.action.eval D t.label (C.spacing 0) c.hG (t.backgroundConfig x) (t.fluct x) (t.pending x)
      (t.boundaryField x) +
    t.action.relicPart t.label (C.spacing 0) c.hG (t.backgroundConfig x) (t.fluct x) (t.pending x)
      (t.boundaryField x)

/-! ### The density predicate -/

/-- **The sets `Ω_i` in the bound of the rotations of a term at the scale `j`** (Core, `def:other-terms`(ii), `eq:rotation-bound`): the domains `Ω_i`, `i ≤ j`, of the label, and
`Λ_j^{∼-1}` in the place of `Ω_{j+1}`. The Core asks the bound at the sites of the layer `Ω_j` of a label of the order `j`, and at those of `Ω_j \ Ω_{j+1}` of a label of a higher order,
the term being a function of the rotated fields `Ad_g F`, which vanish at the bonds with both ends in `Λ_j`. Here the domain of a term is a set of rotations, and a step reads the term
at rotations which are bounded by the radius of the next scale only on `Ω_{j+1} ⊆ Λ_j^{∼-1}`; so the class of the terms asks no bound on `Λ_j^{∼-1}`, and it is the same for the
labels of all the later steps (`FINDINGS.md`, F642). -/
def _root_.CoreLean.WilsonLoop.Label.rotationLayers {ord : ℕ} (ℓ : Label C ord) (j : ℕ) (hj : j ≤ C.k) (i : ℕ) : Finset (Site C.size) :=
  if i ≤ j then ℓ.Ω i else ℓ.innerΛ j hj

/-- **The admissible rotations of a boundary term at the scale `j + 1` with the domain `X`** (Core, `def:other-terms`(iii),
`eq:anchor-rotation`): the rotations `r` with `‖r(y)^{±1} - 1‖ ≤ λ θ^a_m 2^{-(j+1-m)}`, `θ^a_m = c_a ρ_{2,m}`, at the anchors `y` of every relic
region of the scale `m ≤ j + 1` on whose pending variables the term may depend, a region `(X_r, m)` for which the set `X^{∼w}` of the term and `X_r^+` have a point
in common (`Label.nearRelics`); every rotation if there is no such region. The Core asks this for the regions on whose pending variables the term does depend; the domain of a
term can always be taken smaller. The condition is on the regions near the set of the term, and not on the function, since a sum of terms can be independent of a variable on
which its summands depend. -/
def boundaryRotations (ρ : BoundaryRadii) (j : Fin n) (X : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx) : Set (Site C.size → GLN) :=
  {r | ∀ i ∈ t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlargeIter (t.bFamily j).width X)),
    ∀ y ∈ C.relicAnchors i, AnchorBound (r y) (ρ.margin * (C.anchorConst * c.collection.ρ₂ i.1) * 2⁻¹ ^ ((j : ℕ) + 1 - i.1))}

/-- **A term of a density of the order `n`** (Core, `def:density`) with the data `D` shared by the
terms of the density, the numbers `c` and the spaces `S`:

* (`eq:density`) the integrand is `χ_n(Ω_n) exp(exponent)` on the history set `t.history` of the
  term and zero elsewhere;
* (`def:density`(iv), `def:history`) the data of the label have a history, for the formation of
  the label which the term carries, at every field of `t.history`;
* (i) the cut-off functions `φ_j`, `1 ≤ j ≤ n`, have the properties of `def:density`(i); for
  `n ≥ 1` the background is a minimal configuration on `W⁺` for the data of the label at every
  field of `t.history` at which `χ_n(Ω_n)` does not vanish; at the order `0`
  it is the datum `V₀`;
* (iv) the datum `V_n` on the bonds with an end in `Ω_n` is the block field; the measure of the
  term is a product over the components of the region `Z_n` of large fields, with the Haar measure
  on the bonds with an end in `Ω_n` off the relic regions of the scale `n`
  (`DensityTerm.ComponentForm`); almost every field at which `χ_n(Ω_n)` does not
  vanish lies in `t.history`;
* (iii) the domains of the `𝐑`-terms which carry no term of `𝐑_n` are the collected domains of
  `def:collection`, with the depths of `c.collection` (ledger #90);
* (iii) the families `𝐑^{(j)}`, `𝐁^{(j)}`, `1 ≤ j ≤ n`, and the relic terms are in their classes
  (`def:other-terms`), the boundary and relic terms reading the pairs on `X^♮ ∩ W` only
  (`def:label`): their domains restrict into the spaces on `X^♮ ∩ W`, and their values depend on
  the restriction only;
* (v) at every field of the term the background lies in the domains of the terms;
* the families and relic terms take real values at real arguments (ledger #80), and the
  fluctuation and boundary fields are real on the history set.

Departures, each recorded in the ledger:

* The term carries a Borel history set in place of the Core's set of the fields with a history,
  which may be only analytic (see the implementation note "The history set of a term" of the
  module); the integrand is the Core's function up to a `τ`-null set (`integrand_ae_eq`).
* At the order `0` the Core's condition (i) asks for the minimal configuration in `𝔘(a^v_0)` with
  the data `V₀`, which does not exist when `V₀` is not regular, while the proof of
  `thm:inductive` takes `V₀` as the background of `ϱ₀`; we follow the latter (tentative).
* (iv) is **weaker than the letter of `def:density`(iv)**: the Haar factor is on the bonds with
  an end in `Ω_n` off the relic regions of the scale `n` only (`DensityTerm.haarBonds`), resting on
  the tentative ledger #79; if #79 is refuted, the Haar factor of `componentForm` reverts to
  `innerBonds`.  The measures `τ_X` are σ-finite (the Core: positive) and free of the background
  (their relic terms are factors of the integrand, `Core/DensityExpansion.lean`).
* (iii), last clause: the collected boundary terms of the families `𝐑^{(j)}` with `m_j = m` (`RTermFamily.collectedBoundary`) are among the
  boundary terms of the scale `m`. The boundary term of a domain `X̂` is one function, the sum of the collected ones and of the others, and
  the difference with the collected ones is a boundary term where these are defined; so the clause asks that they are defined on the domain of
  the term of `X̂` (`boundary_collected`).
* (i) asks the background to be minimal, not to be the axial representative; the boundary and
  relic terms are not invariant under a gauge transformation of the background alone, so the
  representative is part of the data of the term (the construction takes the axial one, S3e).
* **Unconstrained data, recorded as debts**: the spaces and classes are a parameter
  `S : DensitySpaces N C`; the Core's are `DensitySpaces.core`, in which the sets `𝔓_j` and the
  classes of families are still parameters (ledger #89).
  The constructions must set them to the Core's objects before a conclusion about a constructed
  density is faithful. -/
structure IsDensityTerm (D : DensityCouplings N C) (S : DensitySpaces N C) : Prop where
  /-- `eq:density`: the function under the operation, zero off the history set. -/
  integrand_eq : ∀ x, t.integrand x =
    t.history.indicator (fun x ↦ coreIntegrand (t.testFunction c x) (t.exponent c D x)) x
  /-- (i) The cut-off functions `φ_j`. -/
  cutoff : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → t.label.IsCutoff j hj (t.action.cutoff j)
  /-- (i) The background is minimal on `W⁺` at the fields of the term.  The representative of
  the minimal orbit is part of the data of the term: the boundary and relic terms at the rotation
  `1`, at fixed fluctuation and boundary fields, are not invariant under a gauge transformation of
  the background alone; the construction takes the axial minimiser (S3e). -/
  background_isMinimal : 1 ≤ n → ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    IsMinimal c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v (t.data x) (t.background x)
  /-- (i) At the order `0` the background is the datum `V₀`. -/
  background_eq_data : n = 0 → ∀ x, t.background x = SupportField.restrict _ (t.data x).background
  /-- (iv) The datum `V_n` on the bonds with an end in `Ω_n` is the block field. -/
  data_eq_toBlock : ∀ x, ∀ b ∈ t.innerBonds, t.data x n b.1 b.2 = t.toBlock x b.1 b.2
  /-- (iv) The measure of the term is a product over the components of `Z_n` (ledger #81), with
  the Haar factor off the relic regions of the scale `n`: weaker than the letter of
  `def:density`(iv), resting on the tentative ledger #79 (see the docstring of the structure). -/
  componentForm : Nonempty t.ComponentForm
  /-- (`def:density`(iv), `def:history`) On the history set the data of the label have a history
  for the formation of the label, with the tests of `c`. -/
  hasHistory_of_mem : ∀ x ∈ t.history, t.formation.HasHistory c.historyTests (t.data x)
  /-- (`def:other-terms`(ii), last sentence) The boundary fields are `h_i = 𝐇^{(i-1)}(U_n)`, the
  fields `eq:covariant-boundary-field` of the steps which formed the label, at the background;
  formed with the numbers `c.boundaryParams`, which carry the Core's conditions `M ≥ L² M_c` and
  `M_c ≥ L R₂ M₁` on the block sizes (`DensityConstants.eMc_add_two_le`,
  `DensityConstants.L_mul_R₂_mul_M₁_le`). -/
  boundaryField_eq : ∀ x, t.boundaryField x =
    t.formation.boundaryFields c.boundaryParams (t.backgroundField x)
  /-- (iv) Almost every field at which `χ_n(Ω_n)` does not vanish lies in the history set, so its
  data have a history (the last sentence of `def:density`(iv)). -/
  ae_history : ∀ᵐ x ∂t.measure, t.testFunction c x ≠ 0 → x ∈ t.history
  /-- (iii) The domains which carry no term of `𝐑_n` are the collected domains (Core,
  `def:collection`; ledger #90). -/
  collection : t.action.IsCollection t.label c.collection
  /-- (iii) The families of `𝐑`-terms. -/
  rTerm : ∀ j : Fin n, (t.rFamily j).IsBounded G
    (fun X ↦ S.pairs (j + 1) ((t.rFamily j).sites X) (c.fR * c.α₀ (j + 1)) (c.fR * c.α₁ (j + 1)))
    (C.r (j + 1) (t.label.succ_le_k j)) (c.ϱ (j + 1)) c.κ
  /-- The domains of the `𝐑`-terms are open in the set of the pairs with values in `G^c` and `𝔤^c`. -/
  rTerm_open : ∀ j : Fin n, (t.rFamily j).HasOpenDomains G
  /-- (iii) The families of boundary terms, with the radii of rotation and of the boundary
  fields of the density and a margin, inside the spaces of the pairs on `X^♮ ∩ W`; a term which depends on pending variables is defined at the rotations which
  are close to `1` at the anchors of the regions (`eq:anchor-rotation`, `CoreTerm.boundaryRotations`) only. The domains are open relative to the admissible rotations and
  boundary fields. -/
  boundary : ∀ j : Fin n, ∃ ρ : BoundaryRadii,
    (t.bFamily j).IsBounded G (t.label.boundaryDomains j)
      (fun X ↦ S.layerPairsIn (j + 1) t.label.Ω (fun i ↦ c.fR * c.α₀ i) (fun i ↦ c.fR * c.α₁ i) t.label.support
        ((t.bFamily j).support X)) (t.label.rotationLayers (j + 1) (t.label.succ_le_k j)) ρ
      (t.label.boundaryGeometry (j + 1) (t.label.succ_le_k j)) t.formation.boundaryBonds
      (t.boundaryRotations c ρ j) c.B₀ c.κ ∧
    (∀ X ∈ t.label.boundaryDomains j, ∀ F p, ∀ s ∈ (t.bFamily j).domain X F p, s.2.1 ∈ t.boundaryRotations c ρ j X) ∧
    (t.bFamily j).HasOpenDomains G (t.label.boundaryDomains j) (t.label.rotationLayers (j + 1) (t.label.succ_le_k j)) ρ (t.label.boundaryGeometry (j + 1) (t.label.succ_le_k j)) t.formation.boundaryBonds
      (t.boundaryRotations c ρ j) ∧
    ρ.rotation = c.rotationRadius ∧ ρ.field = c.boundaryFieldRadius
  /-- (`def:other-terms`(iii)) A boundary term depends on the pending variables of the relic regions `(X_r, m_r)` for which its set
  `X^{∼w}` and `X_r^+` have a point in common only; it does not depend on pending variables if there is no such region. -/
  boundary_pending : ∀ j : Fin n, ∀ X ∈ t.label.boundaryDomains j, ¬ (t.bFamily j).PendingFree X →
    (t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlargeIter (t.bFamily j).width X))).Nonempty
  /-- (iii) The relic terms, with the radii of the density, inside the spaces of the pairs on `□^♮ ∩ W`, with open domains relative to the admissible rotations and boundary fields. -/
  relic : ∀ r (hr : r ∈ t.label.relics), ∃ ρ : BoundaryRadii,
    (t.relicTerm r hr).term.IsRelicTerm G (t.relicTerm r hr).cube
      (fun X ↦ S.layerPairsIn r.1 t.label.Ω (fun i ↦ c.fR * c.α₀ i) (fun i ↦ c.fR * c.α₁ i) t.label.support
        ((t.relicTerm r hr).term.support X))
      (t.label.rotationLayers r.1 (t.label.relic_scale_le_k hr)) ρ (t.label.boundaryGeometry r.1 (t.label.relic_scale_le_k hr))
      t.formation.boundaryBonds
      (S.relicFamiliesIn r.1 t.label.support
        ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube}))
      c.B₀ (S.relicNumber r) (C.relicAnchors r) (C.anchorConst * c.collection.ρ₂ r.1) ∧
    (t.relicTerm r hr).term.HasOpenDomains G {{(t.relicTerm r hr).cube}} (t.label.rotationLayers r.1 (t.label.relic_scale_le_k hr)) ρ (t.label.boundaryGeometry r.1 (t.label.relic_scale_le_k hr)) t.formation.boundaryBonds
      (fun X ↦ (t.relicTerm r hr).term.anchoredRotations X (C.relicAnchors r) (ρ.margin * (C.anchorConst * c.collection.ρ₂ r.1))) ∧
    ρ.rotation = c.rotationRadius ∧ ρ.field = c.boundaryFieldRadius
  /-- (`def:label`) The marked cube of a relic term is the marked cube of its region: the first
  cube of `π_m` in `X`, in the lexicographic order of the coordinates of its centre. -/
  relic_cube : ∀ r (hr : r ∈ t.label.relics),
    C.IsMarkedCube r.1 (t.label.relic_scale_le_k hr) r.2 (t.relicTerm r hr).cube
  /-- (`def:label`) The boundary terms read the pairs on `X^♮ ∩ W` only. -/
  boundary_readsOn : ∀ j : Fin n,
    (t.bFamily j).ReadsOn (t.label.boundaryDomains j) t.label.support
  /-- (`def:label`) The relic terms read the pairs on `□^♮ ∩ W` only. -/
  relic_readsOn : ∀ r (hr : r ∈ t.label.relics),
    (t.relicTerm r hr).term.ReadsOn {{(t.relicTerm r hr).cube}} t.label.support
  /-- (`def:other-terms`(ii), (iii)) The boundary terms are functions of the rotated fluctuation fields, and of the rotation at the anchors of the
  relic regions on whose pending variables they may depend. -/
  boundary_rotated : ∀ j : Fin n, (t.bFamily j).ReadsRotatedFields G (t.label.boundaryDomains j)
    fun X ↦ (t.label.nearRelics (j + 1) ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites (Cubes.enlargeIter (t.bFamily j).width X))).biUnion C.relicAnchors
  /-- (`def:other-terms`(iii)) The relic terms are functions of the rotated fluctuation fields, and of the rotation at the anchors of their region if
  they depend on pending variables. -/
  relic_rotated : ∀ r (hr : r ∈ t.label.relics),
    (t.relicTerm r hr).term.ReadsRotatedFields G {{(t.relicTerm r hr).cube}} fun _ ↦ C.relicAnchors r
  /-- (`def:label`, `lem:step-term`) The fluctuation field of the scale `i` lies on the bonds of `𝖻^*(Ω_i)` not in `𝖻^*(Λ_i)`, and `𝖻^*(Λ_i)` consists
  of the bonds of `𝖻^*(Ω_i)` with both ends in `Λ_i`: the field vanishes at the bonds of `T^{(i-1)}` with both ends in `Λ_i`. -/
  fluct_eq_zero : ∀ x ∈ t.history, ∀ i, 1 ≤ i → i ≤ n → ∀ μ, ∀ y ∈ t.label.Λ i, y + C.L ^ (i - 1) • unit _ μ ∈ t.label.Λ i →
    t.fluct x i μ y = 0
  /-- (v) At the fields of the term the background lies in the domains of the terms. -/
  backgroundIn : ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    t.action.BackgroundIn t.label (C.spacing 0) c.hG (S.regularPairs c) S.derived
      (t.backgroundConfig x) (t.fluct x) (t.pending x) (t.boundaryField x)
  /-- (iii), last clause, `def:collection`(ii): the collected boundary terms of a domain `X̂` at the scale `m` which is not contained in
  `Λ_m^{∼-1}`, the sums of the terms `𝐑^{(j)}(X, ·)`, `m_j = m`, `X ⊆ Λ_j^{∼-1}`, `X^{(D_j)} = X̂`, are defined on the domain of the boundary
  term of `X̂`. -/
  boundary_collected : ∀ (j m : Fin n) (h : c.collection.collectScale C ((j : ℕ) + 1) = (m : ℕ) + 1),
    ∀ X ∈ Cubes.domains (C.pi (j + 1) (t.label.succ_le_k j)).num,
      (C.pi (j + 1) (t.label.succ_le_k j)).unionSites X ⊆ t.label.innerΛ (j + 1) (t.label.succ_le_k j) →
      ∀ Xh ∈ t.label.boundaryDomains m, (C.pi (m + 1) (t.label.succ_le_k m)).unionSites Xh =
          t.label.collectSites c.collection (h.le.trans m.isLt) X →
        ¬ (C.pi (m + 1) (t.label.succ_le_k m)).unionSites Xh ⊆ t.label.innerΛ (m + 1) (t.label.succ_le_k m) →
        ∀ F p, ∀ s ∈ (t.bFamily m).domain Xh F p,
          ∃ hX : (t.rFamily j).sites X ⊆ (t.bFamily m).support Xh, s.1.restrict hX ∈ (t.rFamily j).domain X
  /-- The families and the relic terms of the term are real at real arguments (ledger #80). -/
  real : t.action.IsRealOnReal G n t.label.relics
  /-- The fluctuation fields are real on the history set of the term. -/
  fluct_mem : ∀ x ∈ t.history, ∀ i μ y, t.fluct x i μ y ∈ G.lie
  /-- The boundary fields are real on the history set of the term. -/
  boundaryField_mem : ∀ x ∈ t.history, ∀ i μ y, t.boundaryField x i μ y ∈ G.lie

variable {t c}

/-- On the history set of the term, the integrand is `χ_n(Ω_n) exp(exponent)` (Core,
`eq:density`). -/
theorem IsDensityTerm.integrand_eq_of_mem {D : DensityCouplings N C} {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) {x : t.Field} (hx : x ∈ t.history) :
    t.integrand x = coreIntegrand (t.testFunction c x) (t.exponent c D x) := by
  rw [ht.integrand_eq, Set.indicator_of_mem hx]

/-- Off the history set of the term, the integrand vanishes. -/
theorem IsDensityTerm.integrand_eq_zero_of_notMem {D : DensityCouplings N C}
    {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S) {x : t.Field} (hx : x ∉ t.history) :
    t.integrand x = 0 := by
  rw [ht.integrand_eq, Set.indicator_of_notMem hx]

/-- **The integrand vanishes at every field whose data have no history** (Core,
`def:density`(iv): "at every other field of the label the function under `𝐓` is zero"). -/
theorem IsDensityTerm.integrand_eq_zero_of_not_hasHistory {D : DensityCouplings N C}
    {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S) {x : t.Field}
    (hx : ¬t.formation.HasHistory c.historyTests (t.data x)) : t.integrand x = 0 :=
  ht.integrand_eq_zero_of_notMem fun hm ↦ hx (ht.hasHistory_of_mem x hm)

/-- **The integrand vanishes exactly off the fields of the term**, the fields of the history set
at which `χ_n(Ω_n)` does not vanish (Core, `def:density`(iv)). -/
theorem IsDensityTerm.integrand_ne_zero_iff {D : DensityCouplings N C} {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) {x : t.Field} :
    t.integrand x ≠ 0 ↔ x ∈ t.history ∧ t.testFunction c x ≠ 0 := by
  by_cases hm : x ∈ t.history
  · simp [ht.integrand_eq_of_mem hm, hm]
  · simp [ht.integrand_eq_zero_of_notMem hm, hm]

/-- **The support of the integrand is the set of the fields of the term** (Core,
`def:density`(iv)): the fields of the history set at which `χ_n(Ω_n)` does not vanish. -/
theorem IsDensityTerm.support_integrand {D : DensityCouplings N C} {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) :
    Function.support t.integrand = t.history ∩ {x | t.testFunction c x ≠ 0} :=
  Set.ext fun _ ↦ ht.integrand_ne_zero_iff

/-- **The integrand is the Core's function under the operation** (Core, `eq:density` and
`def:density`(iv)), up to a `τ`-null set: `χ_n(Ω_n) exp(exponent)` at the fields whose data have a
history, and zero elsewhere.  The history set contains almost every field at which `χ_n(Ω_n)`
does not vanish (`IsDensityTerm.ae_history`), and `χ_n(Ω_n) exp(exponent)` vanishes where
`χ_n(Ω_n)` does (`coreIntegrand_zero_left`); see the implementation note "The history set of a
term" of the module. -/
theorem IsDensityTerm.integrand_ae_eq {D : DensityCouplings N C} {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) :
    t.integrand =ᵐ[t.measure] {x | t.formation.HasHistory c.historyTests (t.data x)}.indicator
      fun x ↦ coreIntegrand (t.testFunction c x) (t.exponent c D x) := by
  filter_upwards [ht.ae_history] with x hx
  by_cases hm : x ∈ t.history
  · rw [ht.integrand_eq_of_mem hm, Set.indicator_of_mem (ht.hasHistory_of_mem x hm)]
  · have hχ : t.testFunction c x = 0 := not_ne_iff.1 (mt hx hm)
    rw [ht.integrand_eq_zero_of_notMem hm, eq_comm, Set.indicator_apply_eq_zero]
    exact fun _ ↦ by rw [hχ, coreIntegrand_zero_left]

/-- **A term of a density is a positive measure** (ledger #80): at a field of `t.history` and a
nonvanishing test function the exponent is real (`TermAction.im_eval_eq_zero`,
`TermAction.im_relicPart_eq_zero`), so that `χ exp(exponent) ≥ 0`. -/
theorem IsDensityTerm.isPositive {D : DensityCouplings N C} {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) (hD : D.IsRealOnReal G (S.regularPairs c) S.derived n) :
    t.IsPositive := by
  intro x
  by_cases hx : x ∈ t.history
  · rw [ht.integrand_eq_of_mem hx]
    by_cases hχ : t.testFunction c x = 0
    · simp [hχ]
    refine coreIntegrand_nonneg (t.testFunction_nonneg c x) ?_
    have hb := ht.backgroundIn x hx hχ
    have ha : ((C.spacing 0 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    rw [exponent, Complex.add_im,
      TermAction.im_eval_eq_zero hD ht.real ha (t.isGField_backgroundConfig x) (ht.fluct_mem x hx)
        (ht.boundaryField_mem x hx) hb,
      TermAction.im_relicPart_eq_zero ht.real ha (t.isGField_backgroundConfig x)
        (ht.fluct_mem x hx) (ht.boundaryField_mem x hx) hb.relic, add_zero]
  · rw [ht.integrand_eq_zero_of_notMem hx]

end CoreTerm

namespace Density

variable {C G n} (ϱ : Density C G n)

/-- **`ϱ` is a density of the order `n`** with the numbers `c` and the spaces `S` (Core,
`def:density`): the regular families of the scales `1 ≤ j ≤ n` are in their classes and real at
real pairs, and every term satisfies `CoreTerm.IsDensityTerm`. -/
structure IsDensity (c : DensityConstants C G) (S : DensitySpaces N C) : Prop where
  /-- The families `𝐄^{(j)}` are families of regular terms with the constants
  `(ᾱ₀, ᾱ₁, E₀, κ)`. -/
  regular : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
    (ϱ.couplings.E j hj).IsRegular G (S.regularPairs c j hj) c.E₀ c.κ
  /-- The sums of the families `𝐄^{(j)}` over the torus are invariant under its isometries at the
  minimal configurations of the torus for small data (Core, `def:regular-terms`(iv)). -/
  regular_sum : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
    (ϱ.couplings.E j hj).SumCovariant c.hG hj c.a₀v (S.regularPairs c j hj)
  /-- The families `𝐄^{(j)}_c` are families of regular terms on the pairs of the constructions
  with the bounds `E^c_j` (Core, `def:derived-terms`). -/
  regularC : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
    (ϱ.couplings.Ec j hj).IsRegularAlong G (S.derivedOver j hj) (c.Ec j) c.κ
  /-- The sums of the families `𝐄^{(j)}_c` over the torus are invariant under its isometries at the minimal configurations of the torus for small data
  (Core, `def:derived-terms`(iv)). -/
  regularC_sum : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
    (ϱ.couplings.Ec j hj).SumCovariant c.hG hj c.a₀v (S.derived j hj)
  /-- The regular families are real at the real pairs (ledger #80). -/
  real : ϱ.couplings.IsRealOnReal G (S.regularPairs c) S.derived n
  /-- Every term is a term of a density. -/
  term : ∀ ℓ, (ϱ.term ℓ).IsDensityTerm c ϱ.couplings S

/-- **A density is a positive measure** (Core, `def:density`: "a positive measure `ϱ`"; ledger
#80). -/
theorem IsDensity.isPositive {c : DensityConstants C G} {S : DensitySpaces N C}
    (h : ϱ.IsDensity c S) : ϱ.toDensityExpansion.IsPositive :=
  fun ℓ ↦ (h.term ℓ).isPositive h.real

end Density

end WilsonLoop

end CoreLean
