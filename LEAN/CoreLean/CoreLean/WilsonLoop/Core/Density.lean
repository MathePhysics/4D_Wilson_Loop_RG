import CoreLean.CubeCountTorus
import CoreLean.WilsonLoop.Core.BoundaryGeometry
import CoreLean.WilsonLoop.Core.Collection
import CoreLean.WilsonLoop.Core.ComponentForm
import CoreLean.WilsonLoop.Core.CubeTest
import CoreLean.WilsonLoop.Core.DensityExpansion
import CoreLean.WilsonLoop.Core.EffectiveAction
import CoreLean.WilsonLoop.Core.History
import CoreLean.WilsonLoop.Core.LayerPairSpace
import CoreLean.WilsonLoop.Core.Minimiser
import CoreLean.WilsonLoop.Core.LabelBoundaryField

/-!
# Densities of the order `n` — terms with their data, the density predicate, `ϱ₀`

A density of the order `n` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:density`,
`eq:density`; [WL] `eq:density-expansion`) is a positive measure on the gauge fields `V_n` of
`T^{(n)}` which is a sum over terms of the measures

`𝐓[χ_n(Ω_n) exp(−A(g_n(·)⁻², U_n) + 𝐄_n + 𝐑_n + 𝐁_n − E)]`,

with the conditions (i)–(v) of `def:density`.  The step and the operation of the Core
(`def:step-operation`, `def:r-operation`) read the data of each term: its background `U_n`, its
cut-off functions `φ_j`, its families of terms, its relic terms and its fields.  So a density is
here **data**, a `Density`, whose terms carry all of these, together with a **predicate**,
`Density.IsDensity`, which states the conditions of `def:density`; it is not an existential
statement about a measure.

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm`: a term of a density with its data: the effective-action data
  (`TermAction`), the data of the label, the background on `W⁺`, the fluctuation fields, the
  pending variables, the boundary fields, the formation of the label and the fields with a
  history;
  `CoreTerm.bFamily`, `CoreTerm.relicTerm`: its boundary families and relic terms.
* `CoreLean.WilsonLoop.Density`: a countable family of terms and the data shared by them
  (`DensityCouplings`); `Density.toDensityExpansion`.
* `CoreLean.WilsonLoop.DensityConstants`, `CoreLean.WilsonLoop.DensitySpaces`: the numbers of
  `def:density`, of the minimisers and of the test functions, and the spaces of pairs and classes
  of families on which the terms are defined.
* `CoreTerm.testFunction` (`χ_n(Ω_n)`, concrete), `CoreTerm.exponent`.
* `CoreTerm.IsDensityTerm`, `Density.IsDensity`: Core `def:density`.
* `CoreLean.WilsonLoop.Density.initial`: the density `ϱ₀` of the order `0`.

## Main results

* `CoreLean.WilsonLoop.Density.IsDensity.isPositive`: a density is a positive measure
  (ledger #80: reality of the classes of terms gives positivity).
* `CoreLean.WilsonLoop.Density.isDensity_initial`: `ϱ₀ = e^{−g₀⁻² A} dU` is a density of the
  order `0` (Core, the proof of `thm:inductive`).

## Implementation notes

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
  for the formation of the label which the term carries (`IsDensityTerm.history_eq`,
  `Label.Formation.HasHistory`, Core `def:history`), with the tests of `c.historyTests`; the
  minimisers of the deviation tests are taken in the axial gauge of the transport rule `c.𝔱`
  (`CubeTestParams.deviationTest`, an abstract rule, ledger #117).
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
  `eq:pair-space-derived`); that the trivial pair satisfies it rests on two sorried theorems
  (`derivedCharts_one`, `derivedBounds_one`).  The independence of the chart picked upstream,
  of its base `U₀` (`def:derived-minimiser`, `thm:minimiser`(ii)) and of the real part `U`
  (`lem:derived-real-part`), is not proved.
* **The local form** is required on the bonds with an end in `Ω_n` that meet no relic region of
  the scale `n` (`DensityTerm.HasLocalFormOffRelics`): weaker than the letter of
  `def:density`(iv), resting on the tentative ledger #79.
* **The domains of the boundary and relic terms** are read on `X^♮ ∩ W` (Core, `def:label`): the
  pairs of their domains restrict into the spaces of the pairs on `X^♮ ∩ W`
  (`DensitySpaces.layerPairsIn`, for the sequence of domains of the label and the radii
  `α_{0,n}`, `α_{1,n}`), the families of the relic terms restrict into their classes on `□^♮ ∩ W`
  (`DensitySpaces.relicFamiliesIn`), and the terms depend on the restriction only
  (`BoundaryFamily.ReadsOn`).
* **The classes of terms** (`IsRegular`, `IsRegularAlong`, `RTermFamily.IsBounded`,
  `BoundaryFamily.IsBounded`, `IsRelicTerm`) state every clause of `def:regular-terms`,
  `def:derived-terms` and `def:other-terms` except (ledger #85–#88):
  * the covariance (iv) of the sums at the minimal configurations of the regular families
    (#85(iv));
  * the anchor condition `eq:anchor-move` on the pairs of a relic term which depends on its
    pending variables, which needs the field of the move of `def:evaluation-pairs` (#88, #89);
  * the anchor conditions `eq:anchor-rotation` of the boundary terms of the later scales
    `j > m` which depend on the pending variables of a region (with the radius
    `λ θ^a_m 2^{-(j-m)}`), which need the pending variables of each region (#88, S3g); their
    invariance under the gauge transformations is asked at all rotations (`Set.univ`).

  The boundary terms read the sets of the label (`Label.boundaryGeometry`: supports, the pieces
  in which the boundary field is read, the far parts, the bound of the range).  A component of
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
  depend on pending variables of the type `Pending`;
* the data of the label as a function of the fields (the fields `V_j` on the layers);
* the background `U_n` on the set `W⁺`, as a function of the fields;
* the fluctuation fields of the label and the pending variables of its relic regions, as
  functions of the fields;
* the boundary fields `h_i` at the background, on the bonds `𝖲_i` of the steps which formed the
  label (Core, `def:other-terms`(ii), `def:boundary-field`(ii); `IsDensityTerm.boundaryField_eq`
  ties them to `Label.Formation.boundaryFields`);
* the formation of its label from the empty label by steps and operations, and the set of the
  fields whose data have a history for it (Core, `def:history`).

What these data must satisfy is `CoreTerm.IsDensityTerm`. -/
structure CoreTerm extends DensityTerm C G n where
  /-- The type of the pending variables of the relic regions. -/
  Pending : Type
  /-- The data of the effective action. -/
  action : TermAction N C Pending
  /-- The data of the label at a field: the fields `V_j` on the layers. -/
  data : Field → Data G C.toScales
  /-- The background `U_n` on `W⁺` at a field. -/
  background : Field → SupportField G label.supportPlus
  /-- The fluctuation fields of the label at a field. -/
  fluct : Field → ScaleForms N C.size
  /-- The pending variables of the relic regions at a field. -/
  pending : Field → Pending
  /-- The boundary fields `h_i` of the background at a field. -/
  boundaryField : Field → ScaleForms N C.size
  /-- The formation of the label by steps and operations (Core, `def:history`). -/
  formation : label.Formation
  /-- The fields whose data have a history. -/
  history : Set Field

namespace CoreTerm

variable {C G n} (t : CoreTerm C G n)

/-- The background on the torus, as a gauge field: `U_n` on `W⁺`, continued by the datum `V₀` of
the layer `0`. -/
def backgroundField (x : t.Field) : GField G C.size :=
  (t.background x).extend (t.data x).background

/-- The background on the torus: `U_n` on `W⁺`, continued by the datum `V₀` of the layer `0`. -/
def backgroundConfig (x : t.Field) : Config N C.size :=
  (t.backgroundField x).toConfig

/-- The background of a term is a gauge field with values in `G`. -/
theorem isGField_backgroundConfig (x : t.Field) :
    LatticeKappa.IsGField G (t.backgroundConfig x) :=
  GField.isGField_toConfig _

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
`𝔓_j(X)` and the classes of families of `def:derived-terms`; the classes of families of the relic
terms and the numbers `𝒩_X` of the relic regions (`def:other-terms`(iii)).

The Core's spaces are `DensitySpaces.core`, built from `pairSpace` and `layerPairSpace`; the sets
`𝔓_j` and the classes of families are still parameters of it (ledger #89). -/
structure DensitySpaces where
  /-- `𝔘^c_j(Y; α₀, α₁)`. -/
  pairs : ℕ → (Y : Finset (Site C.size)) → ℝ → ℝ → Set (PairOn N Y)
  /-- `𝔘̃^c_j(Y; α̃₀, α̃₁)` for the sequence of domains `Ω`. -/
  layerPairs : ℕ → (ℕ → Finset (Site C.size)) → (Y : Finset (Site C.size)) → (ℕ → ℝ) →
    (ℕ → ℝ) → Set (PairOn N Y)
  /-- `𝔓_j(X)`. -/
  derived : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)
  /-- The classes of families of the pairs of the constructions. -/
  families : (j : ℕ) → (hj : j ≤ C.k) → (X : Finset (C.pi j hj).Idx) →
    Set (PolydiscFamily (PairOn N ((C.pi j hj).unionSites X)))
  /-- The classes of families of the relic terms of the scale `m` with the support `S`. -/
  relicFamilies : (m : ℕ) → (S : Finset (Site C.size)) →
    Set (PolydiscFamily (PairOn N S × (Site C.size → GLN) × (Fin m → Form1 N C.size)))
  /-- The number `𝒩_X` of a relic region `(X, m)`, given as `(m, X)`. -/
  relicNumber : ℕ × Finset (Site C.size) → ℝ

namespace DensitySpaces

variable {C} (S : DensitySpaces N C)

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

/-- The number `c_dom = 2^{6·2^{10}} + 1` bounding the sum of `e^{-κ d_n(Y)}` over the domains `Y`
containing a given cube, for `κ ≥ κ_c` (Core, `eq:domain-sum`); the sum is bounded in
`CoreLean.domain_sum` (`CoreLean/CubeCount.lean`) and on the torus in `CoreLean.domain_sum_torus`
(`CoreLean/CubeCountTorus.lean`), restated as `CoreLean.WilsonLoop.tsum_exp_neg_size_le_cDom`.
It is irreducible (use `cDom_def`): a definitional-equality check which unfolds it evaluates the
power `2^{6144}` in `ℝ` and exhausts the recursion depth. -/
irreducible_def cDom : ℝ := 2 ^ (6 * 2 ^ 10) + 1

/-- `c_dom ≥ 1`. -/
theorem one_le_cDom : 1 ≤ cDom := by
  rw [cDom_def]
  exact le_add_of_nonneg_left (pow_nonneg zero_le_two _)

/-- `c_dom > 0`. -/
theorem cDom_pos : 0 < cDom := zero_lt_one.trans_le one_le_cDom

/-- The number `κ_c = 2⁹ (6 log 2 + 1)` of the count of the domains (Core, the remark after
`def:density`, `eq:domain-sum`; `lem:cube-count`). -/
def kappaC : ℝ := 2 ^ 9 * (6 * Real.log 2 + 1)

theorem kappaC_pos : 0 < kappaC := by
  unfold kappaC
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

/-- **`eq:domain-sum` on the torus with `κ_c` and `c_dom`** (upstream's
`CoreLean.domain_sum_torus`): for `κ ≥ κ_c` and every cube `x`, the sum of `e^{-κ d(X)}` over the
connected unions `X` of cubes containing `x` converges and is at most `c_dom`; here `d` is
upstream's linear size `CoreLean.size` on the torus. -/
theorem tsum_exp_neg_size_le_cDom {s : ℝ} (hs : 0 < s) {M : ℕ} [NeZero M] {κ : ℝ}
    (hκ : kappaC ≤ κ) (x : Fin 4 → ZMod M) :
    Summable (fun X : {X : Finset (Fin 4 → ZMod M) // x ∈ X ∧ Cubes.IsConn X} ↦
      Real.exp (-κ * size s M X.1)) ∧
    ∑' X : {X : Finset (Fin 4 → ZMod M) // x ∈ X ∧ Cubes.IsConn X},
      Real.exp (-κ * size s M X.1) ≤ cDom := by
  rw [cDom_def]
  exact domain_sum_torus hs hκ x

/-- **The number `𝒩_X = 2 c_dom (104 R_m)⁴ ℓ_m²` of a relic region `(X, m)`**, with
`ℓ_m = log ĝ_m⁻²` (Core, `def:other-terms`(iii)): the bound of the oscillation of a relic term
along the families of the constructions, in units of `B₀`.  It depends on the scale `m` only. -/
def relicCount (C : CubeSystem) (ĝ : ℕ → ℝ) (m : ℕ) : ℝ :=
  2 * cDom * (104 * C.R m) ^ 4 * Real.log ((ĝ m ^ 2)⁻¹) ^ 2

variable {C G} in
/-- **The spaces of the Core** (Core, `def:pair-space`, `def:pair-space-layers`,
`def:other-terms`(iii)): `pairs` are the spaces `𝔘^c_j(Y; α₀, α₁) = 𝔘^c_j(Y; α₀, α₁, α₀)` of
`pairSpace`, `layerPairs` the spaces `𝔘̃^c_j` of `layerPairSpace`, both with the numbers
`β_d ∈ (0, 1)`, `B_r ≥ 1`, `β ∈ (0, 1)` and the fixed data `P.setting` of the condition (iv)
(`CorePairSetting.Derived`), and `relicNumber` the number `𝒩_X` of `relicCount`, with the
couplings `ĝ`.  Still parameters, each a recorded debt (ledger #89): the sets `𝔓_j(X)` and the
classes of families of `def:derived-terms`, the classes of families of the relic terms, and the
couplings `ĝ`. -/
def DensitySpaces.core [NeZero N] (P : PairSpaceParams N C G) (ĝ : ℕ → ℝ)
    (derived : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj))
    (families : (j : ℕ) → (hj : j ≤ C.k) → (X : Finset (C.pi j hj).Idx) →
      Set (PolydiscFamily (PairOn N ((C.pi j hj).unionSites X))))
    (relicFamilies : (m : ℕ) → (S : Finset (Site C.size)) →
      Set (PolydiscFamily (PairOn N S × (Site C.size → GLN) × (Fin m → Form1 N C.size)))) :
    DensitySpaces N C where
  pairs j Y α₀ α₁ := pairSpace P j Y α₀ α₁ α₀
  layerPairs j Ω Y α₀ α₁ := layerPairSpace P Ω j Y α₀ α₁
  derived := derived
  families := families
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

/-- The weight `exp(−g₀⁻² A(V₀))` of the density `ϱ₀` at a gauge field `V₀` of `T^{(0)}`. -/
def initialWeight (g₀ : ℝ) (V : GField G (C.cellNum 0)) : ℂ :=
  Complex.exp (-weightedAction (fun _ ↦ (g₀ ^ 2)⁻¹) (V.cast C.cellNum_zero).toConfig)

/-- The weight of `ϱ₀` is a measurable function of the gauge field. -/
theorem measurable_initialWeight (g₀ : ℝ) : Measurable (initialWeight (C := C) (G := G) g₀) :=
  (Complex.continuous_exp.comp ((continuous_weightedAction _).neg.comp
    (GField.continuous_toConfig.comp (GField.continuous_cast _)))).measurable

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
`def:collection`, which fix the depths `D_j` of the collection (`CollectionRadii`).  The numbers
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
  /-- The bounds `ϱ_j` of the `𝐑`-terms. -/
  ϱ : ℕ → ℝ
  /-- The bound `B₀` of the boundary terms. -/
  B₀ : ℝ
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

/-- **The test function `χ_n(Ω_n)` of a term** (Core, `eq:density`, `def:soft-test`; [WL]
`eq:test-function`): the product over the cubes `□` of `𝗌_n` in `Ω_n` of `χ̄(f_□(V_n)/ε_n)`, at the
block field `V_n` of the field; `χ₀ = 1`. -/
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

/-- The test function is a measurable function of the fields of the term, for a positive softness
`κ_s` (`def:soft-test`). -/
theorem measurable_testFunction (hκ : 0 < c.κs) : Measurable (t.testFunction c) :=
  (c.historyTests.measurable_labelTest hκ t.label).comp t.measurable_toBlock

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

/-- **A term of a density of the order `n`** (Core, `def:density`) with the data `D` shared by the
terms of the density, the numbers `c` and the spaces `S`:

* (`eq:density`) the integrand is `χ_n(Ω_n) exp(exponent)` at the fields with a history and zero
  elsewhere;
* (`def:history`) the fields with a history are those at which the data of the label have a
  history for the formation of the label which the term carries;
* (i) the cut-off functions `φ_j`, `1 ≤ j ≤ n`, have the properties of `def:density`(i); for
  `n ≥ 1` the background is a minimal configuration on `W⁺` for the data of the label at every
  field of the term (a field with a history at which `χ_n(Ω_n)` does not vanish); at the order `0`
  it is the datum `V₀`;
* (iv) the datum `V_n` on the bonds with an end in `Ω_n` is the block field; the measure of the
  term is a product over the components of the region `Z_n` of large fields, with the Haar measure
  on the bonds with an end in `Ω_n` off the relic regions of the scale `n`
  (`DensityTerm.ComponentForm`; ledger #81), so that the term is in local form off these relic
  regions (`IsDensityTerm.hasLocalFormOffRelics`); almost every field at which `χ_n(Ω_n)` does not
  vanish has a history;
* (iii) the domains of the `𝐑`-terms which carry no term of `𝐑_n` are the collected domains of
  `def:collection`, with the depths of `c.collection` (ledger #90);
* (iii) the families `𝐑^{(j)}`, `𝐁^{(j)}`, `1 ≤ j ≤ n`, and the relic terms are in their classes
  (`def:other-terms`), the boundary and relic terms reading the pairs on `X^♮ ∩ W` only
  (`def:label`): their domains restrict into the spaces on `X^♮ ∩ W`, and their values depend on
  the restriction only;
* (v) at every field of the term the background lies in the domains of the terms;
* the families and relic terms take real values at real arguments (ledger #80), and the
  fluctuation and boundary fields are real at the fields with a history.

Departures, each recorded in the ledger:

* At the order `0` the Core's condition (i) asks for the minimal configuration in `𝔘(a^v_0)` with
  the data `V₀`, which does not exist when `V₀` is not regular, while the proof of
  `thm:inductive` takes `V₀` as the background of `ϱ₀`; we follow the latter (tentative).
* (iv) is **weaker than the letter of `def:density`(iv)**: the Haar factor is on the bonds with
  an end in `Ω_n` off the relic regions of the scale `n` only (`DensityTerm.haarBonds`), resting on
  the tentative ledger #79; if #79 is refuted, the Haar factor of `componentForm` reverts to
  `innerBonds`.  The measures `τ_X` are σ-finite (the Core: positive) and free of the background
  (their relic terms are factors of the integrand, `Core/DensityExpansion.lean`).
* (iii) **misses the last clause of `def:density`(iii)**: the collected boundary terms of the
  families `𝐑^{(j)}` with `m_j = m` (`def:collection`(ii)) are not yet defined, so they are not
  placed among the boundary terms of the scale `m` (ledger #113, gate #97).
* (i) asks the background to be minimal, not to be the axial representative; the boundary and
  relic terms are not invariant under a gauge transformation of the background alone, so the
  representative is part of the data of the term (the construction takes the axial one, S3e).
* **Unconstrained data, recorded as debts**: the spaces and classes are a parameter
  `S : DensitySpaces N C`; the Core's are `DensitySpaces.core`, in which the sets `𝔓_j` and the
  classes of families are still parameters (ledger #89).
  The constructions must set them to the Core's objects before a conclusion about a constructed
  density is faithful. -/
structure IsDensityTerm (D : DensityCouplings N C) (S : DensitySpaces N C) : Prop where
  /-- `eq:density`: the function under the operation, zero off the fields with a history. -/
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
  /-- (`def:history`) The fields with a history are those at which the data of the label have a
  history for the formation of the label, with the tests of `c`. -/
  history_eq : ∀ x, x ∈ t.history ↔ t.formation.HasHistory c.historyTests (t.data x)
  /-- (`def:other-terms`(ii), last sentence) The boundary fields are `h_i = 𝐇^{(i-1)}(U_n)`, the
  fields `eq:covariant-boundary-field` of the steps which formed the label, at the background;
  formed with the numbers `c.boundaryParams`, which carry the Core's conditions `M ≥ L² M_c` and
  `M_c ≥ L R₂ M₁` on the block sizes (`DensityConstants.eMc_add_two_le`,
  `DensityConstants.L_mul_R₂_mul_M₁_le`). -/
  boundaryField_eq : ∀ x, t.boundaryField x =
    t.formation.boundaryFields c.boundaryParams (t.backgroundField x)
  /-- (iv) Almost every field at which `χ_n(Ω_n)` does not vanish has a history. -/
  ae_history : ∀ᵐ x ∂t.measure, t.testFunction c x ≠ 0 → x ∈ t.history
  /-- (iii) The domains which carry no term of `𝐑_n` are the collected domains (Core,
  `def:collection`; ledger #90). -/
  collection : t.action.IsCollection t.label c.collection
  /-- (iii) The families of `𝐑`-terms. -/
  rTerm : ∀ j : Fin n, (t.rFamily j).IsBounded G
    (fun X ↦ S.pairs (j + 1) ((t.rFamily j).sites X) (c.α₀ (j + 1)) (c.α₁ (j + 1)))
    (C.r (j + 1) (t.label.succ_le_k j)) (c.ϱ (j + 1)) c.κ
  /-- (iii) The families of boundary terms, with some radii of rotation and of the boundary
  fields and a margin, inside the spaces of the pairs on `X^♮ ∩ W`. -/
  boundary : ∀ j : Fin n, ∃ ρ : BoundaryRadii,
    (t.bFamily j).IsBounded G (t.label.boundaryDomains j)
      (fun X ↦ S.layerPairsIn (j + 1) t.label.Ω c.α₀ c.α₁ t.label.support
        ((t.bFamily j).support X)) t.label.Ω ρ
      (t.label.boundaryGeometry (j + 1) (t.label.succ_le_k j)) t.formation.boundaryBonds Set.univ
      c.B₀ c.κ
  /-- (iii) The relic terms, inside the spaces of the pairs on `□^♮ ∩ W`. -/
  relic : ∀ r (hr : r ∈ t.label.relics), ∃ ρ : BoundaryRadii,
    (t.relicTerm r hr).term.IsRelicTerm G (t.relicTerm r hr).cube
      (fun X ↦ S.layerPairsIn r.1 t.label.Ω c.α₀ c.α₁ t.label.support
        ((t.relicTerm r hr).term.support X))
      t.label.Ω ρ (t.label.boundaryGeometry r.1 (t.label.relic_scale_le_k hr))
      t.formation.boundaryBonds
      (S.relicFamiliesIn r.1 t.label.support
        ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube}))
      c.B₀ (S.relicNumber r) (C.relicAnchors r) (C.anchorConst * c.collection.ρ₂ r.1)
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
  /-- (v) At the fields of the term the background lies in the domains of the terms. -/
  backgroundIn : ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    t.action.BackgroundIn t.label (C.spacing 0) c.hG (S.regularPairs c) S.derived
      (t.backgroundConfig x) (t.fluct x) (t.pending x) (t.boundaryField x)
  /-- The families and the relic terms of the term are real at real arguments (ledger #80). -/
  real : t.action.IsRealOnReal G n
  /-- The fluctuation fields are real at the fields with a history. -/
  fluct_mem : ∀ x ∈ t.history, ∀ i μ y, t.fluct x i μ y ∈ G.lie
  /-- The boundary fields are real at the fields with a history. -/
  boundaryField_mem : ∀ x ∈ t.history, ∀ i μ y, t.boundaryField x i μ y ∈ G.lie

variable {t c}

/-- A term of a density is in local form off the relic regions of the scale `n`. -/
theorem IsDensityTerm.hasLocalFormOffRelics {D : DensityCouplings N C} {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) : t.HasLocalFormOffRelics :=
  ht.componentForm.some.hasLocalFormOffRelics

/-- **A term of a density is a positive measure** (ledger #80): at a field with a history and a
nonvanishing test function the exponent is real (`TermAction.im_eval_eq_zero`,
`TermAction.im_relicPart_eq_zero`), so that `χ exp(exponent) ≥ 0`. -/
theorem IsDensityTerm.isPositive {D : DensityCouplings N C} {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) (hD : D.IsRealOnReal G (S.regularPairs c) S.derived n) :
    t.IsPositive := by
  intro x
  rw [ht.integrand_eq]
  by_cases hx : x ∈ t.history
  · rw [Set.indicator_of_mem hx]
    by_cases hχ : t.testFunction c x = 0
    · simp [coreIntegrand, hχ]
    refine coreIntegrand_nonneg (t.testFunction_nonneg c x) ?_
    have hb := ht.backgroundIn x hx hχ
    have ha : ((C.spacing 0 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    rw [exponent, Complex.add_im,
      TermAction.im_eval_eq_zero hD ht.real ha (t.isGField_backgroundConfig x) (ht.fluct_mem x hx)
        (ht.boundaryField_mem x hx) hb,
      TermAction.im_relicPart_eq_zero ht.real ha (t.isGField_backgroundConfig x)
        (ht.fluct_mem x hx) (ht.boundaryField_mem x hx) hb.relic, add_zero]
  · rw [Set.indicator_of_notMem hx]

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
  /-- The families `𝐄^{(j)}_c` are families of regular terms on the pairs of the constructions
  with the bounds `E^c_j` (Core, `def:derived-terms`). -/
  regularC : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
    (ϱ.couplings.Ec j hj).IsRegularAlong G (S.families j hj) (S.derived j hj) (c.Ec j) c.κ
  /-- The regular families are real at the real pairs (ledger #80). -/
  real : ϱ.couplings.IsRealOnReal G (S.regularPairs c) S.derived n
  /-- Every term is a term of a density. -/
  term : ∀ ℓ, (ϱ.term ℓ).IsDensityTerm c ϱ.couplings S

/-- **A density is a positive measure** (Core, `def:density`: "a positive measure `ϱ`"; ledger
#80). -/
theorem IsDensity.isPositive {c : DensityConstants C G} {S : DensitySpaces N C}
    (h : ϱ.IsDensity c S) : ϱ.toDensityExpansion.IsPositive :=
  fun ℓ ↦ (h.term ℓ).isPositive h.real

/-! ### The density `ϱ₀` of the order `0` -/

omit [NeZero N] in
/-- **The term of the density `ϱ₀`** (Core, the proof of `thm:inductive`): the label of the order
`0`, the gauge field `V₀` of `T^{(0)}` as its field with the product of the Haar measures, the
identity map, the integrand `e^{−g₀⁻² A(V₀)}`, the background `V₀`, and no terms besides the
action. -/
@[simps -fullyApplied measure toBlock integrand label action data background fluct pending
  boundaryField formation history]
def initialTerm (g₀ : ℝ) : CoreTerm C G 0 where
  Field := GField G (C.cellNum 0)
  measure := haarField G (C.cellNum 0)
  toBlock := id
  measurable_toBlock := measurable_id
  integrand := initialWeight g₀
  measurable_integrand := measurable_initialWeight g₀
  label := Label.zero C
  Pending := PUnit
  action := TermAction.ofCutoff (fun _ _ ↦ 0) 0
  data := Data.ofZero
  background V := SupportField.restrict _ (Data.ofZero V).background
  fluct _ := 0
  pending _ := PUnit.unit
  boundaryField _ := 0
  formation := .zero
  history := Set.univ

omit [NeZero N] in
/-- **The density `ϱ₀` of the order `0`** (Core, `thm:inductive`; [WL] `def:construction`): the
measure `e^{−g₀⁻² A(V₀)} dV₀` on the gauge fields of `T^{(0)}`, with the one term
`initialTerm g₀`.  The couplings `g` are those of the system of parameters; `ϱ₀` reads `g₀`
only. -/
def initial (g : ℕ → ℝ) : Density C G 0 where
  Index := PUnit
  term _ := initialTerm (g 0)
  couplings := DensityCouplings.ofCoupling g

omit [NeZero N] in
/-- The background of the term of `ϱ₀` is its field `V₀`. -/
theorem backgroundConfig_initialTerm (g₀ : ℝ) :
    (initialTerm g₀).backgroundConfig =
      fun V : GField G (C.cellNum 0) ↦ (V.cast C.cellNum_zero).toConfig := by
  funext V
  rw [CoreTerm.backgroundConfig, CoreTerm.backgroundField, initialTerm_background,
    initialTerm_data]
  exact congrArg GField.toConfig
    ((SupportField.extend_restrict (Data.ofZero V).background).trans (Data.background_ofZero V))

/-- **The term of `ϱ₀` is a term of a density of the order `0`** (Core, the proof of
`thm:inductive`), for every choice of numbers and spaces. -/
theorem isDensityTerm_initialTerm (g : ℕ → ℝ) (c : DensityConstants C G)
    (S : DensitySpaces N C) :
    (initialTerm (g 0)).IsDensityTerm c (DensityCouplings.ofCoupling g) S where
  integrand_eq V := by
    rw [Set.indicator_of_mem (by rw [initialTerm_history]; trivial), initialTerm_integrand,
      CoreTerm.exponent, TermAction.eval_of_ord_zero, TermAction.relicPart_of_ord_zero,
      backgroundConfig_initialTerm]
    simp [initialWeight, coreIntegrand]
  cutoff _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  background_isMinimal h := absurd h (by norm_num)
  background_eq_data _ _ := rfl
  data_eq_toBlock V b _ := by
    rw [initialTerm_data, initialTerm_toBlock]
    exact congrFun (congrFun (Data.ofZero_zero V) b.1) b.2
  history_eq _ := iff_of_true trivial trivial
  boundaryField_eq _ := rfl
  componentForm := ⟨DensityTerm.ComponentForm.ofOrdZero _ (MeasurableEquiv.refl _)
    (MeasurePreserving.id _) fun _ ↦ rfl⟩
  ae_history := Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _
  collection := TermAction.isCollection_of_ord_zero _ _
  rTerm j := j.elim0
  boundary j := j.elim0
  relic _ hr := by simp at hr
  relic_cube _ hr := by simp at hr
  boundary_readsOn j := j.elim0
  relic_readsOn _ hr := by simp at hr
  backgroundIn _ _ _ :=
    { regular := fun j ↦ j.elim0
      rTerm := fun j ↦ j.elim0
      boundary := fun j ↦ j.elim0
      relic := fun _ hr ↦ by simp at hr }
  real := TermAction.isRealOnReal_zero _ _
  fluct_mem _ _ _ _ _ := G.zero_mem_lie
  boundaryField_mem _ _ _ _ _ := G.zero_mem_lie

/-- **`ϱ₀` is a density of the order `0`** (Core, the proof of `thm:inductive`: "it has one term,
with the empty label, the background `V₀`, the Haar measure as its operation, and no terms in the
exponent besides the action"), for every choice of numbers and spaces. -/
theorem isDensity_initial (g : ℕ → ℝ) (c : DensityConstants C G) (S : DensitySpaces N C) :
    (initial (C := C) (G := G) g).IsDensity c S where
  regular _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  regularC _ _ h1 h0 := absurd (h1.trans h0) (by norm_num)
  real := DensityCouplings.isRealOnReal_zero _ _
  term _ := isDensityTerm_initialTerm g c S

end Density

end WilsonLoop

end CoreLean
