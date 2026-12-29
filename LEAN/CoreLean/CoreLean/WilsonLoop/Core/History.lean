module

public import CoreLean.WilsonLoop.Core.BoxWeightSupport
public import CoreLean.WilsonLoop.Core.CubeTest
public import CoreLean.WilsonLoop.Core.DeviationTest
public import CoreLean.WilsonLoop.Core.FieldAverageDomain
public import CoreLean.WilsonLoop.Core.LatticeSymmLinearPart
public import CoreLean.WilsonLoop.Core.ROperationParams
public import CoreLean.WilsonLoop.Core.RLabel
public import CoreLean.WilsonLoop.Core.StepRegions
public import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# Data with a history

This file formalises the formation of a label from the empty label by steps and operations, and
the condition that data of a formed label *have a history*, Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:history`.  The densities of the
Core vanish at the data which have no history (Core, `def:density`(iv), the text after
`def:history`); `CoreLean.WilsonLoop.CoreTerm.IsDensityTerm` asks that the data have a history,
in the sense here, at every field of the measurable set `CoreTerm.history` which a term carries.

## The definition of the Core

A label is formed from the empty label of the order `0` by steps (`def:step-regions`), each
forming a label of the order `n + 1` from one of the order `n`, and by operations (the text after
`lem:r-integrals`), each forming a new label of the order `n` from one of the order `n`.  Whether
data `V` of the label have a history is defined by induction on the formation:

* (i) for the empty label, every gauge field `V₀` on `T^{(0)}` has a history;
* (ii) if the label is formed by a step from a label of the order `n`, then `V` has a history if
  there is a gauge field `V_n` on the bonds of `T^{(n)}` with an end in `Ω_n` such that (a) `V_n`
  equals `V` on the bonds of the layer `n` of the new sequence and `M(V_n)` equals `V` on the
  bonds of the layer `n + 1`; (b) the data `V'` of the old label which equal `V` on the layers
  below `n` and `V_n` on the layer `n` have a history, and `χ_n(Ω_n)` does not vanish at `V'`;
  (c) no factor of the test functions of `def:step-regions`(i) and (iii) for the cubes of
  `Ω_{n+1}^{∼2}` vanishes at `V_n`;
* (iii) if the label is formed by an operation of the order `n`, with `𝒵` the union of the
  small and old components in which the two labels differ, then `V` has a history if there is
  data `W` of the old label such that (a) `W` has a history and `χ_n(Ω_n)` does not vanish at
  `W`; (b) `V` equals `W` on the bonds of the layers with no end in `𝒵^{∼-2}`, the operation `∼`
  being that of `𝗋_n`; (c) for every relic region `(Y, n)` of the new label, a component of `𝒵`
  which the operation leaves in the region of large fields, the function `χ_{n,Λ}` of `Y`
  (`def:box-background`(i)) does not vanish at `V`, and there is an isometry `r` for which `V`
  equals `id` on the bonds of `G_r` and `w^r_Y(V) ≠ 0` (`eq:box-weight`).

## The definitions here

* `CoreLean.WilsonLoop.Label.Formation`: an inductive family, a formation of a label from
  `Label.zero` by steps (`Label.step`) and operations (`Label.rLabel`).
* `CoreLean.WilsonLoop.HistoryTests`: the numbers and functions of the tests which the history
  reads: the numbers of the plaquette tests, the softness `κ_s`, the thresholds `ε_j` and `ϑ_j`,
  and the transport rule `𝔱` of the axial gauge of the minimisers of the deviation tests.
* `CoreLean.WilsonLoop.HistoryTests.regionTest`: the test function `χ_j(X)` of a set of sites;
  `HistoryTests.labelTest`: the test function `χ_n(Ω_n)` of a label, over the cubes of `𝗌_n` in
  `Ω_n` which lie in none of the sets `Y^{∼-6}` of its relic regions `(Y, n)`
  (`Label.densityTestRegion`).
* `CoreLean.WilsonLoop.HistoryTests.plaquetteTestProduct`, `.deviationTestProduct`: the products of
  the soft test functions of `def:step-regions`(i) and (iii) over the cubes of a set.
* `CoreLean.WilsonLoop.HistoryTests.StepTestsPass`: no factor of these tests of the cubes of
  `Ω_{n+1}^{∼2}` vanishes, `def:history`(ii)(c).
* `CoreLean.WilsonLoop.Data.withStep`: data with given fields on the layers `n` and `n + 1`;
  `Data.afterStep`: the data after a step, the label's below `n`, `V_n` and `M(V_n)`.
* `CoreLean.WilsonLoop.HistoryNumbers`: the numbers of all the tests of a history, those of the
  steps (`HistoryTests`), the data of the operations of all orders and the number `boxSmallness`
  of the critical sets of the backgrounds of the boxes.
* `CoreLean.WilsonLoop.Label.relicField`: the field `V_n` on the bonds with an end in a component
  `Y`, and `1` elsewhere, at which the tests of a relic region are read.
* `CoreLean.WilsonLoop.HistoryNumbers.RelicTestsPass`, `.OperationTestsPass`: `χ_{n,Λ} ≠ 0` and,
  for some isometry `r`, `V_n = 1` on `G_r` and `w^r_Y(V_n) ≠ 0`, at a relic region `(Y, n)`,
  respectively at every relic region which an operation forms, `def:history`(iii)(c).
* `CoreLean.WilsonLoop.Label.Formation.HasHistory`: `def:history`.

## Main results

* `CoreLean.WilsonLoop.Label.Formation.hasHistory_zero`, `.hasHistory_step`,
  `.hasHistory_operation`: the clauses (i)-(iii); `.hasHistory_step_iff_afterStep`: (ii) through
  the data after the step.
* `CoreLean.WilsonLoop.Label.Formation.hasHistory_congr`: whether data have a history depends
  only on their values on the bonds of the layers of the label, the data of the label.
* `HistoryTests.regionTest_succ_unionSites` and `HistoryTests.deviationTestProduct_unionSites`
  write the plaquette and deviation tests on a union of cubes of `𝗋_{n+1}` as products over
  the cubes of `𝗌_{n+1}` in the union.
* `CoreLean.WilsonLoop.HistoryTests.regionTest_gauge`, `.labelTest_gauge`,
  `.plaquetteTestProduct_gauge`: the test functions `χ_j(X)`, `χ_n(Ω_n)` and the plaquette tests
  of a step are invariant under every gauge transformation of `T^{(j)}`, in particular under the
  gauge fixing in the proof of `thm:step-identity` (the hypothesis of
  `CoreLean.WilsonLoop.TransportRule.integral_eq_integral_gaugeFixingWeight_smul`).

## Implementation notes

* **Data.**  As everywhere in the Core files (`CoreLean.WilsonLoop.Data`), data are gauge fields
  `V_j` on the whole lattices `T^{(j)}`, of which only the values on the bonds of the layers are
  the data of the label (`hasHistory_congr`).  Accordingly the field `V_n` of (ii) is a gauge
  field on all of `T^{(n)}`, and `V'` is `Function.update V n V_n`.  The tests read `V_n` through
  the test functions, which are defined on all gauge fields.  This resolves a gap of the source:
  the plaquette tests of the cubes of `Ω_n` near its boundary read `V_n` on bonds of `□^{∼4}`
  with no end in `Ω_n` (`def:cube-minimiser`(ii)), while the remark after `def:density` says that
  `χ_n(Ω_n)` tests the data of the layer `n` only (ledger #130).  Here the
  existential over `V_n` leaves the values off the bonds with an end in `Ω_n` free, so that a
  history asks only that *some* continuation of the layer data pass the tests.
* **The deviation test.**  The functions `f'_{□'}(V_n)` of `eq:deviation-test` are
  `CubeTestParams.deviationTest` (`Core/DeviationTest.lean`): they read the minimiser
  `U_{n+1,□'}(M(V_n))` of the cube in the axial gauge of the transport rule `𝔱` of
  `HistoryTests` (an abstract parameter, ledger #117; the Core takes the mean transports).
* **The cubes of `Ω_{n+1}^{∼2}`** are the cubes of `𝗌_{n+1}` contained in the union of the cubes
  of `enlargeIter 2 Ω_{n+1}` of `𝗋_{n+1}` (`Label.stepTestRegion`).  Each is a cube of `D₁` and
  of `D₃` outside `𝖯` and `𝖰` (the remark after `def:history`), so that `f'` is defined at it.
* **The relic regions.**  The tests of (iii)(c) are functions of the field `V_n` on the bonds of
  `T^{(n)}` with an end in `Y`, the data of the new label in `Y`; the Lean functions
  (`CubeTestParams.boxTestFactor`, `CubeTestParams.IsBoxWeightSupport`) take a whole field, and
  are evaluated at the field equal to `V_n` on these bonds and to `1` elsewhere
  (`Label.relicField`), so that the condition reads the data of the label only
  (`hasHistory_congr`).  Their numbers, the data of the operation of the order `n` and the
  number `boxSmallness`, are part of `HistoryNumbers`, as the numbers of the tests of the steps
  are.
* **The small and old components.**  The Core's `𝒵` of (iii) is a union of small and old
  components; `Label.RChoice` does not record that its treated components are, so (iii) asks it
  of the operation (`Label.RChoice.TreatsSmallOld`, with the data `op n` of `HistoryNumbers`).
  Without it a relic region could have an empty box `Λ_Y` (at an order at which no component is
  small and old, e.g. `n = 1`), and (c) would not bound the data in `Y^{∼-6}`.
* **Measurability.**  The set of the data with a history is analytic, and is not shown to be
  Borel; a term of a density carries a Borel subset of it (see the implementation note "The
  history set of a term" of `Core/Density.lean`).
* **The group.**  The statements do not assume the group connected; the Core's group is compact
  and connected (`sec:group`).
-/

@[expose] public section

open Finset

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

noncomputable section

variable {N : ℕ}

/-! ### Formations of labels -/

namespace Label

variable {C : CubeSystem}

/-- **A formation of a label** (Core, `def:history`): the label is formed from the empty label of
the order `0` by steps, each forming a label of the order `n + 1` from one of the order `n`
(`Label.step`, `def:step-regions`), and by operations, each forming the new label of the order `n`
from one of the order `n` (`Label.rLabel`, the text after `lem:r-integrals`).  A formation records
the choices of every step and operation; it is data, not a property of the label.

The operations are admitted at every order, `n = 0` included, and for any choice of treated
components with the properties of `Label.RChoice`; that the components of an operation are small
and old (`def:reduced-regions`), so that the formation is one which the construction makes, is
a predicate on formations to be added with the operation. -/
inductive Formation : {n : ℕ} → Label C n → Type
  /-- The empty label of the order `0`. -/
  | zero : Formation (Label.zero C)
  /-- A step forms a label of the order `n + 1` from a formed label of the order `n`. -/
  | step {n : ℕ} {ℓ : Label C n} (f : Formation ℓ) (hk : n < C.k) (σ : ℓ.StepChoice hk)
      (hLR : 27 < 8 * C.L * C.R (n + 1)) : Formation (ℓ.step σ hLR)
  /-- An operation of the order `n` forms the new label from a formed label of the order `n`. -/
  | operation {n : ℕ} {ℓ : Label C n} (f : Formation ℓ) (ρ : ℓ.RChoice)
      (hLR : 27 < C.L * C.R n) : Formation (ℓ.rLabel ρ hLR)

/-- The set `Ω_{n+1}^{∼2}` of a step, whose cubes of `𝗌_{n+1}` carry the tests which a history
records (Core, `def:history`(ii)(c)): the union of the cubes of `𝗋_{n+1}` within two cubes of
`Ω_{n+1}`. -/
def stepTestRegion {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (Ω : ℓ.newRegions hk) :
    Finset (Site C.size) :=
  (C.r (n + 1) hk).unionSites (enlargeIter 2 ↑Ω)

/-- The new region `Ω_{n+1}` of a step lies in `Ω_{n+1}^{∼2}`. -/
theorem unionSites_region_subset_stepTestRegion {n : ℕ} (ℓ : Label C n) {hk : n < C.k}
    (Ω : ℓ.newRegions hk) : (C.r (n + 1) hk).unionSites Ω ⊆ ℓ.stepTestRegion Ω :=
  unionSites_mono (subset_enlargeIter _ _)

/-- A cube of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}` is a cube of `Ω^{∼2}_{n+1}`: the tests of a step are
taken at it. -/
theorem mem_inner_stepTestRegion_of_mem_innerCubes {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {Ω : ℓ.newRegions hk} {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ C.innerCubes hk Ω) : c ∈ (C.s (n + 1) hk).inner (ℓ.stepTestRegion Ω) := by
  rw [stepTestRegion, inner_unionSites_of_dvd (C.s_side_dvd_r hk)]
  exact refine_mono ((shrink_subset 1 _).trans (subset_enlargeIter 2 _)) hc

/-- `𝒵^{∼-2}` (Core, `def:history`(iii)(b)): the union of the cubes of `𝗋_n` in the region `𝒵`
of an operation which lie two cubes deep in it. -/
def RChoice.shrunkRegion {n : ℕ} {ℓ : Label C n} (ρ : ℓ.RChoice) : Finset (Site C.size) :=
  (C.r n ℓ.ord_le).unionSites (shrink 2 ((C.r n ℓ.ord_le).inner ρ.region))

theorem RChoice.shrunkRegion_subset_region {n : ℕ} {ℓ : Label C n} (ρ : ℓ.RChoice) :
    ρ.shrunkRegion ⊆ ρ.region :=
  (unionSites_mono (shrink_subset _ _)).trans (unionSites_inner_subset _)

/-! ### The layers of a label -/

/-- A label has no bonds in its layers above its order. -/
theorem layerBonds_of_lt {n : ℕ} (ℓ : Label C n) {j : ℕ} (hj : j ≤ C.k) (hnj : n < j) :
    ℓ.toDomainSeq.layerBonds j hj = ∅ := by
  rw [DomainSeq.layerBonds_eq_sdiff]
  change C.bondsMeeting j hj (ℓ.Ω j) \ _ = ∅
  rw [ℓ.Ω_of_lt j hnj, Scales.bondsMeeting_empty, empty_sdiff]

/-- **The layer of a label at its own order** is the set of the bonds with an end in `Ω_n`
(`Ω_{n+1}` is empty). -/
theorem layerBonds_self {n : ℕ} (ℓ : Label C n) :
    ℓ.toDomainSeq.layerBonds n ℓ.ord_le = C.bondsMeeting n ℓ.ord_le (ℓ.Ω n) := by
  rw [DomainSeq.layerBonds_eq_sdiff]
  change _ \ C.bondsMeeting n ℓ.ord_le (ℓ.Ω (n + 1)) = _
  rw [ℓ.Ω_of_lt (n + 1) n.lt_succ_self, Scales.bondsMeeting_empty, sdiff_empty]
  rfl

/-- A step keeps the layers below its order. -/
theorem layerBonds_step_of_lt {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) {j : ℕ} (hj : j ≤ C.k) (hjn : j < n) :
    (ℓ.step σ hLR).toDomainSeq.layerBonds j hj = ℓ.toDomainSeq.layerBonds j hj := by
  simp only [DomainSeq.layerBonds_eq_sdiff]
  change C.bondsMeeting j hj ((ℓ.step σ hLR).Ω j) \ C.bondsMeeting j hj ((ℓ.step σ hLR).Ω (j + 1))
    = C.bondsMeeting j hj (ℓ.Ω j) \ C.bondsMeeting j hj (ℓ.Ω (j + 1))
  rw [ℓ.step_Ω_of_ne σ hLR (by omega), ℓ.step_Ω_of_ne σ hLR (by omega)]

end Label

/-! ### The tests which a history records -/

/-- **The numbers and functions of the tests which a history records** (Core, `def:history`,
`def:soft-test`, `def:step-regions`(i) and (iii)): the numbers of the plaquette tests `f_□`, the
softness `κ_s` and the thresholds `ε_j` of the plaquette tests, the numbers `ϑ_j` (the deviation
test of the step `j + 1` has the threshold `2 ϑ_j`), and the transport rule `𝔱` of the axial
gauge in which the minimisers of the deviation tests `f'_{□'}(V_j)` are taken
(`CubeTestParams.deviationTest`, `eq:deviation-test`; an abstract rule, ledger #117). -/
structure HistoryTests (C : CubeSystem) (G : GaugeGroup N) where
  /-- The numbers of the plaquette tests. -/
  cubeTest : CubeTestParams C G
  /-- The softness `κ_s` of the test functions. -/
  κs : ℝ
  /-- The thresholds `ε_j` of the plaquette tests. -/
  ε : ℕ → ℝ≥0∞
  /-- The numbers `ϑ_j`: `2 ϑ_j` is the threshold of the deviation tests of the step `j + 1`. -/
  ϑ : ℕ → ℝ≥0∞
  /-- The transport rule of the axial gauge of the minimisers of the deviation tests. -/
  𝔱 : TransportRule G C.toScales

namespace HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryTests C G)

/-- **The test function `χ_j(X)` of a set `X` of sites** at a gauge field `V_j` of `T^{(j)}`
(Core, `eq:density`, `def:soft-test`, `eq:step-identity`): the product over the cubes `□` of `𝗌_j`
in `X` of `χ̄(f_□(V_j) / ε_j)`; `χ₀ = 1`.  The test function of a label is `χ_n(Ω_n)`
(`labelTest`, the product over the cubes of `𝗌_n` in `Ω_n` which lie in none of the sets `Y^{∼-6}`
of the relic regions `(Y, n)`), and the step to the order `n + 1` keeps `χ_n(Ω_n \ Ω^∼_{n+1})`, with
the same cubes omitted. -/
def regionTest (j : ℕ) (hj : j ≤ C.k) (X : Finset (Site C.size)) (V : GField G (C.cellNum j)) :
    ℝ :=
  if j = 0 then 1 else H.cubeTest.testProduct j hj H.κs (H.ε j) X V

@[simp]
theorem regionTest_zero (hj : 0 ≤ C.k) (X : Finset (Site C.size)) (V : GField G (C.cellNum 0)) :
    H.regionTest 0 hj X V = 1 := by
  simp [regionTest]

theorem regionTest_of_ne_zero {j : ℕ} (hj0 : j ≠ 0) (hj : j ≤ C.k) (X : Finset (Site C.size))
    (V : GField G (C.cellNum j)) :
    H.regionTest j hj X V = H.cubeTest.testProduct j hj H.κs (H.ε j) X V := by
  simp [regionTest, hj0]

/-- The test function of a set of sites takes its values in `[0, 1]`. -/
theorem regionTest_mem_Icc (j : ℕ) (hj : j ≤ C.k) (X : Finset (Site C.size))
    (V : GField G (C.cellNum j)) : H.regionTest j hj X V ∈ Set.Icc (0 : ℝ) 1 := by
  unfold regionTest
  split_ifs
  · simp
  · exact CubeTestParams.testProduct_mem_Icc ..

/-- The test function of a set of sites is a Borel function of the field. -/
theorem measurable_regionTest (j : ℕ) (hj : j ≤ C.k)
    (X : Finset (Site C.size)) : Measurable (H.regionTest j hj X) := by
  unfold regionTest
  split_ifs
  · exact measurable_const
  · exact CubeTestParams.measurable_testProduct _ _ _ _ _

/-- **The test function `χ_j(X)` is gauge invariant**: `χ_j(X)(V_j^u) = χ_j(X)(V_j)` for every
gauge transformation `u` of `T^{(j)}`, each plaquette test being so (`cubeTest_gauge`).  This is
the invariance of the test functions under the group `𝒰` of the gauge fixing in the proof of
`thm:step-identity`; it holds for all `u`, and it needs no uniqueness of the minimiser of
`thm:minimiser` (the test is the supremum over all minimisers). -/
theorem regionTest_gauge (j : ℕ) (hj : j ≤ C.k) (X : Finset (Site C.size))
    (V : GField G (C.cellNum j)) (u : Site (C.cellNum j) → G.carrier) :
    H.regionTest j hj X (V.gauge u) = H.regionTest j hj X V := by
  simp only [regionTest, H.cubeTest.testProduct_gauge]

/-- **The test function `χ_n(Ω_n)` of a label** at a gauge field `V_n` of `T^{(n)}` (Core,
`def:density`, `eq:density`, `def:soft-test`): the product of `χ̄(f_□(V_n) / ε_n)` over the
cubes `□` of `𝗌_n` in `Ω_n` which lie in none of the sets `Y^{∼-6}` of the relic regions `(Y, n)`
of the label, the operation `∼` being that of `𝗋_n`; `χ₀ = 1`.  It is `regionTest` at the region
`Label.densityTestRegion` of the label, `Ω_n` without the sets `Y^{∼-6}`, whose cubes of `𝗌_n` are
these cubes (`Label.mem_inner_densityTestRegion`). -/
def labelTest {n : ℕ} (ℓ : Label C n) (V : GField G (C.cellNum n)) : ℝ :=
  H.regionTest n ℓ.ord_le ℓ.densityTestRegion V

@[simp]
theorem labelTest_of_ord_zero (ℓ : Label C 0) (V : GField G (C.cellNum 0)) :
    H.labelTest ℓ V = 1 :=
  H.regionTest_zero ..

theorem labelTest_of_ne_zero {n : ℕ} (hn : n ≠ 0) (ℓ : Label C n) (V : GField G (C.cellNum n)) :
    H.labelTest ℓ V = H.cubeTest.testProduct n ℓ.ord_le H.κs (H.ε n) ℓ.densityTestRegion V :=
  H.regionTest_of_ne_zero hn ..

/-- For a label with no relic region of its own order the test function is `χ_n(Ω_n)`, the
product over all the cubes of `𝗌_n` in `Ω_n`. -/
theorem labelTest_of_relicsAt_eq_empty {n : ℕ} (ℓ : Label C n) (h : ℓ.relicsAt n = ∅)
    (V : GField G (C.cellNum n)) : H.labelTest ℓ V = H.regionTest n ℓ.ord_le (ℓ.Ω n) V := by
  rw [labelTest, ℓ.densityTestRegion_eq_Ω h]

/-- The test function of a label takes its values in `[0, 1]`. -/
theorem labelTest_mem_Icc {n : ℕ} (ℓ : Label C n) (V : GField G (C.cellNum n)) :
    H.labelTest ℓ V ∈ Set.Icc (0 : ℝ) 1 :=
  H.regionTest_mem_Icc ..

/-- The test function of a label is a Borel function of the field. -/
theorem measurable_labelTest {n : ℕ} (ℓ : Label C n) : Measurable (H.labelTest ℓ) :=
  H.measurable_regionTest ..

/-- **The test function `χ_n(Ω_n)` of a label is gauge invariant**: `χ_n(Ω_n)(V_n^u) =
χ_n(Ω_n)(V_n)` for every gauge transformation `u` of `T^{(n)}` (`regionTest_gauge`), every factor
being invariant. -/
theorem labelTest_gauge {n : ℕ} (ℓ : Label C n) (V : GField G (C.cellNum n))
    (u : Site (C.cellNum n) → G.carrier) : H.labelTest ℓ (V.gauge u) = H.labelTest ℓ V :=
  H.regionTest_gauge ..

/-- **The plaquette tests of a step** (Core, `def:step-regions`(i)): the product over the cubes
`□'` of `𝗌_{n+1}` in `X` of `χ̄(f_{□'}(V_{n+1}) / ε_{n+1})` at the average `V_{n+1} = M(V_n)`. -/
def plaquetteTestProduct (n : ℕ) (hk : n < C.k) (X : Finset (Site C.size))
    (V : GField G (C.cellNum n)) : ℝ :=
  H.cubeTest.testProduct (n + 1) hk H.κs (H.ε (n + 1)) X
    (stepAverage C.toScales H.cubeTest.hr n hk V)

/-- **The plaquette tests of a step are gauge invariant**: they read `V_n` through the tests of
its average `M(V_n)`, which are invariant under every gauge transformation of `T^{(n)}`
(`CubeTestParams.testProduct_stepAverage_gauge`); in particular under the gauge fixing of the
step (Core, the proof of `thm:step-identity`: "`f(M(V_n))` and the factors just inserted are
invariant").  The deviation tests are not invariant (the same proof: they "compare `V_n` with
fields that do not change under these transformations"). -/
theorem plaquetteTestProduct_gauge (n : ℕ) (hk : n < C.k) (X : Finset (Site C.size))
    (V : GField G (C.cellNum n)) (u : Site (C.cellNum n) → G.carrier) :
    H.plaquetteTestProduct n hk X (V.gauge u) = H.plaquetteTestProduct n hk X V := by
  simp only [plaquetteTestProduct, H.cubeTest.testProduct_stepAverage_gauge]

/-- The deviation test `f'_{□'}(V_n)` of a cube `□'` of `𝗌_{n+1}` (`eq:deviation-test`). -/
def deviation (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n)) :
    ℝ≥0∞ :=
  H.cubeTest.deviationTest H.𝔱 n hk c V

/-- **The reference field `V^{(n)}_{□'}` of the deviation test of a cube** `□'` of `𝗌_{n+1}` at a
gauge field `V_n` of `T^{(n)}` (`eq:deviation-test`): the reference field of the cube at the
average `M(V_n)`. -/
def stepReferenceField (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx)
    (V : GField G (C.cellNum n)) : GField G (C.cellNum n) :=
  H.cubeTest.cubeReferenceField H.𝔱 n hk c (stepAverage C.toScales H.cubeTest.hr n hk V)

/-- The reference field of a cube depends on the field `V_n` through its average only. -/
theorem stepReferenceField_congr {n : ℕ} {hk : n < C.k} (c : (C.s (n + 1) hk).Idx)
    {V V' : GField G (C.cellNum n)}
    (h : stepAverage C.toScales H.cubeTest.hr n hk V =
      stepAverage C.toScales H.cubeTest.hr n hk V') :
    H.stepReferenceField n hk c V = H.stepReferenceField n hk c V' := by
  rw [stepReferenceField, h, stepReferenceField]

/-- Where the plaquette test of the cube passes, the deviation test is the largest deviation of
`V_n` from the reference field `V^{(n)}_{□'}` on the bonds `(□'^{∼2})^*`. -/
theorem deviation_of_test_ne_top {n : ℕ} {hk : n < C.k} {c : (C.s (n + 1) hk).Idx}
    {V : GField G (C.cellNum n)}
    (h : H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk V) ≠ ⊤) :
    H.deviation n hk c V =
      (deviationBonds n hk c).sup (bondDeviation V (H.stepReferenceField n hk c V)) :=
  CubeTestParams.deviationTest_of_test_ne_top h

/-- **The deviation tests of a step** (Core, `def:step-regions`(iii)): the product over the cubes
`□'` of `𝗌_{n+1}` in `X` of `χ̄(f'_{□'}(V_n) / 2ϑ_n)`. -/
def deviationTestProduct (n : ℕ) (hk : n < C.k) (X : Finset (Site C.size))
    (V : GField G (C.cellNum n)) : ℝ :=
  softProduct H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V) ((C.s (n + 1) hk).inner X)

/-- The plaquette tests of a step take their values in `[0, 1]`. -/
theorem plaquetteTestProduct_mem_Icc (n : ℕ) (hk : n < C.k) (X : Finset (Site C.size))
    (V : GField G (C.cellNum n)) : H.plaquetteTestProduct n hk X V ∈ Set.Icc (0 : ℝ) 1 :=
  CubeTestParams.testProduct_mem_Icc ..

/-- The deviation tests of a step take their values in `[0, 1]`. -/
theorem deviationTestProduct_mem_Icc (n : ℕ) (hk : n < C.k) (X : Finset (Site C.size))
    (V : GField G (C.cellNum n)) : H.deviationTestProduct n hk X V ∈ Set.Icc (0 : ℝ) 1 :=
  softProduct_mem_Icc ..

/-- **The tests of a step pass** at a gauge field `V_n` of `T^{(n)}` (Core, `def:history`(ii)(c),
`def:step-regions`(i) and (iii)): no factor of the plaquette tests and of the deviation tests of
the cubes of `Ω_{n+1}^{∼2}` vanishes at `V_n`. -/
def StepTestsPass {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (V : GField G (C.cellNum n)) : Prop :=
  H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) V ≠ 0 ∧
    H.deviationTestProduct n hk (ℓ.stepTestRegion σ.region) V ≠ 0

variable {H} in
theorem StepTestsPass.plaquetteTestProduct_ne_zero {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {σ : ℓ.StepChoice hk} {V : GField G (C.cellNum n)} (h : H.StepTestsPass ℓ σ V) :
    H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) V ≠ 0 :=
  h.1

variable {H} in
theorem StepTestsPass.deviationTestProduct_ne_zero {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {σ : ℓ.StepChoice hk} {V : GField G (C.cellNum n)} (h : H.StepTestsPass ℓ σ V) :
    H.deviationTestProduct n hk (ℓ.stepTestRegion σ.region) V ≠ 0 :=
  h.2

/-- The plaquette tests of a step do not vanish iff none of their factors does. -/
theorem plaquetteTestProduct_ne_zero_iff {n : ℕ} {hk : n < C.k} {X : Finset (Site C.size)}
    {V : GField G (C.cellNum n)} :
    H.plaquetteTestProduct n hk X V ≠ 0 ↔ ∀ c ∈ (C.s (n + 1) hk).inner X,
      softChi H.κs (H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk V) /
        H.ε (n + 1)) ≠ 0 :=
  prod_ne_zero_iff

/-- The deviation tests of a step do not vanish iff none of their factors does. -/
theorem deviationTestProduct_ne_zero_iff {n : ℕ} {hk : n < C.k} {X : Finset (Site C.size)}
    {V : GField G (C.cellNum n)} :
    H.deviationTestProduct n hk X V ≠ 0 ↔
      ∀ c ∈ (C.s (n + 1) hk).inner X, softChi H.κs (H.deviation n hk c V / (2 * H.ϑ n)) ≠ 0 :=
  prod_ne_zero_iff

variable {n : ℕ} (hk : n < C.k) (Ω : Finset (C.r (n + 1) hk).Idx)

/-- **The test function `χ_{n+1}(Ω)` of a union `Ω` of cubes of `𝗋_{n+1}`** (Core,
`def:soft-test`) is the product of the soft plaquette tests of the cubes of `𝗌_{n+1}` in `Ω`. -/
theorem regionTest_succ_unionSites (W : GField G (C.cellNum (n + 1))) :
    H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) W =
      softProduct H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) := by
  rw [H.regionTest_of_ne_zero n.succ_ne_zero, CubeTestParams.testProduct_eq_softProduct,
    inner_unionSites_of_dvd (C.s_side_dvd_r hk)]

/-- **The deviation tests `χ'_n(Ω)` of a union `Ω` of cubes of `𝗋_{n+1}`** (Core,
`def:step-weights`(ii)) are the product of the soft deviation tests of the cubes of `𝗌_{n+1}` in
`Ω`. -/
theorem deviationTestProduct_unionSites (V : GField G (C.cellNum n)) :
    H.deviationTestProduct n hk ((C.r (n + 1) hk).unionSites Ω) V =
      softProduct H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω) := by
  rw [deviationTestProduct, inner_unionSites_of_dvd (C.s_side_dvd_r hk)]

end HistoryTests

/-! ### The data after a step -/

namespace Data

variable {G : GaugeGroup N} {r : ℝ} {S : Scales}

/-- **The data with given fields on the layers `n` and `n + 1`**: the data `V` on the other
layers, a gauge field `V_n` of `T^{(n)}` on the layer `n` and a gauge field `V_{n+1}` of
`T^{(n+1)}` on the layer `n + 1`.  With `V_{n+1} = M(V_n)` these are the data after a step
(`Data.afterStep`); the step identity (Core, `thm:step-identity`) also takes other fields
`V_{n+1}`. -/
def withStep (V : Data G S) (n : ℕ) (Vn : GField G (S.cellNum n))
    (Vn' : GField G (S.cellNum (n + 1))) : Data G S :=
  Function.update (Function.update V n Vn) (n + 1) Vn'

section withStep

variable {V : Data G S} {n : ℕ} {Vn : GField G (S.cellNum n)}
  {Vn' : GField G (S.cellNum (n + 1))} {j : ℕ}

@[simp]
theorem withStep_self : V.withStep n Vn Vn' n = Vn := by
  rw [withStep, Function.update_of_ne (by omega), Function.update_self]

@[simp]
theorem withStep_succ : V.withStep n Vn Vn' (n + 1) = Vn' :=
  Function.update_self ..

/-- Off the layer `n + 1`, the data are the data with `V_n` on the layer `n`. -/
theorem withStep_of_ne_succ (hj : j ≠ n + 1) : V.withStep n Vn Vn' j = Function.update V n Vn j :=
  Function.update_of_ne hj ..

theorem withStep_of_lt (hj : j < n) : V.withStep n Vn Vn' j = V j := by
  rw [withStep_of_ne_succ (by omega), Function.update_of_ne (by omega)]

theorem withStep_of_succ_lt (hj : n + 1 < j) : V.withStep n Vn Vn' j = V j := by
  rw [withStep_of_ne_succ (by omega), Function.update_of_ne (by omega)]

variable (V n) in
/-- The data with given fields on the layers `n` and `n + 1` depend measurably on the two
fields. -/
theorem measurable_withStep :
    Measurable fun p : GField G (S.cellNum n) × GField G (S.cellNum (n + 1)) ↦
      V.withStep n p.1 p.2 :=
  measurable_update'.comp
    ((measurable_update'.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

variable (V n) in
/-- The data with given fields on the layers `n` and `n + 1` depend continuously on the two
fields. -/
theorem continuous_withStep :
    Continuous fun p : GField G (S.cellNum n) × GField G (S.cellNum (n + 1)) ↦
      V.withStep n p.1 p.2 :=
  ((continuous_const (y := V)).update n continuous_fst).update (n + 1) continuous_snd

end withStep

variable [CompactSpace G.carrier]

/-- **The data after a step** (Core, `def:history`(ii)(a), `lem:old-tests`(ii),
`def:step-setting`): the data `V` on the layers below `n`, a gauge field `V_n` of `T^{(n)}` on the
layer `n`, and its average `V_{n+1} = M(V_n)` on the layer `n + 1` (`Data.withStep`).  On the
sequence of a label formed by a step these are the data of the new sequence: they read `V_n` on the
bonds of `T^{(n)}` in `Ω_n \ Ω_{n+1}` and `V_{n+1}` on `𝖼(Ω_{n+1})`; on the layers above `n + 1`
they keep `V`, which the new label does not read. -/
def afterStep (hr : G.IsLogRadius r) (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S)
    (Vn : GField G (S.cellNum n)) : Data G S :=
  V.withStep n Vn (stepAverage S hr n hn Vn)

variable {hr : G.IsLogRadius r} {n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S}
  {Vn : GField G (S.cellNum n)} {j : ℕ}

@[simp]
theorem afterStep_self : afterStep hr n hn V Vn n = Vn :=
  withStep_self

@[simp]
theorem afterStep_succ : afterStep hr n hn V Vn (n + 1) = stepAverage S hr n hn Vn :=
  withStep_succ

/-- Off the layer `n + 1`, the data after the step are the data with `V_n` on the layer `n`. -/
theorem afterStep_of_ne_succ (hj : j ≠ n + 1) :
    afterStep hr n hn V Vn j = Function.update V n Vn j :=
  withStep_of_ne_succ hj

theorem afterStep_of_lt (hj : j < n) : afterStep hr n hn V Vn j = V j :=
  withStep_of_lt hj

theorem afterStep_of_succ_lt (hj : n + 1 < j) : afterStep hr n hn V Vn j = V j :=
  withStep_of_succ_lt hj

end Data

/-! ### The tests of the relic regions which an operation forms -/

/-- **The numbers of all the tests which a history records** (Core, `def:history`): those of the
steps (`HistoryTests`: the plaquette tests, the softness `κ_s`, the thresholds `ε_j` and `ϑ_j`, the
transport rule `𝔱`), and those which the clause (iii)(c) reads at the relic regions `(Y, n)` which
an operation of the order `n` forms: the data `op n` of that operation (`ROperationParams`; its
depth and width fix the box `Λ_Y`, `Label.treatedBox`, and its number `M₀` the cut-offs of the
weight `w^r_Y`), and the number `s` of the critical sets of the backgrounds `V^r_Λ` of the boxes
(`CubeTestParams.boxBackground`; the Core's `c₉ M^{-10}`, `prop:box-general`).  The stages of
the operation read the numbers `HistoryTests` (`StageNumbers` extends them) and take the data of
the operation and the number of the critical sets apart. -/
structure HistoryNumbers (C : CubeSystem) (G : GaugeGroup N) extends HistoryTests C G where
  /-- The data of the operation of each order. -/
  op : ℕ → ROperationParams
  /-- The number `s` of the critical sets of the backgrounds of the boxes. -/
  boxSmallness : ℝ

section RelicField

variable {C : CubeSystem} {G : GaugeGroup N}

/-- **The field at which the tests of a relic region are read** (Core, `def:history`(iii)(c)):
the field `V_n` on the bonds of `T^{(n)}` with an end in the component `Y` of a label `ℓ` of the
order `n`, the data of the label in `Y`, and `1` on the other bonds. -/
def Label.relicField {n : ℕ} (ℓ : Label C n) (Y : Finset (C.pi n ℓ.ord_le).Idx)
    (V : GField G (C.cellNum n)) : GField G (C.cellNum n) :=
  GField.glue (C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)) (GField.restrict _ V) 1

/-- **The field of a relic region reads the field on the bonds with an end in it only.** -/
theorem Label.relicField_congr {n : ℕ} {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {V W : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y), V b.1 b.2 = W b.1 b.2) :
    ℓ.relicField Y V = ℓ.relicField Y W := by
  rw [relicField, relicField]
  congr 1
  exact funext fun b ↦ h b.1 b.2

/-- On a bond with an end in `Y` the field of the relic region is `V_n`. -/
@[simp]
theorem Label.relicField_of_mem {n : ℕ} {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {V : GField G (C.cellNum n)} {μ : Fin 4} {x : Site (C.cellNum n)}
    (h : (μ, x) ∈ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)) :
    ℓ.relicField Y V μ x = V μ x :=
  GField.glue_of_mem h

/-- Off the bonds with an end in `Y` the field of the relic region is `1`. -/
@[simp]
theorem Label.relicField_of_notMem {n : ℕ} {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {V : GField G (C.cellNum n)} {μ : Fin 4} {x : Site (C.cellNum n)}
    (h : (μ, x) ∉ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)) :
    ℓ.relicField Y V μ x = 1 :=
  GField.glue_of_notMem h

end RelicField

namespace HistoryNumbers

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryNumbers C G)

/-- **The tests of a relic region** (Core, `def:history`(iii)(c)): for a component `Y` of the region
`Z_n` of large fields of a label `ℓ` of the order `n`, which an operation of the order `n` leaves in
the region of large fields as the relic region `(Y, n)`, at the field `V_n` on the bonds of
`T^{(n)}` with an end in `Y`: the test function `χ_{n,Λ}` of the box `Λ_Y` (`def:box-background`(i),
`CubeTestParams.boxTestFactor` with the plaquettes of `Y \ Ω_n`, the softness `κ_s` and the
threshold `ε_n`) does not vanish, and there is an isometry `r` (a signed permutation `R` of the
axes) for which `V_n` equals `1` on the bonds of the gauge tree `G_r` of the box and the weight
`w^r_Y(V_n)` does not vanish (`CubeTestParams.IsBoxWeightSupport`, with the cut-offs at the scale
`M₀ ε_n`).  The box `Λ_Y` and `M₀` are those of the data `H.op n` of the operation.

The functions are evaluated at the field equal to `V_n` on the bonds with an end in `Y` and to `1`
elsewhere (`Label.relicField`): the Core's `χ_{n,Λ}` and `w^r_Y` are functions of the field on
these bonds, the data of the new label in `Y`.  For a small and old component the box lies in
`Y`, and the Lean functions read the field on the bonds in `Y` only (`CubeTestParams.IsFreeLocal`,
`Label.boxWeight_congr`), so that they take the same values at `V_n`. -/
def RelicTestsPass {n : ℕ} (ℓ : Label C n) (Y : Finset (C.pi n ℓ.ord_le).Idx)
    (V : GField G (C.cellNum n)) : Prop :=
  H.cubeTest.boxTestFactor H.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)
      (ℓ.treatedBox (H.op n).toOperationParams Y) H.κs (H.ε n).toReal
      ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.Ω n) (ℓ.relicField Y V) ≠ 0 ∧
    ∃ R : SignedPerm (Fin 4),
      (∀ b ∈ gaugeTree (LatticeSymm.ofSignedPerm R)
          ((C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox (H.op n).toOperationParams Y)),
        ℓ.relicField Y V b.1 b.2 = 1) ∧
      H.cubeTest.IsBoxWeightSupport H.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)
        (ℓ.treatedBox (H.op n).toOperationParams Y) H.boxSmallness (LatticeSymm.ofSignedPerm R)
        H.κs ((H.op n).M₀ * (H.ε n).toReal) (ℓ.relicField Y V)

/-- **The tests of the relic regions of an operation pass** (Core, `def:history`(iii)(c)): the
tests `RelicTestsPass` of every component of the second class, which the operation leaves in the
region of large fields as a relic region of the new label. -/
def OperationTestsPass {n : ℕ} {ℓ : Label C n} (ρ : ℓ.RChoice) (V : GField G (C.cellNum n)) :
    Prop :=
  ∀ Y ∈ ρ.treated \ ρ.first, H.RelicTestsPass ℓ Y V

variable {H}

/-- **The tests of a relic region read the field on the bonds with an end in it only.** -/
theorem relicTestsPass_congr {n : ℕ} {ℓ : Label C n} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {V W : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y), V b.1 b.2 = W b.1 b.2) :
    H.RelicTestsPass ℓ Y V ↔ H.RelicTestsPass ℓ Y W := by
  rw [RelicTestsPass, RelicTestsPass, Label.relicField_congr h]

/-- **The tests of the relic regions of an operation read the field on the bonds with an end in
the treated components only.** -/
theorem operationTestsPass_congr {n : ℕ} {ℓ : Label C n} {ρ : ℓ.RChoice}
    {V W : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsMeeting n ℓ.ord_le ρ.region, V b.1 b.2 = W b.1 b.2) :
    H.OperationTestsPass ρ V ↔ H.OperationTestsPass ρ W :=
  forall₂_congr fun _ hY ↦ relicTestsPass_congr fun b hb ↦
    h b (Scales.bondsMeeting_mono (ρ.unionSites_subset_region (mem_sdiff.1 hY).1) hb)

end HistoryNumbers

/-! ### Data with a history -/

namespace Label.Formation

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryNumbers C G)

/-- **Data with a history** (Core, `def:history`): whether data `V` of a formed label have a
history, by induction on the formation, with the numbers `H` of the tests.

* (i) Every datum of the empty label has a history.
* (ii) For a label formed by a step from `ℓ` of the order `n`: there is a gauge field `V_n` of
  `T^{(n)}` which (a) equals `V` on the bonds of the layer `n` of the new label, with `M(V_n)`
  equal to `V` on the bonds of the layer `n + 1`; (b) such that the data `V'` of `ℓ` which equal
  `V` on the layers below `n` and `V_n` on the layer `n` have a history, and `χ_n(Ω_n)` does not
  vanish at `V_n`; (c) at which no factor of the plaquette tests and of the deviation tests of
  the cubes of `Ω_{n+1}^{∼2}` vanishes.
* (iii) For a label formed by an operation from `ℓ` of the order `n`: there are data `W` of `ℓ`
  which (a) have a history, with `χ_n(Ω_n)` nonvanishing at `W`, and (b) equal `V` on the
  bonds of the layers of the new label with no end in `𝒵^{∼-2}`, where the treated components,
  whose union is `𝒵`, are small and old for the data `H.op n` of the operation
  (`Label.RChoice.TreatsSmallOld`, with `Label.IsSmallOld`, which does not include the condition
  (iv) of `def:treated-components`, ledger #440); and (c) at every relic region
  `(Y, n)` of the new label which the operation forms, `χ_{n,Λ}` does not vanish at `V_n` and, for
  some isometry `r`, `V_n` equals `1` on `G_r` and `w^r_Y(V_n) ≠ 0`
  (`HistoryNumbers.OperationTestsPass`). -/
def HasHistory : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → Data G C.toScales → Prop
  | _, _, .zero, _ => True
  | _, _, @Formation.step _ n ℓ f hk σ hLR, V => ∃ Vn : GField G (C.cellNum n),
      (∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le, Vn b.1 b.2 = V n b.1 b.2) ∧
      (∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds (n + 1) hk,
        stepAverage C.toScales H.cubeTest.hr n hk Vn b.1 b.2 = V (n + 1) b.1 b.2) ∧
      HasHistory f (Function.update V n Vn) ∧ H.labelTest ℓ Vn ≠ 0 ∧ H.StepTestsPass ℓ σ Vn
  | _, _, @Formation.operation _ n ℓ f ρ hLR, V => (∃ W : Data G C.toScales,
      HasHistory f W ∧ H.labelTest ℓ (W n) ≠ 0 ∧
      ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds j hj \
        C.bondsMeeting j hj ρ.shrunkRegion, V j b.1 b.2 = W j b.1 b.2) ∧
      ρ.TreatsSmallOld (H.op n).toOperationParams ∧ H.OperationTestsPass ρ (V n)

variable {H}

/-- (i) Every datum of the empty label has a history. -/
@[simp]
theorem hasHistory_zero (V : Data G C.toScales) : (Formation.zero (C := C)).HasHistory H V :=
  trivial

/-- (ii) Data of a label formed by a step. -/
theorem hasHistory_step {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hk : n < C.k)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (V : Data G C.toScales) :
    (f.step hk σ hLR).HasHistory H V ↔ ∃ Vn : GField G (C.cellNum n),
      (∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le, Vn b.1 b.2 = V n b.1 b.2) ∧
      (∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds (n + 1) hk,
        stepAverage C.toScales H.cubeTest.hr n hk Vn b.1 b.2 = V (n + 1) b.1 b.2) ∧
      f.HasHistory H (Function.update V n Vn) ∧ H.labelTest ℓ Vn ≠ 0 ∧ H.StepTestsPass ℓ σ Vn :=
  Iff.rfl

/-- (ii) Data of a label formed by a step, through the data after the step: `V` has a history iff
it equals the data `Data.afterStep` of the label with a gauge field `V_n` on the layers of the new
label, the data of the old label with `V_n` have a history, and `χ_n(Ω_n)` and the tests of the
step do not vanish at `V_n`. -/
theorem hasHistory_step_iff_afterStep {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hk : n < C.k)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (V : Data G C.toScales) :
    (f.step hk σ hLR).HasHistory H V ↔ ∃ Vn : GField G (C.cellNum n),
      (∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds j hj,
        Data.afterStep H.cubeTest.hr n hk V Vn j b.1 b.2 = V j b.1 b.2) ∧
      f.HasHistory H (Function.update V n Vn) ∧ H.labelTest ℓ Vn ≠ 0 ∧ H.StepTestsPass ℓ σ Vn := by
  rw [hasHistory_step]
  refine exists_congr fun Vn ↦ ?_
  rw [← and_assoc]
  refine and_congr ⟨fun ⟨hn, hn1⟩ j hj b hb ↦ ?_, fun h ↦ ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩⟩ Iff.rfl
  · rcases lt_trichotomy j n with hjn | rfl | hnj
    · rw [Data.afterStep_of_lt hjn]
    · rw [Data.afterStep_self]
      exact hn b hb
    · rcases (Nat.succ_le_of_lt hnj).eq_or_lt with rfl | hnj'
      · rw [Data.afterStep_succ]
        exact hn1 b hb
      · rw [Label.layerBonds_of_lt _ hj hnj'] at hb
        exact absurd hb (notMem_empty _)
  · simpa using h n hk.le b hb
  · simpa using h (n + 1) hk b hb

/-- (iii) Data of a label formed by an operation. -/
theorem hasHistory_operation {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) (V : Data G C.toScales) :
    (f.operation ρ hLR).HasHistory H V ↔ (∃ W : Data G C.toScales,
      f.HasHistory H W ∧ H.labelTest ℓ (W n) ≠ 0 ∧
      ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds j hj \
        C.bondsMeeting j hj ρ.shrunkRegion, V j b.1 b.2 = W j b.1 b.2) ∧
      ρ.TreatsSmallOld (H.op n).toOperationParams ∧ H.OperationTestsPass ρ (V n) :=
  Iff.rfl

/-- **Whether data have a history depends only on the data of the label**: on the values of the
fields `V_j` on the bonds of the layers `j` of the label. -/
theorem hasHistory_congr {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {V W : Data G C.toScales}
    (h : ∀ j (hj : j ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds j hj, V j b.1 b.2 = W j b.1 b.2) :
    f.HasHistory H V ↔ f.HasHistory H W := by
  induction f generalizing V W with
  | zero => exact Iff.rfl
  | @step n ℓ f hk σ hLR ih =>
    have key : ∀ Vn : GField G (C.cellNum n), ∀ j (hj : j ≤ C.k),
        ∀ b ∈ ℓ.toDomainSeq.layerBonds j hj,
          Function.update V n Vn j b.1 b.2 = Function.update W n Vn j b.1 b.2 := by
      intro Vn j hj b hb
      rcases lt_trichotomy j n with hjn | rfl | hnj
      · rw [Function.update_of_ne hjn.ne, Function.update_of_ne hjn.ne]
        exact h j hj b (by rwa [ℓ.layerBonds_step_of_lt σ hLR hj hjn])
      · rw [Function.update_self, Function.update_self]
      · rw [ℓ.layerBonds_of_lt hj hnj] at hb
        exact absurd hb (notMem_empty _)
    simp only [hasHistory_step]
    refine exists_congr fun Vn ↦ ?_
    rw [ih (key Vn)]
    refine and_congr (forall₂_congr fun b hb ↦ ?_) (and_congr (forall₂_congr fun b hb ↦ ?_) ?_)
    · rw [h n hk.le b hb]
    · rw [h (n + 1) hk b hb]
    · exact Iff.rfl
  | @operation n ℓ f ρ hLR _ =>
    simp only [hasHistory_operation]
    refine and_congr (exists_congr fun U ↦ and_congr Iff.rfl (and_congr Iff.rfl ?_))
      (and_congr Iff.rfl (HistoryNumbers.operationTestsPass_congr fun b hb ↦ h n ℓ.ord_le b ?_))
    · refine forall₂_congr fun j hj ↦ forall₂_congr fun b hb ↦ ?_
      rw [h j hj b (mem_sdiff.1 hb).1]
    · rw [(ℓ.rLabel ρ hLR).layerBonds_self]
      refine Scales.bondsMeeting_mono ?_ hb
      rw [Label.rLabel_Ω_of_le ρ hLR le_rfl]
      exact subset_union_right

end Label.Formation

end

end WilsonLoop

end CoreLean
