import CoreLean.WilsonLoop.Core.CubeTest
import CoreLean.WilsonLoop.Core.DeviationTest
import CoreLean.WilsonLoop.Core.FieldAverageDomain
import CoreLean.WilsonLoop.Core.RLabel
import CoreLean.WilsonLoop.Core.StepRegions

/-!
# Data with a history

This file formalises the formation of a label from the empty label by steps and operations, and
the condition that data of a formed label *have a history*, Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:history` (l.16335-16354).  The densities of the
Core vanish at the data which have no history (Core, `def:density`(iv), the text after
`def:history`); `CoreLean.WilsonLoop.CoreTerm.IsDensityTerm` ties its set of fields with a history
to the condition here.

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
  components in which the two labels differ, then `V` has a history if there is data `W` of the
  old label such that (a) `W` has a history and `χ_n(Ω_n)` does not vanish at `W`; (b) `V`
  equals `W` on the bonds of the layers with no end in `𝒵^{∼-2}`, the operation `∼` being that
  of `𝗋_n`.

## The definitions here

* `CoreLean.WilsonLoop.Label.Formation`: an inductive family, a formation of a label from
  `Label.zero` by steps (`Label.step`) and operations (`Label.rLabel`).
* `CoreLean.WilsonLoop.HistoryTests`: the numbers and functions of the tests which the history
  reads: the numbers of the plaquette tests, the softness `κ_s`, the thresholds `ε_j` and `ϑ_j`,
  and the transport rule `𝔱` of the axial gauge of the minimisers of the deviation tests.
* `CoreLean.WilsonLoop.HistoryTests.labelTest`: the test function `χ_n(Ω_n)` of a label.
* `CoreLean.WilsonLoop.HistoryTests.plaquetteTestProduct`, `.deviationTestProduct`: the products of
  the soft test functions of `def:step-regions`(i) and (iii) over the cubes of a set.
* `CoreLean.WilsonLoop.Label.Formation.HasHistory`: `def:history`.

## Main results

* `CoreLean.WilsonLoop.Label.Formation.hasHistory_zero`, `.hasHistory_step`,
  `.hasHistory_operation`: the clauses (i)-(iii).
* `CoreLean.WilsonLoop.Label.Formation.hasHistory_congr`: whether data have a history depends
  only on their values on the bonds of the layers of the label, the data of the label.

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
* **Measurability.**  No measurability of the set of the data with a history is needed: the
  densities read it through `Set.indicator` and the measure (`CoreTerm.IsDensityTerm`), at which
  the integrand already vanishes off it.  The set is a projection of a Borel set, an analytic
  set; that it is Borel is not shown.
-/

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
def stepTestRegion {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk) :
    Finset (Site C.size) :=
  (C.r (n + 1) hk).unionSites (enlargeIter 2 (ℓ.newΩ hk σ.P σ.Q))

/-- The new region `Ω_{n+1}` of a step lies in `Ω_{n+1}^{∼2}`. -/
theorem unionSites_newΩ_subset_stepTestRegion {n : ℕ} (ℓ : Label C n) {hk : n < C.k}
    (σ : ℓ.StepChoice hk) :
    (C.r (n + 1) hk).unionSites (ℓ.newΩ hk σ.P σ.Q) ⊆ ℓ.stepTestRegion σ :=
  unionSites_mono (subset_enlargeIter _ _)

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

/-- **The test function `χ_n(Ω_n)` of a label** at a gauge field `V_n` of `T^{(n)}` (Core,
`eq:density`, `def:soft-test`): the product over the cubes `□` of `𝗌_n` in `Ω_n` of
`χ̄(f_□(V_n) / ε_n)`; `χ₀ = 1`. -/
def labelTest {n : ℕ} (ℓ : Label C n) (V : GField G (C.cellNum n)) : ℝ :=
  if n = 0 then 1 else H.cubeTest.testProduct n ℓ.ord_le H.κs (H.ε n) (ℓ.Ω n) V

@[simp]
theorem labelTest_of_ord_zero (ℓ : Label C 0) (V : GField G (C.cellNum 0)) :
    H.labelTest ℓ V = 1 :=
  ite_eq_left rfl

theorem labelTest_of_ne_zero {n : ℕ} (hn : n ≠ 0) (ℓ : Label C n) (V : GField G (C.cellNum n)) :
    H.labelTest ℓ V = H.cubeTest.testProduct n ℓ.ord_le H.κs (H.ε n) (ℓ.Ω n) V :=
  ite_eq_right hn

/-- The test function of a label takes its values in `[0, 1]`. -/
theorem labelTest_mem_Icc {n : ℕ} (ℓ : Label C n) (V : GField G (C.cellNum n)) :
    H.labelTest ℓ V ∈ Set.Icc (0 : ℝ) 1 := by
  unfold labelTest
  split_ifs
  · simp
  · exact CubeTestParams.testProduct_mem_Icc ..

/-- The test function of a label is a Borel function of the field, for `κ_s > 0`. -/
theorem measurable_labelTest (hκ : 0 < H.κs) {n : ℕ} (ℓ : Label C n) :
    Measurable (H.labelTest ℓ) := by
  unfold labelTest
  split_ifs
  · exact measurable_const
  · exact CubeTestParams.measurable_testProduct _ _ _ hκ _ _

/-- **The plaquette tests of a step** (Core, `def:step-regions`(i)): the product over the cubes
`□'` of `𝗌_{n+1}` in `X` of `χ̄(f_{□'}(V_{n+1}) / ε_{n+1})` at the average `V_{n+1} = M(V_n)`. -/
def plaquetteTestProduct (n : ℕ) (hk : n < C.k) (X : Finset (Site C.size))
    (V : GField G (C.cellNum n)) : ℝ :=
  H.cubeTest.testProduct (n + 1) hk H.κs (H.ε (n + 1)) X
    (stepAverage C.toScales H.cubeTest.hr n hk V)

/-- The deviation test `f'_{□'}(V_n)` of a cube `□'` of `𝗌_{n+1}` (`eq:deviation-test`). -/
def deviation (n : ℕ) (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n)) :
    ℝ≥0∞ :=
  H.cubeTest.deviationTest H.𝔱 n hk c V

/-- **The deviation tests of a step** (Core, `def:step-regions`(iii)): the product over the cubes
`□'` of `𝗌_{n+1}` in `X` of `χ̄(f'_{□'}(V_n) / 2ϑ_n)`. -/
def deviationTestProduct (n : ℕ) (hk : n < C.k) (X : Finset (Site C.size))
    (V : GField G (C.cellNum n)) : ℝ :=
  softProduct H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V) ((C.s (n + 1) hk).inner X)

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

end HistoryTests

/-! ### Data with a history -/

namespace Label.Formation

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryTests C G)

/-- **Data with a history** (Core, `def:history`): whether data `V` of a formed label have a
history, by induction on the formation.

* (i) Every datum of the empty label has a history.
* (ii) For a label formed by a step from `ℓ` of the order `n`: there is a gauge field `V_n` of
  `T^{(n)}` which (a) equals `V` on the bonds of the layer `n` of the new label, with `M(V_n)`
  equal to `V` on the bonds of the layer `n + 1`; (b) such that the data `V'` of `ℓ` which equal
  `V` on the layers below `n` and `V_n` on the layer `n` have a history, and `χ_n(Ω_n)` does not
  vanish at `V_n`; (c) at which no factor of the plaquette tests and of the deviation tests of
  the cubes of `Ω_{n+1}^{∼2}` vanishes.
* (iii) For a label formed by an operation from `ℓ` of the order `n`: there are data `W` of `ℓ`
  which (a) have a history, with `χ_n(Ω_n)` nonvanishing at `W`, and (b) equal `V` on the
  bonds of the layers of the new label with no end in `𝒵^{∼-2}`. -/
def HasHistory : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → Data G C.toScales → Prop
  | _, _, .zero, _ => True
  | _, _, @Formation.step _ n ℓ f hk σ hLR, V => ∃ Vn : GField G (C.cellNum n),
      (∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le, Vn b.1 b.2 = V n b.1 b.2) ∧
      (∀ b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds (n + 1) hk,
        stepAverage C.toScales H.cubeTest.hr n hk Vn b.1 b.2 = V (n + 1) b.1 b.2) ∧
      HasHistory f (Function.update V n Vn) ∧ H.labelTest ℓ Vn ≠ 0 ∧
      H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ) Vn ≠ 0 ∧
      H.deviationTestProduct n hk (ℓ.stepTestRegion σ) Vn ≠ 0
  | _, _, @Formation.operation _ n ℓ f ρ hLR, V => ∃ W : Data G C.toScales,
      HasHistory f W ∧ H.labelTest ℓ (W n) ≠ 0 ∧
      ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds j hj \
        C.bondsMeeting j hj ρ.shrunkRegion, V j b.1 b.2 = W j b.1 b.2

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
      f.HasHistory H (Function.update V n Vn) ∧ H.labelTest ℓ Vn ≠ 0 ∧
      H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ) Vn ≠ 0 ∧
      H.deviationTestProduct n hk (ℓ.stepTestRegion σ) Vn ≠ 0 :=
  Iff.rfl

/-- (iii) Data of a label formed by an operation. -/
theorem hasHistory_operation {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) (V : Data G C.toScales) :
    (f.operation ρ hLR).HasHistory H V ↔ ∃ W : Data G C.toScales,
      f.HasHistory H W ∧ H.labelTest ℓ (W n) ≠ 0 ∧
      ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds j hj \
        C.bondsMeeting j hj ρ.shrunkRegion, V j b.1 b.2 = W j b.1 b.2 :=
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
    refine exists_congr fun U ↦ and_congr Iff.rfl (and_congr Iff.rfl ?_)
    refine forall₂_congr fun j hj ↦ forall₂_congr fun b hb ↦ ?_
    rw [h j hj b (mem_sdiff.1 hb).1]

end Label.Formation

end

end WilsonLoop

end CoreLean
