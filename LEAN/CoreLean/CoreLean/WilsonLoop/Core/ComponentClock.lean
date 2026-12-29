module

public import CoreLean.WilsonLoop.Core.ComponentSizes
public import CoreLean.WilsonLoop.Core.ConstructionRun
public import CoreLean.WilsonLoop.Core.StepComponentCubes
public import CoreLean.WilsonLoop.Core.StepDeviationFactors
public import CoreLean.WilsonLoop.Core.ZetaComponents
public import CoreLean.WilsonLoop.Core.ZetaProduct

/-!
# The clock of a component

Core (`BALABAN_CORE.tex`), `lem:step-component-factor`, `def:component-sizes`(iv).

* `StepFrame.StepTermData.failures`: the number `𝖿_𝒳` of the failed tests of a component of a new term.
* `IndexedDensity.componentsIn`: the components of the region of large fields of the old term in a component of the new one.
* `StepFrame.IsFreshClock`: the clock of a component of a fresh density, for given clocks of the old one.
* `StepFrame.IsOperationClock`: the clock of a component after the operation, for given clocks of the fresh density.

The clock is defined along the construction, and the old term of a new one is determined by the index. So we define it as a relation.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid CoreTerm Label DensityTerm.ComponentForm HistoryTests GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame

variable (Φ : StepFrame C G) {n : ℕ} (hk : n < C.k)

namespace StepTermData

variable {Φ hk} {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p)

/-- **The cubes of `𝒳` with a failed test** (Core, `lem:step-component-factor`), for a pair `(𝖯, 𝖰)` and a field of the new term: the cubes of `𝗋_{n+1}` in `𝒳` which contain a cube of `𝖯` or of `𝖰`, or an end of a bond `b` of the
outer variable with `g_n |A'(b)| ≥ ϑ_n / (2 K_m)`. -/
def failedCubes (X : Finset (C.pi (n + 1) (stepLabel d.T p.region p.R p.newΛ).ord_le).Idx) (q : Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx)
    (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) : Finset (C.r (n + 1) hk).Idx :=
  (Label.compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X).filter fun Q => (∃ e ∈ q.1 ∪ q.2, sCube hk e = Q) ∨
    ∃ (e : Fin 4 × Site (C.cellNum n)) (he : C.unitBond n hk e ∈ (Label.StepChoice.ofCascade (ℓ := t.1.label) p.region p.R p.newΛ).outerBonds p.newΛ),
      d.t' / 2 ≤ ENNReal.ofReal (Φ.s.g n * ‖GaugeGroup.LieSpace.val (stepTermAout y ⟨_, he⟩)‖) ∧ ((C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre e.2) = Q ∨ (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (e.2 + unit _ e.1)) = Q)

/-- **The number `𝖿_𝒳`** (Core, `lem:step-component-factor`): the least number of the cubes of `𝒳` with a failed test, over the fields at which the density of the measure of `𝒳` does not vanish and the pairs `(𝖯, 𝖰)` whose product
in `ζ(Ω^c_{n+1})` does not vanish there.  If there are no such fields and pairs, it is the number `Q_𝒳` of the cubes of `𝗋_{n+1}` in `𝒳`; as every number of failed cubes is at most `Q_𝒳`, this is the least element of the set below. -/
def failures (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents) : ℕ :=
  sInf <| insert #(Label.compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) {m | ∃ y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ, ∃ q ∈ t.1.label.zetaPairs hk p.region (Label.compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1),
    d.weights.weight X (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) ((stepSplit t.2 d.T d.isRegionStep.newΛ_eq y).2 X) ≠ 0 ∧
    t.1.label.zetaPart hk p.region Φ.c.historyTests.κs (Φ.c.historyTests.ε (n + 1)) (2 * Φ.c.historyTests.ϑ n)
      (fun e => Φ.c.historyTests.cubeTest.test (n + 1) hk e (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y))
      (compDeviation d.T p.R p.newΛ X.1 (t.1.stepTermToBlock Φ.c t.2 d.T p.region p.R p.newΛ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y))
      (Φ.c.historyTests.gaugeFactor hk d.T.g (stepTermOutField y)) (Label.compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) q.1 q.2 ≠ 0 ∧
    m = #(d.failedCubes X.1 q y)}

end StepTermData

/-- The clocks of the components of the terms of a density: `clk i Z b` says that the component `Z` of the term `i` has the clock `b`. -/
abbrev Clocks {n : ℕ} {hn : n ≤ C.k} (ϱ : IndexedDensity C G n hn) : Type := ϱ.density.Index → Finset (C.pi n hn).Idx → ℕ → Prop

variable {hk}

/-- The components of the region of large fields of the term `i` which lie in the set `S`. -/
def _root_.CoreLean.WilsonLoop.IndexedDensity.componentsIn {n : ℕ} {hn : n ≤ C.k} (ϱ : IndexedDensity C G n hn) (i : ϱ.density.Index) (S : Finset (Site C.size)) : Finset (Finset (C.pi n hn).Idx) :=
  (ϱ.density.term i).label.largeComponents.filter fun Z => (C.pi n hn).unionSites Z ⊆ S

/-- **The clock of a component of a fresh density** (Core, `def:component-sizes`(iv)), for the clocks `clk` of the old density: it is `b_n(Z₁) + 1` if the component contains exactly one component `Z₁` of the old region of large fields,
if `𝖿_𝒳 = 0`, and if the component is small, and it is zero otherwise. -/
def IsFreshClock (K : StepConsts G) (a : ℝ) {ϱ : IndexedDensity C G n hk.le} (clk : Clocks ϱ) (ϱ' : IndexedDensity C G (n + 1) hk) : Clocks ϱ' := fun i' X b =>
  ∃ (i : ϱ.density.Index) (p : (ϱ.density.term i).label.StepTermIndex hk) (d : Φ.StepTermData hk K ϱ.density.couplings (ϱ.formed i) p) (hX : X ∈ (stepLabel d.T p.region p.R p.newΛ).largeComponents),
    ϱ'.formed i' = d.formed a ∧ ϱ'.index i' = ϱ.indexing.stepIndex Density.StepMarks.historyMark i p ∧
    if d.failures ⟨X, hX⟩ = 0 ∧ C.IsSmallComponent hk (cover (C.pi (n + 1) hk) (C.r (n + 1) hk) X) ∧ #(ϱ.componentsIn i ((C.pi (n + 1) hk).unionSites X)) = 1 then
      ∃ Z ∈ ϱ.componentsIn i ((C.pi (n + 1) hk).unionSites X), ∃ b₁, clk i Z b₁ ∧ b = b₁ + 1
    else b = 0

/-- **The clock of a component after the operation** (Core, `def:component-sizes`(iv)), for the clocks `clk` of the fresh density: it is zero for a component on which the operation may act, and the old one for the others. -/
def IsOperationClock {hn : n ≤ C.k} (P : ROperationParams) {ϱ : IndexedDensity C G n hn} (clk : Clocks ϱ) (ϱ' : IndexedDensity C G n hn) : Clocks ϱ' := fun i' Z b =>
  ∃ p, p.2.2.choice.first = ∅ ∧ ϱ'.index i' = operationIndex ϱ P p ∧ if Z ∈ ϱ.oldComponents P p.1 then b = 0 else clk p.1 Z b

end StepFrame

end CoreLean.WilsonLoop

end
