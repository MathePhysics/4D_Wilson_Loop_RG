module

public import CoreLean.WilsonLoop.Proof.ChainRunSetting
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.FullyDressed
import CoreLean.WilsonLoop.Proof.DressedValueContinuity
import CoreLean.WilsonLoop.Proof.GaugeInsertionDeviation
import CoreLean.WilsonLoop.Proof.InsertionContinuity
import CoreLean.WilsonLoop.Proof.ProductionNearOne
import CoreLean.WilsonLoop.Proof.RunOuterVariables

/-!
# Continuity of the dressed value at the reference data — [WL] `lem:flat-values`

The strong class of dressed forms makes the insertions of a flat term holomorphic and bounded
near the reference data of [WL] `def:dressed-loop`(iii). This file deduces the continuity of the
dressed value in any family of fields whose background is continuous and trivial at a point.

## Main statements

* `FullDressedLoopForm.IsFullyDressed.eventually_enorm_insertionAt_le_madeSize`: near the
  reference data one neighbourhood serves all groups in the bound `‖Y_W‖ ≤ S_W`.
* `FullDressedLoopForm.IsFullyDressed.continuousAt_insertionAt`: each insertion is continuous
  at the reference data.
* `FullDressedLoopForm.IsFullyDressed.continuousAt_value_of_backgroundField_eq_one`: the value
  of [WL] `eq:dressed-loop` is continuous there.
* `ParameterConstants.ChainRunSetting.continuousAt_value_of_backgroundField_eq_one`: the same on
  a flat term of a run, where the radii are positive and the outer variables vanish.

## Implementation notes

The reference data is a real configuration of every step on a flat term, whether or not it lies
in the support of the term. So the neighbourhoods `𝒮_j(1)` lie in the production domains of
`eq:production-space`, and no test function enters. The insertions are holomorphic in the pair
of the configuration and its current with the outer variables fixed. The general statements
therefore take outer variables which vanish near the point.

The topology on the parameters is arbitrary. In particular the current of the background is
not assumed continuous: it is a continuous function of the background on the fixed lattice.

## References

* [WL] `def:dressed-loop`(iii),(vii), `eq:dressed-loop`, `eq:step-radius`, `eq:space-of-step`,
  `eq:production-space`, `lem:flat-values`.
-/

public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

/-- The pairs of the production neighbourhood of the trivial field are complex pairs
([WL] `eq:space-of-step`, `eq:production-space`). -/
theorem TermGroup.memComplexified_of_mem_productionNbhd_one {N : ℕ} {G : GaugeGroup N}
    {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
    {hk : k ≤ C.k} {W : TermGroup C γ hk} {Λ : ℝ} {c : DressedLoopConstants Λ}
    {bs : ℕ → DressedLoopBounds}
    {q : PairOn N (W.2.dependenceSet (8 * C.M))} (hG : G.LieInput)
    (hq : q ∈ W.productionNbhd c bs (1 : GField G C.size)) : q.MemComplexified G := by
  obtain ⟨A, hA⟩ := (W.mem_productionNbhd_iff rfl).1 hq
  exact hA.memComplexified hG fun _ _ ↦ G.complexified.one_mem

namespace FullDressedLoopForm.IsFullyDressed

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ}
  {γ : κ → List (Bond C.size)} {π : ∀ i, UnitaryRep G (d i)}
  {Λ : ℝ} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
  {hG : G.LieInput} {F : FullDressedLoopForm t γ (d := d)}
  {X : Type*} [TopologicalSpace X] {x : X → t.Field} {p : X}
  [NeZero N] [CompactSpace G.carrier]

/-- **Near the reference data the insertions are at most their recorded sizes** ([WL]
`def:dressed-loop`(iii),(vii), `eq:production-space`), on one neighbourhood for all groups of a
term without large-field regions. Positive radii of the steps, a background continuous and
trivial at the point, and outer variables which vanish near it are assumed here. -/
theorem eventually_enorm_insertionAt_le_madeSize
    (h : F.IsFullyDressed π c bs (C.spacing 0) hG) (hflat : t.label.NoLargeFields)
    (hr : ∀ j, 1 ≤ j → j ≤ k → 0 < (bs j).stepRadius)
    (hU : ContinuousAt (fun y ↦ t.backgroundField (x y)) p)
    (hp : t.backgroundField (x p) = 1)
    (ho : ∀ᶠ y in 𝓝 p, t.outerVariables (x y) = 0) :
    ∀ᶠ y in 𝓝 p, ∀ W ∈ F.groups,
      ‖F.insertionAt (C.spacing 0) hG (x y) W‖ₑ ≤ F.madeSize W := by
  rw [ContinuousAt, hp] at hU
  filter_upwards [ho, hU.eventually (TermGroup.eventually_forall_mem_productionNbhd_one
    (γ := γ) (hk := t.label.ord_le) hG c bs hr)] with y hy hmem W hW
  rw [DressedLoopForm.insertionAt, hy, CoreTerm.backgroundConfig_eq]
  have hq := mem_productionSpace_of_mem_productionNbhd (h.one_mem_realConf hflat W.1.isLt) (hmem W)
  exact (h.enorm_insertion_le_madeSize hW hq :)

/-- **The insertions are continuous at the reference data** ([WL] `def:dressed-loop`(iii),
`eq:production-space`) on a term without large-field regions: near the trivial field the pair of
the background and its current lies in `𝒮_j(1)`, where the insertion is holomorphic. The
hypotheses on the radii, the background and the outer variables are those of
`eventually_enorm_insertionAt_le_madeSize`. -/
theorem continuousAt_insertionAt
    (h : F.IsFullyDressed π c bs (C.spacing 0) hG) (hflat : t.label.NoLargeFields)
    (hr : ∀ j, 1 ≤ j → j ≤ k → 0 < (bs j).stepRadius)
    (hU : ContinuousAt (fun y ↦ t.backgroundField (x y)) p)
    (hp : t.backgroundField (x p) = 1)
    (ho : ∀ᶠ y in 𝓝 p, t.outerVariables (x y) = 0)
    {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups) :
    ContinuousAt (fun y ↦ F.insertionAt (C.spacing 0) hG (x y) W) p := by
  have hY := (h.holomorphicOn_insertion W hW _
    (h.one_mem_realConf hflat W.1.isLt)).continuousAt_ofCurrent (C.spacing 0) hG (U := 1)
    ((TermGroup.eventually_forall_mem_productionNbhd_one hG c bs hr).mono fun V hV ↦
      ⟨hV W, TermGroup.memComplexified_of_mem_productionNbhd_one hG (hV W)⟩)
  refine (hY.comp_of_eq hU hp).congr ?_
  filter_upwards [ho] with y hy
  rw [DressedLoopForm.insertionAt, hy, CoreTerm.backgroundConfig_eq, Function.comp_apply]

/-- **The dressed value is continuous at the reference data** ([WL] `eq:dressed-loop`,
`lem:flat-values`) for a form in the strong class on a term without large-field regions.

Three conditions on the family of fields are assumed here, expected at the flat index of a run:
the background is continuous at the point, it is trivial there, and the outer variables vanish
near the point. The radii of the steps through `k` are assumed positive
(`eq:step-radius`); at `k = 0` there is no such condition. The insertions need not vanish at
the reference data, so the wrapping and cross species are included. -/
theorem continuousAt_value_of_backgroundField_eq_one
    (h : F.IsFullyDressed π c bs (C.spacing 0) hG) (hflat : t.label.NoLargeFields)
    (hr : ∀ j, 1 ≤ j → j ≤ k → 0 < (bs j).stepRadius)
    (hU : ContinuousAt (fun y ↦ t.backgroundField (x y)) p)
    (hp : t.backgroundField (x p) = 1)
    (ho : ∀ᶠ y in 𝓝 p, t.outerVariables (x y) = 0) (κ₀ : ℂ) :
    ContinuousAt (fun y ↦ F.value π (C.spacing 0) hG κ₀ (x y)) p :=
  h.continuousAt_value hflat hU
    (fun _ hW ↦ h.continuousAt_insertionAt hflat hr hU hp ho hW)
    (h.eventually_enorm_insertionAt_le_madeSize hflat hr hU hp ho) κ₀

end FullDressedLoopForm.IsFullyDressed

/-- **The dressed value on a flat term of a run is continuous at the reference data** ([WL]
`eq:dressed-loop`, `lem:flat-values`), at every order `n ≤ k`. The radii of the run are positive
and its flat terms have no outer variables. Continuity of the background along the family of fields
and its triviality at the point are assumed here. -/
theorem ParameterConstants.ChainRunSetting.continuousAt_value_of_backgroundField_eq_one
    {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc} {n : ℕ} {hn : n ≤ Z.k}
    {i : (Z.density n hn).Index} {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ}
    {γ : κ → List (Bond Z.scales.size)} {π : ∀ i, UnitaryRep G (d i)}
    {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀} {j₀ : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum j₀) G} {hG : G.LieInput}
    {F : FullDressedLoopForm ((Z.density n hn).term i) γ (d := d)}
    {X : Type*} [TopologicalSpace X] {x : X → ((Z.density n hn).term i).Field} {p : X}
    (h : F.IsFullyDressed π c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
      (Z.scales.spacing 0) hG)
    (hflat : ((Z.density n hn).term i).label.NoLargeFields)
    (hU : ContinuousAt (fun y ↦ ((Z.density n hn).term i).backgroundField (x y)) p)
    (hp : ((Z.density n hn).term i).backgroundField (x p) = 1) (κ₀ : ℂ) :
    ContinuousAt (fun y ↦ F.value π (Z.scales.spacing 0) hG κ₀ (x y)) p :=
  h.continuousAt_value_of_backgroundField_eq_one hflat
    (fun _ _ hj ↦ Z.setting.runBounds_stepRadius_pos Z.run.x c E (hj.trans hn)) hU hp
    (.of_forall fun y ↦ Z.runData.outerVariables_run_eq_zero _
      (fun _ ↦ Density.outerVariables_initialTerm _) _ n hn i hflat (x y)) κ₀

end CoreLean.WilsonLoop
