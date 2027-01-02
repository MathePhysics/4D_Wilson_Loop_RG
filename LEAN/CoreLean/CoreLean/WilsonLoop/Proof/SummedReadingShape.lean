module

public import CoreLean.WilsonLoop.Core.DensitySeeds
public import CoreLean.WilsonLoop.Proof.GroupSum
public import CoreLean.WilsonLoop.Proof.OuterReading
public import CoreLean.WilsonLoop.Proof.RetainedMarksFlat
public import CoreLean.WilsonLoop.Proof.SummedLoopVersion
public import CoreLean.WilsonLoop.Proof.SummedRoute
import CoreLean.WilsonLoop.Core.SupportReach
import CoreLean.WilsonLoop.Proof.LargeFieldTermBound
import CoreLean.WilsonLoop.Proof.StoppingTermsOfRun

/-!
# Summed loops with outer fields

## Main definitions

* `FormsLocal` compares groups and local scalar terms away from changes in the marks.
* `ChainRunSetting.IsReadingShape` specifies one form per retained key, evaluated on
  `readingTerm` with the outer fields of the history.
* `ChainRunSetting.IsSummedReadingFamily` adds the sums of the carried loop to this shape.

## Main statements

The leading forms give `isReadingShape_zero`. On the supports, the key and `readingObs`
determine the loop. The same form works on the original term, which stores the outer
fields. A route with this shape gives a summed family at each order
(`IsSummedRoute.isSummedReadingFamily`). The estimates for endpoint families apply by
`IsSummedReadingFamily.isSummedEndpointFamily`.
`exists_isSummedLoop_readingObs` gives a conditional version for these observables.
`exists_isSummedLoop_of_measurable` is the version for any measurable observables.
`sameJointLaw_of_isSummedLoop_readingObs` gives the joint law used in the induction.

## Implementation notes

Changing the fluctuation coordinate leaves the measure and the integrand unchanged.
The observables record the block field, background and outer fields. Pending variables
are absent from the current insertion arguments. Existence of a conditional version
alone gives neither a dressed form nor its locality.

## References

[WL] `def:dressed-loop`, `sec:assembly`, `eq:flat-value-ratio`, `lem:term-bound`.
Supplement `prop:ensemble-operation`(ii), `lem:marked-seeds`, `lem:piece-locality`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- The seed body of Core `lem:operation-seeds` is the closed neighbourhood of the
component with radius `2w + 2` sides of the coarse cubes, in fine sites. -/
theorem CubeSystem.HistorySeed.siteNbhd_component_eq_body {C : CubeSystem} {n : ℕ}
    {hn : n ≤ C.k} {A : Type*} (σ : C.HistorySeed n hn A) (w : ℕ) :
    siteNbhd ((C.pi n hn).unionSites σ.component) ((2 * w + 2) * (C.M * C.R n) * C.L ^ n) =
      (C.pi n hn).unionSites (σ.body w) := by
  rw [Nat.mul_assoc, ← C.r_side hn, CubeSystem.HistorySeed.component,
    CubeSystem.HistorySeed.body, CubeGrid.unionSites_refine (C.pi_side_dvd_r hn),
    CubeGrid.unionSites_refine (C.pi_side_dvd_r hn)]
  refine Finset.Subset.antisymm
    ((C.r n hn).siteNbhd_unionSites_subset_enlargeIter (le_of_eq (Nat.mul_comm _ _)))
    fun x hx ↦ ?_
  obtain ⟨c, hc, hcx⟩ := Cubes.mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hx)
  obtain ⟨y, hy, hxy⟩ := (C.r n hn).exists_cubeOf_eq_dinf_le hcx.symm
  exact mem_siteNbhd.2 ⟨y, CubeGrid.mem_unionSites.2 (hy ▸ hc), hxy⟩

section FormsLocal

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {hn : n ≤ C.k} {ι : Type*}
  {κ : Type*} [DecidableEq κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}

/-- Radius in fine sites of the enlargement by `2c + 2` layers of `r_n` in Core
`lem:operation-seeds`, with `c` the width of the operation. -/
def OperationParams.seedRadius (P : OperationParams) (C : CubeSystem) (n : ℕ) : ℕ :=
  (2 * P.width + 2) * (C.M * C.R n) * C.L ^ n

/-- Radius in fine sites of `c'' + 4` layers of `r_n`, with `c'' = max {3c + 3, 101}` the width
of the density after an operation of width `c` (Core `prop:operation-locality`). Supplement
`prop:operation-groups`(iii) compares the groups of two terms whose indices agree up to `c''`
layers of the set `K_n(W)` of [WL] `lem:label-locality`. -/
def OperationParams.operationRadius (P : OperationParams) (C : CubeSystem) (n : ℕ) : ℕ :=
  (operationWidth P.width + 4) * (C.M * C.R n) * C.L ^ n

/-- For Supplement `eq:mark-locality`, take the union of the `r_n` parents of each large
component. If a slot in this hull has changed, its enlarged hull must miss `D`. For a
seed, `HistorySeed.cover_component` recovers its cubes and
`HistorySeed.siteNbhd_component_eq_body` identifies the enlarged hull with its body. -/
def FarFromDifference (ℓ : Label C n) (m m' : C.HistorySlot n hn → Density.HistoryMark) (r : ℕ)
    (D : Finset (Site C.size)) : Prop :=
  ∀ X ∈ ℓ.largeComponents,
    let hull := (C.pi n hn).refine (C.r n hn) ((C.pi n hn).cover (C.r n hn) X)
    (∃ q : C.HistorySlot n hn, q.sites ⊆ (C.pi n hn).unionSites hull ∧ m q ≠ m' q) →
      Disjoint (siteNbhd ((C.pi n hn).unionSites hull) r) D

/-- Locality in the marks for Supplement `lem:marked-seeds` and `lem:piece-locality`.
This compares both labels and includes indices of groups absent from both forms.
Equal marks make `FarFromDifference` automatic. In the intended run the retained history
should determine the label as in Core `def:local-density`(L). Earlier large regions and
relics of the label lie in its current large region. The first-class components whose
marks were erased have disappeared from the label. This reconstruction is not proved here.

We assume one global constant `E_const` across all keys at a given order. This is stronger
than Supplement `def:letter-parts`(iii), which compares families over one base term.
The canonical forms of `CanonicalLoopsFor` must have this invariant at every order; the two steps
follow from them for every input form (`fresh_and_operation_of_canonical`).
A component can first become old at order `n + 1`, so equality for seed pairs at order `n`
does not cover all the fresh pairs. An arbitrary history indexing also need not satisfy
the label locality of Core `def:local-density`(L).

A shift independent of the label is consistent with [WL] `eq:scalar-bounds`, which bounds
the constant by the step remainders alone. The operation retains `exp (𝓔(t_∅))`, and the
terms of `log Ξ` away from `D` and the marked components cancel in Supplement
`lem:marked-seeds`. Preservation of the global equality remains open.

The radius `r` depends on the density. Before an operation of width `c`, [WL]
`lem:label-locality` needs agreement up to `c` layers of `K_n(W)`. Use the `2c + 2` layers of
`OperationParams.seedRadius`. After it the width is `c'' = max {3c + 3, 101}`, and a group made by
the operation records the blocks with nontrivial marks up to that distance (Supplement
`prop:operation-groups`(iii)). Use the `c'' + 4` layers of `OperationParams.operationRadius`.

DEVIATION: We test the distance in sites from the domain of the group. In the source `K_n(W)` is one
layer about the cubes of `r_n` which meet the dependence set, the blocks of the bonds whose outer
fields are read, and the anchors. The dependence set and the blocks add less than two layers for
`R_n ≥ 7`, as `lem:piece-locality` assumes. In Supplement `prop:operation-groups` the domain
contains the pending components which the group reads, with layers about them, and so the
anchors. Hence three layers beyond the width should suffice. This count is not proved here. -/
structure FormsLocal (T : ι → CoreTerm C G n) (m : ι → C.HistorySlot n hn → Density.HistoryMark)
    (r : ℕ) (F : ∀ i, FullDressedLoopForm (T i) γ (d := d)) : Prop where
  /-- Group data agree far from the changes. Incompatibility agrees for two such groups. -/
  group_congr : ∀ i j (W : TermGroup C γ hn),
    FarFromDifference (T i).label (m i) (m j) r
      ((C.groupGrid hn W.1).unionSites W.2.domain) →
    FarFromDifference (T j).label (m j) (m i) r
      ((C.groupGrid hn W.1).unionSites W.2.domain) →
      (W ∈ (F i).groups ↔ W ∈ (F j).groups) ∧ (W ∈ (F i).attached ↔ W ∈ (F j).attached) ∧
      (F i).insertion W = (F j).insertion W ∧ (F i).θ W = (F j).θ W ∧
      (F i).subtracted W = (F j).subtracted W ∧ (F i).madeSize W = (F j).madeSize W ∧
      (F i).perInsertionCoeff W = (F j).perInsertionCoeff W ∧
      ∀ W' : TermGroup C γ hn,
        FarFromDifference (T i).label (m i) (m j) r
          ((C.groupGrid hn W'.1).unionSites W'.2.domain) →
        FarFromDifference (T j).label (m j) (m i) r
          ((C.groupGrid hn W'.1).unionSites W'.2.domain) →
          ((F i).Incompatible W W' ↔ (F j).Incompatible W W')
  /-- A local term agrees when every group of its cluster is far from the changes. -/
  localTerm_congr : ∀ i j (l : Fin n) (X : Multiset (TaggedGroup (C.groupGrid hn l) γ ℕ)),
    (∀ W ∈ X,
      FarFromDifference (T i).label (m i) (m j) r
        ((C.groupGrid hn l).unionSites W.domain) ∧
      FarFromDifference (T j).label (m j) (m i) r
        ((C.groupGrid hn l).unionSites W.domain)) →
      (F i).localTerm l X = (F j).localTerm l X
  /-- We assume the constant part of [WL] `def:dressed-loop`(e) is common to all terms. -/
  constant_eq : ∀ i j, (F i).constant = (F j).constant

end FormsLocal

namespace ParameterConstants.ChainRunSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}
  (Z : PC.ChainRunSetting G P eMc O Hc) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
  {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (hG : G.LieInput)
  (κ₀ : ℂ) (n : ℕ) (hn : n ≤ Z.k)

/-- The observables for collection in Supplement `prop:ensemble-operation`(ii), including
the outer fields read by the insertions of [WL] `def:dressed-loop`. -/
def readingObs (i : (Z.density n hn).Index) (y : ((Z.density n hn).term i).Field) :
    (GField G (Z.setting.cubeSystem.cellNum n) × GField G Z.setting.cubeSystem.size) ×
      ScaleForms N Z.setting.cubeSystem.size :=
  (((Z.density n hn).term i).blockBackground y, Z.outerReading n hn i y)

/-- The observables for Supplement `prop:ensemble-operation`(ii) are measurable. -/
theorem measurable_readingObs (i : (Z.density n hn).Index) : Measurable (Z.readingObs n hn i) :=
  (CoreTerm.measurable_blockBackground _).prodMk (Z.measurable_outerReading n hn i)

/-- Enlarge the `r_n`-hull by this many fine sites to obtain the seed body in Core
`lem:operation-seeds`. The four layers of π-cubes in Supplement `eq:piece-set` enlarge
the set of the letter and its parameters separately. -/
def localityRadius : ℕ :=
  (Z.runData.op n).toOperationParams.seedRadius Z.setting.cubeSystem n

/-- The radius of the run gives exactly the seed body of Core `lem:operation-seeds`. -/
theorem siteNbhd_component_eq_body {A : Type*} (σ : Z.setting.cubeSystem.HistorySeed n hn A) :
    siteNbhd ((Z.setting.cubeSystem.pi n hn).unionSites σ.component) (Z.localityRadius n) =
      (Z.setting.cubeSystem.pi n hn).unionSites (σ.body (Z.runData.op n).width) :=
  σ.siteNbhd_component_eq_body (Z.runData.op n).width

/-- The flat terms used for [WL] `eq:flat-value-ratio` have one retained key. -/
theorem retainedKey_eq_of_flatIndex (i j : (Z.density n hn).FlatIndex hn) :
    Z.retainedKey n hn i = Z.retainedKey n hn j :=
  Z.runData.retainedKey_eq_of_label_eq_top _ _ n hn i.2 j.2

/-- On flat terms the outer coordinates of [WL] `sec:collar-groups` vanish. -/
theorem outerReading_eq_zero_of_flatIndex (i : (Z.density n hn).FlatIndex hn) (y) :
    Z.outerReading n hn i y = 0 :=
  Z.runData.outerReading_eq_zero (Density.initialForm (Z.setting.parameterSystem Z.run.x).coupling)
    (TubeSetting.historyCoeff Z.run.β Z.run.x) n hn i.1 i.2 y

/-- At a fixed block field the observables used for [WL] `eq:flat-value-ratio` agree
on all flat terms, including points where the integrand vanishes. -/
theorem readingObs_flatField_eq_of_flatIndex (i j : (Z.density n hn).FlatIndex hn)
    (V : GField G (Z.setting.cubeSystem.cellNum n)) :
    Z.readingObs n hn i ((Z.density n hn).flatField hn
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) =
    Z.readingObs n hn j ((Z.density n hn).flatField hn
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j V) := by
  refine Prod.ext (Prod.ext ?_ (Z.backgroundField_flatField_eq_of_flatIndex n hn i j V)) ?_
  · have hV := (Z.density n hn).toBlock_flatField hn
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn)
    exact (hV i V).trans (hV j V).symm
  · exact (Z.outerReading_eq_zero_of_flatIndex n hn i _).trans
      (Z.outerReading_eq_zero_of_flatIndex n hn j _).symm

/-- **The form of a summed loop with the outer fields** ([WL] `def:dressed-loop`,
`sec:assembly`, Supplement `prop:ensemble-operation`(ii)). Locality in the marks and Borel
measurability of scalar evaluations are assumed here for Supplement `lem:marked-seeds`.
These are separate from the endpoint condition.

The shape carries no information on the run: at every order the leading words times `κ₀` have it
(`isReadingShape_leading`). State it together with the joint law of the loop
(`MarkedDensity.SameRouteLaw` or `MarkedDensity.SameJointLaw`). -/
structure IsReadingShape
    (F : ∀ i, FullDressedLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim))
    (W' : ∀ i, ((Z.density n hn).term i).Field → ℂ) : Prop where
  /-- The form represents the loop wherever the integrand is nonzero. -/
  isEndpointFormOf : ∀ i, (F i).IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
    c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀ (W' i)
  /-- Regular groups occur on a flat term ([WL] `prop:old-regions`(ii)). -/
  exists_regularPartIn : ∀ i, ∃ p, ((Z.density n hn).term p).label.NoLargeFields ∧
    (F i).RegularPartIn (F p)
  /-- A single form suffices for all histories with the same retained key. -/
  onTerm_eq : ∀ i j, Z.retainedKey n hn i = Z.retainedKey n hn j →
    (F i).onTerm (Z.readingTerm n hn j) = F j
  /-- Locality of the data in the retained marks across keys. -/
  formsLocal : FormsLocal (Z.readingTerm n hn) (fun i ↦ (Z.retainedKey n hn i).2)
    ((Z.runData.op n).operationRadius Z.setting.cubeSystem n) F
  /-- Scalar evaluations of insertions are Borel after extension by zero. -/
  measurable_insertionAt : ∀ i, ∀ W ∈ (F i).groups, ∀ φ : Module.Dual ℂ
      (PiTensorProduct ℂ fun I : W.2.intervals ↦
        Matrix (Fin (E.loops[I.1.1].2.dim)) (Fin (E.loops[I.1.1].2.dim)) ℂ),
    Measurable ({y | ((Z.density n hn).term i).integrand y ≠ 0}.indicator
      fun y ↦ φ ((F i).insertionAt (Z.scales.spacing 0) hG y W))
  /-- Flat terms agree over every block field, even off the supports. -/
  eq_on_flat : ∀ i j : (Z.density n hn).FlatIndex hn, ∀ V,
    W' i ((Z.density n hn).flatField hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V)
      = W' j ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) j V)

/-- The leading forms at order zero satisfy the clauses of [WL] `def:dressed-loop`
with the outer fields. -/
theorem isReadingShape_zero [NeZero L] (rg : RGConstruction G L) (h : 0 ≤ Z.k) :
    Z.IsReadingShape c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E 0) 0 h
      (fun _ ↦ .leading _ _) (Z.ensembleLoop hq E 0 h) := by
  have H := (Z.isSummedEndpointFamily_zero c hq E hG rg h).toIsSummedShape
  have : Subsingleton (Z.density 0 h).Index := inferInstanceAs (Subsingleton PUnit)
  refine
    { isEndpointFormOf := Z.isEndpointForm_leading_zero c hq E hG rg h
      exists_regularPartIn := fun i ↦ H.exists_regularPartIn i
      onTerm_eq := ?_
      formsLocal := ?_
      measurable_insertionAt := fun _ _ hW ↦ (Set.notMem_empty _ hW).elim
      eq_on_flat := H.eq_on_flat }
  · intro i j _
    rw [Subsingleton.elim i j]
    exact FullDressedLoopForm.onTerm_self _
  · exact
      { group_congr := fun _ _ W ↦ Fin.elim0 W.1
        localTerm_congr := fun _ _ l ↦ Fin.elim0 l
        constant_eq := fun _ _ ↦ rfl }

variable {Z c hq E hG κ₀ n hn}

/-- For Supplement `prop:ensemble-operation`(ii), on the supports a loop of this shape
is constant on each fibre of the retained key and the observables. -/
theorem IsReadingShape.eq_of_readingObs_eq
    {F : ∀ i, FullDressedLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsReadingShape c hq E hG κ₀ n hn F W') {i j : (Z.density n hn).Index}
    (hk : Z.retainedKey n hn i = Z.retainedKey n hn j) {x : ((Z.density n hn).term i).Field}
    {y : ((Z.density n hn).term j).Field} (hx : ((Z.density n hn).term i).integrand x ≠ 0)
    (hy : ((Z.density n hn).term j).integrand y ≠ 0)
    (ho : Z.readingObs n hn i x = Z.readingObs n hn j y) : W' i x = W' j y := by
  have hU : (Z.readingTerm n hn i).backgroundField x = (Z.readingTerm n hn j).backgroundField y :=
    congrArg (fun o ↦ o.1.2) ho
  have hA : (Z.readingTerm n hn i).outerVariables x = (Z.readingTerm n hn j).outerVariables y :=
    congrArg Z.setting.cubeSystem.latticeForm (congrArg Prod.snd ho)
  rw [(h.isEndpointFormOf i).value_eq x hx, (h.isEndpointFormOf j).value_eq y hy,
    ← h.onTerm_eq i j hk]
  exact DressedLoopForm.value_onTerm_congr _ (F i).toDressedLoopForm _ _ _ hU hA

/-- The bound before division by the step factor in [WL] `eq:term-bound`, on the support.
Assume `eq:attached-condition` and a bound on the regular sum, expected at stopping from
`eq:insertion-total` and `prop:old-regions`(ii). -/
theorem IsReadingShape.norm_le
    {F : ∀ i, FullDressedLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsReadingShape c hq E hG κ₀ n hn F W')
    (hA : c.AttachedCondition Z.setting.cubeSystem
      (Z.setting.runBounds c Z.run.x E n).localBound 1 n)
    (i : (Z.density n hn).Index) (y : ((Z.density n hn).term i).Field)
    (hy : ((Z.density n hn).term i).integrand y ≠ 0) {R : ℝ}
    (hR : ∑' W, (F i).regularWeight (Z.scales.spacing 0) hG y W ≤ R) :
    ‖W' i y‖ ≤ ‖κ₀‖ * Real.exp ((Z.setting.runBounds c Z.run.x E n).constBound + R) *
      Real.exp ((c.Cfam + 1) * ((Z.density n hn).term i).label.historyVolume Finset.univ) := by
  have hF := h.isEndpointFormOf i
  rw [hF.value_eq y hy]
  exact hF.isFullyDressed.isDressed.norm_value_le_of_tsum_regularWeight_le hy κ₀ hR zero_le_one hA

/-- The form of [WL] `def:dressed-loop` also represents the loop on the original term,
which stores the outer fields read by the form. -/
theorem IsReadingShape.isEndpointFormOf_onTerm
    {F : ∀ i, FullDressedLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsReadingShape c hq E hG κ₀ n hn F W') (i : (Z.density n hn).Index) :
    ((F i).onTerm ((Z.density n hn).term i)).IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
      c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀
      (W' i) :=
  (h.isEndpointFormOf i).onTerm_of_eq_fluct (Z.outerReading_eq_fluct n hn i)

/-- The case of a flat term in `IsReadingShape.isEndpointFormOf_onTerm`, where the outer
fields of [WL] `def:dressed-loop` vanish. -/
theorem IsReadingShape.isEndpointFormOf_onTerm_of_flat
    {F : ∀ i, FullDressedLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsReadingShape c hq E hG κ₀ n hn F W') (i : (Z.density n hn).FlatIndex hn) :
    ((F i).onTerm ((Z.density n hn).term i)).IsEndpointFormOf (fun j ↦ E.loops[j].2.toUnitaryRep)
      c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E) (Z.scales.spacing 0) hG κ₀
      (W' i) :=
  h.isEndpointFormOf_onTerm i.1

section Families

variable (Z c hq E hG κ₀ n hn)

/-- A summed loop of [WL] `cor:dressed-every-step` at one order. Its forms read the
outer fields. The identity of sums in Supplement `prop:ensemble-operation`(ii) is tested
here only on the retained key, block field and background. -/
structure IsSummedReadingFamily
    (F : ∀ i, FullDressedLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim))
    (W' : ∀ i, ((Z.density n hn).term i).Field → ℂ) : Prop
    extends Z.IsReadingShape c hq E hG κ₀ n hn F W' where
  /-- The sums over each retained key, tested on the block field and background. -/
  isSummedLoop : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
    (Z.retainedKey n hn) (Z.blockBackground n hn) (Z.ensembleLoop hq E n hn) W'

/-- The leading words at order zero give a summed family without any transport of laws
([WL] `def:dressed-loop`, `cor:dressed-every-step`). -/
theorem isSummedReadingFamily_zero [NeZero L] (rg : RGConstruction G L) (h : 0 ≤ Z.k) :
    Z.IsSummedReadingFamily c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E 0) 0 h
      (fun _ ↦ .leading _ _) (Z.ensembleLoop hq E 0 h) :=
  ⟨Z.isReadingShape_zero c hq E hG rg h,
    (Z.isSummedEndpointFamily_zero c hq E hG rg h).isSummedLoop⟩

variable {Z c hq E hG κ₀ n hn}
  {F : ∀ i, FullDressedLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
    (d := fun j ↦ (E.loops.get j).2.dim)}
  {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}

/-- The inclusion of regular groups in [WL] `prop:old-regions`(ii) is unchanged when
the forms are read on the original terms. -/
theorem IsReadingShape.exists_regularPartIn_onTerm
    (h : Z.IsReadingShape c hq E hG κ₀ n hn F W') (i : (Z.density n hn).Index) :
    ∃ p, ((Z.density n hn).term p).label.NoLargeFields ∧
      ((F i).onTerm ((Z.density n hn).term i)).RegularPartIn
        ((F p).onTerm ((Z.density n hn).term p)) := by
  obtain ⟨p, hp, hR⟩ := h.exists_regularPartIn i
  exact ⟨p, hp, hR.regularGroups_subset, hR.insertion_eq, hR.subtracted_eq, hR.perInsertionCoeff_eq,
    hR.madeSize_eq⟩

/-- From a route as in [WL] `cor:dressed-every-step`, take the loop at one order and
project its law to the observables used for summation. The projection uses the two
transports through `IsSummedRoute.sameJointLaw`. -/
theorem IsSummedRoute.isSummedReadingFamily [ConnectedSpace G.carrier]
    {v : ∀ n (hn : n ≤ Z.k), ∀ i, ((Z.marked n hn).density.term i).Field → ℂ}
    (h : Z.IsSummedRoute hq E v)
    (hF : Z.IsReadingShape c hq E hG κ₀ n hn F (v n hn)) :
    Z.IsSummedReadingFamily c hq E hG κ₀ n hn F (v n hn) :=
  ⟨hF, TermExpansion.isSummedLoop_iff_sameKeyLaw.2 ⟨(h.isBoundedLoop n hn).1,
    (h.isBoundedLoop n hn).2, (h.sameJointLaw Z hq E n hn).symm⟩⟩

/-- A loop with forms reading the outer fields has the shape of a summed loop in [WL]
`def:dressed-loop`, `sec:assembly`, with no group bound to a relic region. -/
theorem IsReadingShape.isSummedShape (h : Z.IsReadingShape c hq E hG κ₀ n hn F W') :
    Z.IsSummedShape c hq E hG κ₀ n hn (fun i ↦ (F i).toBound _) W' where
  isBoundFormOf i := (h.isEndpointFormOf i).isBoundFormOf _ _
  exists_regularPartIn := h.exists_regularPartIn
  eq_on_flat := h.eq_on_flat

/-- The same loop and forms serve in [WL] `lem:term-bound` on every term, including terms
with large fields, with no group bound to a relic region. The sums and the common value on
flat terms for `eq:flat-value-ratio` are unchanged. -/
theorem IsSummedReadingFamily.isSummedEndpointFamily
    (h : Z.IsSummedReadingFamily c hq E hG κ₀ n hn F W') :
    Z.IsSummedEndpointFamily c hq E hG κ₀ n hn (fun i ↦ (F i).toBound _) W' :=
  ⟨h.toIsReadingShape.isSummedShape, h.isSummedLoop⟩

end Families

/-! ### Collection with the outer fields -/

/-- The bounded measurable loops of Supplement `prop:ensemble-operation` on the marked run. -/
abbrev IsBoundedLoop (Z : PC.ChainRunSetting G P eMc O Hc) (n : ℕ) (hn : n ≤ Z.k)
    (v : ∀ i, ((Z.marked n hn).density.term i).Field → ℂ) : Prop :=
  (Z.marked n hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop v

/-- A bounded measurable loop has a version depending only on the key and any family of
measurable observables, for Supplement `prop:ensemble-operation`(ii). -/
theorem exists_isSummedLoop_of_measurable {n : ℕ} {hn : n ≤ Z.k} {Ω : Type*} [MeasurableSpace Ω]
    {obs : ∀ i, ((Z.density n hn).term i).Field → Ω} (hobs : ∀ i, Measurable (obs i))
    {w : ∀ i, ((Z.marked n hn).density.term i).Field → ℂ} (hw : Z.IsBoundedLoop n hn w) :
    ∃ g, TermExpansion.IsKeyTest g ∧
      (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
        (Z.retainedKey n hn) obs w fun i y ↦ g (Z.retainedKey n hn i) (obs i y) := by
  have hfin := Z.setting.totalMass_historyDensity_ne_top Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isHistory hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn))
  exact TermExpansion.exists_isSummedLoop_factorsThrough _
    ((Z.density n hn).toDensityExpansion.toTermExpansion.mass_ne_top hfin)
    _ hobs hw.1 hw.2

/-- A bounded measurable loop has a version depending only on the key and the observables
for Supplement `prop:ensemble-operation`(ii). Identifying it with the explicit quotient
is a separate step. -/
theorem exists_isSummedLoop_readingObs {n : ℕ} {hn : n ≤ Z.k}
    {w : ∀ i, ((Z.marked n hn).density.term i).Field → ℂ} (hw : Z.IsBoundedLoop n hn w) :
    ∃ g, TermExpansion.IsKeyTest g ∧
      (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
        (Z.retainedKey n hn) (Z.readingObs n hn) w
        fun i y ↦ g (Z.retainedKey n hn i) (Z.readingObs n hn i y) :=
  exists_isSummedLoop_of_measurable (Z.measurable_readingObs n hn) hw

/-- Projecting away the outer fields gives the joint law used for [WL] `sec:assembly`
from the sums in Supplement `prop:ensemble-operation`(ii). -/
theorem sameJointLaw_of_isSummedLoop_readingObs {n : ℕ} {hn : n ≤ Z.k}
    {w w' : ∀ i, ((Z.marked n hn).density.term i).Field → ℂ}
    (h : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (Z.retainedKey n hn) (Z.readingObs n hn) w w') :
    (Z.marked n hn).SameJointLaw w (Z.marked n hn) w' := by
  have h' : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (Z.retainedKey n hn) (fun i ↦ ((Z.density n hn).term i).blockBackground) w w' :=
    TermExpansion.IsSummedLoop.coarsen
      (𝔈 := (Z.density n hn).toDensityExpansion.toTermExpansion) (k := Z.retainedKey n hn)
      (obs := Z.readingObs n hn) (k' := Z.retainedKey n hn) (o := Prod.fst) (fun _ _ h ↦ h)
      measurable_fst h
  exact (TermExpansion.isSummedLoop_iff_sameKeyLaw.1 h').2.2.symm

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
