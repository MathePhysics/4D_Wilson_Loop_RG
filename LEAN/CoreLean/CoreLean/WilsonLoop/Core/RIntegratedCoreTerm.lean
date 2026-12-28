module

public import CoreLean.WilsonLoop.Core.RIntegratedLaw
public import CoreLean.WilsonLoop.Core.RIntegratedTerm
public import CoreLean.WilsonLoop.Core.ROperationLift
public import CoreLean.WilsonLoop.Core.StepBoxTests

/-!
# The state and the histories of a part of `𝐑`, the first class integrated out

The part `(𝒳, 𝒳₁)` of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:r-operation`) on a term `τ_t` is, the old fields of the first class integrated out, the term
`DensityTerm.ComponentForm.ROperationData.rIntegratedTerm` of `Core/RIntegratedTerm.lean`.  This
file gives it the label, the data and the background of `thm:r-operation`(i) and the formation of
`def:history`(iii), as `CoreTerm.rOperationCoreTerm` does for the form of the part which keeps the
old fields.

## Main definitions

Let `D` be the integrals over the old fields of the components, for a component form `f` of `τ_t`.

* `DensityTerm.ComponentForm.ROperationData.rHistory`: the history set of the new term.
* `DensityTerm.ComponentForm.ROperationData.rCoreTerm`: the new term with its state, its formation
  and its history set.
* `DensityTerm.ComponentForm.ROperationData.rCoreForm`: its component form.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.stateLocal_rCoreForm`: the state of the new term is
  local in its component form if that of `τ_t` is in `f`.
* `DensityTerm.ComponentForm.ROperationData.data_eq_toBlock_rCoreTerm`: the datum `V_n` on the bonds
  with an end in the new `Ω_n` is the block field.
* `DensityTerm.ComponentForm.ROperationData.hasHistorySupport_rCoreTerm`: the integrand of the new
  term lives on its history set, where its test function does not vanish.
* `DensityTerm.ComponentForm.ROperationData.ae_history_rCoreTerm`: almost every field at which the
  new test function does not vanish lies in the new history set, if `τ_t` has this property and the
  integrals over the first class against the measure of `τ_t` do not vanish at almost every such
  field; `DensityTerm.ComponentForm.ROperationData.mass_ne_zero_of_mem_rHistory`: the masses of the
  integrals do not vanish on the new history set.
* `DensityTerm.ComponentForm.ROperationData.exists_oldPoint_mem_history`: over a field of the new
  history set there is an old field in the old history set.

## Implementation notes

* **The state of `τ_t` is read at one old field** (`basePoint`), which has the base values in the
  first class.  This is right if off `𝒵` the state does not depend on the fields of the first class
  (see `rCoreTerm`).  The new label does not read the old data on the layers `j < n` in `𝒵` nor the
  pending variables of the first class, and on the bonds of the layer `n` with an end in `𝒵` the new
  data are the new field `V_n` (`Label.RChoice.newData`).
* **The history set.**  Many old fields lie over a field of the new term, those which the
  coordinates of the integrals over the first class give.  The new field has a history if the old
  history is satisfied, with `χ_n(Ω_n) ≠ 0`, on a set of coordinates of positive measure at which
  the density of the integrals does not vanish.  "For some old field", which is what
  `def:history`(iii)(a) reads, is a projection, which is not a Borel set in general.

## References

* Core, `def:r-operation`, the text after `lem:r-integrals`, `thm:r-operation`(i),
  `def:history`(iii), `def:density`(i), (iv).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) (ρ : t.label.RChoice)

/-! ### The history set -/

/-- The fields of the new term and the coordinates of the integrals over the first class at which
the old field lies in the history set of `τ_t` with `χ_n(Ω_n) ≠ 0`, and the density of the integrals
does not vanish. -/
def rHistoryPairs : Set (f.RSpace P hL ρ × D.RCoord ρ) :=
  {p | (D.oldPoint p.1 p.2 ∈ t.history ∧ t.testFunction c (D.oldPoint p.1 p.2) ≠ 0) ∧
    D.density (D.rBlock p.1) p.2 ≠ 0}

theorem measurableSet_rHistoryPairs : MeasurableSet (D.rHistoryPairs hL c ρ) :=
  ((D.measurable_oldPoint _ ρ) (t.measurableSet_history.inter
    (t.measurable_testFunction c (measurableSet_singleton 0).compl))).inter
      (D.measurable_density_rBlock hL ρ (measurableSet_singleton 0).compl)

/-- **The history set of the new term** (Core, `def:history`(iii)(a), (c)): the fields over which
the old fields in the history set of `τ_t` with `χ_n(Ω_n) ≠ 0` have positive measure, and whose
parts near the components of the second class pass the tests of the relic regions
(`operationTestsPass_rCoreTerm`).  The second condition, `relicSet`, asks also that the factor
`1 - χ_n(Y^{∼-6})` of the density of such a component does not vanish, more than (iii)(c); it holds
at almost every field of the new term, as the clause (iii)(c) does. -/
def rHistory : Set (f.RSpace P hL ρ) :=
  {y | D.coordMeasure ρ {β | (y, β) ∈ D.rHistoryPairs hL c ρ} ≠ 0 ∧
    ∀ Y : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents,
      y.2 Y ∈ D.relicSet 𝔫 r s ρ Y}

theorem measurableSet_rHistory : MeasurableSet (D.rHistory hL 𝔫 r s c ρ) := by
  simp only [rHistory, Set.ofPred_and, Set.ofPred_forall]
  refine (measurable_measure_prodMk_left (D.measurableSet_rHistoryPairs hL c ρ)
    (measurableSet_singleton 0).compl).inter ?_
  exact .iInter fun Y ↦ (measurable_pi_apply Y).comp measurable_snd (D.measurableSet_relicSet ..)

variable {D hL 𝔫 r s c ρ} in
/-- **Over a field of the history set of the new term there is an old field of the history set of
`τ_t`** with `χ_n(Ω_n) ≠ 0`, at coordinates where the density of the integrals does not vanish
(Core, `def:history`(iii)(a)). -/
theorem exists_oldPoint_mem_history {y : f.RSpace P hL ρ}
    (hy : y ∈ D.rHistory hL 𝔫 r s c ρ) : ∃ β, (D.oldPoint y β ∈ t.history ∧
      t.testFunction c (D.oldPoint y β) ≠ 0) ∧ D.density (D.rBlock y) β ≠ 0 :=
  nonempty_of_measure_ne_zero hy.1

/-! ### The term -/

/-- **The part `(𝒳, 𝒳₁)` of `𝐑` on a term `τ_t`, the first class integrated out, with its new label,
data and background** (Core, `thm:r-operation`(i), with the text after `lem:r-integrals` and the
formation of `def:history`(iii)): the labelled term `rIntegratedTerm`, with the new data
(`Label.RChoice.newData`) of the data of `τ_t` at `basePoint` and of the new field `V_n`, the
background of the new label at the new data and the boundary fields of the new formation at it, the
formation of the new label by the operation, the history set `rHistory`, and the weight `1`: the
factors which the Core places in the measures `τ_X` of the components which the operation leaves
(the remark after `def:density`) are not singled out as a weight here, nor is the weight of `τ_t`
carried (ledger, debt: reading it at `basePoint` is right only for weights local to the components,
the locality follow-up of `CoreTerm.weight`).  So every term of a density of a run has the weight
`1` again, and `IsDensityTerm.ae_history` is not reached through the weight along the run.  The
action, the
fluctuation fields and the pending variables are those of `τ_t` at `basePoint`, as in
`CoreTerm.rOperationCoreTerm`: the action of `thm:r-operation`(ii)–(iv) is not formed here.

`basePoint` has the base values in the first class, not the old fields over which the integrand is
integrated.  So the state read there is that of the old fields over the new field only if off `𝒵` it
does not depend on the fields of the first class.  This is not a consequence of `StateLocal`; it is
the property `ComponentLocal` (`Core/ComponentLocality.lean`) of the form of `τ_t`.  The term of
`ϱ₀` has it, a step keeps it (`Density.componentLocal_stepComponentForm`), and so does this term
(`componentLocal_rCoreForm`, `data_oldPoint_eq`, `Core/RIntegratedHistory.lean`); so the forms which
the run of a history carries have it (`ParameterConstants.TubeSetting.componentLocal_historyForm`,
`Proof/HistoryDensity.lean`). -/
def rCoreTerm : CoreTerm C G n :=
  let T := D.rIntegratedTerm hL 𝔫 r s ρ
  let base : T.Field → t.Field := D.basePoint
  have hbase : Measurable base := D.measurable_basePoint _ ρ
  let data : T.Field → Data G C.toScales := fun y ↦ ρ.newData (t.data (base y)) (T.toBlock y)
  have hdata : Measurable data :=
    (t.measurable_data.comp hbase).rChoice_newData ρ T.measurable_toBlock
  CoreTerm.ofComponents T t.Pending t.action data
    (fun y ↦ T.label.background c.cubeTest 𝔱 (data y)) (fun y ↦ t.fluct (base y))
    (fun y ↦ t.pending (base y))
    (fun y ↦ (t.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryFields
      c.boundaryParams (T.label.backgroundField c.cubeTest 𝔱 (data y)))
    hdata ((T.label.measurable_background _ _).comp hdata) (t.measurable_fluct.comp hbase)
    (t.measurable_pending.comp hbase)
    ((Label.Formation.measurable_boundaryFields _).comp
      ((T.label.measurable_backgroundField _ _).comp hdata))
    (t.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n))
    (D.rHistory hL 𝔫 r s c ρ) (D.measurableSet_rHistory hL 𝔫 r s c ρ) 1 measurable_one

theorem toDensityTerm_rCoreTerm :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).toDensityTerm = D.rIntegratedTerm hL 𝔫 r s ρ :=
  rfl

theorem label_rCoreTerm : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label =
    t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n) :=
  rfl

/-- The integrand of the new term is the integral over the old fields of the first class. -/
theorem integrand_rCoreTerm :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).integrand = D.rIntegrand hL 𝔫 r s t.integrand :=
  rfl

theorem formation_rCoreTerm : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).formation =
    t.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n) :=
  rfl

theorem action_rCoreTerm : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).action = t.action :=
  rfl

variable (y : f.RSpace P hL ρ)

theorem toBlock_rCoreTerm : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).toBlock y = D.rBlock y :=
  rfl

/-- The data of the new term are the new data of the old data at `basePoint` and of the new field
`V_n`. -/
theorem data_rCoreTerm : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data y =
    ρ.newData (t.data (D.basePoint y)) (D.rBlock y) :=
  rfl

/-- The state of the new term: the new data, the background of the new label at them, the
fluctuation fields and the pending variables of `τ_t` at `basePoint`, and the boundary fields of the
new formation at the background. -/
theorem state_rCoreTerm : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).state y =
    ⟨(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data y, (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).background y,
      t.fluct (D.basePoint y), t.pending (D.basePoint y),
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).boundaryField y⟩ :=
  rfl

/-- The fluctuation fields of the new term are those of `τ_t` at `basePoint`. -/
theorem fluct_rCoreTerm :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).fluct y = t.fluct (D.basePoint y) :=
  (CoreTerm.fluct_apply _ _).trans (congrArg (·.fluct) (D.state_rCoreTerm hL 𝔫 r s c 𝔱 ρ y))

/-- **The outer variables of the new term are those of `τ_t`** at `basePoint`: the operation makes
no new ones, and integrates out those in the components of the first class (Core,
`thm:r-operation`(v)). -/
theorem outerVariables_rCoreTerm :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).outerVariables y = t.outerVariables (D.basePoint y) :=
  congrArg C.latticeForm (D.fluct_rCoreTerm hL 𝔫 r s c 𝔱 ρ y)

/-- The pending variables of the new term are those of `τ_t` at `basePoint`. -/
theorem pending_rCoreTerm :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).pending y = t.pending (D.basePoint y) :=
  (CoreTerm.pending_apply _ _).trans (congrArg (·.pending) (D.state_rCoreTerm hL 𝔫 r s c 𝔱 ρ y))

/-- **The background of the new term is that of its label at its data** (Core,
`thm:r-operation`(i)). -/
theorem hasAxialBackground_rCoreTerm : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).HasAxialBackground c 𝔱 :=
  fun _ _ ↦ rfl

/-- The boundary fields of the new term are those of its formation at its background (Core,
`def:other-terms`(ii)). -/
theorem boundaryField_rCoreTerm : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).boundaryField y =
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).formation.boundaryFields c.boundaryParams
      ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).backgroundField y) :=
  rfl

/-! ### The component form and the locality of the state -/

/-- **The component form of the new term** (Core, `def:density`(iv), `thm:r-operation`(v)). -/
def rCoreForm : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).ComponentForm :=
  D.rComponentForm hL 𝔫 r s ρ

variable {D hL 𝔫 r s c 𝔱 ρ}

omit [NeZero N] in
/-- On the bonds with no end in `𝒵` the old field `V_n` at `basePoint` is the new one. -/
theorem toBlock_basePoint_eq_of_notMem_region {b : Fin 4 × Site (C.cellNum n)}
    (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hb : b ∉ C.bondsMeeting n t.label.ord_le ρ.region) :
    t.toBlock (D.basePoint y) b.1 b.2 = D.rBlock y b.1 b.2 :=
  D.toBlock_basePoint_eq y
    (fun _ hX hbX ↦ hb (ρ.mem_bondsMeeting_region.2 ⟨_, hX, hbX⟩))
    fun _ hX hbX ↦ hb ((hρ _ hX).treatedBoxBonds_subset_bondsMeeting_region hX hbX)

/-- **The datum `V_n` of the new term on the bonds with an end in the new `Ω_n` is the block field**
(Core, `def:density`(iv)), for a choice which treats small and old components and a term with this
property. -/
theorem data_eq_toBlock_rCoreTerm (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (ht : ∀ x, ∀ b ∈ t.innerBonds, t.data x n b.1 b.2 = t.toBlock x b.1 b.2)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).innerBonds) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data y n b.1 b.2 = D.rBlock y b.1 b.2 := by
  rw [data_rCoreTerm]
  by_cases hZ : b ∈ C.bondsMeeting n t.label.ord_le ρ.region
  · exact Label.RChoice.newData_self_of_mem hZ
  · rw [Label.rLabel_innerBonds] at hb
    rw [Label.RChoice.newData_self_of_notMem hZ, ht _ _ ((mem_union.1 hb).resolve_right hZ)]
    exact toBlock_basePoint_eq_of_notMem_region (hL := hL) y hρ hZ

/-- **The state of the new term is local in its component form** (Core, `def:density`(iv),
`thm:r-operation`(i), (v)): off the Haar distributed field `V_n` it reads the fields of the
components only, if the state of `τ_t` does so in `f`, for a choice which treats small and old
components. -/
theorem stateLocal_rCoreForm (hρ : ρ.TreatsSmallOld P.toOperationParams) (hf : f.StateLocal) :
    (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).StateLocal := by
  have hsplit {y y' : f.RSpace P hL ρ} (h : y.2 = y'.2) :
      (f.split (D.basePoint y)).2 = (f.split (D.basePoint y')).2 := by
    simp only [basePoint, split_fibrePoint, h]
  refine ⟨fun (y y' : f.RSpace P hL ρ) (h : y.2 = y'.2) ↦ ?_,
    fun Y (y y' : f.RSpace P hL ρ) (h : y.2 Y = y'.2 Y) j hj b hb hb' ↦ ?_,
    fun (y y' : f.RSpace P hL ρ) (h : y.2 = y'.2) ↦ ?_,
    fun (y y' : f.RSpace P hL ρ) (h : y.2 = y'.2) ↦ ?_⟩
  · rw [data_rCoreTerm, data_rCoreTerm, toBlock_rCoreTerm]
    funext j
    rcases eq_or_ne j n with rfl | hj
    · rw [Function.update_self]
      funext μ x
      by_cases hZ : (μ, x) ∈ C.bondsMeeting j t.label.ord_le ρ.region
      · exact Label.RChoice.newData_self_of_mem hZ
      · rw [Label.RChoice.newData_self_of_notMem hZ, hf.data_self]
        exact toBlock_basePoint_eq_of_notMem_region (hL := hL) y hρ hZ
    · rw [Function.update_of_ne hj, Label.RChoice.newData_of_ne hj, Label.RChoice.newData_of_ne hj,
        hf.data_eq _ _ (hsplit h), Function.update_of_ne hj]
  · -- Below the layer `n` the new data are the old ones, which read the old fields of the
    -- component, kept by the new term; the new `Ω_{j+1}` contains the old one.
    obtain ⟨hY, hYf⟩ := Label.mem_largeComponents_rLabel.1 Y.2
    have hΩ : ∀ z, z ∈ (C.pi n t.label.ord_le).unionSites Y.1 \
        (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).Ω (j + 1) →
          z ∈ (C.pi n t.label.ord_le).unionSites Y.1 \ t.label.Ω (j + 1) := fun z hz ↦ by
      rw [Label.rLabel_Ω_of_le _ _ hj, mem_sdiff, mem_union, not_or] at hz
      exact mem_sdiff.2 ⟨hz.1, hz.2.1⟩
    rw [data_rCoreTerm, data_rCoreTerm, Label.RChoice.newData_of_ne hj.ne,
      Label.RChoice.newData_of_ne hj.ne]
    refine hf.data_congr ⟨Y.1, hY⟩ _ _ ?_ j hj b (hΩ _ hb) (hΩ _ hb')
    simp only [basePoint, split_fibrePoint]
    change (y.2.joinAt _ Y.1 hY) = (y'.2.joinAt _ Y.1 hY)
    rw [RFields.joinAt_of_notMem _ _ hY hYf, RFields.joinAt_of_notMem _ _ hY hYf]
    exact congrArg Prod.fst h
  · rw [fluct_rCoreTerm, fluct_rCoreTerm, hf.fluct_eq _ _ (hsplit h)]
  · rw [pending_rCoreTerm, pending_rCoreTerm, hf.pending_eq _ _ (hsplit h)]

/-! ### The tests of the relic regions -/

/-- **At the fields of the history set the tests of the relic regions of the operation pass** (Core,
`def:history`(iii)(c)) for the datum `V_n` of the new term, for an operation with the numbers which
the histories record and a choice which treats small and old components. -/
theorem operationTestsPass_rCoreTerm (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hP : c.op n = P)
    (hs : c.boxSmallness = s) (hρ : ρ.TreatsSmallOld P.toOperationParams) {y : f.RSpace P hL ρ}
    (hy : y ∈ (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).history) :
    c.historyNumbers.OperationTestsPass ρ ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data y n) := by
  refine (HistoryNumbers.operationTestsPass_congr fun b hb ↦ ?_).2
    (operationTestsPass_rBlock (H := c.historyNumbers) h𝔫 hP hs hρ hy.2)
  rw [data_rCoreTerm]
  exact Label.RChoice.newData_self_of_mem hb

/-! ### The support of the integrand -/

omit [NeZero N] in
/-- The coordinates at which a term of the new integrand does not vanish have positive measure where
the new integrand does not vanish. -/
theorem measure_ne_zero_of_rIntegrand_ne_zero {F : t.Field → ℂ}
    {y : f.RSpace P hL ρ} (h : D.rIntegrand hL 𝔫 r s F y ≠ 0) :
    D.coordMeasure ρ {β | F (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ) ≠ 0} ≠ 0 := fun h0 ↦
  h (integral_eq_zero_of_ae h0)

/-- **The integrand of the new term lives on its history set, where its test function does not
vanish** (Core, `def:density`(iv), `lem:box-tests`), for a term `τ_t` with this property whose
integrand carries the tests of `lem:box-tests`, a choice which treats small and old components, the
stages reading the tests of the constants, and integrals over the first class whose old fields lie
over `V_n` on the slabs (`ComponentIntegral.IsOverSlab`). -/
theorem hasHistorySupport_rCoreTerm (h : t.HasHistorySupport c)
    (hb : t.HasBoxTests c P.toOperationParams) (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
    (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).HasHistorySupport c := by
  intro (y : f.RSpace P hL ρ) hy
  have hm := measure_ne_zero_of_rIntegrand_ne_zero (D := D) (F := t.integrand) hy
  have key {β : D.RCoord ρ}
      (hβ : t.integrand (D.oldPoint y β) * (D.rWeight hL 𝔫 r s y β : ℂ) ≠ 0) :
      t.integrand (D.oldPoint y β) ≠ 0 ∧ D.rFactor hL 𝔫 r s y β ≠ 0 ∧
        D.density (D.rBlock y) β ≠ 0 := by
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hβ
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 h₂)
    exact ⟨h₁, h₂, NNReal.coe_ne_zero.1 h₃⟩
  obtain ⟨β, hβ⟩ := nonempty_of_measure_ne_zero hm
  obtain ⟨h₁, h₂, h₃⟩ := key hβ
  have h₂' := left_ne_zero_of_mul (left_ne_zero_of_mul h₂)
  refine ⟨⟨fun h0 ↦ hm (measure_mono_null (fun β hβ ↦ ?_) h0),
    relicIndicator_ne_zero_iff.1 (left_ne_zero_of_mul h₂')⟩, ?_⟩
  · exact ⟨h _ (key hβ).1, (key hβ).2.2⟩
  refine c.historyTests.labelTest_rLabel_ne_zero hρ _ (fun b hb ↦ (D.toBlock_oldPoint_eq hD y β h₃
    fun X hX hbX ↦ hb (Scales.bondsMeeting_mono (subset_biUnion_of_mem _ hX) hbX)).symm)
    (h _ h₁).2 (fun X hX ↦ hb _ h₁ X (hρ X hX)) fun X hX ↦ ?_
  exact h𝔫 ▸ prod_ne_zero_iff.1 (right_ne_zero_of_mul h₂') X hX

/-! ### Almost every field has a history -/

/-- **The integrals over the first class do not vanish at a field of the new history set**: where
the densities of the components of `τ_t` are `1`, the clause on the masses in `ae_history_rCoreTerm`
is necessary. -/
theorem mass_ne_zero_of_mem_rHistory {y : f.RSpace P hL ρ}
    (hy : y ∈ D.rHistory hL 𝔫 r s c ρ) (X : ρ.first) :
    (D.firstIntegral X.2).mass (GField.restrict (t.label.offBoxBonds P X) (D.rBlock y)) ≠ 0 := by
  have hm : Measurable fun β : D.RCoord ρ ↦ D.density (D.rBlock y) β := by fun_prop
  have h : ∫⁻ β, D.density (D.rBlock y) β ∂D.coordMeasure ρ ≠ 0 := fun h0 ↦
    hy.1 (measure_mono_null (fun β hβ ↦ ENNReal.coe_ne_zero.2 hβ.2)
      (ae_iff.1 ((lintegral_eq_zero_iff hm.coe_nnreal_ennreal).1 h0)))
  rw [lintegral_density] at h
  exact prod_ne_zero_iff.1 h X (mem_univ X)

omit [NeZero N] in
/-- **The integrals over the first class against the measure of `τ_t` do not vanish** at a field of
the new term at which the masses of the integrals do not vanish, if the density `weightAt` of the
measure of `τ_t` does not vanish at almost every old field over it at which the density of the
integrals does not. -/
theorem lintegral_density_mul_weightAt_ne_zero {y : f.RSpace P hL ρ}
    (hm : ∀ X : ρ.first,
      (D.firstIntegral X.2).mass (GField.restrict (t.label.offBoxBonds P X) (D.rBlock y)) ≠ 0)
    (hw : ∀ᵐ β ∂D.coordMeasure ρ,
      D.density (D.rBlock y) β ≠ 0 → f.weightAt (D.oldPoint y β) ≠ 0) :
    ∫⁻ β, D.density (D.rBlock y) β * f.weightAt (D.oldPoint y β) ∂D.coordMeasure ρ ≠ 0 := by
  have hd : Measurable fun β : D.RCoord ρ ↦ (D.density (D.rBlock y) β : ℝ≥0∞) :=
    (D.measurable_density ρ).comp measurable_prodMk_left |>.coe_nnreal_ennreal
  have hdw : Measurable fun β : D.RCoord ρ ↦
      (D.density (D.rBlock y) β : ℝ≥0∞) * f.weightAt (D.oldPoint y β) :=
    hd.mul ((f.measurable_weightAt.comp
      ((D.measurable_oldPoint hL ρ).comp measurable_prodMk_left)).coe_nnreal_ennreal)
  have hpos : ∫⁻ β, D.density (D.rBlock y) β ∂D.coordMeasure ρ ≠ 0 := by
    rw [lintegral_density]
    exact prod_ne_zero_iff.2 fun X _ ↦ hm X
  intro h0
  refine hpos (lintegral_eq_zero_of_ae_eq_zero ?_)
  filter_upwards [(lintegral_eq_zero_iff hdw).1 h0, hw] with β hβ hβw
  by_contra hne
  exact mul_ne_zero hne (ENNReal.coe_ne_zero.2 (hβw (ENNReal.coe_ne_zero.1 hne))) hβ

/-- **Almost every field of the new term at which its test function does not vanish lies in its
history set** (Core, `def:density`(iv), the last sentence, for the terms of `𝐑ϱ`), for a term `τ_t`
with this property, a choice which treats small and old components, integrals over the first class
which are changes of variables, whose old fields lie over `V_n` on the slabs, and whose integrals
against the measure of `τ_t` do not vanish at almost every field at which the new test function
does not: the density of the integrals times the density `weightAt` of the measure of `τ_t`
(`def:density`(iv) and the remark after it) at the old fields has a nonzero integral.  Where the
densities of the components of `τ_t` are `1`, this is that the masses of the integrals do not
vanish (`lintegral_density`).  At every old field over such a field, where the density of the
integrals does not vanish, the old `χ_n(Ω_n)` does not vanish
(`HistoryTests.labelTest_ne_zero_of_rLabel`), so almost every one at which the density of `τ_t`
does not vanish lies in the history set of `τ_t` (`ae_ae_oldPoint`), and they have positive measure
by the clause on the integrals.  The tests of the relic regions pass at almost every field by the
form of the measure (`ae_relicIndicator_eq_one`).  Neither the integrand of `τ_t` nor the factors of
the operation at the old fields are read, and the sets of the changes of variables are
arbitrary. -/
theorem ae_history_rCoreTerm (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, ∃ S, (D.firstIntegral X.2).IsChangeOfVariables S)
    (hO : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    (hae : ∀ᵐ x ∂t.measure, t.testFunction c x ≠ 0 → x ∈ t.history)
    (hmass : ∀ᵐ y ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).measure,
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).testFunction c y ≠ 0 →
        ∫⁻ β, D.density (D.rBlock y) β * f.weightAt (D.oldPoint y β) ∂D.coordMeasure ρ ≠ 0) :
    ∀ᵐ y ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).measure,
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).testFunction c y ≠ 0 →
        y ∈ (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).history := by
  have hold : ∀ᵐ y ∂f.rRefMeasure P hL ρ r, ∀ᵐ β ∂D.coordMeasure ρ,
      D.density (D.rBlock y) β ≠ 0 → f.weightAt (D.oldPoint y β) ≠ 0 →
        t.testFunction c (D.oldPoint y β) ≠ 0 → D.oldPoint y β ∈ t.history :=
    D.ae_ae_oldPoint (p := fun x ↦ t.testFunction c x ≠ 0 → x ∈ t.history) hρ hD hae
  filter_upwards [hold.filter_mono (D.rMeasure_absolutelyContinuous hL 𝔫 r s ρ).ae_le,
    D.ae_relicIndicator_eq_one hL 𝔫 r s ρ, hmass] with (y : f.RSpace P hL ρ) hy hrelic hm hχ
  refine ⟨fun h0 ↦ hm hχ (lintegral_eq_zero_of_ae_eq_zero ?_),
    relicIndicator_ne_zero_iff.1 (hrelic ▸ one_ne_zero)⟩
  have h0' : ∀ᵐ β ∂D.coordMeasure ρ, (y, β) ∉ D.rHistoryPairs hL c ρ := ae_iff.2 (by simpa using h0)
  filter_upwards [hy, h0'] with β hβ hβ0
  by_contra hne
  obtain ⟨hd, hw⟩ := mul_ne_zero_iff.1 hne
  replace hd : D.density (D.rBlock y) β ≠ 0 := ENNReal.coe_ne_zero.1 hd
  have hχ' : t.testFunction c (D.oldPoint y β) ≠ 0 :=
    c.historyTests.labelTest_ne_zero_of_rLabel hρ _ (fun b hb ↦ (D.toBlock_oldPoint_eq hO y β hd
        fun X hX hbX ↦ hb (Scales.bondsMeeting_mono (subset_biUnion_of_mem _ hX) hbX)).symm) hχ
  exact hβ0 ⟨⟨hβ hd (ENNReal.coe_ne_zero.1 hw) hχ', hχ'⟩, hd⟩

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean
