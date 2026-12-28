module

public import CoreLean.WilsonLoop.Core.BoundaryChangeProp
public import CoreLean.WilsonLoop.Core.DensityExpansion
public import CoreLean.WilsonLoop.Core.EvaluationReference
public import CoreLean.WilsonLoop.Core.FluctuationChart
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.StepRegionDistance
public import CoreLean.WilsonLoop.Core.StepUnitFormBridge
public import CoreLean.WilsonLoop.Lattice.GlueCast

/-!
# The field of the step identity — `eq:step-field`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:step-identity`) writes the integral of a
term of the order `n` after the step to the order `n + 1` as a sum over the regions `Ω_{n+1}` of
integrals over the field `V^{out}_n` on the bonds with no end in `Ω_{n+1}`, the field `W` on
`𝖼(Ω_{n+1})` and the fluctuation `A` on `𝖻^*(Ω_{n+1})`, at the field `eq:step-field`:
`V^{out}_n` off `𝖻(Ω_{n+1})` and `exp(i[g_n C A - h D̃(g_n C A)]) V^{(n)}_W` on `𝖻(Ω_{n+1})`.
This file defines these variables and the field, for a region `Ω_{n+1}` of the step.

## Main definitions

* `CoreLean.WilsonLoop.Label.stepOutBonds`: the bonds of `V^{out}_n`;
  `Label.stepCoordinateSets`: the sets `𝖼(Ω_{n+1})`, `𝖻(Ω_{n+1})` of the coordinates.
* `CoreLean.WilsonLoop.Label.IsStepGaugeInvariant`: the invariance of the factor `Φ` of the
  theorem, at almost every field and for almost every transformation.
* `CoreLean.WilsonLoop.HistoryTests.stepNewField`: the field `(W, M(V^{out}_n))` of `T^{(n+1)}`;
  `stepNewData`: the data of `lem:old-tests`(ii) with `W` in the place of `V_{n+1}` on
  `𝖼(Ω_{n+1})`; `stepRegularSet`: the set `𝒲`; `stepEvaluationFieldAt`: the field `V^{(n)}_W`;
  `stepMinimiserAt`: the minimal configuration `U_{n+1}(W, V^{out}_n)`, of which `V^{(n)}_W` is
  the average (`stepEvaluationFieldAt_eq_fieldAverage`);
  `stepReference`: the reference field `V^{ref}_W`, `V^{(n)}_W` on `𝖻(Ω_{n+1})` completed by
  `V^{out}_n`.
* `CoreLean.WilsonLoop.HistoryTests.stepField`: the field `eq:step-field`.
* `CoreLean.WilsonLoop.HistoryTests.IsStepReferenceFamily`: the case of a step of
  `thm:fluctuation-coordinates`.

## Main statements

* `Label.coarse_stepCoordinateSets`: `𝖼(Ω_{n+1})` is the set of the bonds of `T^{(n+1)}` with an end
  in `Ω_{n+1}`.
* `Label.bondsMeeting_subset_haarBonds_of_distGE`: the bonds with an end in a set which keeps the
  length of a bond from `Z_n` are Haar distributed bonds of the label; so are those of
  `𝖻(Ω_{n+1})` (`Label.stepBonds_subset_haarBonds`) and those with an end in the points `𝖯'¹` of
  the gauge fixing (`Label.containsBondsAt_haarBonds_offCentrePoints`; Core, the proof of
  `thm:step-identity`: `Ω_{n+1} ⊂ D₂`, and the relic regions are not touched).
* `Label.IsStepGaugeInvariant.of_isGaugeInvariantOn`: a function invariant at every field has the
  invariance; `.comp`, `.comp₂`: a function of one or two invariant functions is invariant.
* `HistoryTests.stepReference_apply_of_mem_fine`, `stepReference_apply_of_notMem_fine`,
  `restrict_fine_stepReference`: the reference field on and off `𝖻(Ω_{n+1})`.
* `HistoryTests.stepField_apply_of_notMem`, `stepField_apply_of_mem_regionUnitBonds`,
  `stepField_zero_apply`: the field `eq:step-field` is `V^{out}_n` off `𝖻(Ω_{n+1})`
  (`stepField_mem_extensions`), and `e^{i g A(b)} V^{(n)}_W(b)` on `𝖻^*(Ω_{n+1})`.
* `HistoryTests.continuousOn_stepField`: the field is continuous in `(W, A)` on `𝒲` times the
  fluctuations with `g_n ‖A‖_∞ ≤ a ≤ a_8` (`thm:fluctuation-coordinates`(iii)).
* `HistoryTests.stepNewData_restrict_stepAverage`,
  `HistoryTests.stepEvaluationFieldAt_restrict_stepAverage`,
  `HistoryTests.stepMinimiser_eq_stepMinimiserAt`: at `W = M(V_n)` the data, the field `V^{(n)}_W`
  and the configuration `U_{n+1}(W, V^{out}_n)` are those of `lem:old-tests`(ii)
  (`Data.afterStep`).
* `HistoryTests.measurable_stepNewField`, `measurable_stepNewData`,
  `measurableSet_stepRegularSet`, `measurable_stepEvaluationFieldAt`: the field `(W, M(V^{out}_n))`,
  the data, the set `𝒲` and, in the setting of `thm:minimiser`, the field `V^{(n)}_W` depend
  measurably on `(W, V^{out}_n)`.

## Implementation notes

* **The regions.**  The objects of this file depend on the choice of a step only through its
  region `Ω_{n+1}`, and are indexed by the regions (`Label.newRegions`): the sequence of domains is
  `Label.stepSeq`, which is that of the label of every choice with the region
  (`Label.toDomainSeq_step`).  Where a result on a choice is applied, its support is transported
  by `DomainSeq.Support.congr`.
* **No representative.**  In `lem:old-tests` and `prop:boundary-change` the new field is read off a
  field `V_n` of `T^{(n)}` (`Data.afterStep`).  On the right of `eq:step-identity` the variables
  are `V^{out}_n` and `W`, and the Core's `𝒲` is the set of the `W` for which "the data of
  `lem:old-tests`(ii), with `W` in the place of `V_{n+1}` on `𝖼(Ω_{n+1})`, are regular with the
  constant `ε'`".  This is stated as it stands: `stepNewData` has `V^{out}_n` on the layer `n` and
  `(W, M(V^{out}_n))` on the layer `n + 1`, with no field `V_n` of which it would be the data
  after the step.  The new sequence reads the layer `n` on the bonds with no end in `Ω_{n+1}` and
  the layer `n + 1` on `𝖼(Ω_{n+1})` (`DomainSeq.layerBonds_eq_sdiff`), so that at `W = M(V_n)` the
  data are `Data.afterStep` of `V_n` (`stepNewData_restrict_stepAverage`).
* **The fields are total.**  `V^{out}_n` and `W` are the values on their bonds of fields of the
  whole lattice (`GField.glue`): `V^{out}_n` is continued by a fixed field which carries the fixed
  fields of the label.  The fluctuation `A` is a function on `𝖻^*(Ω_{n+1})`
  (`Label.regionUnitBonds`, in `Core/BoundaryChangeProp.lean`), which is by definition the set
  `Label.stepUnitBonds` of the choices with the region, on which `prop:boundary-change` takes it.
* **Measurability.**  `V^{(n)}_W` reads the minimiser of the new sequence, a choice, which is a
  Borel function of the data in the setting of `thm:minimiser` (`HistoryTests.MinimiserSetting`);
  the field `eq:step-field` is continuous in `(W, A)` at each `V^{out}_n`
  (`continuousOn_stepField`).

## References

* Core, `thm:step-identity` and its proof, `def:step-setting`, `def:step-regions`,
  `thm:fluctuation-coordinates`, `lem:old-tests`, `def:density`(iv).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {hk : n < C.k}

/-- **The bonds of the field `V^{out}_n` of a step** (Core, `thm:step-identity`): the Haar
distributed bonds of the label (`Label.haarBonds`) with no end in the region `Ω_{n+1}`. -/
def stepOutBonds (Ω : Finset (C.r (n + 1) hk).Idx) : Finset (Fin 4 × Site (C.cellNum n)) :=
  ℓ.haarBonds \ C.stepBonds hk Ω

theorem mem_stepOutBonds {Ω : Finset (C.r (n + 1) hk).Idx} {b : Fin 4 × Site (C.cellNum n)} :
    b ∈ ℓ.stepOutBonds Ω ↔ b ∈ ℓ.haarBonds ∧
      b ∉ C.stepBonds hk Ω :=
  mem_sdiff

/-- A bond of `𝖻^*(Ω_{n+1})` is a bond of `𝖻(Ω_{n+1})`. -/
theorem mem_stepBonds_of_unitBond_mem_regionUnitBonds {Ω : ℓ.newRegions hk}
    {b : Fin 4 × Site (C.cellNum n)} (hb : C.unitBond n hk b ∈ ℓ.regionUnitBonds Ω) :
    b ∈ C.stepBonds hk Ω :=
  (Scales.mem_stepStarBonds.1 (Scales.mem_unitStarBonds.1 hb)).1

/-- **The bonds with an end in a set `X` which keeps from `Z_n` a distance of the length `a_n` of a
bond of `T^{(n)}` are Haar distributed bonds of the label** (Core, the proof of
`thm:step-identity`, "The gauge fixing"): a bond which is not Haar distributed has an end in `Z_n`
(`Label.mem_bondsMeeting_Z_of_notMem_haarBonds`), so that both its ends lie within `a_n` of
`Z_n`. -/
theorem bondsMeeting_subset_haarBonds_of_distGE {X : Finset (Site C.size)} {d : ℕ}
    (hX : DistGE d X (ℓ.Z n)) (hd : C.L ^ n ≤ d) :
    C.bondsMeeting n ℓ.ord_le X ⊆ ℓ.haarBonds := by
  intro b hb
  by_contra hbH
  have hXZ : Disjoint X (ℓ.Z n) := hX.disjoint ((pow_pos C.L_pos n).trans_le hd)
  -- the ends of the bond lie within `a_n` of `Z_n`
  have key (y) (hy : y ∈ bondEnds b) : (C.cells n ℓ.ord_le).centre y ∉ X := by
    obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1
      (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting
        (mem_bondsMeeting_Z_of_notMem_haarBonds hbH) hy)
    exact hX.notMem_of_dinf_le hz (disjoint_right.1 hXZ hz) (hyz.trans hd)
  exact (Scales.mem_bondsMeeting.1 hb).elim (key _ (Sym2.mem_mk_left ..))
    (key _ (Sym2.mem_mk_right ..))

/-- **The bonds of `𝖻(Ω_{n+1})` are Haar distributed bonds of the label** (Core, the proof of
`thm:step-identity`: `Ω_{n+1} ⊂ D₂`, and the relic regions are not touched): the distance
`8 M R_{n+1} a_{n+1}` of the region from `Z_n` (`Label.distGE_Z_of_mem_newRegions`) is at least the
length `a_n` of a bond. -/
theorem stepBonds_subset_haarBonds (Ω : ℓ.newRegions hk) :
    C.stepBonds hk Ω ⊆ ℓ.haarBonds := by
  refine ℓ.bondsMeeting_subset_haarBonds_of_distGE (distGE_Z_of_mem_newRegions Ω.2)
    ((C.pow_le_r_side n.le_succ hk).trans ?_)
  rw [C.r_side hk, mul_assoc (8 * C.M), mul_assoc 8, ← mul_assoc C.M]
  exact Nat.le_mul_of_pos_left _ (by norm_num)

/-- **The points `𝖯'¹ = ⋃_{y ∈ 𝖯¹} B¹(y) \ {y}` of the gauge fixing lie in `D₂`** (Core, the proof
of `thm:step-identity`, "The gauge fixing"): `D₂` is a union of cubes of `𝗋_{n+1}`, in which the
blocks `B¹(y)` are nested. -/
theorem centre_mem_unionSites_D₂_of_mem_offCentrePoints {P : Finset (C.s (n + 1) hk).Idx}
    {z : Site (C.cellNum n)} (hz : z ∈ C.offCentrePoints n hk (ℓ.gaugePoints hk P)) :
    (C.cells n ℓ.ord_le).centre z ∈ (C.r (n + 1) hk).unionSites (ℓ.D₂ hk P) := by
  have h := (Scales.mem_offCentrePoints.1 hz).1
  rw [gaugePoints_eq_pointsIn, pointsIn_unionSites (C.cells_side_dvd_r hk), mem_refine] at h
  rw [mem_unionSites, ← parent_cubeOf (C.cells_side_dvd_r hk)]
  exact (cubeOf_centre_eq_parent (Scales.cells_side_dvd_cells ℓ.ord_le hk n.le_succ) z).symm ▸ h

/-- **The gauge transformations of the gauge fixing act on Haar distributed bonds only** (Core, the
proof of `thm:step-identity`, "The gauge fixing": they "do not touch the bonds with an end in a
relic region `(Y, n) ⊂ Z_n`"): for every set `𝖯` of cubes of `𝗌_{n+1}`, each bond of `T^{(n)}` with
an end in `𝖯'¹` is a Haar distributed bond of the label.  The points `𝖯'¹` lie in
`D₂ ⊆ 𝕋 \ Z'^{∼5}_n`, at a distance of five cubes of `𝗋_{n+1}` from `Z_n`.  This is the hypothesis
on the bonds in `TransportRule.integral_eq_integral_gaugeFixingWeight_smul`. -/
theorem containsBondsAt_haarBonds_offCentrePoints (P : Finset (C.s (n + 1) hk).Idx) :
    GField.ContainsBondsAt ℓ.haarBonds
      (C.offCentrePoints n hk (ℓ.gaugePoints hk P) : Set (Site (C.cellNum n))) := by
  refine GField.containsBondsAt_iff.2 fun b hb ↦
    ℓ.bondsMeeting_subset_haarBonds_of_distGE (ℓ.distGE_D₂_Z hk (P := P)) ?_
      (Scales.mem_bondsMeeting.2 (hb.imp ℓ.centre_mem_unionSites_D₂_of_mem_offCentrePoints
        ℓ.centre_mem_unionSites_D₂_of_mem_offCentrePoints))
  exact (C.pow_le_r_side n.le_succ hk).trans (Nat.le_mul_of_pos_left _ (by norm_num))

variable (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- **The sets of the coordinates of a step to a region** (Core, `def:step-setting`(i), (ii)): the
sets `𝖼(Ω_{n+1})` and `𝖻(Ω_{n+1})` of the sequence of the region,
`DomainSeq.stepCoordinateSets`. -/
abbrev stepCoordinateSets (Ω : ℓ.newRegions hk) : CoordinateSets C.L (C.cellNum (n + 1)) :=
  (ℓ.stepSeq hLR Ω).stepCoordinateSets n hk

/-- **The coarse coordinates of a step are the bonds of `T^{(n+1)}` with an end in `Ω_{n+1}`**
(Core, `def:unit-form`, `def:step-operation`). -/
theorem coarse_stepCoordinateSets (Ω : ℓ.newRegions hk) :
    (ℓ.stepCoordinateSets hLR Ω).coarse =
      C.bondsMeeting (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) := by
  rw [stepCoordinateSets, DomainSeq.coarse_stepCoordinateSets, stepSeq_Ω_succ]

/-- The second set of the coordinates of a step is `𝖻(Ω_{n+1})`, on the unit lattice of
`T^{(n+1)}`. -/
theorem fine_stepCoordinateSets (Ω : ℓ.newRegions hk) :
    (ℓ.stepCoordinateSets hLR Ω).fine =
      (C.stepBonds hk Ω).map
        (C.unitBond n hk).toEmbedding := by
  rw [stepCoordinateSets, DomainSeq.fine_stepCoordinateSets, stepSeq_Ω_succ]

/-- The star bonds of the sets of the coordinates of a step are `𝖻^*(Ω_{n+1})`. -/
theorem starBonds_stepCoordinateSets (Ω : ℓ.newRegions hk) :
    (ℓ.stepCoordinateSets hLR Ω).starBonds = ℓ.regionUnitBonds Ω := by
  rw [stepCoordinateSets, DomainSeq.starBonds_stepCoordinateSets, stepSeq_Ω_succ, regionUnitBonds]

/-- The number of the star bonds of the sets of the coordinates of a step is `#𝖻^*(Ω_{n+1})`. -/
theorem card_starBonds_stepCoordinateSets (Ω : ℓ.newRegions hk) :
    Fintype.card (ℓ.stepCoordinateSets hLR Ω).starBonds =
      (C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)).card := by
  rw [Fintype.card_coe, ℓ.starBonds_stepCoordinateSets hLR Ω, regionUnitBonds,
    Scales.unitStarBonds, Finset.card_map]

/-- **A bond of `T^{(n)}` is, on the unit lattice of `T^{(n+1)}`, a fine bond of the sets of the
coordinates of a step iff it meets `Ω_{n+1}`.** -/
theorem unitBond_mem_fine_stepCoordinateSets_iff (Ω : ℓ.newRegions hk)
    {b : Fin 4 × Site (C.cellNum n)} :
    C.unitBond n hk b ∈ (ℓ.stepCoordinateSets hLR Ω).fine ↔
      b ∈ C.stepBonds hk Ω := by
  rw [stepCoordinateSets, DomainSeq.unitBond_mem_fine_stepCoordinateSets_iff, stepSeq_Ω_succ]

/-! ### The invariance of `Φ` -/

variable {G : GaugeGroup N} [CompactSpace G.carrier]

variable [CompactSpace G.carrier]

variable (hk) in
/-- **The invariance of the factor `Φ` of `thm:step-identity`** (Core): on the gauge fields of
`T^{(n)}` which equal a fixed field `F` off the Haar distributed bonds of the label
(`GField.glue`), `Φ` is invariant under the gauge transformations of `T^{(n)}` which equal `id` at
the points of `T^{(n+1)}` and at the sites outside the blocks `B¹(y)` of the points `y` of
`T^{(n+1)}` in `𝕋 \ Z'^{∼5}_n`: for every set `𝖯` of cubes of `𝗌_{n+1}`, at almost every such field,
under almost every gauge transformation which is `id` outside the points `𝖯'¹` of the blocks of
`𝖯¹ = Label.gaugePoints 𝖯`.

**Almost everywhere** is the meaning of the Core.  Its `Φ` is the density of the measure of a term
with respect to the Haar measures of its fields (`def:density`(iv), `lem:stage-invariance`(ii)), a
class of functions up to null sets, so that an equation between its values has a meaning almost
everywhere only.  The gauge fixing of the step averages over the transformations under the
integral over the fields (`TransportRule.integral_eq_integral_gaugeFixingWeight_smul`) and uses no
more.  The sets `𝖯` stay outside, since the group of the points of a smaller set is a null set in
that of a larger one.  A function invariant at every field has the property
(`IsStepGaugeInvariant.of_isGaugeInvariantOn`). -/
def IsStepGaugeInvariant {α : Type*} (F : GField G (C.cellNum n))
    (Φ : GField G (C.cellNum n) → α) : Prop :=
  ∀ P : Finset (C.s (n + 1) hk).Idx,
    ∀ᵐ v ∂(Measure.pi fun _ : ℓ.haarBonds ↦ haar G),
      ∀ᵐ u ∂(Measure.pi fun _ : C.offCentrePoints n hk (ℓ.gaugePoints hk P) ↦ haar G),
        Φ ((GField.glue ℓ.haarBonds v F).gauge (C.extendOne n hk (ℓ.gaugePoints hk P) u)) =
          Φ (GField.glue ℓ.haarBonds v F)

variable {ℓ}

/-- **A function invariant at every field has the invariance of `thm:step-identity`**: it is enough
that `Φ` is invariant, at every extension of `F` into the Haar distributed bonds, under every gauge
transformation which is `id` outside the points `𝖯'` of the blocks of all the points `y` of
`T^{(n+1)}` in `𝕋 \ Z'^{∼5}_n` (`Label.gaugePoints` at `𝖯 = ∅`, `mem_gaugePoints_empty`). -/
theorem IsStepGaugeInvariant.of_isGaugeInvariantOn {α : Type*} {F : GField G (C.cellNum n)}
    {Φ : GField G (C.cellNum n) → α}
    (h : GField.IsGaugeInvariantOn
      (C.offCentrePoints n hk (ℓ.gaugePoints hk ∅) : Set (Site (C.cellNum n)))
      (GField.extensions ℓ.haarBonds F) Φ) : ℓ.IsStepGaugeInvariant hk F Φ :=
  fun P ↦ .of_forall fun v ↦ .of_forall fun u ↦ h.gauge_eq
    (fun _ hz ↦ Scales.extendOne_apply_of_notMem u fun hz' ↦
      hz (Scales.offCentrePoints_mono (ℓ.gaugePoints_subset_gaugePoints_empty P) hz'))
    (GField.glue_mem_extensions _ v F)

/-- A gauge-invariant function has the invariance of `thm:step-identity`. -/
theorem IsStepGaugeInvariant.of_forall {α : Type*} {F : GField G (C.cellNum n)}
    {Φ : GField G (C.cellNum n) → α}
    (h : ∀ (u : GaugeTransform G.carrier (C.cellNum n)) (V : GField G (C.cellNum n)),
      Φ (u • V) = Φ V) : ℓ.IsStepGaugeInvariant hk F Φ :=
  .of_isGaugeInvariantOn (.of_forall h)

/-- **A function of an invariant function is invariant** under the gauge transformations of
`thm:step-identity`. -/
theorem IsStepGaugeInvariant.comp {α β : Type*} {F : GField G (C.cellNum n)}
    {Φ : GField G (C.cellNum n) → α} (h : ℓ.IsStepGaugeInvariant hk F Φ) (g : α → β) :
    ℓ.IsStepGaugeInvariant hk F fun V ↦ g (Φ V) :=
  fun P ↦ (h P).mono fun _ hv ↦ hv.mono fun _ hu ↦ congrArg g hu

/-- **A function of two invariant functions is invariant** under the gauge transformations of
`thm:step-identity`: for instance the product `Φ W` of `Φ` and a factor of the integrand ([WL], the
proof of `prop:step-identity`). -/
theorem IsStepGaugeInvariant.comp₂ {α β γ : Type*} {F : GField G (C.cellNum n)}
    {Φ : GField G (C.cellNum n) → α} {Ψ : GField G (C.cellNum n) → β}
    (h : ℓ.IsStepGaugeInvariant hk F Φ) (h' : ℓ.IsStepGaugeInvariant hk F Ψ) (g : α → β → γ) :
    ℓ.IsStepGaugeInvariant hk F fun V ↦ g (Φ V) (Ψ V) :=
  fun P ↦ by
    filter_upwards [h P, h' P] with v hv hv'
    filter_upwards [hv, hv'] with u hu hu'
    rw [hu, hu']

end Label

/-! ### The fields of the right side -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
  (Ω : ℓ.newRegions hk) (W : Finset (Site C.size)) (V : Data G C.toScales)

/-- **The field of `T^{(n+1)}` on the right of `eq:step-identity`** (Core, `thm:step-identity`):
"the field which equals `W` on `𝖼(Ω_{n+1})` and `M(V^{out}_n)` on the other bonds", the argument
of `f` and of `χ_{n+1}(Ω_{n+1})`.  Here `w` is the field `W` and `Vo` a gauge field of `T^{(n)}`
which is `V^{out}_n` on the bonds with no end in `Ω_{n+1}`. -/
def stepNewField (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) : GField G (C.cellNum (n + 1)) :=
  GField.glue (ℓ.stepCoordinateSets hLR Ω).coarse w (stepAverage C.toScales H.cubeTest.hr n hk Vo)

/-- **The data of the new sequence with `W` on `𝖼(Ω_{n+1})`** (Core, the proof of
`thm:step-identity`, "the data of `lem:old-tests`(ii), with `W` in the place of `V_{n+1}` on
`𝖼(Ω_{n+1})`"): the data `V` of the label on the layers below `n`, the field `V^{out}_n` on the
layer `n` and the field `stepNewField` on the layer `n + 1`. -/
def stepNewData (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) : Data G C.toScales :=
  V.withStep n Vo (H.stepNewField ℓ hLR Ω w Vo)

/-- At the averages `W = M(V_n)` on `𝖼(Ω_{n+1})` of a field `V_n` and `V^{out}_n = V_n`, the data
are those of `lem:old-tests`(ii) at `V_n` (`Data.afterStep`). -/
@[simp]
theorem stepNewData_restrict_stepAverage (Vn : GField G (C.cellNum n)) :
    H.stepNewData ℓ hLR Ω V (GField.restrict (ℓ.stepCoordinateSets hLR Ω).coarse
      (stepAverage C.toScales H.cubeTest.hr n hk Vn)) Vn =
      Data.afterStep H.cubeTest.hr n hk V Vn := by
  rw [stepNewData, stepNewField, GField.glue_restrict, Data.afterStep]

/-- **The set `𝒲` of a step** (Core, the proof of `thm:step-identity`): the gauge fields `W` on
`𝖼(Ω_{n+1})` for which the data `stepNewData` are regular with the constant
`ε' = 2 L² (1 + κ_s) ε̂` (`newDataConstant`) on the support `W` of the new sequence, at a fixed
field `V^{out}_n`. -/
def stepRegularSet (ε : ℝ) (Vo : GField G (C.cellNum n)) :
    Set ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) :=
  {w | IsRegularData H.cubeTest.hr (ℓ.stepSeq hLR Ω) W (H.stepNewData ℓ hLR Ω V w Vo)
    (H.newDataConstant ε)}

/-- **The field `V^{(n)}_W` of a step** (Core, `eq:evaluation-field`, `thm:step-identity`): the
field `V^{(n)} = M^n(U_{n+1})` of the new sequence at the data `stepNewData`, in which `W` is the
field on `𝖼(Ω_{n+1})`.  At the data of a field `V_n` it is `stepEvaluationField`
(`stepEvaluationFieldAt_restrict_stepAverage`). -/
def stepEvaluationFieldAt (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) : GField G (C.cellNum n) :=
  evaluationField H.cubeTest.hr (ℓ.stepSeq hLR Ω) W H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
    H.cubeTest.a₁v n hk (H.stepNewData ℓ hLR Ω V w Vo)

/-- At the averages `W = M(V_n)` on `𝖼(Ω_{n+1})` of a field `V_n` and `V^{out}_n = V_n`, the field
`V^{(n)}_W` of the region of a choice is the field `V^{(n)}` of `lem:old-tests`(ii) at `V_n`. -/
@[simp]
theorem stepEvaluationFieldAt_restrict_stepAverage (σ : ℓ.StepChoice hk)
    (Vn : GField G (C.cellNum n)) :
    H.stepEvaluationFieldAt ℓ hLR σ.region W V (GField.restrict
      (ℓ.stepCoordinateSets hLR σ.region).coarse (stepAverage C.toScales H.cubeTest.hr n hk Vn))
      Vn = H.stepEvaluationField ℓ σ hLR W V Vn := by
  rw [stepEvaluationFieldAt, stepNewData_restrict_stepAverage, stepEvaluationField,
    Label.toDomainSeq_step]

/-- **The minimal configuration `U_{n+1}(W, V^{out}_n)` of a fibre** (Core, `thm:step-identity`,
`lem:old-tests`(ii), `def:step-setting`(iii)): the axial minimiser of the new sequence on the
support `W` for the data `stepNewData`, in which `w`, the field `W` on `𝖼(Ω_{n+1})`, and
`V^{out}_n` are the fields of the layers `n + 1` and `n`, at the numbers of the tests, continued
off the support by the datum `V₀` (`stepBackgroundField`).  At the data of a field `V_n` it is
the background `U_{n+1}` of `lem:old-tests`(ii) (`stepMinimiser_eq_stepMinimiserAt`), and
`V^{(n)}_W` is its average (`stepEvaluationFieldAt_eq_fieldAverage`). -/
def stepMinimiserAt (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) : GField G C.size :=
  stepBackgroundField H.cubeTest.hr (ℓ.stepSeq hLR Ω) W H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
    H.cubeTest.a₁v (H.stepNewData ℓ hLR Ω V w Vo)

/-- **`V^{(n)}_W` is the average of the order `n` of `U_{n+1}(W, V^{out}_n)`** (Core,
`eq:evaluation-field`). -/
theorem stepEvaluationFieldAt_eq_fieldAverage
    (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) :
    H.stepEvaluationFieldAt ℓ hLR Ω W V w Vo =
      fieldAverage C.toScales H.cubeTest.hr n hk.le (H.stepMinimiserAt ℓ hLR Ω W V w Vo) :=
  evaluationField_eq_fieldAverage ..

/-- **The background `U_{n+1}` of `lem:old-tests`(ii) at a field `V_n` is the minimal configuration
of its fibre** `(M(V_n)|_{𝖼(Ω_{n+1})}, V_n)`: the data are those of `Data.afterStep`
(`stepNewData_restrict_stepAverage`), and the sequence of the label of a choice is that of its
region (`Label.toDomainSeq_step`). -/
theorem stepMinimiser_eq_stepMinimiserAt (σ : ℓ.StepChoice hk) (Vn : GField G (C.cellNum n)) :
    H.stepMinimiser ℓ σ hLR W V Vn =
      H.stepMinimiserAt ℓ hLR σ.region W V
        (GField.restrict (ℓ.stepCoordinateSets hLR σ.region).coarse
          (stepAverage C.toScales H.cubeTest.hr n hk Vn)) Vn := by
  rw [stepMinimiserAt, stepNewData_restrict_stepAverage, stepMinimiser, Label.toDomainSeq_step]

/-- **The reference field `V^{ref}_W` of a step** (Core, `thm:fluctuation-coordinates`, the case
of a step: `V^{ref}_W = V^{(n)}_W`), on the unit lattice of `T^{(n+1)}`: the field `V^{(n)}_W` on
`𝖻(Ω_{n+1})`, completed by the fixed field `V^{out}_n` (here `Vo`) on the other bonds.  The
coordinates read the reference field on `𝖻(Ω_{n+1})` and on the bonds `𝖿'` of the fixed field.
On `𝖿'`, `V^{(n)}_W` is `V^{out}_n` for `W ∈ 𝒲` and `ε' ≤ a^v_1` in the setting of
`thm:minimiser` (`MinimiserSetting`; `DomainSeq.fieldAverage_cast_apply_of_mem_fixedBonds`),
so that there the two agree.  The completion makes the family depend on `W` only through its
values on `𝖻(Ω_{n+1})`, which is what the continuity in `W` (`thm:background-field`(iii)) is
about.  It is the field `evaluationReference` of the new sequence at the data `stepNewData`. -/
def stepReference (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) : GField G (C.L * C.cellNum (n + 1)) :=
  evaluationReference H.cubeTest.hr (ℓ.stepSeq hLR Ω) W H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
    H.cubeTest.a₁v n hk (ℓ.stepCoordinateSets hLR Ω)
    (Vo.cast (C.L_mul_cellNum_succ (by omega)).symm) (H.stepNewData ℓ hLR Ω V w Vo)

/-- **The function `B̃ = g_n A` on the star bonds of the coordinates** (Core, the proof of
`thm:step-identity`), for a fluctuation `A` on `𝖻^*(Ω_{n+1})` with values in `𝔤`
(`Label.starBonds_stepCoordinateSets`): the variable of the coordinates of the fluctuation. -/
def stepScaledFluct (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    (ℓ.stepCoordinateSets hLR Ω).starBonds → LieSpace H.cubeTest.hG :=
  fun b ↦ g • A ⟨b.1, ℓ.starBonds_stepCoordinateSets hLR Ω ▸ b.2⟩

omit [CompactSpace G.carrier] in
theorem stepScaledFluct_apply (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)
    (b : (ℓ.stepCoordinateSets hLR Ω).starBonds) :
    H.stepScaledFluct ℓ hLR Ω g A b = g • A ⟨b.1, ℓ.starBonds_stepCoordinateSets hLR Ω ▸ b.2⟩ :=
  rfl

/-- **The field `eq:step-field`** (Core, `thm:step-identity`): the gauge field of `T^{(n)}` which
is `V^{out}_n` outside `𝖻(Ω_{n+1})` and `exp(i[g_n C A - h D̃(g_n C A)]) V^{(n)}_W` on
`𝖻(Ω_{n+1})`: the coordinates `Ψ(W, g_n A)` of `thm:fluctuation-coordinates` (`fluctCoord`) at the
reference field `V^{ref}_W` (`stepReference`: `V^{(n)}_W` on `𝖻(Ω_{n+1})`, completed by
`V^{out}_n`), for the coupling `g = g_n`, a fluctuation `A` on
`𝖻^*(Ω_{n+1})`, the field `w = W` on `𝖼(Ω_{n+1})` and a gauge field `Vo` of `T^{(n)}`, read off
`𝖻(Ω_{n+1})`. -/
def stepField (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)
    (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) (Vo : GField G (C.cellNum n)) :
    GField G (C.cellNum n) :=
  (GField.glue (ℓ.stepCoordinateSets hLR Ω).fine
    (fluctCoord H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
      (H.stepReference ℓ hLR Ω W V w Vo) (H.stepScaledFluct ℓ hLR Ω g A))
    (Vo.cast (C.L_mul_cellNum_succ (by omega)).symm)).cast (C.L_mul_cellNum_succ (by omega))

/-! ### The field `eq:step-field` on and off `𝖻(Ω_{n+1})` -/

variable {ℓ hLR Ω W V} {g : ℝ} {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
  {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}

/-- **The reference field is `V^{(n)}_W` on `𝖻(Ω_{n+1})`.** -/
theorem stepReference_apply_of_mem_fine {b : Fin 4 × Site (C.L * C.cellNum (n + 1))}
    (hb : b ∈ (ℓ.stepCoordinateSets hLR Ω).fine) :
    H.stepReference ℓ hLR Ω W V w Vo b.1 b.2 =
      (H.stepEvaluationFieldAt ℓ hLR Ω W V w Vo).cast (C.L_mul_cellNum_succ (by omega)).symm
        b.1 b.2 :=
  evaluationReference_apply_of_mem hb

/-- **The reference field is `V^{out}_n` off `𝖻(Ω_{n+1})`.** -/
theorem stepReference_apply_of_notMem_fine {b : Fin 4 × Site (C.L * C.cellNum (n + 1))}
    (hb : b ∉ (ℓ.stepCoordinateSets hLR Ω).fine) :
    H.stepReference ℓ hLR Ω W V w Vo b.1 b.2 =
      Vo.cast (C.L_mul_cellNum_succ (by omega)).symm b.1 b.2 :=
  evaluationReference_apply_of_notMem hb

/-- The reference field restricted to `𝖻(Ω_{n+1})` is `V^{(n)}_W` restricted to it. -/
@[simp]
theorem restrict_fine_stepReference :
    GField.restrict (ℓ.stepCoordinateSets hLR Ω).fine (H.stepReference ℓ hLR Ω W V w Vo) =
      GField.restrict (ℓ.stepCoordinateSets hLR Ω).fine
        ((H.stepEvaluationFieldAt ℓ hLR Ω W V w Vo).cast (C.L_mul_cellNum_succ (by omega)).symm) :=
  restrict_fine_evaluationReference

/-- **The field `eq:step-field` is `V^{out}_n` off `𝖻(Ω_{n+1})`** (Core, `thm:step-identity`). -/
theorem stepField_apply_of_notMem {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ C.stepBonds hk Ω) :
    H.stepField ℓ hLR Ω W V g A w Vo b.1 b.2 = Vo b.1 b.2 :=
  GField.cast_glue_mem_extensions (C.L_mul_cellNum_succ (j := n) (by omega)).symm
    (fun _ ↦ ℓ.unitBond_mem_fine_stepCoordinateSets_iff hLR Ω) _ Vo b hb

variable {H} in
/-- **The field `eq:step-field` is an extension of `V^{out}_n` into `𝖻(Ω_{n+1})`**
(`stepField_apply_of_notMem`). -/
theorem stepField_mem_extensions (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.stepField ℓ hLR Ω W V g A w Vo ∈ GField.extensions (C.stepBonds hk Ω) Vo :=
  fun _ hb ↦ H.stepField_apply_of_notMem hb

/-- **The field `eq:step-field` is `e^{i g_n A(b)} V^{(n)}_W(b)` on `𝖻^*(Ω_{n+1})`** (Core, the
proof of `thm:step-identity`): on the bonds which are not central the linearised configuration
is `C B̃ = B̃`, and `h` vanishes (`fluctCoord_apply_of_mem_starBonds`). -/
theorem stepField_apply_of_mem_regionUnitBonds {b : Fin 4 × Site (C.cellNum n)}
    (hb : C.unitBond n hk b ∈ ℓ.regionUnitBonds Ω) :
    H.stepField ℓ hLR Ω W V g A w Vo b.1 b.2 =
      expChart (g • A ⟨_, hb⟩) * H.stepEvaluationFieldAt ℓ hLR Ω W V w Vo b.1 b.2 := by
  have hstar : C.unitBond n hk b ∈ (ℓ.stepCoordinateSets hLR Ω).starBonds :=
    ℓ.starBonds_stepCoordinateSets hLR Ω ▸ hb
  have hfine := (ℓ.stepCoordinateSets hLR Ω).starBonds_subset hstar
  rw [C.unitBond_apply] at hstar hfine
  rw [stepField, GField.cast_glue_of_mem _ hfine,
    fluctCoord_apply_of_mem_starBonds _ _ _ hstar, stepScaledFluct,
    H.stepReference_apply_of_mem_fine hfine, GField.cast_apply_cast]
  rfl

/-- **At `A = 0` the field `eq:step-field` is `V^{(n)}_W` on `𝖻^*(Ω_{n+1})`.** -/
theorem stepField_zero_apply {b : Fin 4 × Site (C.cellNum n)}
    (hb : C.unitBond n hk b ∈ ℓ.regionUnitBonds Ω) :
    H.stepField ℓ hLR Ω W V g 0 w Vo b.1 b.2 =
      H.stepEvaluationFieldAt ℓ hLR Ω W V w Vo b.1 b.2 := by
  rw [H.stepField_apply_of_mem_regionUnitBonds hb, Pi.zero_apply, smul_zero, expChart_zero,
    one_mul]

/-! ### The case of a step of `thm:fluctuation-coordinates` -/

variable (ℓ hLR Ω W V)

/-- **The case of a step of `thm:fluctuation-coordinates`** (Core, the last paragraph of the
theorem), for a fixed field `V^{out}_n`: with `𝖼' = 𝖼(Ω_{n+1})`, `𝖻' = 𝖻(Ω_{n+1})`, the field
`V^{out}_n` as the fixed field, the set `𝒲` of the fields `W` on `𝖼(Ω_{n+1})` with regular data
(`stepRegularSet`) and the reference field `V^{ref}_W` (`stepReference`: `V^{(n)}_W` on
`𝖻(Ω_{n+1})`, completed by `V^{out}_n`), the hypotheses of the theorem hold (`IsReferenceFamily`):
`𝒲` is a Borel set, `V^{ref}_W` depends continuously on `W ∈ 𝒲` (`thm:background-field`), forms a
setting of the coordinates with the fixed field, and has the averages `W` on `𝖼(Ω_{n+1})`.

`thm:step-identity` asks "the hypotheses of `thm:fluctuation-coordinates` and
`thm:background-field` for the parameters"; here they are this statement at each region and each
field `V^{out}_n`, the form in which `coarseAverage_glue_fluctCoord`, `exists_fluctCoord_eq` and
`integral_smul_eq_integral_fluctCoord` take them.  It follows from the Core's conditions on `ε̂`, in
the setting of `thm:minimiser` with the mean transports (`UsesMeanTransports`), by
`HistoryTests.exists_isStepReferenceFamily` (`Core/StepReferenceFamily.lean`). -/
def IsStepReferenceFamily (ε : ℝ) (Vo : GField G (C.cellNum n)) : Prop :=
  IsReferenceFamily H.cubeTest.hr (ℓ.stepCoordinateSets hLR Ω)
    (Vo.cast (C.L_mul_cellNum_succ (by omega)).symm) (H.stepRegularSet ℓ hLR Ω W V ε Vo)
    fun w ↦ H.stepReference ℓ hLR Ω W V w Vo

omit [CompactSpace G.carrier] in
/-- The variable `B̃ = g_n A` of the coordinates depends continuously on the fluctuation `A`. -/
theorem continuous_stepScaledFluct (g : ℝ) :
    Continuous (H.stepScaledFluct ℓ hLR Ω g) :=
  continuous_pi fun _ ↦ (continuous_apply _).const_smul g

omit [CompactSpace G.carrier] in
/-- **The fluctuations with `g_n ‖A‖_∞ ≤ a` have `‖g_n A‖_∞ ≤ a`** on the star bonds of the
coordinates, for `g_n ≥ 0` and `a ≥ 0`: the domain of the integral over `A` lies in that of
`thm:fluctuation-coordinates`(iii) for `a ≤ a_8`. -/
theorem norm_lieForm_stepScaledFluct_le {g a : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG g a) :
    ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ hLR Ω g A)‖ ≤ a :=
  (norm_lieForm_le_iff ha).2 fun _ ↦ norm_val_smul_le_of_mem_fluctDomain hg hA _

variable {ℓ hLR Ω W V} in
/-- **The field `eq:step-field` is continuous** (Core, `thm:fluctuation-coordinates`(iii)) in the
field `W ∈ 𝒲` and the fluctuation `A` on `𝖻^*(Ω_{n+1})` with `g_n ‖A‖_∞ ≤ a`, at a fixed field
`V^{out}_n`, under the hypotheses of `thm:fluctuation-coordinates` (`IsStepReferenceFamily` and
the condition on `a_8 ≥ a`), for `g_n ≥ 0`: `continuousOn_fluctCoord`, glued to `V^{out}_n` off
`𝖻(Ω_{n+1})`. -/
theorem continuousOn_stepField {ε a a₈ : ℝ} {Vo : GField G (C.cellNum n)}
    (hfam : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo)
    (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤
      unitFixedRadius H.cubeTest.r C.L) {g : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (haa₈ : a ≤ a₈) :
    ContinuousOn (fun p : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
        (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) ↦
          H.stepField ℓ hLR Ω W V g p.2 p.1 Vo)
      (H.stepRegularSet ℓ hLR Ω W V ε Vo ×ˢ fluctDomain H.cubeTest.hG g a) := by
  have hΨ := continuousOn_fluctCoord (hG := H.cubeTest.hG) C.odd_L (C.three_le_cellNum_succ hk)
    hfam ha₈
  have hf : Continuous fun p : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
      (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) ↦
        (p.1, H.stepScaledFluct ℓ hLR Ω g p.2) :=
    continuous_fst.prodMk ((H.continuous_stepScaledFluct ℓ hLR Ω g).comp continuous_snd)
  have hmaps : Set.MapsTo (fun p : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
      (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) ↦ (p.1, H.stepScaledFluct ℓ hLR Ω g p.2))
      (H.stepRegularSet ℓ hLR Ω W V ε Vo ×ˢ fluctDomain H.cubeTest.hG g a)
      (H.stepRegularSet ℓ hLR Ω W V ε Vo ×ˢ
        {B | ‖lieForm H.cubeTest.hG (ℓ.stepCoordinateSets hLR Ω).starBonds B‖ ≤ a₈}) :=
    fun p hp ↦ Set.mk_mem_prod hp.1
      ((H.norm_lieForm_stepScaledFluct_le ℓ hLR Ω hg ha hp.2).trans haa₈)
  have h₁ := hΨ.comp hf.continuousOn hmaps
  have h₂ := (GField.continuous_cast (C.L_mul_cellNum_succ (j := n) (by omega))).comp_continuousOn
    ((GField.continuous_glue_left _
      (Vo.cast (C.L_mul_cellNum_succ (j := n) (by omega)).symm)).comp_continuousOn h₁)
  exact h₂

/-! ### Measurability in the setting of `thm:minimiser` -/

/-- **The field `(W, M(V^{out}_n))` of `T^{(n+1)}` depends measurably on `(W, V^{out}_n)`**: `W`
glued to the averages `M(V^{out}_n)` (`measurable_stepAverage`). -/
theorem measurable_stepNewField :
    Measurable fun p : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
        GField G (C.cellNum n) ↦ H.stepNewField ℓ hLR Ω p.1 p.2 :=
  (GField.measurable_glue _).comp
    (measurable_fst.prodMk ((measurable_stepAverage C.toScales H.cubeTest.hr n hk).comp
      measurable_snd))

/-- **The data `stepNewData` depend measurably on `(W, V^{out}_n)`.** -/
theorem measurable_stepNewData :
    Measurable fun p : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
        GField G (C.cellNum n) ↦ H.stepNewData ℓ hLR Ω V p.1 p.2 :=
  (Data.measurable_withStep V n).comp (measurable_snd.prodMk (H.measurable_stepNewField ℓ hLR Ω))

/-- **The set `𝒲` is a Borel set of `(W, V^{out}_n)`** (`measurableSet_isRegularData`): the
measurable dependence of `𝒲` on `V^{out}_n` which the integral over `V^{out}_n` of the integrals
over `𝒲` asks. -/
theorem measurableSet_stepRegularSet (ε : ℝ) :
    MeasurableSet {p : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
        GField G (C.cellNum n) | p.1 ∈ H.stepRegularSet ℓ hLR Ω W V ε p.2} :=
  measurableSet_isRegularData H.cubeTest.hr (ℓ.stepSeq hLR Ω) W
    (fun i ↦ (measurable_pi_apply i).comp (H.measurable_stepNewData ℓ hLR Ω V))
    (H.newDataConstant ε)

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ}

/-- **The field `V^{(n)}_W` depends measurably on `(W, V^{out}_n)`**, in the setting of
`thm:minimiser` (`MinimiserSetting`), on a support of the new sequence for the numbers `M₁`, `R₂`
of `thm:minimiser`: the minimiser of the new sequence is a Borel function of its data
(`MinimiserSetting.measurable_evaluationField`).  It is the measurability which the
decomposition of the integrand over the sets `𝖱`, outside the integrals over `V^{out}_n` and `W`,
asks. -/
theorem measurable_stepEvaluationFieldAt (hS : H.MinimiserSetting K hr hG eMc)
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂) :
    Measurable fun p : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
        GField G (C.cellNum n) ↦ H.stepEvaluationFieldAt ℓ hLR Ω W.sites V p.1 p.2 :=
  (hS.measurable_evaluationField (ℓ.stepSeq hLR Ω) W n hk).comp (H.measurable_stepNewData ℓ hLR Ω V)

/-- The reference field `V^{ref}_W` of the coordinates depends measurably on `(W, V^{out}_n)`. -/
theorem measurable_stepReference (hS : H.MinimiserSetting K hr hG eMc)
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂) :
    Measurable fun p : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
        GField G (C.cellNum n) ↦ H.stepReference ℓ hLR Ω W.sites V p.1 p.2 :=
  measurable_evaluationReference (hS.measurable_axialMinimiser (ℓ.stepSeq hLR Ω) W)
    ((GField.continuous_cast _).measurable.comp measurable_snd) (H.measurable_stepNewData ℓ hLR Ω V)

end HistoryTests

end WilsonLoop

end CoreLean
