module

public import CoreLean.WilsonLoop.Core.LabelGaugeCut
public import CoreLean.WilsonLoop.Core.OperationRelicSupport
public import CoreLean.WilsonLoop.Core.RHaarBlock
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOnNull
public import CoreLean.WilsonLoop.Proof.ComponentNearOne
public import CoreLean.WilsonLoop.Proof.HistoryBlockRun
public import CoreLean.WilsonLoop.Proof.HistoryMarkReading
public import CoreLean.WilsonLoop.Proof.RelicDensityOpen
public import CoreLean.WilsonLoop.Proof.RunLabels

/-!
# The measures of the components charge the fields near `1` along a run

The measure `τ_X` of every component `X` of a term of `ϱ^h_n` (Core, `def:density`(iv)) charges the
fields at which the data of `X` are near `1` (`ComponentForm.ChargesNearOne`).  The step of the
construction keeps this (`RunData.chargesNearOne_freshForm`); here the operation `𝐑` does, and so it
holds along every history, for `𝔤 ≠ 0`, with the distance `δ̄_j` on the layer `j`.

The operation (Core, `def:r-operation`, `lem:r-term`, `thm:r-operation`(v)) leaves the fields and
the measure of an untreated component, whose data, block field and relic regions are the old ones.
A component `Y` of the second class becomes a relic region of the order `n`.  Its data are in the
new domains, except for the block field, and its measure is `τ_Y` times the measure of the new field
with the density `κ_Y = (1 - χ_n(Y^{∼-6})) 1{χ_{n,Λ} ≠ 0} w^r_Y/𝒩^r_Y`.  By
`IsTestedOperationNumbers.exists_isOpen_relicDensity_ne_zero` there is an open set `U` of fields
within `δ̄_n` of `1` at which `κ_Y ≠ 0`, with an element `E` which is `1` on the gauge tree `G_r`
and off the box.  The new field lies in `U` if it is near `E` on the bonds of the component with a
new field, and the old field is near `1` on the others, the slab, which meets no relic region.
These fields are not a null set.

The second part is on the relic regions of a component on which the operation of the order `n + 1`
acts.  A relic region `(Y, j)` of a term of a run is a component which the operation of the order
`j` has left, recorded in the marks of the term.  By the condition (iv) of
`def:treated-components` no such component of an order `h ≤ j ≤ n`, with `h` the old order of the
operation, meets a treated one.  So the relic regions which meet one have an order `< h`.

## Main definitions

* `Label.IsRelicDensityNeZeroNearSlice`: `κ_X` does not vanish on an open set which meets the slice.
* `CubeSystem.RecordsRelics`: the relic regions of a label are remaining components of the marks.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.chargesNearOne_rCoreForm`,
  `RunData.chargesNearOne_nextForm`: the operation keeps `ChargesNearOne`.
* `ParameterConstants.TubeSetting.chargesNearOne_historyForm`: the terms of `ϱ^h_n` have it.
* `RunData.recordsRelics_run`: every relic region of a run is a remaining component of its marks.
* `ParameterConstants.TubeSetting.relic_subset_Z_oldOrder`: a relic region which meets a component
  on which the operation acts has an order `< h` and lies in `Z_h`.
* `CoreTerm.NearOneOn.data_le_of_relics_subset`: the data near `1`, with `Z_h` in place of the relic
  regions.

## References

* Core, `def:density`(iv), `def:r-operation`, `lem:r-term`, `eq:r-term`, `thm:r-operation`(v),
  `def:box-weight`, `def:treated-components`(iv), the new label after `lem:r-integrals`.
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Neighbourhoods of a field -/

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-- **The fields within a small deviation of a field `E` lie in a given neighbourhood of `E`**
(Core, `eq:deviation-test`): the topology of the fields is that of their matrices, and the torus has
finitely many bonds. -/
theorem exists_forall_bondDeviation_le_imp_mem {m : ℕ} [NeZero m] {U : Set (GField G m)}
    (hU : IsOpen U) {E : GField G m} (hE : E ∈ U) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ V : GField G m, (∀ b, bondDeviation V E b ≤ η) → V ∈ U := by
  have hval : Topology.IsInducing fun g : G.carrier ↦
      ((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) :=
    Units.isOpenEmbedding_val.isInducing.comp .subtypeVal
  have hcurry : Continuous fun (w : Fin 4 × Site m → G.carrier) μ x ↦ w (μ, x) := by fun_prop
  have hnhds : (fun (w : Fin 4 × Site m → G.carrier) μ x ↦ w (μ, x)) ⁻¹' U ∈
      nhds fun b : Fin 4 × Site m ↦ E b.1 b.2 := (hU.preimage hcurry).mem_nhds hE
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, u, hu, huU⟩ := hnhds
  choose ε hε h using fun b ↦
    ((hval.basis_nhds Metric.nhds_basis_closedBall).mem_iff (t := u b)).1 (hu b)
  refine ⟨univ.inf fun b ↦ ENNReal.ofReal (ε b),
    (Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun b _ ↦ ENNReal.ofReal_pos.2 (hε b),
    fun V hV ↦ huU (a := fun b ↦ V b.1 b.2) fun b _ ↦ h b (mem_closedBall_iff_norm.2 ?_)⟩
  exact (bondDeviation_le_ofReal_iff_norm_sub_le (hε b).le).1
    ((hV b).trans (Finset.inf_le (mem_univ b)))

/-! ### The relic regions near a component -/

namespace Label

variable {n : ℕ} {ℓ : Label C n}

/-- **The blocks of a bond which meets an untreated component meet no treated component** (Core,
the new label after `lem:r-integrals`): a bond meets at most one component. -/
theorem RChoice.disjoint_bondCells_region (ρ : ℓ.RChoice) {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) {i : ℕ} (hi : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i (hi.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y)) :
    Disjoint (C.bondCells (hi.trans ℓ.ord_le) b) ρ.region := by
  have hb' : b ∉ C.bondsMeeting i (hi.trans ℓ.ord_le) ρ.region := fun h ↦ by
    simp only [Scales.mem_bondsMeeting, ρ.mem_region, ← exists_or, ← and_or_left] at h
    obtain ⟨X, hX, hbX⟩ := h
    exact hYt (eq_of_mem_bondsMeeting_largeComponents hi hY (ρ.treated_subset hX) hb
      (Scales.mem_bondsMeeting.2 hbX) ▸ hX)
  rw [Scales.mem_bondsMeeting, not_or] at hb'
  exact disjoint_left.2 fun z hz ↦ mem_compl.1 (C.bondCells_subset _
    (ρ.isUnion_region.of_dvd ((Scales.cells_side_dvd_cells (hi.trans ℓ.ord_le) ℓ.ord_le hi).trans
      (C.cells_side_dvd_pi ℓ.ord_le))).compl (mem_compl.2 hb'.1) (mem_compl.2 hb'.2) hz)

/-- **Near an untreated component an operation removes no relic region** (Core, the new label after
`lem:r-integrals`): an old relic region is one of the new label, or lies in a treated component and
does not meet the blocks of a bond which meets the untreated one. -/
theorem RChoice.mem_rLabel_relics_or_disjoint (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ ℓ.largeComponents) (hYt : Y ∉ ρ.treated) {i : ℕ}
    (hi : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i (hi.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y))
    {q : ℕ × Finset (Site C.size)} (hq : q ∈ ℓ.relics) :
    q ∈ (ℓ.rLabel ρ hLR).relics ∨ Disjoint (C.bondCells (hi.trans ℓ.ord_le) b) q.2 := by
  by_cases h : q.2 ⊆ ρ.region
  · exact .inr ((ρ.disjoint_bondCells_region hY hYt hi hb).mono_right h)
  · exact .inl ((mem_rLabel_relics ρ hLR).2 (.inr ⟨hq, h⟩))

/-- **The blocks of a bond of the slab of a treated component meet no relic region** (Core,
`lem:reduced-regions`(i), `def:box-weight`(iv)), in a label with isolated relic regions: a relic
region near the component lies in it, hence in its box, and the slab has no end in the box. -/
theorem IsSmallOld.disjoint_bondCells_of_mem_slabBonds {P : ROperationParams}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : ℓ.IsSmallOld P.toOperationParams Y)
    (hℓ : ℓ.IsolatedRelics) (ρ : ℓ.RChoice) (hYt : Y ∈ ρ.treated)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.slabBonds P Y)
    {q : ℕ × Finset (Site C.size)} (hq : q ∈ ℓ.relics) :
    Disjoint (C.bondCells ℓ.ord_le b) q.2 := by
  refine disjoint_left.2 fun z hz hzq ↦ ?_
  obtain ⟨hbY, hbox⟩ := mem_offBoxBonds.1 (mem_slabBonds.1 hb).1
  have hqZ : q.2 ⊆ ℓ.Z n := (ℓ.relic_subset_Z hq).trans (ℓ.Z_mono (ℓ.relic_scale q hq).2)
  -- the point `z` is near the component, and so lies in it
  have hside : 2 * C.L ^ n ≤ (2 * P.width + 2) * (C.r n ℓ.ord_le).side :=
    Nat.mul_le_mul (Nat.le_add_left _ _) ((Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)).trans
      (ℓ.pi_side_le le_rfl))
  have key {x : Site C.size} (hx : x ∈ C.bondCells ℓ.ord_le b)
      (hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y) : z ∈ (C.pi n ℓ.ord_le).unionSites Y :=
    hY.mem_of_dinf_le hxY (hqZ hzq) ((Scales.dinf_le_two_mul_of_mem_bondCells hx hz).trans hside)
  have hzY : z ∈ (C.pi n ℓ.ord_le).unionSites Y := (Scales.mem_bondsMeeting.1 hbY).elim
    (key (C.centre_mem_bondCells_left _ b)) (key (C.centre_mem_bondCells_right _ b))
  -- so the relic region lies in the box of the component
  have hqY : q.2 ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    (ρ.subset_or_disjoint_unionSites (ℓ.relic_box q hq).isDinfPreconnected hqZ hYt).resolve_right
      fun h ↦ disjoint_left.1 h hzq hzY
  have hzbox : z ∈ ℓ.treatedBox P.toOperationParams Y :=
    hY.siteNbhd_relic_subset_treatedBox hℓ hq hqY (subset_siteNbhd _ _ hzq)
  have hbox' := not_or.1 (mt Scales.mem_bondsMeeting.2 hbox)
  exact mem_compl.1 (C.bondCells_subset _ (hY.isUnion_treatedBox.of_dvd
    (C.cells_side_dvd_pi ℓ.ord_le)).compl (mem_compl.2 hbox'.1) (mem_compl.2 hbox'.2) hz) hzbox

/-- **The density of a relic region does not vanish on an open set which meets the slice** (Core,
`lem:r-term`, `eq:r-term`): there is an open set of fields within `θ` of `1` at which `κ_X ≠ 0`, and
it contains a field which is `1` on the gauge tree `G_r` and off the bonds with an end in the box.

Along a history this is `exists_isOpen_relicDensity_ne_zero` with `θ = δ̄_n`, for `𝔤 ≠ 0`. -/
def IsRelicDensityNeZeroNearSlice [CompactSpace G.carrier] (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
    (θ : ℝ≥0∞) : Prop :=
  ∃ U : Set (GField G (C.cellNum n)), IsOpen U ∧
    (∃ E ∈ U, (∀ b ∈ ℓ.boxGaugeTreeAt P X R, E b.1 b.2 = 1) ∧
      ∀ b ∉ ℓ.treatedBoxBonds P X, E b.1 b.2 = 1) ∧
    ∀ V ∈ U, ℓ.relicDensity P X 𝔫 R s V ≠ 0 ∧ ∀ b, bondDeviation V 1 b ≤ θ

end Label

/-! ### The operation on a term -/

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {f : t.ComponentForm}
  {P : ROperationParams} {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales} {ρ : t.label.RChoice}
  {θ : ℕ → ℝ≥0∞} {η : ℝ≥0∞}

/-- **The data of an untreated component of the new term are near `1` if the old ones are** (Core,
`def:r-operation`, the new label after `lem:r-integrals`): on the bonds of the component the data
and the block field are the old ones, and near it no relic region is removed. -/
theorem nearOneOn_rCoreTerm_of_notMem_treated {y : f.RSpace P hL ρ}
    {Y : Finset (C.pi n t.label.ord_le).Idx} (hY : Y ∈ t.label.largeComponents)
    (hYt : Y ∉ ρ.treated) (h : t.NearOneOn Y θ η (D.basePoint y)) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).NearOneOn Y θ η y := by
  have hLR := C.lt_L_mul_R_of_le_L hL n
  have hYn : Y ∈ (t.label.rLabel ρ hLR).largeComponents :=
    Label.mem_largeComponents_rLabel.2 ⟨hY, fun h ↦ hYt (ρ.first_subset h)⟩
  -- a bond of the data of the component below `n`, and its data
  have hdata {i : ℕ} {b : Fin 4 × Site (C.cellNum i)}
      (hb : (⟨i, b⟩ : C.toScales.Bond) ∈ (t.label.rLabel ρ hLR).dataBonds Y) :
      (⟨i, b⟩ : C.toScales.Bond) ∈ t.label.dataBonds Y ∧ ∃ hi : i ≤ n,
        b ∈ C.bondsMeeting i (hi.trans t.label.ord_le)
          ((C.pi n t.label.ord_le).unionSites Y) := by
    obtain ⟨hb₁, hb₂⟩ := Label.mem_dataBonds.1 hb
    obtain ⟨_, hin, hbY⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hb₁
    exact ⟨Label.mem_dataBonds.2 ⟨hb₁, fun hi h ↦ hb₂ hi (Scales.bondsMeeting_mono
      (Label.Ω_subset_rLabel_Ω ρ hLR _) h)⟩, hin, Scales.bondsWithin_subset_bondsMeeting _ hbY⟩
  have hnew {i : ℕ} (hin : i < n) : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data y i =
      t.data (D.basePoint y) i := by
    rw [data_rCoreTerm, Label.RChoice.newData_of_ne hin.ne]
  -- a bond of the component, and the block field there
  have hblock {b : Fin 4 × Site (C.cellNum n)}
      (hb : b ∈ (t.label.rLabel ρ hLR).componentBonds Y) :
      b ∈ t.label.componentBonds Y ∧
        (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).toBlock y b.1 b.2 = t.toBlock (D.basePoint y) b.1 b.2 := by
    obtain ⟨hbY, hbh⟩ := Label.mem_componentBonds.1 hb
    have hbf : b ∉ ρ.fieldBonds P Y := fun h ↦ hYt (Label.RChoice.mem_fieldBonds.1 h).1
    have hbo : b ∉ t.label.haarBonds := fun h ↦
      hbf (Label.RChoice.mem_fieldBonds_of_mem_haarBonds hY hbY h hbh)
    refine ⟨Label.mem_componentBonds.2 ⟨hbY, hbo⟩, ?_⟩
    rw [toBlock_rCoreTerm, basePoint, toBlock_fibrePoint]
    exact (GField.glue_of_notMem hbh).trans ((rRest_of_notMem_fieldBonds y.2 ⟨Y, hYn⟩ hbY hbf).trans
      (GField.glue_of_notMem hbo).symm)
  refine ⟨fun i hi hin b hb hbl ↦ ?_, fun i hi hin b hb hq ↦ ?_, fun b hb hq ↦ ?_, fun b hb hq ↦ ?_⟩
  · rw [hnew hin]
    obtain ⟨hbo, hi', hbY⟩ := hdata hb
    refine h.data_le_of_mem_layerBonds i hi hin b hbo ?_
    rw [DomainSeq.layerBonds_eq_sdiff] at hbl ⊢
    obtain ⟨h₁, h₂⟩ := mem_sdiff.1 hbl
    refine mem_sdiff.2 ⟨?_, fun h ↦ h₂ (Scales.bondsMeeting_mono
      (Label.Ω_subset_rLabel_Ω ρ hLR _) h)⟩
    change b ∈ C.bondsMeeting i hi ((t.label.rLabel ρ hLR).Ω i) at h₁
    rw [Label.rLabel_Ω_of_le _ _ hin.le, Scales.mem_bondsMeeting, mem_union, mem_union] at h₁
    have hd := disjoint_left.1 (ρ.disjoint_bondCells_region hY hYt hi' hbY)
    exact Scales.mem_bondsMeeting.2 (h₁.imp
      (·.resolve_right (hd (C.centre_mem_bondCells_left _ b)))
      (·.resolve_right (hd (C.centre_mem_bondCells_right _ b))))
  · rw [hnew hin]
    obtain ⟨hbo, hi', hbY⟩ := hdata hb
    exact h.data_le i hi hin b hbo fun q hqo ↦
      (ρ.mem_rLabel_relics_or_disjoint hLR hY hYt hi' hbY hqo).elim (hq q) id
  · obtain ⟨hbo, hbe⟩ := hblock hb
    rw [bondDeviation_congr hbe rfl]
    exact h.toBlock_le_of_lt b hbo fun q hqo hqn ↦ (ρ.mem_rLabel_relics_or_disjoint hLR hY hYt
      le_rfl (Label.mem_componentBonds.1 hbo).1 hqo).elim (hq q · hqn) id
  · obtain ⟨hbo, hbe⟩ := hblock hb
    rw [bondDeviation_congr hbe rfl]
    exact h.toBlock_le b hbo fun q hqo ↦ (ρ.mem_rLabel_relics_or_disjoint hLR hY hYt
      le_rfl (Label.mem_componentBonds.1 hbo).1 hqo).elim (hq q) id

/-- **The data of a component of the second class are near `1` if its new field is within `θ n` of
`1`** (Core, `def:r-operation`, the new label after `lem:r-integrals`): the domains of the new label
contain the component, so that it has no data below the order `n`, and it is a relic region of the
order `n`, which every bond of the component meets. -/
theorem nearOneOn_rCoreTerm_of_mem_treated {y : f.RSpace P hL ρ}
    (Y : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.largeComponents) (hY : Y.1 ∈ ρ.treated \ ρ.first)
    (h : ∀ b, bondDeviation (D.relicBlock (ρ := ρ) (ρ.treated_subset (mem_sdiff.1 hY).1) (y.2 Y))
      1 b ≤ θ n) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).NearOneOn Y θ η y := by
  have hLR := C.lt_L_mul_R_of_le_L hL n
  have hdata {i : ℕ} (hin : i < n) {b : Fin 4 × Site (C.cellNum i)} :
      (⟨i, b⟩ : C.toScales.Bond) ∉ (t.label.rLabel ρ hLR).dataBonds Y.1 := fun hb ↦ by
    obtain ⟨hb₁, hb₂⟩ := Label.mem_dataBonds.1 hb
    obtain ⟨hi, -, hbY⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hb₁
    refine hb₂ hi (Scales.bondsMeeting_mono ?_ (Scales.bondsWithin_subset_bondsMeeting _ hbY))
    rw [Label.rLabel_Ω_of_le _ _ hin]
    exact (ρ.unionSites_subset_region (mem_sdiff.1 hY).1).trans subset_union_right
  refine ⟨fun i _ hin b hb ↦ (hdata hin hb).elim, fun i _ hin b hb ↦ (hdata hin hb).elim,
    fun b hb _ ↦ ?_, fun b hb hq ↦ ?_⟩
  · refine (bondDeviation_congr ?_ rfl).trans_le (h b)
    rw [D.relicBlock_eq_relicField y Y hY]
    exact (Label.relicField_of_mem (Label.mem_componentBonds.1 hb).1).symm
  · refine absurd (hq _ ((Label.mem_rLabel_relics ρ hLR).2 (.inl ⟨Y.1, hY, rfl⟩))) ?_
    exact (Scales.mem_bondsMeeting.1 (Label.mem_componentBonds.1 hb).1).elim
      (fun h ↦ not_disjoint_iff.2 ⟨_, C.centre_mem_bondCells_left _ b, h⟩)
      fun h ↦ not_disjoint_iff.2 ⟨_, C.centre_mem_bondCells_right _ b, h⟩

omit [NeZero N] in
/-- **The fields of a component of the second class whose new field lies in an open set which meets
the slice are not a null set** (Core, `lem:r-term`, `eq:r-term`, `def:box-weight`(ii)), for the
measure `τ_Y ⊗ (δ_1 on G_r, Haar elsewhere)`: with old fields near `1`, for which the field on the
slab is near `1`, and new fields near a field on the slice which is `1` off the box. -/
theorem refMeasure_setOf_relicBlock_mem_ne_zero (hf : f.ChargesNearOne θ)
    (hℓ : t.label.IsolatedRelics) {Y : Finset (C.pi n t.label.ord_le).Idx} (hY : Y ∈ ρ.treated)
    (hYo : t.label.IsSmallOld P.toOperationParams Y) {U : Set (GField G (C.cellNum n))}
    (hU : IsOpen U) {E : GField G (C.cellNum n)} (hE : E ∈ U)
    (htree : ∀ b ∈ t.label.boxGaugeTreeAt P Y (r Y), E b.1 b.2 = 1)
    (hoff : ∀ b ∉ t.label.treatedBoxBonds P Y, E b.1 b.2 = 1) :
    f.refMeasure P ρ r Y {φ | D.relicBlock (ρ := ρ) (ρ.treated_subset hY) φ ∈ U} ≠ 0 := by
  classical
  obtain ⟨ε, hε, hεU⟩ := exists_forall_bondDeviation_le_imp_mem hU hE
  set A : Set (f.Φ Y) := {φ | ∀ x : t.Field, (f.split x).2 ⟨Y, ρ.treated_subset hY⟩ = φ →
    t.NearOneOn Y θ ε x}
  set B : Set (ρ.fieldBonds P Y → G.carrier) :=
    Set.univ.pi fun b ↦ {g | bondDeviation (fun _ _ ↦ g) E b.1 ≤ ε}
  have hA : f.τ Y A ≠ 0 := hf ⟨Y, ρ.treated_subset hY⟩ ε hε
  have hB : Measure.piDiracOn {b | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1 (haar G) B ≠ 0 := by
    refine Measure.piDiracOn_univ_pi_ne_zero (fun b hb ↦ ?_) fun b _ ↦ ?_
    · exact ((bondDeviation_congr (V' := E) (W' := E) (htree b.1 hb).symm rfl).trans
        (bondDeviation_self E b.1)).trans_le zero_le
    · exact haar_setOf_bondDeviation_const_le_ne_zero E b.1 hε
  refine mt (measure_mono_null (fun φ hφ ↦ hεU _ fun b ↦ ?_))
    (?_ : f.refMeasure P ρ r Y (A ×ˢ B) ≠ 0)
  swap
  · rw [refMeasure, Measure.prod_prod]
    exact mul_ne_zero hA hB
  obtain ⟨hφA, hφB⟩ := hφ
  by_cases hbY : b ∈ t.label.regionBonds Y
  swap
  · refine ((bondDeviation_congr (V' := E) (W' := E) ?_ rfl).trans
      (bondDeviation_self E b)).trans_le zero_le
    exact (Label.relicField_of_notMem hbY).trans
      (hoff b fun h ↦ hbY (hYo.treatedBoxBonds_subset_regionBonds h)).symm
  have hglue : D.relicBlock (ρ := ρ) (ρ.treated_subset hY) φ b.1 b.2 = GField.glue
      (ρ.fieldBonds P Y) φ.2 (f.rest (Function.update D.base ⟨Y, ρ.treated_subset hY⟩ φ.1))
      b.1 b.2 := Label.relicField_of_mem hbY
  by_cases hbf : b ∈ ρ.fieldBonds P Y
  · exact (bondDeviation_congr (hglue.trans (GField.glue_of_mem hbf)) rfl).trans_le
      (hφB ⟨b, hbf⟩ (Set.mem_univ _))
  · -- a bond of the slab, where the field is the old one and `E = 1`
    have hbs : b ∈ t.label.slabBonds P Y := by_contra fun h ↦
      hbf (Label.RChoice.mem_fieldBonds.2 ⟨hY, hbY, h⟩)
    obtain ⟨hbo, hbh⟩ := Label.mem_slabBonds.1 hbs
    have hx := hφA (f.fibrePoint (Function.update D.base ⟨Y, ρ.treated_subset hY⟩ φ.1) 1) (by
      rw [split_fibrePoint]
      exact Function.update_self ..)
    refine (bondDeviation_congr ?_ (hoff b (Label.mem_offBoxBonds.1 hbo).2)).trans_le
      (hx.toBlock_le b (Label.mem_componentBonds.2 ⟨hbY, hbh⟩) fun q hq ↦
        hYo.disjoint_bondCells_of_mem_slabBonds hℓ ρ hY hbs hq)
    rw [toBlock_fibrePoint]
    exact (hglue.trans (GField.glue_of_notMem hbf)).trans (GField.glue_of_notMem hbh).symm

/-- **The operation keeps the property that the measures of the components charge the fields near
`1`** (Core, `def:r-operation`, `lem:r-term`, `thm:r-operation`(v)), for small and old components
and isolated relic regions, if the density `κ_Y` of every component of the second class does not
vanish on an open set which meets the slice, within `θ n` of `1`.  The measure of an untreated
component is the old one times a probability measure; that of a component of the second class has
the density `κ_Y`. -/
theorem chargesNearOne_rCoreForm (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hℓ : t.label.IsolatedRelics) (hf : f.ChargesNearOne θ)
    (hκ : ∀ Y ∈ ρ.treated \ ρ.first,
      t.label.IsRelicDensityNeZeroNearSlice P Y 𝔫 (r Y) s (θ n)) :
    (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).ChargesNearOne θ := by
  intro Y η hη
  obtain ⟨hYl, hYf⟩ := (D.mem_largeComponents_rCoreTerm hL 𝔫 r s c 𝔱).1 Y.2
  by_cases hYt : Y.1 ∈ ρ.treated
  · have hY : Y.1 ∈ ρ.treated \ ρ.first := mem_sdiff.2 ⟨hYt, hYf⟩
    obtain ⟨U, hU, ⟨E, hE, htree, hoff⟩, hUκ⟩ := hκ _ hY
    have h := D.refMeasure_setOf_relicBlock_mem_ne_zero (r := r) hf hℓ hYt (hρ _ hYt) hU hE htree
      hoff
    refine mt (fun h0 ↦ ?_) h
    have h1 := (withDensity_apply_eq_zero
      (D.measurable_fieldDensity 𝔫 r s ρ Y.1).coe_nnreal_ennreal).1 h0
    refine measure_mono_null (fun φ hφ ↦ Set.mem_inter ?_ fun y hy ↦ ?_) h1
    · refine ENNReal.coe_ne_zero.2 ?_
      rw [fieldDensity, dite_eq_left hY]
      exact (hUκ _ hφ).1
    · subst hy
      exact D.nearOneOn_rCoreTerm_of_mem_treated Y hY (hUκ _ hφ).2
  · rw [D.rCoreForm_τ_of_notMem_treated hL 𝔫 r s c 𝔱 fun h ↦ hYt (mem_sdiff.1 h).1]
    have hprod : f.refMeasure P ρ r Y.1 ({φ : f.Φ Y.1 | ∀ x : t.Field,
        (f.split x).2 ⟨Y.1, hYl⟩ = φ → t.NearOneOn Y.1 θ η x} ×ˢ Set.univ) ≠ 0 := by
      rw [refMeasure, Measure.prod_prod, measure_univ, mul_one]
      exact hf ⟨Y.1, hYl⟩ η hη
    refine mt (measure_mono_null fun φ hφ y hy ↦ ?_) hprod
    subst hy
    exact D.nearOneOn_rCoreTerm_of_notMem_treated hYl hYt
      (hφ.1 _ (D.split_basePoint_snd_of_notMem hL y hYl hYf))

end DensityTerm.ComponentForm.ROperationData

/-! ### The operation of a run -/

namespace Density

open DensityTerm.ComponentForm

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {ϱ : Density C G n}
  {F : ∀ i, (ϱ.term i).ComponentForm} {P : ROperationParams} {J : Set ϱ.Index}
  {D : ∀ i : J, (F i).ROperationData P} {S : ϱ.ComponentSets} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}
  {θ : ℕ → ℝ≥0∞}

/-- **The measures of the components of the terms of `𝐑ϱ` charge the fields near `1`** (Core,
`def:r-operation`, `thm:r-operation`(v)) if those of `ϱ` do and the densities `κ_X` of the small and
old components do not vanish on an open set which meets the slice
(`ROperationData.chargesNearOne_rCoreForm`). -/
theorem chargesNearOne_rCoreMeanFormOn (hℓ : ∀ i, (ϱ.term i).label.IsolatedRelics)
    (hF : ∀ i : J, (F i).ChargesNearOne θ)
    (hκ : ∀ i X, (ϱ.term i).label.IsSmallOld P.toOperationParams X → ∀ R,
      (ϱ.term i).label.IsRelicDensityNeZeroNearSlice P X 𝔫 R s (θ n))
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).ChargesNearOne θ :=
  ChargesNearOne.mulIntegrand
    (ROperationData.chargesNearOne_rCoreForm p.2.2.treatsSmallOld (hℓ p.1) (hF p.1) fun X hX ↦
      hκ p.1 X (p.2.2.treatsSmallOld X (mem_sdiff.1 hX).1) _) _ measurable_const

end Density

namespace RunData

variable [CompactSpace G.carrier] [NeZero N] (𝔇 : RunData C G) {n : ℕ}

/-- **A step and the operation after it keep the property that the measures of the components charge
the fields near `1`** (Core, `def:density`(iv), `def:step-operation`, `def:r-operation`,
`lem:r-term`, `thm:r-operation`(v)): if in the forms `f` of the terms of `ϱ` they do, with positive
distances `θ` on the layers, and the labels are spaced, then so they do in the forms of the terms of
`𝐑 F T ϱ`, for operations whose densities `κ_X` do not vanish on an open set which meets the slice,
within `θ (n + 1)` of `1`. -/
theorem chargesNearOne_nextForm {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    (hℓ : ∀ i, (ϱ.term i).label.IsSpaced) {θ : ℕ → ℝ≥0∞} (hθ : ∀ i, 0 < θ i)
    (hf : ∀ i, (f i).ChargesNearOne θ) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
    (hκ : ∀ i X, ((𝔇.fresh f hk a).term i).label.IsSmallOld (𝔇.op (n + 1)).toOperationParams X →
      ∀ R, ((𝔇.fresh f hk a).term i).label.IsRelicDensityNeZeroNearSlice (𝔇.op (n + 1)) X
        (𝔇.c.stageNumbers ϱ.couplings.coupling) R 𝔇.s (θ (n + 1)))
    (p : (𝔇.next f hk 𝔥 a).Index) : (𝔇.nextForm f hk 𝔥 a p).ChargesNearOne θ :=
  DensityTerm.ComponentForm.ChargesNearOne.withFluct
    (Density.chargesNearOne_rCoreMeanFormOn (D := 𝔇.nextData f hk 𝔥 a) (hL := 𝔇.hL)
      (𝔫 := 𝔇.c.stageNumbers ϱ.couplings.coupling) (s := 𝔇.s) (c := 𝔇.c) (𝔱 := 𝔇.c.𝔱)
      (fun i ↦ (Density.isSpaced_label_stepOpt hℓ (𝔇.stepData f hk) i).isolatedRelics)
      (fun i ↦ 𝔇.chargesNearOne_freshForm (fun i ↦ (hℓ i).confinedRelics) hθ hf hk a i.1)
      hκ p)
    ((Label.measurable_outerFluct _).comp (CoreTerm.measurable_fluct _))

end RunData

/-! ### The relic regions of a run are remaining components of its marks -/

namespace CubeSystem

open Cubes CubeGrid Density

variable {n : ℕ} {hn : n ≤ C.k} {𝔥 : C.HistorySlot n hn → HistoryMark} {ℓ : Label C n}

/-- **The marks record the relic regions** (Core, `def:treated-components`(iv), the new label after
`lem:r-integrals`): every relic region `(Y, j)` of the label is a remaining component of the marks
at the order `j`, a component which the operation of the order `j` left untreated or put in the
second class (`CubeSystem.remainingCubes`).  Along a run this is `RunData.recordsRelics_run`. -/
def RecordsRelics (𝔥 : C.HistorySlot n hn → HistoryMark) (ℓ : Label C n) : Prop :=
  ∀ q ∈ ℓ.relics, ∃ hq : q.1 ≤ C.k,
    ∃ A ∈ touchComponents (C.remainingCubes .historyMark 𝔥 q.1 hq), (C.r q.1 hq).unionSites A = q.2

/-- Before the operation of the order `n` the marks of this order are plain, and no component of the
order `n` remains (Core, `def:treated-components`(iv)). -/
theorem remainingCubes_eq_empty_of_plainAt (hp : OperationMarks.historyMark.PlainAt 𝔥) :
    C.remainingCubes .historyMark 𝔥 n hn = ∅ :=
  eq_empty_of_forall_notMem fun _ hc ↦
    let ⟨q, hq, _, hr⟩ := mem_remainingCubes.1 hc
    OperationMarks.not_isRemaining_of_mem_plain (hp q hq) hr

/-- Before the operation of the order `n` every recorded relic region has an order `< n` (Core, the
new label after `lem:r-integrals`): a component of the order `n` remains only after it. -/
theorem RecordsRelics.order_lt (h : RecordsRelics 𝔥 ℓ)
    (hp : OperationMarks.historyMark.PlainAt 𝔥) {q : ℕ × Finset (Site C.size)}
    (hq : q ∈ ℓ.relics) : q.1 < n := by
  obtain ⟨_, A, hA, -⟩ := h q hq
  obtain ⟨j, Y⟩ := q
  refine (ℓ.relic_scale _ hq).2.lt_of_ne fun hj ↦ ?_
  subst hj
  obtain ⟨c, hc⟩ := nonempty_of_mem_touchComponents hA
  exact notMem_empty c
    (remainingCubes_eq_empty_of_plainAt hp ▸ subset_of_mem_touchComponents hA hc)

/-- A step keeps the relic regions and the remaining components (Core, `def:step-operation`). -/
theorem RecordsRelics.step {hk : n < C.k} {𝔥 : C.HistorySlot n hk.le → HistoryMark}
    (h : RecordsRelics 𝔥 ℓ) (q : ℓ.StepTermIndex hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    RecordsRelics (q.index .historyMark 𝔥) (ℓ.step q.choice hLR) := fun r hr ↦ by
  simpa only [Label.StepTermIndex.remainingCubes_index StepMarks.historyMark_mem_plain] using h r hr

/-- **The operation of the order `n` records its relic regions** (Core, the new label after
`lem:r-integrals`): a new relic region is a component of the second class, which remains, and the
operation does not change the remaining components of the smaller orders. -/
theorem RecordsRelics.operation {Q : OperationParams} (h : RecordsRelics 𝔥 ℓ)
    {S : Finset (Finset (C.pi n hn).Idx)} (hS : S ⊆ ℓ.smallOldComponents Q)
    (hp : OperationMarks.historyMark.PlainAt 𝔥) (p : ℓ.Orientations S × ℓ.SmallOldChoice Q S)
    (hLR : 27 < C.L * C.R n) :
    RecordsRelics (ℓ.operationIndex .historyMark 𝔥 p) (ℓ.rLabel p.2.choice hLR) := fun q hq ↦ by
  rcases (Label.mem_rLabel_relics _ _).1 hq with ⟨X, hX, rfl⟩ | ⟨hq, -⟩
  · obtain ⟨hXt, hXf⟩ := mem_sdiff.1 hX
    exact ⟨hn, _, (Label.mem_touchComponents_remainingCubes_operationIndex hS hp).2
      ⟨X, p.2.treated_subset hXt, hXf, rfl⟩, (p.2.treatsSmallOld X hXt).unionSites_cover⟩
  · obtain ⟨hqk, A, hA, hAq⟩ := h q hq
    exact ⟨hqk, A, by rwa [Label.remainingCubes_operationIndex_of_lt (h.order_lt hp hq)], hAq⟩

/-- **A relic region which meets a component on which the operation may act is older than the
component** (Core, `def:treated-components`(iv)): its order is smaller than the old order `h` of the
operation, as the operations of the orders `h ≤ j < n` have left no component in the treated one. -/
theorem RecordsRelics.lt_oldOrder {Q : OperationParams} (h : RecordsRelics 𝔥 ℓ)
    (hp : OperationMarks.historyMark.PlainAt 𝔥) {X : Finset (C.pi n hn).Idx}
    (hX : X ∈ ℓ.markedOldComponents .historyMark Q 𝔥) {q : ℕ × Finset (Site C.size)}
    (hq : q ∈ ℓ.relics) (hqX : ¬Disjoint q.2 ((C.pi n hn).unionSites X)) :
    q.1 < Q.oldOrder n := by
  obtain ⟨hqk, A, hA, hAq⟩ := h q hq
  by_contra! hQ
  refine hqX ((disjoint_remainingCubes hX (h.order_lt hp hq) hQ).symm.mono_left ?_)
  exact hAq.symm.subset.trans (unionSites_mono (subset_of_mem_touchComponents hA))

end CubeSystem

namespace Density

open CubeSystem

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ}

/-- The marks of the terms of `F T ϱ` record their relic regions if those of `ϱ` do (Core,
`def:step-operation`), for optional step data. -/
theorem recordsRelics_stepOpt {ϱ : Density C G n} {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ t, RecordsRelics (𝔥 t) (ϱ.term t).label) {c : DensityConstants C G}
    (σ : Option (ϱ.StepData c hk)) (a : ℝ) (i : ((ϱ.stepOpt σ).mulFactor a).Index) :
    RecordsRelics (stepOptIndex .historyMark 𝔥 a σ i)
      (((ϱ.stepOpt σ).mulFactor a).term i).label := by
  cases σ with
  | none => exact i.elim
  | some σ =>
    obtain ⟨t, q⟩ := i
    rw [label_term_mulFactor_stepOpt_some]
    exact (h t).step q _

end Density

/-- **Every relic region `(Y, j)` of a term of a run is a remaining component of its marks** (Core,
`def:treated-components`(iv), the new label after `lem:r-integrals`): the operation of the order `j`
has left `Y` untreated or put it in the second class (`CubeSystem.remainingCubes`). -/
theorem RunData.recordsRelics_run [CompactSpace G.carrier] [NeZero N] (𝔇 : RunData C G)
    {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ) :
    ∀ (n : ℕ) (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index),
      CubeSystem.RecordsRelics (𝔇.runMarks f₀ a n hn t) ((𝔇.run f₀ a n hn).term t).label
  | 0, _, _ => fun q hq ↦ by
    have := (Label.relic_scale _ q hq)
    omega
  | n + 1, hn, ⟨⟨i, _⟩, p⟩ =>
    (Density.recordsRelics_stepOpt (𝔇.recordsRelics_run f₀ a n (Nat.le_of_succ_le hn))
      (𝔇.stepData (𝔇.runForm f₀ a n _) hn) (a n) i).operation
        (Density.markedOldComponents_subset i)
        (Density.plainAt_stepOptIndex Density.StepMarks.historyMark_mem_plain _ _) p
        (C.lt_L_mul_R_of_le_L 𝔇.hL _)

/-! ### Along a history -/

/-- **The data near `1`, with one region in place of the relic regions** (Core,
`def:treated-components`(iv)): if the relic regions which meet the component `X` lie in a set `K`,
then the data of `X` on the layers below `n` are within `Θ` of `1`, and within `η` at the bonds
whose blocks do not meet `K`.  For a treated component `K = Z_h`, by
`ParameterConstants.TubeSetting.relic_subset_Z_oldOrder`. -/
theorem CoreTerm.NearOneOn.data_le_of_relics_subset {n : ℕ} {t : CoreTerm C G n}
    {X : Finset (C.pi n t.label.ord_le).Idx} {θ : ℕ → ℝ≥0∞} {Θ η : ℝ≥0∞} {y : t.Field}
    (h : t.NearOneOn X θ η y) (hθ : ∀ i < n, θ i ≤ Θ) {K : Finset (Site C.size)}
    (hK : ∀ q ∈ t.label.relics, ¬Disjoint q.2 ((C.pi n t.label.ord_le).unionSites X) → q.2 ⊆ K)
    (i : ℕ) (hi : i ≤ C.k) (hin : i < n) (b : Fin 4 × Site (C.cellNum i))
    (hb : b ∈ C.bondsWithin i hi ((C.pi n t.label.ord_le).unionSites X))
    (hbl : b ∈ t.label.toDomainSeq.layerBonds i hi) :
    bondDeviation (t.data y i) 1 b ≤ Θ ∧
      (Disjoint (C.bondCells hi b) K → bondDeviation (t.data y i) 1 b ≤ η) := by
  have hd : (⟨i, b⟩ : C.toScales.Bond) ∈ t.label.dataBonds X := by
    refine Label.mk_mem_dataBonds (hj := hi) hin.le hb ?_
    rw [DomainSeq.layerBonds_eq_sdiff] at hbl
    exact (mem_sdiff.1 hbl).2
  refine ⟨(h.data_le_of_mem_layerBonds i hi hin b hd hbl).trans (hθ i hin), fun hbK ↦
    h.data_le i hi hin b hd fun q hq ↦ ?_⟩
  by_cases hX : Disjoint q.2 ((C.pi n t.label.ord_le).unionSites X)
  · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    exact hX.symm.mono_left (C.bondCells_subset hi ((CubeGrid.isUnion_unionSites X).of_dvd
      ((Scales.cells_side_dvd_cells hi t.label.ord_le hin.le).trans
        (C.cells_side_dvd_pi t.label.ord_le))) h₁ h₂)
  · exact hbK.mono_right (hK q hq hX)

namespace ParameterConstants.TubeSetting

open GaugeGroup

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
  (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

variable {S 𝔇 x} in
/-- **The density of a relic region does not vanish on an open set which meets the slice, within
`δ̄_n` of `1`**, along every history, for `𝔤 ≠ 0` (Core, `lem:r-term`, `eq:r-term`;
`IsTestedOperationNumbers.exists_isOpen_relicDensity_ne_zero`). -/
theorem IsTestedOperationNumbers.isRelicDensityNeZeroNearSlice [Nontrivial (LieSpace 𝔇.c.hG)]
    (h : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} {ℓ : Label S.cubeSystem n}
    {X : Finset (S.cubeSystem.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld (𝔇.op n).toOperationParams X) (R : SignedPerm (Fin 4)) :
    ℓ.IsRelicDensityNeZeroNearSlice (𝔇.op n) X
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s (ENNReal.ofReal (𝔇.δ n)) :=
  let ⟨U, hU, hE, hκ⟩ := h.exists_isOpen_relicDensity_ne_zero hR hop hx hX R one_pos
  ⟨U, hU, hE, fun V hV ↦ ⟨(hκ V hV).1, (hκ V hV).2.1⟩⟩

/-- **The measures of the components of the terms of `ϱ^h_n` charge the fields near `1`** (Core,
`def:density`(iv), `def:step-operation`, `def:r-operation`, `lem:r-term`, `thm:r-operation`(v)),
along every history, for `𝔤 ≠ 0`: for every component and every `η > 0` the fields at which
the data of the layer `j` are within `δ̄_j` of `1`, and those off the relic regions within `η`, are
not a null set. -/
theorem chargesNearOne_historyForm [Nontrivial (LieSpace 𝔇.c.hG)]
    (htest : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) :
    ∀ (n : ℕ) (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index),
      (S.historyForm 𝔇 β x n hn i).ChargesNearOne fun j ↦ ENNReal.ofReal (𝔇.δ j)
  | 0, _, _ => DensityTerm.ComponentForm.chargesNearOne_of_ord_eq_zero _ _
  | n + 1, hn, p =>
    𝔇.chargesNearOne_nextForm (S.isSpaced_label_historyDensity 𝔇 β x n (Nat.le_of_succ_le hn))
      (fun j ↦ ENNReal.ofReal_pos.2 (hR.δ_pos j))
      (chargesNearOne_historyForm htest hR hop hx n (Nat.le_of_succ_le hn)) hn _ _
      (fun _ _ hX R ↦ by
        rw [S.coupling_historyDensity]
        exact htest.isRelicDensityNeZeroNearSlice hR hop hx hX R) p

/-- **A relic region which meets a component on which the operation of the order `n + 1` acts has an
order smaller than the old order `h` of the operation, and lies in `Z_h`** (Core,
`def:treated-components`(iv), the new label after `lem:r-integrals`), for the terms of
`F_{n+1} T ϱ^h_n`. -/
theorem relic_subset_Z_oldOrder {n : ℕ} (hn : n + 1 ≤ S.k)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).Index)
    {X : Finset (S.cubeSystem.pi (n + 1)
      ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).term i).label.ord_le).Idx}
    (hX : X ∈ S.historyOldComponents 𝔇 β x n hn i)
    {q : ℕ × Finset (Site S.cubeSystem.size)}
    (hq : q ∈ ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.relics)
    (hqX : ¬Disjoint q.2 ((S.cubeSystem.pi (n + 1)
      ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).term i).label.ord_le).unionSites X)) :
    q.1 < (𝔇.op (n + 1)).oldOrder (n + 1) ∧
      q.2 ⊆ ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).term i).label.Z ((𝔇.op (n + 1)).oldOrder (n + 1)) := by
  have hrec := Density.recordsRelics_stepOpt
    (𝔇.recordsRelics_run (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n
      (Nat.le_of_succ_le hn))
    (𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn) (historyCoeff β x n) i
  have hlt := hrec.lt_oldOrder
    (Density.plainAt_stepOptIndex Density.StepMarks.historyMark_mem_plain _ _) hX hq hqX
  exact ⟨hlt, (Label.relic_subset_Z _ hq).trans (Label.Z_mono _ hlt.le)⟩

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
