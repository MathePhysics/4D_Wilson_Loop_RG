module

public import CoreLean.WilsonLoop.Core.ChainNewLabelBackground
public import CoreLean.WilsonLoop.Core.ComponentHaarBlocks
public import CoreLean.WilsonLoop.Core.ComponentNearData
public import CoreLean.WilsonLoop.Core.StepLayerIncrement

/-!
# The Haar blocks of the components in local form

The stages of the operation on a small and old component `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`) integrate the data `V_j` on the
bonds `𝖻(D_j)` against the Haar measure, at fixed values of "the fields of the term other than
`V^{(m)}_j` on `𝖻(D_j)`".  For the stages to be a change of variables with the other fields as
parameters, the data which they read must not depend on the variables which they integrate: off the
bonds of the block (`DensityTerm.ComponentForm.HaarBlock`), the data must be functions of the rest
of the block and of the fields of the other components (`HaarBlock.IsLocalOn`).

This is not so on every bond of `X`: off `Ω_j` the data of the scale `j` are averages of the data
of the scale `j - 1` (`Label.HasAveragedData`), which read the Haar distributed data.  It is so on
the bonds of the determining set `𝐁` of the label (`DomainSeq.layerBonds`: the bonds of the scale
`j ≤ n` with an end in `Ω_j` and none in `Ω_{j+1}`) which meet `X` (`Label.componentLayerBonds`).
There the data are, at the scales `j < n`, the Haar distributed data themselves
(`Label.componentHaarBonds`) or the fixed fields of the relic regions, and at the scale `n` the
field `V_n` of `X`, which the steps and the operations make from the fields of the order `n`.

`DensityTerm.ComponentForm.HasLocalComponentHaarBlocks` asks for every component a block on its Haar
distributed bonds in local form on these bonds.  At the order `0` there are no such bonds; a step
keeps the property (`CoreTerm.hasLocalComponentHaarBlocks_stepTermComponentForm`): the new data on
the layers below `n` are the old ones, on the layer `n` the field `V^{out}_n` (variables of the new
block) or the old field `V_n`, and on the layer `n + 1` the Haar distributed field `W`.  An
operation keeps it (`Density.hasLocalComponentHaarBlocks_rCoreMeanFormOn`): the layers of the new
label which meet an untreated component are layers of the old label, where the new data are the
old ones at `basePoint`, and the fields of `basePoint` off the component are functions of the
other fields of the new term; a treated component of the second class has no Haar distributed
bonds.

## Main definitions

* `CoreLean.WilsonLoop.Label.componentLayerBonds`: the bonds of the layers of the label which meet a
  component.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HasLocalComponentHaarBlocks`: every component has a
  block on its Haar distributed bonds in local form on these bonds.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.isLocalOn_stepHaarBlock`,
  `CoreLean.WilsonLoop.CoreTerm.isLocalOn_stepComponentHaarBlock`: the blocks which a step builds
  from blocks in local form are in local form.
* `CoreLean.WilsonLoop.CoreTerm.hasLocalComponentHaarBlocks_stepTermComponentForm`,
  `CoreLean.WilsonLoop.Density.hasLocalComponentHaarBlocks_stepOptComponentForm`: a step keeps
  the property.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.ROperationData.isLocalOn_rHaarBlock`,
  `CoreLean.WilsonLoop.Density.isLocalOn_rCoreMeanHaarBlockOn`,
  `CoreLean.WilsonLoop.Density.isLocalOn_rCoreMeanComponentHaarBlockOn`,
  `CoreLean.WilsonLoop.Density.hasLocalComponentHaarBlocks_rCoreMeanFormOn`: so does an operation.

## Implementation notes

* **The bonds meet the component**; they need not lie within it.  The blocks are on the bonds which
  meet a component (`Label.componentHaarBonds`), and a bond of the scale `j < n` which meets a
  component `Y` of `Z_n` within a component `X` of `Z_{n+1}` but not within `Y` is a bond of `X`
  after the step: the property is carried by the steps only in this form.  The stages read bonds
  within `X` (`Label.dataBonds`).

## References

* Core, `lem:stage-coordinates`, `def:sequence` (`eq:layers`), `def:regular-fields`,
  `def:density`(iv),
  `def:step-operation`, the product form read in the proof of `lem:step-term`, `def:r-operation`,
  `thm:r-operation`(v).
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The bonds of the layers which meet a component -/

namespace Label

variable {n : ℕ} (ℓ : Label C n)

/-- **The bonds of the layers of the label which meet a component** `X` (Core, `def:sequence`, the
layers `Γ_j` of `eq:layers` and the determining set `𝐁`; `def:regular-fields`, data on the bonds of
the layers): the bonds of the scales `j ≤ n` with an end in `Ω_j`, none in `Ω_{j+1}`, and an end in
`X`.  On these bonds the data of the label are not averages of the data of a lower scale (the remark
at the plaquettes of the data, after `def:regular-fields`). -/
def componentLayerBonds (X : Finset (C.pi n ℓ.ord_le).Idx) : Set C.toScales.Bond :=
  {b | ∃ h : b.1 ≤ n, b.2 ∈ ℓ.toDomainSeq.layerBonds b.1 (h.trans ℓ.ord_le) ∧
    b.2 ∈ C.bondsMeeting b.1 (h.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X)}

variable {ℓ} {X : Finset (C.pi n ℓ.ord_le).Idx}

theorem mk_mem_componentLayerBonds {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)} :
    (⟨j, b⟩ : C.toScales.Bond) ∈ ℓ.componentLayerBonds X ↔
      b ∈ ℓ.toDomainSeq.layerBonds j (hj.trans ℓ.ord_le) ∧
        b ∈ C.bondsMeeting j (hj.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hj, h⟩⟩

variable (ℓ) in
/-- **The bonds of the layers of the new label of an operation which meet an untreated component
are bonds of the layers of the old label which meet it** (Core, the new label after
`lem:r-integrals`): the new layer `n` adds only bonds which meet `𝒵`
(`RChoice.mem_layerBonds_rLabel`), and a bond meets at most one component. -/
theorem RChoice.componentLayerBonds_rLabel_subset (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (hX : X ∈ ℓ.largeComponents) (hXt : X ∉ ρ.treated) :
    (ℓ.rLabel ρ hLR).componentLayerBonds X ⊆ ℓ.componentLayerBonds X := by
  rintro ⟨j, d⟩ ⟨hjn, hlay, hmeet⟩
  refine ⟨hjn, (ρ.mem_layerBonds_rLabel hLR _ hlay).resolve_left ?_, hmeet⟩
  rintro ⟨rfl, hd⟩
  obtain ⟨Y, hY, hdY⟩ := ρ.mem_bondsMeeting_region.1 hd
  exact hXt (eq_of_mem_regionBonds (ρ.treated_subset hY) hX hdY hmeet ▸ hY)

end Label

/-! ### Blocks in local form on the layers -/

namespace DensityTerm.ComponentForm

variable {n : ℕ} {t : CoreTerm C G n} (f : t.ComponentForm)

/-- **The Haar distributed data of the components in local form** (Core, `lem:stage-coordinates`,
`def:density`(iv)): every component `X` of `Z_n` has a block on its Haar distributed bonds
(`HasComponentHaarBlocks`) in local form on the bonds of the layers which meet `X`: off the bonds of
the block, the data there are functions of the rest of the block and of the other fields. -/
def HasLocalComponentHaarBlocks : Prop :=
  ∀ X : t.label.largeComponents,
    ∃ B : f.HaarBlock X (t.label.componentHaarBonds X.1) (fun k ↦ k.1),
      B.IsLocalOn (t.label.componentLayerBonds X.1)

variable {f}

theorem HasLocalComponentHaarBlocks.hasComponentHaarBlocks (h : f.HasLocalComponentHaarBlocks) :
    f.HasComponentHaarBlocks :=
  fun X ↦ let ⟨B, _⟩ := h X; ⟨B⟩

/-- A further factor in the integrand keeps the blocks in local form. -/
theorem HasLocalComponentHaarBlocks.mulIntegrand (h : f.HasLocalComponentHaarBlocks)
    (W : t.Field → ℂ) (hW : Measurable W) : (f.mulIntegrand W hW).HasLocalComponentHaarBlocks :=
  fun X ↦ let ⟨B, hB⟩ := h X; ⟨B.mulIntegrand W hW, hB.mulIntegrand W hW⟩

/-- **At the order `0` there are no Haar distributed bonds**, and the empty block is in local
form. -/
theorem hasLocalComponentHaarBlocks_of_ord_eq_zero {t : CoreTerm C G 0} (f : t.ComponentForm) :
    f.HasLocalComponentHaarBlocks := fun X ↦
  have := Finset.isEmpty_coe_sort.2 (t.label.componentHaarBonds_zero X.1)
  ⟨.empty, HaarBlock.isLocalOn_empty _⟩

end DensityTerm.ComponentForm

/-! ### The steps -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}
  (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)
  (hT : T.HasReferenceFamilies) (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)
  (w : t.stepTermField c f T Ω R Λ → NNReal) (hw : Measurable w)

/-- **A component of `Z_n` which a bond of a component `X` of `Z_{n+1}` meets lies in `X`**: the
bond meets the component of `Z_{n+1}` which contains it, and distinct components of `Z_{n+1}` meet
no common bond (`Label.eq_of_mem_bondsMeeting_largeComponents`). -/
theorem stepVarComponent_inl_eq_of_mem_bondsMeeting {j : ℕ} (hj : j ≤ n + 1)
    {X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents} {Y : t.label.largeComponents}
    {b : Fin 4 × Site (C.cellNum j)}
    (hbX : b ∈ C.bondsMeeting j (hj.trans hk) ((C.pi (n + 1) hk).unionSites X.1))
    (hbY : b ∈ C.bondsMeeting j (hj.trans hk) ((C.pi n t.label.ord_le).unionSites Y.1)) :
    t.stepVarComponent c T Ω R Λ (.inl Y) = X.1 := by
  have hX' := t.stepVarComponent_inl_mem_largeComponents c T Ω R Λ Y
  exact Label.eq_of_mem_bondsMeeting_largeComponents hj hX' X.2
    (Scales.bondsMeeting_mono ((t.stepVarComponent_inl_eq_iff c T Ω R Λ hX').1 rfl) hbY) hbX

variable {κ : t.label.largeComponents → Type} [∀ Y, Fintype (κ Y)]
  {bond : ∀ Y, κ Y → C.toScales.Bond}

/-- **The block which a step builds is in local form on the layers** (Core, `def:step-operation`,
`lem:stage-coordinates`), if the blocks of the old components are, for a form whose state is local
(`StateLocal`, `ComponentLocal`).  Off the bonds of the block, at two fields of the new term with
the same field `W`, the same fields of the other components and the same rest of the block:

* on the layers `j < n` the data are those of the fibre; a bond meets at most one component `Y` of
  `Z_n`, which lies in `X`, and there the data read the rest of the block of `Y` only;
* on the layer `n` the datum is the variable `V^{out}_n`, a coordinate of the block, or the old
  field `V_n` on a bond of a component `Y ⊆ X`, which reads the rest of the block of `Y` only;
* on the layer `n + 1` the datum is the Haar distributed field `W`. -/
theorem isLocalOn_stepHaarBlock (hs : f.StateLocal) (hc : f.ComponentLocal)
    (b : ∀ Y, f.HaarBlock Y (κ Y) (bond Y)) (hb : ∀ Y k, (bond Y k).1 < n)
    (hl : ∀ Y, (b Y).IsLocalOn (t.label.componentLayerBonds Y.1))
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.stepHaarBlock hΛ hT F hF w hw b hb X).IsLocalOn
      ((t.label.step (.ofCascade Ω R Λ) T.hLR).componentLayerBonds X.1) := by
  intro (x : t.stepTermField c f T Ω R Λ) (y : t.stepTermField c f T Ω R Λ) h₁ h₂ h₃
  rintro ⟨j, d⟩ ⟨⟨hjn, hlay, hmeet⟩, hd⟩
  -- the data of the fibre which agrees with `x.1` off a component `Y ⊆ X` of `Z_n` and with `y.1`
  -- on `Y` agree with those of `x.1` on the layers which meet `Y`, off the bonds of its block
  have key (Y : t.label.largeComponents) (hYX : t.stepVarComponent c T Ω R Λ (.inl Y) = X.1)
      {e : C.toScales.Bond} (he : e ∈ t.label.componentLayerBonds Y.1)
      (hne : ∀ k, bond Y k ≠ e) :
      (f.fibreData x.1).toBond e = (f.fibreData (Function.update x.1 Y (y.1 Y))).toBond e := by
    refine hl Y _ _ (by simp only [split_fibrePoint]) (fun Y' hY' ↦ ?_) ?_ ⟨he, ?_⟩
    · simp only [split_fibrePoint, Function.update_of_ne hY']
    · simp only [split_fibrePoint, Function.update_self]
      exact congrFun h₃ ⟨.inl Y, hYX⟩
    · rintro ⟨k, hk'⟩
      exact hne k hk'
  have hdk (Y : t.label.largeComponents) (hYX : t.stepVarComponent c T Ω R Λ (.inl Y) = X.1)
      (k : κ Y) : bond Y k ≠ ⟨j, d⟩ := fun hk' ↦ hd ⟨⟨⟨.inl Y, hYX⟩, k⟩, hk'⟩
  dsimp only at hjn hlay hmeet
  change (t.stepTermData c f T Ω R Λ x).toBond ⟨j, d⟩ = (t.stepTermData c f T Ω R Λ y).toBond ⟨j, d⟩
  rcases Nat.lt_or_ge j n with hj | hj
  · -- the layers below `n`: the data of the fibres
    rw [stepTermData_toBond_of_lt x hj, stepTermData_toBond_of_lt y hj]
    rw [Label.layerBonds_step_of_lt _ _ _ _ hj] at hlay
    have hterm := Label.mk_mem_termDataBonds_of_mem_layerBonds hlay
    by_cases hY : ∃ Y : t.label.largeComponents,
        d ∈ C.bondsMeeting j (hj.le.trans t.label.ord_le) ((C.pi n t.label.ord_le).unionSites Y.1)
    · obtain ⟨Y, hdY⟩ := hY
      have hYX := stepVarComponent_inl_eq_of_mem_bondsMeeting (c := c) (T := T) hjn hmeet hdY
      refine (key Y hYX ((Label.mk_mem_componentLayerBonds hj.le).2 ⟨hlay, hdY⟩)
        (hdk Y hYX)).trans ?_
      refine hc.data_eq _ _ j hj d hterm fun Y' hdY' ↦ ?_
      obtain rfl : Y' = Y := Subtype.ext
        (Label.eq_of_mem_bondsMeeting_largeComponents hj.le Y'.2 Y.2 hdY' hdY)
      simp only [split_fibrePoint, Function.update_self]
    · exact hc.data_eq _ _ j hj d hterm fun Y' hdY' ↦ absurd ⟨Y', hdY'⟩ hY
  rcases hjn.lt_or_eq with hj' | rfl
  · -- the layer `n`: `V^{out}_n`, a coordinate of the block, or the old field `V_n` of a component
    obtain rfl : n = j := by omega
    simp only [Data.toBond_apply, stepTermData, stepNewData, Data.withStep_self]
    rw [Label.layerBonds_step_self, mem_sdiff] at hlay
    by_cases hdo : d ∈ t.label.stepOutBonds Ω
    · exact absurd ⟨⟨⟨.inr (.inl ⟨d, hdo⟩),
        (t.stepVarComponent_inr_inl_eq_iff c T Ω R Λ X.2).2 hmeet⟩, PUnit.unit⟩, rfl⟩ hd
    simp only [stepTermOutField, GField.glue_of_notMem hdo]
    have hdh : d ∉ t.label.haarBonds := fun h ↦ hdo ((Label.mem_stepOutBonds _).2 ⟨h, hlay.2⟩)
    obtain ⟨Y, hY, hdY⟩ := Label.exists_mem_largeComponents_of_notMem_haarBonds hdh
    have hYX := stepVarComponent_inl_eq_of_mem_bondsMeeting (c := c) (T := T) (Y := ⟨Y, hY⟩)
      n.le_succ hmeet hdY
    have hrest (φ : f.Fields) : (f.fibreData φ).toBond ⟨n, d⟩ = f.rest φ d.1 d.2 := by
      rw [fibreData, Data.toBond_apply, hs.data_self, toBlock_fibrePoint,
        GField.glue_of_notMem hdh]
    rw [← hrest, ← hrest, key ⟨Y, hY⟩ hYX ((Label.mk_mem_componentLayerBonds le_rfl).2
      ⟨hlay.1, hdY⟩) fun k hk' ↦ (hb _ k).ne (congrArg Sigma.fst hk'), hrest, hrest]
    exact f.rest_congr ⟨Y, hY⟩ _ _ (Function.update_self ..) d
      (Label.mem_componentBonds.2 ⟨hdY, hdh⟩)
  · -- the layer `n + 1`: the Haar distributed field `W`
    have hdh : d ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).haarBonds := by
      rw [Label.haarBonds_eq_innerBonds _ (Label.relicsAt_step _ _)]
      rwa [Label.layerBonds_self] at hlay
    simp only [Data.toBond_apply, stepTermData, stepNewData, Data.withStep_succ]
    change t.stepTermToBlock c f T Ω R Λ x d.1 d.2 = t.stepTermToBlock c f T Ω R Λ y d.1 d.2
    rw [t.stepTermToBlock_eq_glue c f T hΛ x, t.stepTermToBlock_eq_glue c f T hΛ y,
      GField.glue_of_mem hdh, GField.glue_of_mem hdh]
    exact congrFun h₁ ⟨d, hdh⟩

/-- **The block of a component which a step builds from blocks in local form is in local form**
(`stepComponentHaarBlock`, `isLocalOn_stepHaarBlock`), for a form whose state is local. -/
theorem isLocalOn_stepComponentHaarBlock (hs : f.StateLocal) (hc : f.ComponentLocal)
    (b : ∀ Y, f.HaarBlock Y (t.label.componentHaarBonds Y.1) fun k ↦ k.1)
    (hl : ∀ Y, (b Y).IsLocalOn (t.label.componentLayerBonds Y.1))
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.stepComponentHaarBlock hΛ hT F hF w hw b X).IsLocalOn
      ((t.label.step (.ofCascade Ω R Λ) T.hLR).componentLayerBonds X.1) :=
  (t.isLocalOn_stepHaarBlock hΛ hT F hF w hw hs hc b _ hl X).comap _ _ _

/-- **A step keeps the blocks of the components in local form** (Core, `def:step-operation`,
`lem:stage-coordinates`), for a form whose state is local (`isLocalOn_stepComponentHaarBlock`). -/
theorem hasLocalComponentHaarBlocks_stepTermComponentForm (hs : f.StateLocal)
    (hc : f.ComponentLocal) (h : f.HasLocalComponentHaarBlocks) :
    (t.stepTermComponentForm c f T hΛ hT F hF w hw).HasLocalComponentHaarBlocks := fun X ↦ by
  choose B hB using h
  exact ⟨_, t.isLocalOn_stepComponentHaarBlock hΛ hT F hF w hw hs hc B hB X⟩

end CoreTerm

/-! ### The operations -/

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) {ρ : t.label.RChoice}
  {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}

/-- **The block of an untreated component in the term of the operation is in local form on the
layers** (Core, `def:r-operation`, `thm:r-operation`(v), `lem:stage-coordinates`), if its block in
the old term is: on the layers of the new label which meet the component the new data are the old
ones at `basePoint` (`Label.RChoice.componentLayerBonds_rLabel_subset`), and the fields of `τ_t` at
`basePoint` other than those of the component are functions of the other fields of the new term:
the Haar distributed field `V_n` of the old label is that of the new one, or a new field of a
component of the second class. -/
theorem isLocalOn_rHaarBlock {Y : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.largeComponents}
    (hY : Y.1 ∉ ρ.treated)
    {B : f.HaarBlock ⟨Y.1, ((D.mem_largeComponents_rCoreTerm hL 𝔫 r s c 𝔱).1 Y.2).1⟩ κ bond}
    (hb : ∀ k, (bond k).1 < n) (hB : B.IsLocalOn (t.label.componentLayerBonds Y.1)) :
    (D.rHaarBlock hL 𝔫 r s c 𝔱 hY B hb).IsLocalOn
      ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.componentLayerBonds Y.1) := by
  obtain ⟨hYo, hYf⟩ := (D.mem_largeComponents_rCoreTerm hL 𝔫 r s c 𝔱).1 Y.2
  intro (x : f.RSpace P hL ρ) (y : f.RSpace P hL ρ) h₁ h₂ h₃
  replace h₁ : x.1 = y.1 := h₁
  replace h₂ (Z : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.largeComponents) (hZ : Z ≠ Y) :
      x.2 Z = y.2 Z := h₂ Z hZ
  replace h₃ : (B.factor.equiv (x.2 Y).1).2 = (B.factor.equiv (y.2 Y).1).2 :=
    congrArg Prod.fst h₃
  rintro ⟨j, d⟩ ⟨hlay, hd⟩
  have hold := ρ.componentLayerBonds_rLabel_subset _ (C.lt_L_mul_R_of_le_L hL n) hYo hY hlay
  -- the new data on the layers which meet `Y` are the old ones at `basePoint`
  have hnew (z : f.RSpace P hL ρ) : ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data z).toBond ⟨j, d⟩ =
      (t.data (D.basePoint z)).toBond ⟨j, d⟩ := by
    obtain ⟨hjn, -, hmeet⟩ := hlay
    rcases hjn.lt_or_eq with hj | rfl
    · exact D.toBond_data_rCoreTerm_of_lt hL 𝔫 r s c 𝔱 z hj
    rw [Data.toBond_apply, D.data_rCoreTerm, Label.RChoice.newData_self_of_notMem]
    · rfl
    intro hd'
    obtain ⟨X, hX, hdX⟩ := ρ.mem_bondsMeeting_region.1 hd'
    exact hY (Label.eq_of_mem_regionBonds (ρ.treated_subset hX) hYo hdX hmeet ▸ hX)
  rw [hnew, hnew]
  refine hB _ _ ?_ (fun Z hZ ↦ ?_) ?_ ⟨hold, hd⟩
  · -- the Haar distributed field `V_n` of the old label
    simp only [basePoint, split_fibrePoint]
    funext b
    simp only [GField.restrict_apply, rBlock]
    by_cases hbn : b.1 ∈ (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).haarBonds
    · rw [GField.glue_of_mem hbn, GField.glue_of_mem hbn, h₁]
    rw [GField.glue_of_notMem hbn, GField.glue_of_notMem hbn]
    obtain ⟨Z, hZ, hbZ⟩ := Label.exists_mem_regionBonds_of_notMem_haarBonds_rLabel b.2 hbn
    have hZo := ρ.treated_subset (mem_sdiff.1 hZ).1
    have hbZ' := Label.RChoice.mem_fieldBonds_of_mem_haarBonds (P := P) hZo hbZ b.2 hbn
    let Z' : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents :=
      ⟨Z, Label.mem_largeComponents_rLabel.2 ⟨hZo, (mem_sdiff.1 hZ).2⟩⟩
    rw [rRest_of_mem x.2 Z' hbZ', rRest_of_mem y.2 Z' hbZ',
      h₂ Z' fun h ↦ hY (congrArg Subtype.val h ▸ (mem_sdiff.1 hZ).1)]
  · -- the fields of the other components
    simp only [basePoint, split_fibrePoint]
    change x.2.joinAt _ Z.1 Z.2 = y.2.joinAt _ Z.1 Z.2
    by_cases hZf : Z.1 ∈ ρ.first
    · rw [RFields.joinAt_of_mem _ _ _ hZf, RFields.joinAt_of_mem _ _ _ hZf]
    rw [RFields.joinAt_of_notMem _ _ _ hZf, RFields.joinAt_of_notMem _ _ _ hZf]
    have hZY : Z.1 ≠ Y.1 := fun h ↦ hZ (Subtype.ext h)
    let Z' : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents :=
      ⟨Z.1, Label.mem_largeComponents_rLabel.2 ⟨Z.2, hZf⟩⟩
    -- (`▸` keeps the unifier from comparing the two forms of the new label)
    exact congrArg Prod.fst (h₂ Z' fun h ↦ hZY (congrArg Subtype.val h ▸ rfl))
  · -- the rest of the block
    rw [D.split_basePoint_snd_of_notMem hL x hYo hYf, D.split_basePoint_snd_of_notMem hL y hYo hYf]
    exact h₃

end DensityTerm.ComponentForm.ROperationData

/-! ### The steps of the densities -/

namespace Density

open DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The step keeps the blocks of the components in local form** for the terms of a density
(`CoreTerm.hasLocalComponentHaarBlocks_stepTermComponentForm`). -/
theorem hasLocalComponentHaarBlocks_stepComponentForm (σ : ϱ.StepData c hk)
    (hs : ∀ i, (σ.componentForm i).StateLocal) (hc : ∀ i, (σ.componentForm i).ComponentLocal)
    (h : ∀ i, (σ.componentForm i).HasLocalComponentHaarBlocks) (p : (ϱ.step σ).Index) :
    (stepComponentForm σ p).HasLocalComponentHaarBlocks :=
  (ϱ.term p.1).hasLocalComponentHaarBlocks_stepTermComponentForm p.2.newΛ_choice.le
    (σ.hasReferenceFamilies p.1) _ _ _ _ (hs p.1) (hc p.1) (h p.1)

/-- **The terms of `F T ϱ` have blocks in local form** if the forms of the step data have them and
have local states; the factor `F` changes neither the fields nor the data. -/
theorem hasLocalComponentHaarBlocks_stepOptComponentForm (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (hs : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).StateLocal)
    (hc : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).ComponentLocal)
    (h : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).HasLocalComponentHaarBlocks)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) :
    (stepOptComponentForm a σ i).HasLocalComponentHaarBlocks :=
  forall_stepOpt (p := fun σ i ↦ (stepOptComponentForm a σ i).HasLocalComponentHaarBlocks)
    (fun τ hτ i ↦ (hasLocalComponentHaarBlocks_stepComponentForm τ (hs τ hτ) (hc τ hτ) (h τ hτ)
      i).mulIntegrand _ (CoreTerm.measurable_historyFactor _ a)) i

section Operation

variable {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index}
  {D : ∀ i : J, (F i).ROperationData P} {S : ϱ.ComponentSets} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {s : ℝ} {𝔱 : TransportRule G C.toScales}

/-- **The block of an untreated component of a term of `𝐑ϱ` is in local form on the layers** if
its block in the term of `ϱ` is (`ROperationData.isLocalOn_rHaarBlock`); the weight of the
orientations changes neither the fields nor the data. -/
theorem isLocalOn_rCoreMeanHaarBlockOn {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    {Y : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.largeComponents}
    (hY : Y.1 ∉ p.2.2.choice.treated)
    {B : (F p.1).HaarBlock ⟨Y.1, (Label.mem_largeComponents_rLabel
      (hLR := C.lt_L_mul_R_of_le_L hL n)).1 Y.2 |>.1⟩ κ bond}
    (hb : ∀ k, (bond k).1 < n) (hB : B.IsLocalOn ((ϱ.term p.1).label.componentLayerBonds Y.1)) :
    (rCoreMeanHaarBlockOn p hY B hb).IsLocalOn
      (((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.componentLayerBonds Y.1) :=
  ((D p.1).isLocalOn_rHaarBlock hL 𝔫 p.2.1.extend s c 𝔱 hY hb hB).mulIntegrand _ _

/-- **The block of a component of a term of `𝐑ϱ` which the operation builds from blocks in local
form is in local form** (`rCoreMeanComponentHaarBlockOn`): the block of an untreated component by
`isLocalOn_rCoreMeanHaarBlockOn`, the empty block of a treated one trivially. -/
theorem isLocalOn_rCoreMeanComponentHaarBlockOn (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    (b : ∀ Y, (F p.1).HaarBlock Y ((ϱ.term p.1).label.componentHaarBonds Y.1) fun k ↦ k.1)
    (hb : ∀ Y, (b Y).IsLocalOn ((ϱ.term p.1).label.componentLayerBonds Y.1))
    (Y : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.largeComponents) :
    (rCoreMeanComponentHaarBlockOn p b Y).IsLocalOn
      (((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.componentLayerBonds Y.1) := by
  unfold rCoreMeanComponentHaarBlockOn
  split_ifs with hYt
  · have hW : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.componentHaarBonds Y.1 = ∅ :=
      Label.componentHaarBonds_rLabel_of_mem_treated _ (C.lt_L_mul_R_of_le_L hL n) hYt
    have := Finset.isEmpty_coe_sort.2 hW
    exact HaarBlock.isLocalOn_empty _
  · exact (isLocalOn_rCoreMeanHaarBlockOn p hYt _ (hb _)).comap _ _ _

/-- **The operation keeps the blocks of the components in local form** (Core, `def:r-operation`,
`thm:r-operation`(v), `lem:stage-coordinates`; `isLocalOn_rCoreMeanComponentHaarBlockOn`). -/
theorem hasLocalComponentHaarBlocks_rCoreMeanFormOn
    (h : ∀ i : J, (F i).HasLocalComponentHaarBlocks) (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).HasLocalComponentHaarBlocks := fun Y ↦ by
  choose B hB using h p.1
  exact ⟨_, isLocalOn_rCoreMeanComponentHaarBlockOn p B hB Y⟩

end Operation

end Density

end WilsonLoop

end CoreLean
