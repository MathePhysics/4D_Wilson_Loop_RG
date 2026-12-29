module

public import CoreLean.WilsonLoop.Core.DensityAxialBackground
public import CoreLean.WilsonLoop.Core.ROperationDensity
public import CoreLean.WilsonLoop.Core.ROperationOrder
public import CoreLean.WilsonLoop.Core.TermConstruction

/-!
# The terms of `𝐑ϱ` with their new labels, data and backgrounds — `thm:r-operation`(i)

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(iv))
maps a density `ϱ` of the order `n` to `𝐑ϱ = ∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`, which
`Density.rOperation` forms as an expansion into labelled terms, one for each term `τ_t` and each
choice `ρ` of the small and old components `𝒳` and of their subset `𝒳₁` of the first class.  By
`thm:r-operation`(i) "the terms are indexed by the terms `τ_{t,𝒳}` … and by the sets `𝒳₁ ⊂ 𝒳`
…, and their labels, data, and backgrounds are the new ones", in the sense of the text after
`lem:r-integrals`: "The new data is that of the old label on the bonds with no end in `𝒵`, and the
field `V_n` on the bonds of `T^{(n)}` with an end in `𝒵`, and the new background `U_n` is the
minimal configuration for the new data."  This file lifts the parts of `𝐑ϱ` to terms of a density
(`CoreTerm`) with these labels, data and backgrounds, and with the formation of the new label by
the operation (`def:history`(iii)).

## Main definitions

* `Label.RChoice.newData ρ V V_n`: the new data of an operation, `V` off the bonds of `T^{(n)}` with
  an end in `𝒵` and the field `V_n` on these bonds (`Data.piecewise`).
* `CoreTerm.rOperationBase`: the projection of the fields of a part of `𝐑` on `τ_t` to the fields
  of `τ_t` (`Label.rComponentsTermBase`), at which the old state is read; it is quasi measure
  preserving (`CoreTerm.quasiMeasurePreserving_rOperationBase`,
  `Label.quasiMeasurePreserving_rComponentsTermBase`), and off the bonds with an end in the boxes
  the block field of the part is that of `τ_t` at it
  (`CoreTerm.toBlock_rOperationTerm_of_forall_notMem`).
* `CoreTerm.rOperationCoreTerm`: the part `ρ` of `𝐑` on `τ_t` as a `CoreTerm`: the labelled term
  `CoreTerm.rOperationTerm`, the new data at the old data of the base point and the block field,
  the background of the new label at the new data (`Label.background`), the boundary fields of
  the formation at this background, the formation `Formation.operation`, and the history set of
  the base points in the history set of `τ_t` at which `χ_n(Ω_n)` does not vanish.

## Main statements

* `Density.rOperationDensity`: the density with these terms and the couplings of `ϱ`, for given sets
  `Θ` of the components which the operation may treat.
* `CoreTerm.toDensityTerm_rOperationCoreTerm`: the lift forgets to `CoreTerm.rOperationTerm`, by
  `rfl`.
* `CoreTerm.data_eq_toBlock_rOperationCoreTerm`: the clause `IsDensityTerm.data_eq_toBlock` of
  `def:density`(iv) for the new terms, from that of `τ_t`.
* `CoreTerm.hasAxialBackground_rOperationCoreTerm`,
  `CoreTerm.background_rOperationCoreTerm_of_ord_eq_zero`,
  `CoreTerm.boundaryField_rOperationCoreTerm_eq`: the clauses on the background and the boundary
  fields (`HasAxialBackground`, `IsDensityTerm.background_eq_data`,
  `IsDensityTerm.boundaryField_eq`) hold for the new terms with no hypothesis.

## Implementation notes

* **What the lift is not.**  The new terms carry the action, the fluctuation fields and the pending
  variables of `τ_t` at the base point, and all the fields of the part.  The Core's terms of `𝐑ϱ`
  have the action of `thm:r-operation`(ii)–(iv) and, for a component of the second class, the
  pending variables of `𝐓'_n(Y)` (v); the fields of `𝐓'_n(X)` of the first class are integrated
  out.  So the terms here do not satisfy `IsDensityTerm.integrand_eq`, and they are not those of the
  run: these are the terms `DensityTerm.ComponentForm.ROperationData.rCoreTerm` with the first class
  integrated out (`Core/RIntegratedCoreTerm.lean`), whose integrals are computed from the terms
  here (`Density.rOperationMean`, `Core/ROperationMean.lean`).
* **The order of the components.**  The fields of a part follow the order `𝒳.toList` of the
  components (`Label.rComponentsTerm`).  The data, the background and the history set of the new
  terms are functions of the base point and of the block field, which do not depend on it; the
  measures and the complex measures of the parts do not either
  (`Label.toMeasure_rComponentsTerm_eq_toList`, `Label.complexMeasure_rComponentsTerm_eq_toList`).
* **The new background** is that of the new label (`Label.background` of `Label.rLabel ρ`), on its
  set `W⁺`, at the new data: the measurable axial minimiser at the orders `n ≥ 1`, the datum `V₀` at
  the order `0`, where the operation treats no component (`RChoice.one_le_of_mem`).
* **The history set** asks, of the base point, the history of `τ_t` and `χ_n(Ω_n) ≠ 0`: these are
  `def:history`(iii)(a) for the data of `τ_t` with `V_n` the block field.  The clauses
  `IsDensityTerm.hasHistories` and `IsDensityTerm.ae_history` are proved for the terms of the
  run (`Core/RIntegratedHistory.lean`, `Core/RIntegratedCoreTerm.lean`).
* **Comparing with the old term.**  Compare the components of a new term with those of `τ_t`
  through `state_rOperationCoreTerm`, `data_rOperationCoreTerm`, `fluct_rOperationCoreTerm` and
  `pending_rOperationCoreTerm`, never by `rfl`: an equation `f (rOperationCoreTerm …) x = f t y`
  with the same head `f` makes the unifier, and the kernel, try `rOperationCoreTerm … =?= t`,
  which unfolds `Label.rComponentsTerm` along `𝒳.toList` and times out.  For the same reason
  `toDensityTerm_rOperationCoreTerm` is not a `simp` lemma.
* **The isometries** `r` are parameters, one per term and component, as in `Density.rOperation`
  (ledger #626); the state of the new terms does not read them.  The Core's mean over them, `𝔼_r`
  of `def:r-operation`, is `Density.rOperationMean` (`Core/ROperationMean.lean`).

## References

* Core, `def:r-operation`, `lem:r-integrals` and the text after it (the new label, data and
  background), `thm:r-operation`(i), `def:history`(iii), `def:density`(i), (iv).
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

universe u

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The new data of an operation -/

namespace Label.RChoice

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} (ρ : ℓ.RChoice)

/-- **The new data of an operation** (Core, the text after `lem:r-integrals`): "that of the old
label on the bonds with no end in `𝒵`, and the field `V_n` on the bonds of `T^{(n)}` with an end in
`𝒵`", for the old data `V` and a gauge field `V_n` of `T^{(n)}`: the data `V` pieced together on
the layer `n` with `V_n` on the bonds `C.bondsMeeting n _ ρ.region` (`Data.piecewise`).  On the
layers `j < n` the bonds with an end in `𝒵` keep the old data, on which the Core is silent: they
are not layer bonds of the new label (`𝒵 ⊂ Ω'_{j+1}`), which does not read them. -/
def newData (V : Data G C.toScales) (Vn : GField G (C.cellNum n)) : Data G C.toScales :=
  Data.piecewise (fun j hj ↦ if j = n then C.bondsMeeting j hj ρ.region else ∅)
    (Function.update V n Vn) V

variable {ρ} {V : Data G C.toScales} {Vn : GField G (C.cellNum n)} {μ : Fin 4}
  {y : Site (C.cellNum n)}

/-- On the bonds of `T^{(n)}` with an end in `𝒵`, the new data are the field `V_n`. -/
@[simp]
theorem newData_self_of_mem (h : (μ, y) ∈ C.bondsMeeting n ℓ.ord_le ρ.region) :
    ρ.newData V Vn n μ y = Vn μ y := by
  rw [newData, Data.piecewise_apply_of_mem ℓ.ord_le (by simpa using h), Function.update_self]

/-- On the bonds of `T^{(n)}` in a treated component, the new data are the field `V_n`. -/
theorem newData_self_of_mem_bondsWithin {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
    ρ.newData V Vn n b.1 b.2 = Vn b.1 b.2 :=
  newData_self_of_mem (Scales.mem_bondsMeeting.2
    (.inl (unionSites_subset_region ρ hX (Scales.mem_bondsWithin.1 hb).1)))

/-- On the bonds of `T^{(n)}` with no end in `𝒵`, the new data are the old ones. -/
@[simp]
theorem newData_self_of_notMem (h : (μ, y) ∉ C.bondsMeeting n ℓ.ord_le ρ.region) :
    ρ.newData V Vn n μ y = V n μ y := by
  rw [newData, Data.piecewise_apply_of_notMem ℓ.ord_le (by simpa using h)]

/-- On the layers other than `n`, the new data are the old ones. -/
@[simp]
theorem newData_of_ne {j : ℕ} (hj : j ≠ n) : ρ.newData V Vn j = V j := by
  funext μ y
  by_cases hjk : j ≤ C.k
  · rw [newData, Data.piecewise_apply_of_notMem hjk (by simp [hj])]
  · rw [newData, Data.piecewise_apply_of_not_le _ _ hjk]

/-- On the layer `n`, the new data are the old datum `V_n` glued with the field `V_n` on the bonds
with an end in `𝒵`. -/
theorem newData_self :
    ρ.newData V Vn n = GField.glue (C.bondsMeeting n ℓ.ord_le ρ.region)
      (GField.restrict (C.bondsMeeting n ℓ.ord_le ρ.region) Vn) (V n) := by
  funext μ y
  by_cases h : (μ, y) ∈ C.bondsMeeting n ℓ.ord_le ρ.region
  · rw [newData_self_of_mem h, GField.glue_of_mem h, GField.restrict_apply]
  · rw [newData_self_of_notMem h, GField.glue_of_notMem h]

/-- The new datum of the layer `n` is the field `V_n`, if this agrees with the old datum on the
bonds with no end in `𝒵`. -/
theorem newData_self_eq
    (h : ∀ b ∉ C.bondsMeeting n ℓ.ord_le ρ.region, V n b.1 b.2 = Vn b.1 b.2) :
    ρ.newData V Vn n = Vn := by
  funext μ y
  by_cases hb : (μ, y) ∈ C.bondsMeeting n ℓ.ord_le ρ.region
  · exact newData_self_of_mem hb
  · exact (newData_self_of_notMem hb).trans (h _ hb)

end Label.RChoice

/-- **The new data are a measurable function of the old data and of the field `V_n`**
(`Measurable.data_piecewise`). -/
@[fun_prop]
theorem _root_.Measurable.rChoice_newData {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {G : GaugeGroup N} (ρ : ℓ.RChoice) {α : Type*} [MeasurableSpace α] {f : α → Data G C.toScales}
    {g : α → GField G (C.cellNum n)} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ ρ.newData (f a) (g a) :=
  (measurable_update'.comp (hf.prodMk hg)).data_piecewise hf

/-! ### The base point of a part -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  (P : ROperationParams) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **The projection of the fields of a part of `Π_{X ∈ l} 𝐑_X` to the fields of the base term is
quasi measure preserving** (Core, `def:box-weight`(iv), `def:r-operation`(iii)): each `𝐑_X` takes
the measure `τ ⊗ κ(π ·)` of its pairs, whose first projection carries `τ`-null sets to null sets
(`Measure.quasiMeasurePreserving_fst_compProd`).  So what holds for almost every field of the base
term holds at the base point of almost every field of the part. -/
theorem quasiMeasurePreserving_rComponentsTermBase (l : List (Finset (C.pi n ℓ.ord_le).Idx))
    (𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (t : ExpansionTerm.{u} (GField G (C.cellNum n))) :
    QuasiMeasurePreserving (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ t)
      (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).measure t.measure := by
  induction l with
  | nil => exact QuasiMeasurePreserving.id _
  | cons X l ih => exact ih.comp Measure.quasiMeasurePreserving_fst_compProd

end Label

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)
  (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **The base point of a field of a part of `𝐑` on a term** (Core, `def:r-operation`(iii), (iv)):
a field of the part `ρ` of `Π_{X ∈ 𝒳} 𝐑_X τ_{t,𝒳}` is a field of `τ_t` with values on the box of
each treated component (`Label.rComponentsTerm`); the base point forgets the values on the boxes
(`Label.rComponentsTermBase`).  The state of `τ_t` is read at it. -/
def rOperationBase (ρ : t.label.RChoice) : (t.rOperationTerm P hL 𝔫 r s ρ).Field → t.Field :=
  t.label.rComponentsTermBase P 𝔫 r s ρ.treated.toList ρ.first
    (t.rDecompositionTerm P hL 𝔫 r s ρ.treatable ρ.treated).toExpansionTerm

/-- The base point is a measurable function of the fields of the part. -/
@[fun_prop]
theorem measurable_rOperationBase (ρ : t.label.RChoice) :
    Measurable (t.rOperationBase P hL 𝔫 r s ρ) :=
  t.label.measurable_rComponentsTermBase ..

/-- **The base point of a field of a part of `𝐑` is quasi measure preserving** to the fields of
`τ_t` (`Label.quasiMeasurePreserving_rComponentsTermBase`): the term `τ_{t,𝒳}` has the measure of
`τ_t`, its density multiplied by the factors of `def:r-operation`(ii). -/
theorem quasiMeasurePreserving_rOperationBase (ρ : t.label.RChoice) :
    QuasiMeasurePreserving (t.rOperationBase P hL 𝔫 r s ρ)
      (t.rOperationTerm P hL 𝔫 r s ρ).measure t.measure :=
  t.label.quasiMeasurePreserving_rComponentsTermBase P 𝔫 r s _ _ _

variable {t P hL 𝔫 r s} in
/-- **Off the bonds with an end in the boxes, the block field of a part of `𝐑` is that of `τ_t` at
the base point** (Core, `def:box-weight`(iv), `def:r-operation`(iii)): each `𝐑_X` resamples the
field on the bonds with an end in its box `Λ_X` only.  No hypothesis on the choice. -/
theorem toBlock_rOperationTerm_of_forall_notMem {ρ : t.label.RChoice}
    (x : (t.rOperationTerm P hL 𝔫 r s ρ).Field) {μ : Fin 4} {y : Site (C.cellNum n)}
    (h : ∀ X ∈ ρ.treated, (μ, y) ∉ t.label.treatedBoxBonds P X) :
    (t.rOperationTerm P hL 𝔫 r s ρ).toBlock x μ y =
      t.toBlock (t.rOperationBase P hL 𝔫 r s ρ x) μ y :=
  t.label.toBlock_rComponentsTerm_of_notMem _ _ x fun X hX ↦ h X (mem_toList.1 hX)

variable {t P hL 𝔫 r s} in
/-- **Off the bonds with an end in `𝒵`, the block field of a part of `𝐑` is that of `τ_t` at the
base point** (Core, `def:box-weight`(iv), `def:r-operation`(iii)), for a choice which treats small
and old components: each `𝐑_X` resamples the field on the bonds with an end in its box
`Λ_X ⊂ X ⊂ 𝒵` only. -/
theorem toBlock_rOperationTerm_of_notMem {ρ : t.label.RChoice}
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (x : (t.rOperationTerm P hL 𝔫 r s ρ).Field)
    {μ : Fin 4} {y : Site (C.cellNum n)} (h : (μ, y) ∉ C.bondsMeeting n t.label.ord_le ρ.region) :
    (t.rOperationTerm P hL 𝔫 r s ρ).toBlock x μ y =
      t.toBlock (t.rOperationBase P hL 𝔫 r s ρ x) μ y :=
  toBlock_rOperationTerm_of_forall_notMem x fun X hX hb ↦
    h ((hρ X hX).treatedBoxBonds_subset_bondsMeeting_region hX hb)

/-! ### The lift -/

variable [NeZero N] (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The part `ρ` of `𝐑` on a term `τ_t`, with its new label, data and background** (Core,
`thm:r-operation`(i), with the new label, data and background of the text after `lem:r-integrals`
and the formation of `def:history`(iii)): the labelled term `rOperationTerm` (the part of
`Π_{X ∈ 𝒳} 𝐑_X τ_{t,𝒳}` with the new label `Label.rLabel ρ`), with

* the new data (`Label.RChoice.newData`) of the data of `τ_t` at the base point and of the block
  field of the part;
* the background of the new label at the new data (`Label.background`, with the numbers
  `c.cubeTest` and the transport rule `𝔱`), and the boundary fields of the new formation at it;
* the formation of the new label by the operation from that of `τ_t`, and the history set of the
  fields whose base point lies in the history set of `τ_t` with `χ_n(Ω_n) ≠ 0` there
  (`def:history`(iii)(a));
* the action, the fluctuation fields and the pending variables of `τ_t` at the base point.

The action is not the Core's: its terms of `𝐑ϱ` have the action of `thm:r-operation`(ii)–(iv)
and the pending variables of (v).  This term is the layer (i) and is not a term of a density in the
sense of `IsDensityTerm` (see the module docstring).  It is meant for the choices which treat small
and old components; at the other choices its value is junk. -/
def rOperationCoreTerm (ρ : t.label.RChoice) : CoreTerm C G n :=
  let T := t.rOperationTerm P hL 𝔫 r s ρ
  let base := t.rOperationBase P hL 𝔫 r s ρ
  let hbase := t.measurable_rOperationBase P hL 𝔫 r s ρ
  let data : T.Field → Data G C.toScales := fun x ↦ ρ.newData (t.data (base x)) (T.toBlock x)
  have hdata : Measurable data :=
    (t.measurable_data.comp hbase).rChoice_newData ρ T.measurable_toBlock
  CoreTerm.ofComponents T t.Pending t.action data
    (fun x ↦ T.label.background c.cubeTest 𝔱 (data x)) (fun x ↦ t.fluct (base x))
    (fun x ↦ t.pending (base x))
    (fun x ↦ (t.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryFields
      c.boundaryParams (T.label.backgroundField c.cubeTest 𝔱 (data x)))
    hdata ((T.label.measurable_background _ _).comp hdata) (t.measurable_fluct.comp hbase)
    (t.measurable_pending.comp hbase)
    ((Label.Formation.measurable_boundaryFields _).comp
      ((T.label.measurable_backgroundField _ _).comp hdata))
    (t.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n))
    (base ⁻¹' (t.history ∩ {y | t.testFunction c y ≠ 0}))
    (hbase (t.measurableSet_history.inter
      (t.measurable_testFunction c (measurableSet_singleton 0).compl)))

variable (ρ : t.label.RChoice)

/-- The labelled term of a new term.  Not a `simp` lemma: rewriting with it changes the type of
the fields, `Field`, under the dependent projections (`state`, `measure`), which then cannot be
closed by `simp`; use it with `rw`. -/
theorem toDensityTerm_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toDensityTerm = t.rOperationTerm P hL 𝔫 r s ρ :=
  rfl

theorem toExpansionTerm_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toExpansionTerm =
      (t.rOperationTerm P hL 𝔫 r s ρ).toExpansionTerm :=
  rfl

/-- The label of a new term is the new label.  It is proved through `toDensityTerm_` rather than by
`rfl`, so that `simp` uses it as a rewrite and not as a `dsimp` lemma: as a `dsimp` lemma it would
also rewrite the label inside the types of the components of the state (`SupportField G
label.supportPlus`) and leave goals whose two sides print the same. -/
@[simp]
theorem label_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).label = Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n) :=
  (congrArg DensityTerm.label (t.toDensityTerm_rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ)).trans
    (t.label_rOperationTerm P hL 𝔫 r s ρ)

@[simp]
theorem innerBonds_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).innerBonds =
      (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).innerBonds :=
  congrArg Label.innerBonds (t.label_rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ)

@[simp]
theorem toBlock_rOperationCoreTerm (x : (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).Field) :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toBlock x = (t.rOperationTerm P hL 𝔫 r s ρ).toBlock x :=
  rfl

@[simp]
theorem integrand_rOperationCoreTerm (x : (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).Field) :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).integrand x =
      (t.rOperationTerm P hL 𝔫 r s ρ).integrand x :=
  rfl

@[simp]
theorem action_rOperationCoreTerm : (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).action = t.action :=
  rfl

@[simp]
theorem formation_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).formation =
      t.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n) :=
  rfl

@[simp]
theorem history_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).history =
      t.rOperationBase P hL 𝔫 r s ρ ⁻¹' (t.history ∩ {y | t.testFunction c y ≠ 0}) :=
  rfl

variable {t P hL 𝔫 r s c 𝔱 ρ} in
/-- A field lies in the history set of a new term iff its base point lies in the history set of
`τ_t` and `χ_n(Ω_n)` does not vanish there. -/
theorem mem_history_rOperationCoreTerm {x : (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).Field} :
    x ∈ (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).history ↔
      t.rOperationBase P hL 𝔫 r s ρ x ∈ t.history ∧
        t.testFunction c (t.rOperationBase P hL 𝔫 r s ρ x) ≠ 0 := by
  rw [history_rOperationCoreTerm]
  rfl

variable (x : (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).Field)

/-- The data of a new term are the new data of the old data at the base point and of the block
field. -/
@[simp]
theorem data_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).data x =
      ρ.newData (t.data (t.rOperationBase P hL 𝔫 r s ρ x))
        ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toBlock x) :=
  rfl

/-- The background of a new term is the background of the new label at the new data. -/
@[simp]
theorem background_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).background x =
      (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).background c.cubeTest 𝔱
        ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).data x) :=
  rfl

/-- The state of a new term: the new data, the background of the new label at them, the
fluctuation fields and the pending variables of `τ_t` at the base point, and the boundary fields of
the new formation at the background. -/
theorem state_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).state x =
      ⟨(t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).data x,
        (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).background x,
        t.fluct (t.rOperationBase P hL 𝔫 r s ρ x), t.pending (t.rOperationBase P hL 𝔫 r s ρ x),
        (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).boundaryField x⟩ :=
  rfl

/-- The fluctuation fields of a new term are those of `τ_t` at the base point. -/
@[simp]
theorem fluct_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).fluct x =
      t.fluct (t.rOperationBase P hL 𝔫 r s ρ x) := by
  rw [fluct_apply, state_rOperationCoreTerm]

/-- The pending variables of a new term are those of `τ_t` at the base point. -/
@[simp]
theorem pending_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).pending x =
      t.pending (t.rOperationBase P hL 𝔫 r s ρ x) := by
  rw [pending_apply, state_rOperationCoreTerm]

/-- The background of a new term on the torus is the background of the new label on the torus at
the new data. -/
theorem backgroundField_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).backgroundField x =
      (Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).backgroundField c.cubeTest 𝔱
        ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).data x) :=
  rfl

/-- **The boundary fields of a new term are those of its formation at its background** (Core,
`def:other-terms`(ii), the clause `IsDensityTerm.boundaryField_eq`), with no hypothesis. -/
theorem boundaryField_rOperationCoreTerm_eq :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).boundaryField x =
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).formation.boundaryFields c.boundaryParams
        ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).backgroundField x) :=
  rfl

/-- **The background of a new term is the background of its label at its data** (Core,
`thm:r-operation`(i), "the new background `U_n` is the minimal configuration for the new data", with
`lem:axial-representative`): `HasAxialBackground`, with no hypothesis. -/
theorem hasAxialBackground_rOperationCoreTerm :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).HasAxialBackground c 𝔱 :=
  fun _ _ ↦ rfl

/-- **At the order `0` the background of a new term is the datum `V₀`** (the clause
`IsDensityTerm.background_eq_data`), with no hypothesis. -/
theorem background_rOperationCoreTerm_of_ord_eq_zero (hn : n = 0) :
    (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).background x =
      SupportField.restrict _ ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).data x).background :=
  Label.background_of_ord_eq_zero _ _ hn _

variable {t P hL 𝔫 r s c 𝔱 ρ}

/-- **The new datum `V_n` on the bonds with an end in the new `Ω_n` is the block field** (Core,
`def:density`(iv) for the terms of `𝐑ϱ`, the clause `IsDensityTerm.data_eq_toBlock`), for a choice
which treats small and old components and a term whose datum `V_n` on the bonds with an end in
`Ω_n` is its block field.  On the bonds with an end in `𝒵` the new data are the block field by
definition (`Label.RChoice.newData`); on the others, which have an end in the old `Ω_n`
(`Label.rLabel_innerBonds`), they are the old data at the base point, the old block field there,
and the operation does not change the block field off `𝒵` (`toBlock_rOperationTerm_of_notMem`). -/
theorem data_eq_toBlock_rOperationCoreTerm (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (ht : ∀ x, ∀ b ∈ t.innerBonds, t.data x n b.1 b.2 = t.toBlock x b.1 b.2) :
    ∀ x, ∀ b ∈ (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).innerBonds,
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).data x n b.1 b.2 =
        (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toBlock x b.1 b.2 := by
  rintro x ⟨μ, y⟩ hb
  rw [data_rOperationCoreTerm]
  by_cases hZ : (μ, y) ∈ C.bondsMeeting n t.label.ord_le ρ.region
  · exact Label.RChoice.newData_self_of_mem hZ
  · have hΩ : (μ, y) ∈ t.innerBonds := by
      have hb' : (μ, y) ∈ (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).innerBonds := hb
      rw [Label.rLabel_innerBonds] at hb'
      exact (mem_union.1 hb').resolve_right hZ
    rw [Label.RChoice.newData_self_of_notMem hZ, ht _ _ hΩ]
    exact (toBlock_rOperationTerm_of_notMem hρ x hZ).symm

/-- **`def:density`(iv) for the terms of `𝐑ϱ`, from a term of a density**: the clause
`IsDensityTerm.data_eq_toBlock` of the new terms (`data_eq_toBlock_rOperationCoreTerm`). -/
theorem IsDensityTerm.data_eq_toBlock_rOperationCoreTerm {D : DensityCouplings N C}
    {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    ∀ x, ∀ b ∈ (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).innerBonds,
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).data x n b.1 b.2 =
        (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toBlock x b.1 b.2 :=
  CoreTerm.data_eq_toBlock_rOperationCoreTerm hρ ht.data_eq_toBlock

end CoreTerm

/-! ### The lift of `𝐑ϱ` -/

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  (ϱ : Density C G n) (P : ROperationParams) (Θ : ϱ.ComponentSets) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : (i : ϱ.Index) → Finset (C.pi n (ϱ.term i).label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The terms of `𝐑ϱ` with their new labels, data and backgrounds** (Core, `thm:r-operation`(i)):
the terms are indexed by the terms `τ_t` of `ϱ` and the choices `ρ` of a set `𝒳 ⊆ Θ t` of small and old
components and of its subset `𝒳₁` of the first class (`Label.SmallOldChoice`), and the term
`(t, ρ)` is `CoreTerm.rOperationCoreTerm`; the couplings are those of `ϱ`
(`thm:r-operation`(ii) for the regular families and the coefficients).  It forgets to the
expansion `Density.rOperation` (`toDensityExpansion_rOperationDensity`), so its measure is `𝐑ϱ`.
Its terms keep the action, the fluctuation fields and the pending variables of `ϱ`, so it is not a
density in the sense of `IsDensity` (`thm:r-operation`(ii)–(v) are not formed here). -/
def rOperationDensity : Density C G n where
  Index := Σ i : ϱ.Index, (ϱ.term i).label.SmallOldChoice P.toOperationParams (Θ i)
  term p := (ϱ.term p.1).rOperationCoreTerm P hL 𝔫 (r p.1) s c 𝔱 p.2.choice
  couplings := ϱ.couplings

@[simp]
theorem rOperationDensity_Index :
    (ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).Index =
      Σ i : ϱ.Index, (ϱ.term i).label.SmallOldChoice P.toOperationParams (Θ i) :=
  rfl

@[simp]
theorem rOperationDensity_term (i : ϱ.Index)
    (ρ : (ϱ.term i).label.SmallOldChoice P.toOperationParams (Θ i)) :
    (ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).term ⟨i, ρ⟩ =
      (ϱ.term i).rOperationCoreTerm P hL 𝔫 (r i) s c 𝔱 ρ.choice :=
  rfl

@[simp]
theorem rOperationDensity_couplings :
    (ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).couplings = ϱ.couplings :=
  rfl

/-- **The lift of `𝐑ϱ` forgets to `𝐑ϱ`** (Core, `thm:r-operation`(i)): its expansion into
labelled terms is `Density.rOperation`. -/
@[simp]
theorem toDensityExpansion_rOperationDensity :
    (ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).toDensityExpansion = ϱ.rOperation P Θ hL 𝔫 r s :=
  rfl

/-- **The measure of the lift is `∑_t ∑_𝒳 (Π_{X ∈ 𝒳} 𝐑_X) τ_{t,𝒳}`** (Core, `def:r-operation`(iv);
`Density.toMeasure_rOperation`). -/
theorem toMeasure_rOperationDensity (hΘ : ∀ i, Θ i ⊆ (ϱ.term i).smallOldComponents P) :
    (ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).toMeasure =
      Measure.sum fun i ↦ (ϱ.term i).rOperationMeasure P hL 𝔫 (r i) s (hΘ i) :=
  ϱ.toMeasure_rOperation P Θ hL 𝔫 r s hΘ

/-- **The lift of `𝐑ϱ` is positive for a positive density** (Core, `lem:r-integrals`;
`Density.isPositive_rOperation`). -/
theorem isPositive_rOperationDensity (hϱ : ϱ.toDensityExpansion.IsPositive) :
    (ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).toDensityExpansion.IsPositive :=
  ϱ.isPositive_rOperation P Θ hL 𝔫 r s hϱ

/-- **The lift of `𝐑ϱ` has the total mass of `ϱ`** (Core, `lem:r-integrals`;
`Density.toMeasure_rOperation_apply_univ`), for a positive density whose terms satisfy the
hypotheses `CoreTerm.IsRIntegralsSetting`.  It rests on `Density.toMeasure_rOperation_apply_univ`,
which is open (ledger #838). -/
theorem toMeasure_rOperationDensity_apply_univ [ConnectedSpace G.carrier]
    (hΘ : ∀ i, Θ i ⊆ (ϱ.term i).smallOldComponents P) {B₃ : ϱ.Index → ℝ}
    (hϱ : ϱ.toDensityExpansion.IsPositive)
    (h : ∀ i, (ϱ.term i).IsRIntegralsSetting P (Θ i) hL 𝔫 (r i) s (B₃ i)) :
    (ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).toMeasure Set.univ = ϱ.toMeasure Set.univ :=
  ϱ.toMeasure_rOperation_apply_univ P Θ hL 𝔫 r s hΘ hϱ h

/-- **The terms of the lift of `𝐑ϱ` have axial backgrounds** (Core, `thm:r-operation`(i): "their
… backgrounds are the new ones"), with no hypothesis. -/
theorem hasAxialBackground_rOperationDensity (p : (ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).Index) :
    ((ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).term p).HasAxialBackground c 𝔱 :=
  (ϱ.term p.1).hasAxialBackground_rOperationCoreTerm P hL 𝔫 (r p.1) s c 𝔱 p.2.choice

variable {ϱ c} in
/-- **`def:density`(iv) for the terms of the lift of `𝐑ϱ`** (Core, `thm:r-operation`(i)): for a
density `ϱ`, the datum `V_n` of every new term on the bonds with an end in its `Ω_n` is its block
field (`CoreTerm.data_eq_toBlock_rOperationCoreTerm`). -/
theorem IsDensity.data_eq_toBlock_rOperationDensity {S : DensitySpaces N C} (hϱ : ϱ.IsDensity c S)
    (p : (ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).Index) :
    ∀ x, ∀ b ∈ ((ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).term p).innerBonds,
      ((ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).term p).data x n b.1 b.2 =
        ((ϱ.rOperationDensity P Θ hL 𝔫 r s c 𝔱).term p).toBlock x b.1 b.2 :=
  (hϱ.term p.1).data_eq_toBlock_rOperationCoreTerm p.2.treatsSmallOld

end Density

end WilsonLoop

end CoreLean
