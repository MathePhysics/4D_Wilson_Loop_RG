module

public import CoreLean.WilsonLoop.Core.ComponentIntegral
public import CoreLean.WilsonLoop.Core.ComponentLocality
public import CoreLean.WilsonLoop.Core.StageLocality
public import CoreLean.WilsonLoop.Core.StepHaarBlock

/-!
# The data of a component as a function of the old fields near it

The stages of the operation on a small and old component `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`) read the data of the label on
the bonds `𝖣_X` within `X` only (`Label.dataBonds`, `Core/StageLocality.lean`), and the Core fixes
"the fields of the term other than `V^{(m)}_j` on `𝖻(D_j)`".  This file shows that these data are
a measurable function of the old fields near `X` (`DensityTerm.ComponentForm.NearFields`): the
Haar distributed field on the bonds which meet `X`, and the fields `φ_X` of `X`.

* At a bond of a scale `j < n` the datum reads the fields of the components which the bond meets
  only (`DensityTerm.ComponentForm.ComponentLocal`), and a bond within `X` meets no other component
  (`DensityTerm.ComponentForm.agreeAt_of_notMem_otherComponentBonds`).
* At the scale `n` the datum is the block field (`DensityTerm.ComponentForm.StateLocal.data_self`):
  on a Haar distributed bond within `X` the Haar field, which is near `X` since no Haar distributed
  bond has an end in the box of `X` (`Label.IsSmallOld.disjoint_treatedBoxBonds_haarBonds`), and on
  the other bonds of `X` a function of `φ_X` (`DensityTerm.ComponentForm.rest_congr`).

The function is the data at the field which has the given near fields and fixed values `x₀` of the
others (`DensityTerm.ComponentForm.nearData`).

A Haar block of `X` (`DensityTerm.ComponentForm.HaarBlock`: the data `V_j` on `𝖻(D_j)`, Haar
distributed under `τ_X`) splits the fields `φ_X` into its coordinates and a rest.  The stages
integrate the coordinates and keep the rest.  On a set `R` of bonds on which the data, off the bonds
of the block, do not read its coordinates (`HaarBlock.IsLocalOn`), the data are the coordinates on
the bonds of the block and a measurable function `HaarBlock.localData` of the Haar field near `X`
and of the rest elsewhere: this function, with any fixed values on the bonds of the block, is the
data `V₀` of the composite of the stages, as a function of its parameters.

## Main definitions

* `CoreLean.WilsonLoop.Label.otherComponentBonds`: the bonds which meet the other components.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.ofNearFields`: the field with given old fields
  near `X` and the other fields of a field `x₀`.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.nearData`: its data.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock.IsLocalOn`: off its bonds, the data on
  `R` do not read the coordinates of a block.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock.localData`: the data at a Haar field
  near `X`, a rest of the block, and fixed values of its coordinates.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock.localParam`: the Haar field near `X`
  and the rest of a block at a field of the term, the parameters of the local data.

## Main statements

* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.eqOn_data_of_nearFields_eq`: on `𝖣_X` the data
  read the fields near `X` only.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.measurable_nearData`: `nearData` is measurable.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.data_eqOn_nearData`: on `𝖣_X` the data of every
  field are `nearData` of its near fields.
* `HaarBlock.isLocalOn_empty`, `HaarBlock.IsLocalOn.reindex`, `HaarBlock.IsLocalOn.comap`,
  `HaarBlock.IsLocalOn.mulIntegrand`: the operations on blocks keep the local form.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock.IsLocalOn.data_eqOn_localData`: the
  factorisation of the data on `R` off the bonds of a block in local form.

## References

* Core, `def:density`(iv), `def:component-measure`, `lem:stage-coordinates`, the remark after
  `def:preparatory-tests` ("the coordinates … are functions of the fields of the component").
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The bonds of the other components -/

/-- **The bonds of the other components** at the scale `j`: the bonds of `T^{(j)}` which meet the
rest `Z_n ∖ X` of `Z_n`.  Off them the fields of a component `X` determine the outer variables and
the data (Core, `def:density`(iv);
`DensityTerm.ComponentForm.agreeAt_of_notMem_otherComponentBonds`). -/
def Label.otherComponentBonds (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) (j : ℕ)
    (hj : j ≤ C.k) : Set (Fin 4 × Site (C.cellNum j)) :=
  C.bondsMeeting j hj (ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X)

namespace DensityTerm.ComponentForm

/-! ### The data near a component -/

section NearFields

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {X : t.label.largeComponents} {x y : t.Field}

/-- **Two fields with the same fields of `X` agree at every bond which meets no other component**
(Core, `def:density`(iv)). -/
theorem agreeAt_of_notMem_otherComponentBonds (h : (f.split x).2 X = (f.split y).2 X) {j : ℕ}
    {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∉ t.label.otherComponentBonds X j hj) :
    f.AgreeAt x y hj b := fun Y hbY ↦ by
  obtain rfl | hXY := eq_or_ne Y X
  · exact h
  refine absurd (Scales.bondsMeeting_mono (fun z hz ↦ mem_sdiff.2
    ⟨Label.unionSites_subset_Z_of_mem_largeComponents Y.2 hz, fun hzX ↦ ?_⟩) hbY) hb
  exact disjoint_left.1 (Cubes.disjoint_of_mem_touchComponents Y.2 X.2 (Subtype.coe_ne_coe.2 hXY))
    (CubeGrid.mem_unionSites.1 hz) (CubeGrid.mem_unionSites.1 hzX)

/-- **The data of a term on the bonds `𝖣_X` read the fields near `X` only** (Core,
`def:density`(iv), the remark after `def:preparatory-tests`): on the layers below `n` this is the
locality component by component, a bond within `X` meeting no other component; on the layer `n` the
datum is the block field, a function of the fields of `X` off the Haar distributed bonds. -/
theorem eqOn_data_of_nearFields_eq (hf : f.StateLocal) (hf' : f.ComponentLocal)
    (hX : t.label.IsSmallOld P.toOperationParams X) (h : f.nearFields P X x = f.nearFields P X y) :
    Set.EqOn (t.data x).toBond (t.data y).toBond (t.label.dataBonds X) := by
  rintro ⟨j, b⟩ hbD
  obtain ⟨hj, hjn, hb⟩ :=
    Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 (Label.dataBonds_subset_bondsUpTo hbD)
  have hXe : (f.split x).2 X = (f.split y).2 X := congrArg Prod.snd h
  rcases hjn.eq_or_lt with rfl | hjn
  · change t.data x j b.1 b.2 = t.data y j b.1 b.2
    rw [hf.data_self, hf.data_self]
    have hbX : b ∈ t.label.regionBonds X := Scales.bondsWithin_subset_bondsMeeting _ hb
    by_cases hbh : b ∈ t.label.haarBonds
    · have hbn : b ∈ t.label.nearHaarBonds P X := Label.mem_nearHaarBonds.2
        ⟨Label.mem_offBoxBonds.2 ⟨hbX, fun hbB ↦
          disjoint_left.1 hX.disjoint_treatedBoxBonds_haarBonds hbB hbh⟩, hbh⟩
      rw [f.toBlock_eq, f.toBlock_eq, GField.glue_of_mem hbh, GField.glue_of_mem hbh]
      exact congrFun (congrArg Prod.fst h) ⟨b, hbn⟩
    · exact f.toBlock_eq_of_mem_componentBonds X hXe (Label.mem_componentBonds.2 ⟨hbX, hbh⟩)
  · refine hf'.data_eq x y j hjn b (Label.dataBonds_subset_termDataBonds hbD)
      (agreeAt_of_notMem_otherComponentBonds hXe fun hbZ ↦ ?_)
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    exact (Scales.mem_bondsMeeting.1 hbZ).elim (fun h ↦ (mem_sdiff.1 h).2 h₁)
      fun h ↦ (mem_sdiff.1 h).2 h₂

variable (f P X) in
/-- **A measurable field of the term with given fields near `X`**: the other fields are those of a
field `x₀`. -/
def ofNearFields (x₀ : t.Field) (φ : f.NearFields P X) : t.Field :=
  open Classical in
  f.fibrePoint (Function.update (f.split x₀).2 X φ.2) fun b ↦
    if hb : b.1 ∈ t.label.nearHaarBonds P X then φ.1 ⟨b.1, hb⟩ else (f.split x₀).1 b

@[simp]
theorem nearFields_ofNearFields (x₀ : t.Field) (φ : f.NearFields P X) :
    f.nearFields P X (f.ofNearFields P X x₀ φ) = φ := by
  refine Prod.ext (funext fun b ↦ ?_) ?_
  · simp [nearFields, ofNearFields]
  · simp [nearFields, ofNearFields]

@[simp]
theorem split_ofNearFields_snd_self (x₀ : t.Field) (φ : f.NearFields P X) :
    (f.split (f.ofNearFields P X x₀ φ)).2 X = φ.2 := by
  rw [ofNearFields, split_fibrePoint]
  exact Function.update_self ..

theorem split_ofNearFields_snd_of_ne (x₀ : t.Field) (φ : f.NearFields P X)
    {Y : t.label.largeComponents} (hY : Y ≠ X) :
    (f.split (f.ofNearFields P X x₀ φ)).2 Y = (f.split x₀).2 Y := by
  rw [ofNearFields, split_fibrePoint]
  exact Function.update_of_ne hY ..

/-- The Haar field of `ofNearFields` reads the near Haar field only. -/
theorem split_ofNearFields_fst_congr (x₀ : t.Field) {φ ψ : f.NearFields P X} (h : φ.1 = ψ.1) :
    (f.split (f.ofNearFields P X x₀ φ)).1 = (f.split (f.ofNearFields P X x₀ ψ)).1 := by
  simp only [ofNearFields, split_fibrePoint, h]

@[fun_prop]
theorem measurable_ofNearFields (x₀ : t.Field) : Measurable (f.ofNearFields P X x₀) := by
  classical
  have h : Measurable fun (φ : f.NearFields P X) (b : t.haarBonds) ↦
      if hb : b.1 ∈ t.label.nearHaarBonds P X then φ.1 ⟨b.1, hb⟩ else (f.split x₀).1 b := by
    refine measurable_pi_iff.2 fun b ↦ ?_
    split_ifs
    exacts [(measurable_pi_apply _).comp measurable_fst, measurable_const]
  exact f.measurable_fibrePoint.comp (((measurable_update _).comp measurable_snd).prodMk h)

variable (f P X) in
/-- **The data of a component at given old fields near it**: the data of the label at the field
`ofNearFields`. -/
def nearData (x₀ : t.Field) (φ : f.NearFields P X) : Data G C.toScales :=
  t.data (f.ofNearFields P X x₀ φ)

variable (f P X) in
/-- **The data `nearData` are a measurable function of the near fields.** -/
@[fun_prop]
theorem measurable_nearData (x₀ : t.Field) : Measurable (f.nearData P X x₀) :=
  t.measurable_data.comp (measurable_ofNearFields x₀)

/-- **On the bonds `𝖣_X` the data of the label are a function of the old fields near `X`** (Core,
`def:density`(iv), the remark after `def:preparatory-tests`): at every field `x` they are the data
`nearData` of the near fields of `x`, whatever the other fields `x₀`
(`eqOn_data_of_nearFields_eq`). -/
theorem data_eqOn_nearData (hs : f.StateLocal) (hc : f.ComponentLocal)
    (hX : t.label.IsSmallOld P.toOperationParams X) (x₀ x : t.Field) :
    Set.EqOn (t.data x).toBond (f.nearData P X x₀ (f.nearFields P X x)).toBond
      (t.label.dataBonds X) :=
  eqOn_data_of_nearFields_eq hs hc hX (nearFields_ofNearFields x₀ _).symm

end NearFields

/-! ### Blocks in local form -/

namespace HaarBlock

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {X : t.label.largeComponents} {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}
  {R R' : Set C.toScales.Bond}

/-- **A block in local form on a set `R` of bonds** (Core, `lem:stage-coordinates`; the remark after
`def:preparatory-tests`): off the bonds of the block, the data of the label on `R` do not read the
coordinates of the block.  Two fields of the term with the same Haar field, the same fields of the
components other than `X`, and the same rest of the block (`MeasureTheory.Measure.PiFactor.Rest`)
have the same data on `R` off the bonds of the block.

This is the companion of `ExpansionTerm.IsLocalOn` (whose product form is
`ExpansionTerm.isLocalOn_iff`) for the data of a component: the data on `R` are the coordinates of
the block on its bonds and, on the other bonds of `R ⊆ 𝖣_X`, a measurable function of the Haar
field near `X` and of the rest (`HaarBlock.IsLocalOn.data_eqOn_localData`).  The rest holds the
fields of `X` which the stages of an operation do not integrate (Core, `def:component-measure`):
the data of `𝐁₀` which no stage changes, the fields `A'_j`, the field of the scale `h` in
`W_h^{∼1}` and the fields of the order `h` in `Z_h ∩ X`, each with its reference measure. -/
def IsLocalOn (B : f.HaarBlock X κ bond) (R : Set C.toScales.Bond) : Prop :=
  ∀ x y : t.Field, (f.split x).1 = (f.split y).1 →
    (∀ Y, Y ≠ X → (f.split x).2 Y = (f.split y).2 Y) →
      (B.factor.equiv ((f.split x).2 X)).2 = (B.factor.equiv ((f.split y).2 X)).2 →
        Set.EqOn (t.data x).toBond (t.data y).toBond (R \ Set.range bond)

variable {B : f.HaarBlock X κ bond}

theorem IsLocalOn.mono (h : B.IsLocalOn R) (hR : R' ⊆ R) : B.IsLocalOn R' :=
  fun x y h₁ h₂ h₃ ↦ (h x y h₁ h₂ h₃).mono (Set.sdiff_subset_sdiff_left hR)

/-- **A block without bonds is in local form on every set of bonds**: its rest is all of `φ_X`. -/
theorem isLocalOn_empty [IsEmpty κ] (R : Set C.toScales.Bond) :
    (HaarBlock.empty : f.HaarBlock X κ bond).IsLocalOn R := by
  intro x y h₁ h₂ h₃
  have hX : (f.split x).2 X = (f.split y).2 X :=
    (HaarBlock.empty : f.HaarBlock X κ bond).factor.equiv.injective
      (Prod.ext (Subsingleton.elim _ _) h₃)
  obtain rfl : x = y := f.split.injective <| Prod.ext h₁ <| funext fun Y ↦ by
    by_cases hY : Y = X
    · exact hY ▸ hX
    · exact h₂ Y hY
  exact Set.eqOn_refl _ _

/-- A further factor in the integrand keeps the local form of a block. -/
theorem IsLocalOn.mulIntegrand (h : B.IsLocalOn R) (W : t.Field → ℂ) (hW : Measurable W) :
    (B.mulIntegrand W hW).IsLocalOn R :=
  h

/-- **The local form along an equivalence of the indices.** -/
theorem IsLocalOn.reindex (h : B.IsLocalOn R) {κ' : Type} [Fintype κ'] (e : κ ≃ κ') :
    (B.reindex e).IsLocalOn R := by
  intro x y h₁ h₂ h₃
  rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ]
  exact h x y h₁ h₂ h₃

open Classical in
/-- **The local form along an injective map of the indices** (`HaarBlock.comap`): the coordinates
outside the range of `e` join the rest, and the data on their bonds are these coordinates. -/
theorem IsLocalOn.comap (h : B.IsLocalOn R) {κ' : Type} [Fintype κ'] (e : κ' → κ)
    (he : Function.Injective e) {bond' : κ' → C.toScales.Bond} (hb : ∀ k, bond (e k) = bond' k) :
    (B.comap e he hb).IsLocalOn R := by
  intro x y h₁ h₂ h₃
  -- the rest of `B.comap e he hb` is the coordinates of `B` off the range of `e` and its rest
  have h₄ := congrArg Prod.snd h₃
  have h₅ := congrArg Prod.fst h₃
  rintro c ⟨hcR, hc⟩
  by_cases hcb : c ∈ Set.range bond
  · obtain ⟨k, rfl⟩ := hcb
    have hk : ¬∃ k', e k' = k := fun ⟨k', hk'⟩ ↦ hc ⟨k', by rw [← hb, hk']⟩
    rw [B.data_eq, B.data_eq]
    exact congrFun h₅ ⟨k, hk⟩
  · exact h x y h₁ h₂ h₄ ⟨hcR, hcb⟩

variable (P) in
/-- **The local data of a block** at a Haar field `w` near `X` and a rest `r` of the block: the data
of the label at the field with these near Haar field and rest, the values `c₀` of the coordinates of
the block, and the other fields of `x₀` (`ComponentForm.nearData`).  On the bonds of a block in
local form on `R ⊆ 𝖣_X` other than those of the block, these are the data of the label
(`IsLocalOn.data_eqOn_localData`); on the bonds of the block they are `c₀`
(`localData_toBond`). -/
def localData (B : f.HaarBlock X κ bond) (x₀ : t.Field) (c₀ : κ → G.carrier)
    (p : (t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest) : Data G C.toScales :=
  f.nearData P X x₀ (p.1, B.factor.equiv.symm (c₀, p.2))

variable (P) in
/-- **The local data are a measurable function** of the near Haar field and of the rest. -/
@[fun_prop]
theorem measurable_localData (B : f.HaarBlock X κ bond) (x₀ : t.Field) (c₀ : κ → G.carrier) :
    Measurable (B.localData P x₀ c₀) :=
  (f.measurable_nearData P X x₀).comp <| measurable_fst.prodMk <|
    B.factor.equiv.symm.measurable.comp (measurable_const.prodMk measurable_snd)

variable (P) in
/-- **The parameters of the local data of a block** at a field `x` of the term (Core,
`lem:stage-coordinates`, `thm:r-operation`(v): the fields which the stages do not integrate): the
Haar field near `X` and the rest of the block (`localData`). -/
def localParam (B : f.HaarBlock X κ bond) (x : t.Field) :
    (t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest :=
  ((f.nearFields P X x).1, (B.factor.equiv ((f.split x).2 X)).2)

variable (P) in
/-- **The parameters of the local data are a measurable function of the field.** -/
@[fun_prop]
theorem measurable_localParam (B : f.HaarBlock X κ bond) : Measurable (B.localParam P) :=
  (measurable_fst.comp (f.measurable_nearFields P X)).prodMk <| measurable_snd.comp <|
    B.factor.equiv.measurable.comp <| (measurable_pi_apply X).comp <|
      measurable_snd.comp f.split.measurable

/-- **The parameters of the local data do not read the coordinates of the block**: two fields with
the same Haar field and the same rest of the block have the same parameters. -/
theorem localParam_congr (B : f.HaarBlock X κ bond) {x y : t.Field}
    (h₁ : (f.split x).1 = (f.split y).1)
    (h₂ : (B.factor.equiv ((f.split x).2 X)).2 = (B.factor.equiv ((f.split y).2 X)).2) :
    B.localParam P x = B.localParam P y := by
  simp only [localParam, nearFields, h₁, h₂]

/-- **On the bonds of the block the local data are the values `c₀`.** -/
theorem localData_toBond (B : f.HaarBlock X κ bond) (x₀ : t.Field) (c₀ : κ → G.carrier)
    (p : (t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest) (k : κ) :
    (B.localData P x₀ c₀ p).toBond (bond k) = c₀ k := by
  rw [localData, nearData, B.data_eq, split_ofNearFields_snd_self, MeasurableEquiv.apply_symm_apply]

/-- **The factorisation of the data of a component** (Core, `lem:stage-coordinates`; the remark
after `def:preparatory-tests`): for a block in local form on `R ⊆ 𝖣_X`, the data of the label on
`R` off the bonds of the block are the local data `localData` of the Haar field near `X` and of the
rest of the block, a measurable function of these (`measurable_localData`).  On the bonds of the
block the data are its coordinates (`HaarBlock.data_eq`). -/
theorem IsLocalOn.data_eqOn_localData (hs : f.StateLocal) (hc : f.ComponentLocal)
    (hX : t.label.IsSmallOld P.toOperationParams X) (h : B.IsLocalOn R)
    (hR : R ⊆ t.label.dataBonds X) (x₀ : t.Field) (c₀ : κ → G.carrier) (x : t.Field) :
    Set.EqOn (t.data x).toBond (B.localData P x₀ c₀ (B.localParam P x)).toBond
      (R \ Set.range bond) := by
  refine ((data_eqOn_nearData hs hc hX x₀ x).mono (Set.sdiff_subset.trans hR)).trans ?_
  refine h _ _ (split_ofNearFields_fst_congr x₀ rfl) (fun Y hY ↦ ?_) ?_
  · rw [split_ofNearFields_snd_of_ne x₀ _ hY, split_ofNearFields_snd_of_ne x₀ _ hY]
  · rw [split_ofNearFields_snd_self, split_ofNearFields_snd_self, MeasurableEquiv.apply_symm_apply]
    rfl

end HaarBlock

end DensityTerm.ComponentForm

end WilsonLoop

end CoreLean
