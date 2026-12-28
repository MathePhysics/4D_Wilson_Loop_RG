module

public import CoreLean.WilsonLoop.Core.BoxResampling
public import CoreLean.WilsonLoop.Core.ComponentIntegralChangeOfVariables
public import CoreLean.WilsonLoop.Core.RIntegratedFields
public import CoreLean.WilsonLoop.Core.RLabelVariables
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ProdProdProdComm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiComp

/-!
# The law of the old fields over the fields of the new term

The part `(𝒳, 𝒳₁)` of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:r-operation`) on a term `τ_t`, the old fields of the first class `𝒳₁` integrated out, has the
fields `y` of `Core/RIntegratedFields.lean`; over `y` and the coordinates `β` of the integrals
`𝐓'_n(X)`, `X ∈ 𝒳₁`, lies the old field `oldPoint y β` of `τ_t`.  If these integrals are changes of
variables (`eq:stage-jacobian`), the reference measure of the fields `y`, times that of the
coordinates with the product `J` of the densities, is carried by `(y, β) ↦ oldPoint y β` to the
measure of `τ_t` on the fields whose parts near the components of the first class lie in the sets of
the changes of variables.  It is the part of the identity of the measures (`lem:r-integrals`) which
the integrals of `thm:r-operation`(v) add: the boxes are treated by `lem:box-slice`.

## Main definitions

* `DensityTerm.ComponentForm.bondLaw`: the laws of the new field `V_n` on its bonds.
* `DensityTerm.ComponentForm.weightAt`: the density `∏_X w_X(V_n, φ_X)` of the measure of `τ_t` at
  a field.
* `DensityTerm.ComponentForm.firstSplit`: the fields of `τ_t`, split into those near the components
  of the first class and the rest.
* `DensityTerm.ComponentForm.ROperationData.lawDensity`: the density of the integrals over the
  first class times `weightAt` at the old field, the density of the law of the old fields.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.measurePreserving_rBlock_comp`: on a family of bonds
  with variables the new field `V_n` has independent values with the laws `bondLaw`, the Haar
  measure off the sets `G_r` of the boxes of the second class, and is independent of the kept old
  fields.
* `DensityTerm.ComponentForm.ROperationData.map_restrict_oldPoint`: the law of the old fields and of
  the new field on the boxes of the treated components, which are independent.
* `DensityTerm.ComponentForm.ROperationData.map_oldPoint`: the law of the old fields.
* `DensityTerm.ComponentForm.ROperationData.ae_ae_oldPoint`: what holds at almost every field of
  `τ_t` holds at almost every old field over almost every field of the new term, where the density
  of the measure of `τ_t` does not vanish.

## Implementation notes

`ρ.treated` and `ρ.first` are `𝒳` and `𝒳₁`.  The variables of `V_n` in the new term are indexed by
`Label.RChoice.FieldIndex` (`Core/RLabelVariables.lean`).  The bonds of the components of the first
class off their boxes and the far Haar distributed bonds are different bonds with variables off the
boxes of the treated components (`readBond`), which gives the independence of the arguments of the
integrals and of the new field on the boxes (`measurePreserving_restrict_lawArgs`).

The measure of `τ_t` is the product measure of its component form with the density
`∏_X w_X(V_n, φ_X)` (`def:density`(iv) and the remark after it).  The measure over the fields of the
new term carries this density at the old field, `weightAt (oldPoint y β)`, next to the density of
the integrals: on the right is the measure of `τ_t` itself.

## References

* Core, `def:r-operation`, `lem:r-integrals`, `lem:stage-coordinates`(iii), `eq:stage-jacobian`,
  `thm:r-operation`(v), `def:density`(iv).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm

variable {t : DensityTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {hL : 28 ≤ C.L} {ρ : t.label.RChoice}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)}

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

variable (P hL ρ r) in
/-- The laws of the new field `V_n` on its bonds: the Haar measure off the sets `G_r` of the boxes
of the second class, and the Dirac mass at `1` on these sets (`Label.boxBondLaw`). -/
abbrev bondLaw : Fin 4 × Site (C.cellNum n) → Measure G.carrier :=
  t.label.boxBondLaw G P r (ρ.treated \ ρ.first)

/-- The variables of the new field `V_n` are independent, with the laws `bondLaw`. -/
theorem measurePreserving_bondLaw (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    MeasurePreserving (fun q : (ℓ⁺.haarBonds → G.carrier) ×
        (∀ Y : ℓ⁺.largeComponents, ρ.fieldBonds P Y → G.carrier) ↦
        (Sum.elim q.1 fun b ↦ q.2 b.1 b.2 : ρ.FieldIndex P hL → G.carrier))
      ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun Y ↦
        Measure.piDiracOn {b | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1 (haar G)))
      (Measure.pi fun i : ρ.FieldIndex P hL ↦ bondLaw P ρ r i.bond) := by
  have hhaar (b : ℓ⁺.haarBonds) : bondLaw (G := G) P ρ r b = haar G :=
    Label.boxBondLaw_of_forall_notMem_treatedBoxBonds fun Y hY hb ↦
      ((Label.mem_haarBonds_rLabel ρ _).1 b.2).2 Y hY
        ((hρ Y (mem_sdiff.1 hY).1).treatedBoxBonds_subset_regionBonds hb)
  have hY (Y : ℓ⁺.largeComponents) :
      Measure.piDiracOn {b : ρ.fieldBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1
        (haar G) = Measure.pi fun b : ρ.fieldBonds P Y ↦ bondLaw P ρ r b := by
    obtain ⟨hYl, hYf⟩ := Label.mem_largeComponents_rLabel.1 Y.2
    refine Measure.piDiracOn_eq_pi_of _ _ _ (fun b hb ↦ Label.boxBondLaw_of_mem
      (mem_sdiff.2 ⟨(Label.RChoice.mem_fieldBonds.1 b.2).1, hYf⟩) hb) fun b hb ↦
        Label.boxBondLaw_of_forall_notMem fun Y' hY' hb' ↦ hb ?_
    obtain rfl : Y' = Y := Label.eq_of_mem_regionBonds (ρ.treated_subset (mem_sdiff.1 hY').1) hYl
      ((hρ Y' (mem_sdiff.1 hY').1).treatedBoxBonds_subset_regionBonds
        (C.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb')) (ρ.fieldBonds_subset_regionBonds b.2)
    exact hb'
  have hH : (Measure.pi fun _ : ℓ⁺.haarBonds ↦ haar G) =
      Measure.pi fun b : ℓ⁺.haarBonds ↦ bondLaw P ρ r b :=
    congrArg Measure.pi (funext fun b ↦ (hhaar b).symm)
  simp_rw [hY]
  rw [hH]
  have h := (measurePreserving_sumPiEquivProdPi_symm
    fun i : ρ.FieldIndex P hL ↦ bondLaw (G := G) P ρ r i.bond).comp
    ((MeasurePreserving.id _).prod (measurePreserving_piCurry
      (fun (Y : ℓ⁺.largeComponents) (b : ρ.fieldBonds P Y) ↦
        bondLaw (G := G) P ρ r b)).symm)
  convert h using 1
  · funext q i
    rcases i <;> rfl
  · rfl

namespace ROperationData

variable (D : f.ROperationData P)

/-- On a bond with a variable the new field `V_n` is this variable. -/
theorem rBlock_eq (y : f.RSpace P hL ρ) {b : Fin 4 × Site (C.cellNum n)}
    (hb : ρ.IsFieldBond P hL b) : D.rBlock y b.1 b.2 =
      (Sum.elim y.1 fun b ↦ (y.2 b.1).2 b.2 : ρ.FieldIndex P hL → G.carrier)
        (Label.RChoice.fieldIndex hb) := by
  unfold Label.RChoice.fieldIndex
  split_ifs with h
  · exact GField.glue_of_mem h
  · exact (GField.glue_of_notMem h).trans (rRest_of_mem y.2 _ (hb.resolve_left h).choose_spec)

/-- **The new field `V_n` on a family of bonds**, together with the old fields of the components
which the new label keeps: on a family `κ` of different bonds on which `V_n` is a variable, the new
field is independent of the kept old fields and has independent values with the laws `bondLaw`, the
Haar measure off the sets `G_r` of the boxes of the second class and the Dirac mass at `1` on
them. -/
theorem measurePreserving_rBlock_comp (hρ : ρ.TreatsSmallOld P.toOperationParams) {K : Type*}
    [Fintype K] {κ : K → Fin 4 × Site (C.cellNum n)} (hκ : κ.Injective)
    (h : ∀ k, ρ.IsFieldBond P hL (κ k)) :
    MeasurePreserving (fun y : f.RSpace P hL ρ ↦
        ((fun k ↦ D.rBlock y (κ k).1 (κ k).2), fun Y ↦ (y.2 Y).1)) (f.rRefMeasure P hL ρ r)
      ((Measure.pi fun k ↦ bondLaw P ρ r (κ k)).prod
        (Measure.pi fun Y : ℓ⁺.largeComponents ↦ f.τ Y)) := by
  have he : Function.Injective fun k ↦ Label.RChoice.fieldIndex (h k) := fun k k' hk ↦ hκ <| by
    simpa using congrArg Label.RChoice.FieldIndex.bond hk
  have h₁ := measurePreserving_pi_comp
    (fun i : ρ.FieldIndex P hL ↦ bondLaw (G := G) P ρ r i.bond) he
  simp_rw [Label.RChoice.bond_fieldIndex] at h₁
  have h₂ := (MeasurePreserving.id (Measure.pi fun _ : ℓ⁺.haarBonds ↦
    haar G)).prod (measurePreserving_piProd
      (fun Y : ℓ⁺.largeComponents ↦ f.τ Y) fun Y ↦
        Measure.piDiracOn {b : ρ.fieldBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1
          (haar G))
  have h₃ := (measurePreserving_prodLeftComm _ _ _).comp h₂
  have h₄ := ((h₁.comp (measurePreserving_bondLaw hρ)).prod (.id _)).comp
    (Measure.measurePreserving_swap.comp h₃)
  convert h₄ using 1
  · funext y
    exact Prod.ext (funext fun k ↦ D.rBlock_eq y (h k)) rfl
  · rfl

variable (hL) in
/-- **The arguments of the integrals over the first class** at a field of the new term and at
coordinates, with the rest of the field of `τ_t` which the integrals do not change: the field `V_n`
on the far Haar distributed bonds, and the old fields of the components of the new label. -/
def lawArgs (p : f.RSpace P hL ρ × D.RCoord ρ) :
    (∀ X : ρ.first, (t.label.offBoxBonds P X → G.carrier) × (D.firstIntegral X.2).Coord) ×
      (ρ.farHaarBonds → G.carrier) × ∀ Y : ℓ⁺.largeComponents, f.Φ Y :=
  (fun X ↦ D.rArg X (D.rBlock p.1) p.2, GField.restrict ρ.farHaarBonds (D.rBlock p.1),
    fun Y ↦ (p.1.2 Y).1)

/-- **The arguments of the integrals and the new field on the boxes are independent**: the field on
the boxes of the treated components has independent values with the laws `bondLaw`; the fields on
the bonds off the boxes of the components of the first class are Haar distributed; and independent
of them are the coordinates and the rest of the field of `τ_t`. -/
theorem measurePreserving_restrict_lawArgs (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    MeasurePreserving
      (fun p ↦ (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.lawArgs hL p))
      ((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ))
      ((Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod
        ((Measure.pi fun X : ρ.first ↦
          (Measure.pi fun _ ↦ haar G).prod (D.firstIntegral X.2).ν).prod
            ((Measure.pi fun _ ↦ haar G).prod
              (Measure.pi fun Y : ℓ⁺.largeComponents ↦ f.τ Y)))) := by
  have h₀ := D.measurePreserving_rBlock_comp (hL := hL) (r := r) hρ
    hρ.injective_sumElim_treatedBoxBonds (Sum.rec
      (fun b ↦ hρ.isFieldBond_of_mem_treatedBoxBonds b.2) Label.RChoice.isFieldBond_readBond)
  have hhaar (k) : bondLaw (G := G) P ρ r (ρ.readBond P k) = haar G :=
    Label.boxBondLaw_of_forall_notMem_treatedBoxBonds fun Y hY ↦
      hρ.readBond_notMem_treatedBoxBonds k (mem_sdiff.1 hY).1
  have hs := measurePreserving_sumPiEquivProdPi fun k : ρ.treatedBoxBonds P ⊕ _ ↦
    bondLaw (G := G) P ρ r (Sum.elim (↑) (ρ.readBond P) k)
  simp only [Sum.elim_inl, Sum.elim_inr, hhaar] at hs
  have h₁ := (measurePreserving_prodAssoc _ _ _).comp ((hs.prod (.id _)).comp h₀)
  have h₂ : MeasurePreserving
      (fun V : (Σ X : ρ.first, t.label.offBoxBonds P X) ⊕ ρ.farHaarBonds → G.carrier ↦
        ((fun (X : ρ.first) (b : t.label.offBoxBonds P X) ↦ V (.inl ⟨X, b⟩)),
          fun b ↦ V (.inr b))) (Measure.pi fun _ ↦ haar G)
      ((Measure.pi fun _ ↦ Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G)) :=
    ((measurePreserving_piCurry fun (X : ρ.first) (_ : t.label.offBoxBonds P X) ↦ haar G).prod
      (.id _)).comp (measurePreserving_sumPiEquivProdPi fun _ ↦ haar G)
  have h₃ := (measurePreserving_prodAssoc _ _ _).comp
    ((h₂.prod (.id (Measure.pi fun Y : ℓ⁺.largeComponents ↦ f.τ Y))).prod
      (.id (D.coordMeasure ρ)))
  have h₄ := (measurePreserving_prodProdProdComm _ _ _ _).comp
    (((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp h₃)
  have h₅ := ((measurePreserving_piProd (fun X : ρ.first ↦ Measure.pi
    fun _ : t.label.offBoxBonds P X ↦ haar G) fun X ↦ (D.firstIntegral X.2).ν).symm.prod
      (.id _)).comp h₄
  exact ((MeasurePreserving.id _).prod h₅).comp
    ((measurePreserving_prodAssoc _ _ _).comp (h₁.prod (.id (D.coordMeasure ρ))))

/-- The integrals over the first class on their arguments: the old fields near the components of the
first class (`ComponentIntegral.oldFields`). -/
def lawOldFields (q : (∀ X : ρ.first,
    (t.label.offBoxBonds P X → G.carrier) × (D.firstIntegral X.2).Coord)) (X : ρ.first) :
    f.NearFields P X :=
  (D.firstIntegral X.2).oldFields (q X)

end ROperationData

/-! ### The density of the measure of `τ_t` -/

variable (f) in
/-- **The density of the measure of a term at a field** (Core, `def:density`(iv) with the remark
after it): the product `∏_X w_X(V_n, φ_X)` of the densities of the components (`totalWeight`) at the
fields `φ_X` of the components and the field `V_n` of the term.  The splitting `f.split` carries the
measure of the term to the product of the Haar measures and of the measures `τ_X` with this
density (`measurePreserving_split`). -/
def weightAt (x : t.Field) : ℝ≥0 :=
  f.totalWeight (f.split x).2 (t.toBlock x)

variable (f) in
@[fun_prop]
theorem measurable_weightAt : Measurable f.weightAt :=
  f.measurable_totalWeight.comp
    ((measurable_snd.comp f.split.measurable).prodMk t.measurable_toBlock)

/-- The density at the field with given split fields. -/
theorem weightAt_split_symm (p : (t.haarBonds → G.carrier) × f.Fields) :
    f.weightAt (f.split.symm p) = f.totalWeight p.2 (GField.glue t.haarBonds p.1 (f.rest p.2)) := by
  rw [weightAt, f.toBlock_eq, MeasurableEquiv.apply_symm_apply]

variable (f) in
/-- **One number bounds the density of the measure of a term**: `weightAt ≤ w` at every field.  This
is not a clause of the Core, which bounds the density `w_X(V_n, φ_X)` of a component at fixed fields
`φ_X` only (`def:density`(iv) and the remark after it, `ComponentForm.weight_bounded`); it is what
the pointwise bound of a new integrand of `𝐑` asks of a term whose fields of the first class the
operation integrates out, when the densities of all its components are in the integrand
(`ROperationData.lintegral_lawDensity_le`). -/
def HasBoundedWeight : Prop :=
  ∃ w : ℝ≥0, ∀ x, f.weightAt x ≤ w

variable (f ρ P hL) in
/-- **The fields of `τ_t`, split along the first class**: the old fields near each component of the
first class (`nearFields`), and the rest, the Haar distributed field on the far bonds and the fields
of the components which the new label keeps. -/
def firstSplit (hρ : ρ.TreatsSmallOld P.toOperationParams) : t.Field ≃ᵐ
    (∀ X : ρ.first, f.NearFields P X) ×
      (ρ.farHaarBonds → G.carrier) × ∀ Y : ℓ⁺.largeComponents, f.Φ Y :=
  f.split.trans <|
    (((MeasurableEquiv.piSplit _ hρ.bijective_haarBonds).trans
      ((MeasurableEquiv.piCurry fun (X : ρ.first)
        (_ : t.label.nearHaarBonds P X) ↦
          G.carrier).prodCongr (.refl _))).prodCongr
      (MeasurableEquiv.piSplit (fun X : t.label.largeComponents ↦ f.Φ X)
        (Label.RChoice.bijective_largeComponents (ρ := ρ) (hL := hL)))).trans <|
    MeasurableEquiv.prodProdProdComm.trans <|
      (MeasurableEquiv.piProd
        (fun X : ρ.first ↦ t.label.nearHaarBonds P X → G.carrier)
        fun X ↦ f.Φ X).symm.prodCongr (.refl _)

/-- The first part of the splitting: the old fields near the components of the first class. -/
theorem firstSplit_fst (hρ : ρ.TreatsSmallOld P.toOperationParams) (x : t.Field) (X : ρ.first) :
    (f.firstSplit P hL ρ hρ x).1 X =
      f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x :=
  rfl

/-- The second part of the splitting: the far Haar distributed field and the kept old fields. -/
theorem firstSplit_snd (hρ : ρ.TreatsSmallOld P.toOperationParams) (x : t.Field) :
    (f.firstSplit P hL ρ hρ x).2 =
      ((fun b : ρ.farHaarBonds ↦
          (f.split x).1 ⟨b, (Label.RChoice.mem_farHaarBonds.1 b.2).1⟩),
        fun Y : ℓ⁺.largeComponents ↦
          (f.split x).2 ⟨Y, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩) :=
  rfl

/-- **The splitting carries the measure of `τ_t` to the product of the measures**, with the density
of the measure of `τ_t` (`weightAt`, Core, `def:density`(iv)) at the field with the split parts. -/
theorem measurePreserving_firstSplit (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    MeasurePreserving (f.firstSplit P hL ρ hρ) t.measure
      (((Measure.pi fun X : ρ.first ↦ (Measure.pi fun _ ↦ haar G).prod (f.τ X)).prod
        ((Measure.pi fun _ ↦ haar G).prod
          (Measure.pi fun Y : ℓ⁺.largeComponents ↦ f.τ Y))).withDensity
        fun q ↦ (f.weightAt ((f.firstSplit P hL ρ hρ).symm q) : ℝ≥0∞)) := by
  have h₁ := ((measurePreserving_piCurry fun (X : ρ.first)
    (_ : t.label.nearHaarBonds P X) ↦ haar G).prod (.id _)).comp
      (measurePreserving_piSplit (fun _ ↦ haar G) hρ.bijective_haarBonds)
  have h₂ := measurePreserving_piSplit (fun X : t.label.largeComponents ↦ f.τ X)
    (Label.RChoice.bijective_largeComponents (ρ := ρ) (hL := hL))
  -- The splitting after `f.split`, which carries the product measures.
  have hE : MeasurePreserving (fun p ↦ f.firstSplit P hL ρ hρ (f.split.symm p))
      ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun X : t.label.largeComponents ↦ f.τ X))
      ((Measure.pi fun X : ρ.first ↦ (Measure.pi fun _ ↦ haar G).prod (f.τ X)).prod
        ((Measure.pi fun _ ↦ haar G).prod
          (Measure.pi fun Y : ℓ⁺.largeComponents ↦ f.τ Y))) := by
    convert ((measurePreserving_piProd (fun X : ρ.first ↦ Measure.pi
      fun _ : t.label.nearHaarBonds P X ↦ haar G) fun X ↦ f.τ X).symm.prod
        (.id _)).comp ((measurePreserving_prodProdProdComm _ _ _ _).comp (h₁.prod h₂)) using 1
    funext p
    simp only [firstSplit, MeasurableEquiv.trans_apply, MeasurableEquiv.apply_symm_apply]
    rfl
  have hw : Measurable fun q ↦ (f.weightAt ((f.firstSplit P hL ρ hρ).symm q) : ℝ≥0∞) :=
    (f.measurable_weightAt.comp (f.firstSplit P hL ρ hρ).symm.measurable).coe_nnreal_ennreal
  refine ⟨(f.firstSplit P hL ρ hρ).measurable, ?_⟩
  have hsplit : ⇑(f.firstSplit P hL ρ hρ) =
      (fun p ↦ f.firstSplit P hL ρ hρ (f.split.symm p)) ∘ f.split :=
    funext fun x ↦ by simp
  rw [hsplit, ← Measure.map_map hE.measurable f.split.measurable,
    f.measurePreserving_split.map_eq, ← hE.map_eq,
    ← Measure.map_withDensity_comp _ hE.measurable hw]
  congr 2
  funext p
  rw [Function.comp_apply, MeasurableEquiv.symm_apply_apply, weightAt_split_symm, totalWeight]

namespace ROperationData

variable (D : f.ROperationData P)

/-- **The old field over a field of the new term, split along the first class**: near the components
of the first class it is given by the integrals, and the rest is that of the new term. -/
theorem firstSplit_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (p : f.RSpace P hL ρ × D.RCoord ρ) :
    f.firstSplit P hL ρ hρ (D.oldPoint p.1 p.2) =
      (D.lawOldFields (D.lawArgs hL p).1, (D.lawArgs hL p).2) := by
  refine Prod.ext (funext fun X ↦ ?_) ?_
  · rw [firstSplit_fst, nearFields, oldPoint, split_fibrePoint]
    exact Prod.ext rfl (p.1.2.joinAt_of_mem
      (fun X hX ↦ (D.firstIntegral hX).point (D.rArg ⟨X, hX⟩ (D.rBlock p.1) p.2)) _ X.2)
  · rw [firstSplit_snd, oldPoint, split_fibrePoint]
    exact Prod.ext rfl (funext fun Y ↦ p.1.2.joinAt_of_notMem
      (fun X hX ↦ (D.firstIntegral hX).point (D.rArg ⟨X, hX⟩ (D.rBlock p.1) p.2)) _
        (Label.mem_largeComponents_rLabel.1 Y.2).2)

variable (hL ρ) in
/-- The new field `V_n` on the boxes and the old field are measurable functions of the field of the
new term and of the coordinates. -/
theorem measurable_restrict_oldPoint : Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦
    (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2) :=
  (((GField.measurable_restrict _).comp (D.measurable_rBlock hL ρ)).comp measurable_fst).prodMk
    (D.measurable_oldPoint hL ρ)

/-- **The density of the law of the old fields over the fields of the new term** (Core,
`thm:r-operation`(v), `eq:stage-jacobian`, `def:density`(iv)): the density of the integrals over the
first class (the product of the Jacobians) at the new field `V_n` times the density `weightAt` of
the measure of `τ_t` at the old field. -/
def lawDensity (y : f.RSpace P hL ρ) (β : D.RCoord ρ) : ℝ≥0 :=
  D.density (D.rBlock y) β * f.weightAt (D.oldPoint y β)

variable (hL ρ) in
@[fun_prop]
theorem measurable_lawDensity :
    Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.lawDensity p.1 p.2 :=
  (D.measurable_density_rBlock hL ρ).mul (f.measurable_weightAt.comp (D.measurable_oldPoint hL ρ))

/-- Where the density of the law does not vanish, neither does that of the integrals. -/
theorem density_ne_zero_of_lawDensity_ne_zero {y : f.RSpace P hL ρ} {β : D.RCoord ρ}
    (h : D.lawDensity y β ≠ 0) : D.density (D.rBlock y) β ≠ 0 :=
  left_ne_zero_of_mul h

/-- **The law of the old fields and of the new field on the boxes, over the fields of the new term**
(Core, `thm:r-operation`(v), with `eq:stage-jacobian` and `def:density`(iv)), for a choice which
treats small and old components: if the integral over the old fields of every component `X` of the
first class is a change of variables on a set `S X`, the reference measure of the fields of the new
term times the measure of the coordinates, with the density of the integrals and the density
`weightAt` of the measure of `τ_t` at the old field, is carried by the pair of the new field `V_n`
on the boxes and of `oldPoint` to the product of the laws `bondLaw` and of the measure of `τ_t`,
restricted to the fields whose part near `X` is in `S X`: the old field is independent of the new
values in the boxes. -/
theorem map_restrict_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {S : ∀ X : ρ.first, Set (f.NearFields P X)}
    (hS : ∀ X : ρ.first, (D.firstIntegral X.2).IsChangeOfVariables (S X)) :
    (((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)).withDensity fun p ↦
        (D.lawDensity p.1 p.2 : ℝ≥0∞)).map
          (fun p ↦ (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2)) =
      (Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod (t.measure.restrict
        {x | ∀ X : ρ.first, f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x ∈ S X}) := by
  have hE := f.measurePreserving_firstSplit (hL := hL) hρ
  have hA := D.measurePreserving_restrict_lawArgs (hL := hL) (r := r) hρ
  have hd (X : ρ.first) : Measurable fun q ↦ ((D.firstIntegral X.2).dens q : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (D.firstIntegral X.2).measurable_dens
  have hg : Measurable fun q : ∀ X : ρ.first, (t.label.offBoxBonds P X → G.carrier) ×
      (D.firstIntegral X.2).Coord ↦ ∏ X, ((D.firstIntegral X.2).dens (q X) : ℝ≥0∞) :=
    Finset.measurable_fun_prod _ fun X _ ↦ (hd X).comp (measurable_pi_apply X)
  have hSm : MeasurableSet (Set.univ.pi S) :=
    MeasurableSet.univ_pi fun X ↦ (hS X).measurableSet
  have hw : Measurable fun q ↦ (f.weightAt ((f.firstSplit P hL ρ hρ).symm q) : ℝ≥0∞) :=
    (f.measurable_weightAt.comp (f.firstSplit P hL ρ hρ).symm.measurable).coe_nnreal_ennreal
  -- The integrals over the components of the first class side by side, with the identity on the
  -- field on the boxes and on the rest, after the splitting `hA` of the arguments.
  have hF := Measure.IsChangeOfVariables.pi (fun X ↦ (hS X).isChangeOfVariables) hd
  have hΦ := ((Measure.IsChangeOfVariables.id _).prod (hF.prod (.id _) hg.aemeasurable
    aemeasurable_const) aemeasurable_const (by fun_prop)).comp hA.isChangeOfVariables
      aemeasurable_const (by fun_prop)
  have h := (hΦ.congr_density (d' := fun p ↦ (D.density (D.rBlock p.1) p.2 : ℝ≥0∞))
    (.of_forall fun p ↦ ?_)).congr_map
      (φ' := (MeasurableEquiv.refl _).prodCongr (f.firstSplit P hL ρ hρ) ∘
        fun p ↦ (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2))
      (.of_forall fun p ↦ ?_)
  · -- With the density of the measure of `τ_t` at the old field.
    have he : Measurable fun q : (∀ b : ρ.treatedBoxBonds P, G.carrier) ×
        ((∀ X : ρ.first, f.NearFields P X) ×
          (ρ.farHaarBonds → G.carrier) × ∀ Y : ℓ⁺.largeComponents, f.Φ Y) ↦
        (f.weightAt ((f.firstSplit P hL ρ hρ).symm q.2) : ℝ≥0∞) :=
      hw.comp measurable_snd
    have h' := (h.withDensity (D.measurable_density_rBlock hL ρ).coe_nnreal_ennreal.aemeasurable
      he.aemeasurable).congr_density
        (d' := fun p ↦ (D.lawDensity p.1 p.2 : ℝ≥0∞))
        (.of_forall fun p ↦ ?_)
    swap
    · change _ * (f.weightAt ((f.firstSplit P hL ρ hρ).symm
        (f.firstSplit P hL ρ hρ (D.oldPoint p.1 p.2))) : ℝ≥0∞) = _
      rw [MeasurableEquiv.symm_apply_apply]
      exact (ENNReal.coe_mul ..).symm
    refine ((MeasurableEquiv.refl _).prodCongr
      (f.firstSplit P hL ρ hρ)).map_measurableEquiv_injective ?_
    have hset : {x | ∀ X : ρ.first,
          f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x ∈ S X} =
        f.firstSplit P hL ρ hρ ⁻¹' (Set.univ.pi S ×ˢ Set.univ) := by
      ext x
      simp [firstSplit_fst]
    rw [Measure.map_map (MeasurableEquiv.measurable _) (D.measurable_restrict_oldPoint hL ρ),
      h'.map_withDensity]
    change _ = Measure.map (Prod.map id (f.firstSplit P hL ρ hρ)) _
    rw [← Measure.map_prod_map _ _ measurable_id (MeasurableEquiv.measurable _), Measure.map_id,
      hset, ← Measure.restrict_map (MeasurableEquiv.measurable _) (hSm.prod .univ), hE.map_eq,
      restrict_withDensity (hSm.prod .univ), prod_withDensity_right hw, ← Measure.prod_restrict,
      Measure.restrict_univ, Measure.restrict_pi_pi]
  · simp only [Pi.mul_apply, Pi.one_apply, Function.comp_apply, one_mul, mul_one]
    exact (ENNReal.ofNNReal_finsetProd _ _).symm
  · exact Prod.ext rfl (D.firstSplit_oldPoint hρ p).symm

/-- **The law of the old fields over the fields of the new term** (Core, `thm:r-operation`(v), with
`eq:stage-jacobian` and `def:density`(iv)), for a choice which treats small and old components: if
the integral over the old fields of every component `X` of the first class is a change of variables
on a set `S X`, the reference measure of the fields of the new term times the measure of the
coordinates, with the density of the integrals and the density `weightAt` of the measure of `τ_t`
at the old field, is carried by `oldPoint` to the measure of `τ_t`, restricted to the fields whose
part near `X` is in `S X`. -/
theorem map_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {S : ∀ X : ρ.first, Set (f.NearFields P X)}
    (hS : ∀ X : ρ.first, (D.firstIntegral X.2).IsChangeOfVariables (S X)) :
    (((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)).withDensity fun p ↦
        (D.lawDensity p.1 p.2 : ℝ≥0∞)).map
          (fun p ↦ D.oldPoint p.1 p.2) =
      t.measure.restrict
        {x | ∀ X : ρ.first, f.nearFields P ⟨X, ρ.first_subset_largeComponents X.2⟩ x ∈ S X} := by
  have h := congrArg (Measure.map Prod.snd) (D.map_restrict_oldPoint (hL := hL) (r := r) hρ hS)
  rwa [Measure.map_map measurable_snd (D.measurable_restrict_oldPoint hL ρ), Measure.map_snd_prod,
    measure_univ, one_smul] at h

/-- **A property of almost every field of `τ_t` holds at almost every old field over the fields of
the new term** (Core, `thm:r-operation`(v), `def:density`(iv)), at the coordinates where neither the
density of the integrals over the first class nor the density `weightAt` of the measure of `τ_t` at
the old field vanishes. -/
theorem ae_ae_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, ∃ S, (D.firstIntegral X.2).IsChangeOfVariables S) {p : t.Field → Prop}
    (hp : ∀ᵐ x ∂t.measure, p x) :
    ∀ᵐ y ∂f.rRefMeasure P hL ρ r, ∀ᵐ β ∂D.coordMeasure ρ,
      D.lawDensity y β ≠ 0 → p (D.oldPoint y β) := by
  choose S hS using hD
  have hm := (D.measurable_lawDensity hL ρ).coe_nnreal_ennreal
  have h₁ : ∀ᵐ x ∂(((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)).withDensity fun q ↦
      (D.lawDensity q.1 q.2 : ℝ≥0∞)).map
        (fun q ↦ D.oldPoint q.1 q.2), p x := by
    rw [D.map_oldPoint hρ hS]
    exact ae_restrict_of_ae hp
  have h₂ := Measure.ae_ae_of_ae_prod ((ae_withDensity_iff hm).1
    (ae_of_ae_map (D.measurable_oldPoint hL ρ).aemeasurable h₁))
  exact h₂.mono fun y hy ↦ hy.mono fun β hβ hd ↦ hβ (ENNReal.coe_ne_zero.2 hd)

/-- **The new field `V_n` on the bonds of a component of the first class off its box** has a law
which is absolutely continuous with respect to the Haar measure. -/
theorem quasiMeasurePreserving_restrict_offBoxBonds (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ ρ.first) :
    QuasiMeasurePreserving (fun y : f.RSpace P hL ρ ↦
      GField.restrict (t.label.offBoxBonds P X) (D.rBlock y)) (f.rRefMeasure P hL ρ r)
        (Measure.pi fun _ ↦ haar G) := by
  have h := D.measurePreserving_rBlock_comp (hL := hL) (r := r) hρ
    (κ := ((↑) : t.label.offBoxBonds P X → Fin 4 × Site (C.cellNum n))) Subtype.val_injective
    fun b ↦ Label.RChoice.isFieldBond_readBond (.inl ⟨⟨X, hX⟩, b⟩)
  have hhaar (b : t.label.offBoxBonds P X) : bondLaw (G := G) P ρ r b = haar G :=
    Label.boxBondLaw_of_forall_notMem_treatedBoxBonds fun Y hY ↦
      hρ.readBond_notMem_treatedBoxBonds (.inl ⟨⟨X, hX⟩, b⟩) (mem_sdiff.1 hY).1
  simp_rw [hhaar] at h
  exact Measure.quasiMeasurePreserving_fst.comp h.quasiMeasurePreserving

end ROperationData

end DensityTerm.ComponentForm

end WilsonLoop

end CoreLean
