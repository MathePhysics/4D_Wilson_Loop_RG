module

public import CoreLean.WilsonLoop.Core.LocalHaarBlocksRest
public import CoreLean.WilsonLoop.Core.RelicDensityMass

/-!
# The rests of the blocks of the operation on the support of the integrand

The term of the operation `𝐑` on a term `t` (Core, `def:r-operation`, `thm:r-operation`(v);
`ROperationData.rCoreTerm`) integrates the integrand of `t` over the fields of the components of
the first class (`ROperationData.rIntegrand`), at the fields `oldPoint y β` of `t` which keep the
fields of the other components.  So where the new integrand does not vanish, the old one does not
vanish at a field with the same old fields of the components outside the first class
(`ROperationData.exists_integrand_ne_zero_of_rIntegrand_ne_zero`,
`ROperationData.split_oldPoint_snd_of_notMem`).

The blocks of the components of the new term (`Density.rCoreMeanComponentHaarBlockOn`) then have
rests of finite measure on the support of the new integrand if the old blocks have them on the
support of the old integrand:

* an untreated component keeps its block, whose rest gains the new field `V_n` on the bonds with a
  new field, with a probability measure (`ROperationData.isRestFiniteOn_rHaarBlock`);
* a component of the second class has the empty block, whose rest is all its fields, with the
  measure `τ_Y ⊗ κ_Y dU` of `eq:r-term`; the density `κ_Y` has mass at most `1` on each fibre
  (`ROperationData.lintegral_fieldDensity_le_one`), so that the fields whose old rests lie in a
  set of finite measure have finite measure (`ROperationData.fieldMeasure_lt_top`).

## Main statements

* `Density.hasRestFiniteComponentHaarBlocks_rCoreMeanFormOn`: the operation keeps blocks in local
  form whose rests are of finite measure on the support of the integrand (Core, `def:r-operation`,
  `thm:r-operation`(v)).

## References

* Core, `def:r-operation`, `lem:r-term`, `eq:r-term`, `lem:r-normalisation`(i),
  `def:component-measure`, `thm:r-operation`(v).
-/

@[expose] public section

open Finset MeasureTheory Function

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

section Fields

variable [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) {hL : 28 ≤ C.L} (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) {ρ : t.label.RChoice}

omit [NeZero N] in
/-- **The fields of a component outside `𝒳₁` at `oldPoint`** are those which the new term keeps. -/
theorem split_oldPoint_snd_of_notMem (y : f.RSpace P hL ρ) (β : D.RCoord ρ)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ t.label.largeComponents)
    (h : X ∉ ρ.first) :
    (f.split (D.oldPoint y β)).2 ⟨X, hX⟩ =
      (y.2 ⟨X, Label.mem_largeComponents_rLabel.2 ⟨hX, h⟩⟩).1 := by
  simp only [oldPoint, split_fibrePoint, RFields.join, RFields.joinAt_of_notMem _ _ _ h,
    RFields.keptField]

omit [NeZero N] in
/-- **Where the integral over the first class does not vanish, the old function does not vanish
at some field `oldPoint y β`** (Core, `lem:r-term`). -/
theorem exists_ne_zero_of_rIntegrand_ne_zero {F : t.Field → ℂ} {y : f.RSpace P hL ρ}
    (h : D.rIntegrand hL 𝔫 r s F y ≠ 0) : ∃ β, F (D.oldPoint y β) ≠ 0 := by
  by_contra! hF
  refine h ?_
  rw [rIntegrand]
  simp only [hF, zero_mul, integral_zero]

/-- **The density `κ_Y` of a component of the second class has mass at most `1` on each fibre**
(Core, `lem:r-normalisation`(i), `def:component-measure`: the measure `w^r_Y dU / 𝒩^r_Y` of the
field near `Y` is normalised): at fixed old fields `φ₁` of `Y`, the integral of
`κ_Y = (1 - χ_n(Y^{∼-6})) 1{χ_{n,Λ} ≠ 0} w^r_Y/𝒩^r_Y` against the Haar measure off `G_r` on the
slice `V_n = 1` on `G_r` is at most `1`, `𝒩^r_Y` being the integral of `w^r_Y` on the slice and the
other factors lying in `[0, 1]`.

The bonds with a new field of `Y` are those of its box and old Haar distributed bonds near `Y`
(`Label.RChoice.fieldBonds_eq`, for a small and old `Y`).  `𝒩^r_Y` reads the latter, so the fields
of the box are integrated first, at fixed values of the others
(`Measure.lintegral_piDiracOn_le_of_forall_le`): their measure is the box measure `boxHaar` of
`def:box-weight`(ii), against which `κ_Y` has mass at most `1`
(`Label.lintegral_relicDensity_glue_le_one`). -/
theorem lintegral_relicDensity_relicBlock_le_one {Y : Finset (C.pi n t.label.ord_le).Idx}
    (hY : Y ∈ ρ.treated) (hYo : t.label.IsSmallOld P.toOperationParams Y) (φ₁ : f.Φ Y) :
    ∫⁻ v, (t.label.relicDensity P Y 𝔫 (r Y) s
        (D.relicBlock (ρ := ρ) (ρ.treated_subset hY) (φ₁, v)) : ℝ≥0∞)
      ∂Measure.piDiracOn {b : ρ.fieldBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1
        (haar G) ≤ 1 := by
  classical
  have hsub : t.label.treatedBoxBonds P Y ⊆ ρ.fieldBonds P Y := by
    rw [Label.RChoice.fieldBonds_eq hY hYo]
    exact subset_union_left
  -- The coordinates on the bonds with an end in the box are integrated first.
  let S : Finset (ρ.fieldBonds P Y) := univ.filter fun b ↦ b.1 ∈ t.label.treatedBoxBonds P Y
  let e : S ≃ t.label.treatedBoxBonds P Y :=
    { toFun i := ⟨i.1.1, (mem_filter.1 i.2).2⟩
      invFun b := ⟨⟨b.1, hsub b.2⟩, mem_filter.2 ⟨mem_univ _, b.2⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine Measure.lintegral_piDiracOn_le_of_forall_le _ _ _ S (by fun_prop) fun x ↦ ?_
  have hmp := Measure.measurePreserving_comp_piDiracOn
    {b : t.label.treatedBoxBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1 (haar G) e
  rw [show e ⁻¹' {b | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} =
    {i : S | i.1 ∈ ({b : ρ.fieldBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} : Set _)}
    from rfl] at hmp
  rw [← hmp.lintegral_comp (by fun_prop)]
  refine le_of_eq_of_le (lintegral_congr fun u ↦ ?_)
    (Label.lintegral_relicDensity_glue_le_one (𝔫 := 𝔫) (s := s)
      (t.label.relicField Y (GField.glue _ x
      (f.rest (Function.update D.base ⟨Y, ρ.treated_subset hY⟩ φ₁)))))
  rw [relicBlock, ← Label.relicField_glue hYo.treatedBoxBonds_subset_regionBonds]
  congr 3
  funext μ z
  by_cases hb : (μ, z) ∈ t.label.treatedBoxBonds P Y
  · rw [GField.glue_of_mem (hsub hb), GField.glue_of_mem hb]
    simp only [updateFinset, univ_eq_attach, mem_filter, mem_attach, hb, and_self, ↓reduceDIte,
      comp_apply, S]
    rfl
  · rw [GField.glue_of_notMem hb]
    by_cases hf : (μ, z) ∈ ρ.fieldBonds P Y
    · rw [GField.glue_of_mem hf, GField.glue_of_mem hf]
      simp only [updateFinset, univ_eq_attach, mem_filter, mem_attach, hb, and_false,
        ↓reduceDIte, S]
    · rw [GField.glue_of_notMem hf, GField.glue_of_notMem hf]

/-- **The density of the measure of the fields of a component has mass at most `1` on each
fibre** of the old fields (`lintegral_relicDensity_relicBlock_le_one`; `1` off the second
class). -/
theorem lintegral_fieldDensity_le_one (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (Y : Finset (C.pi n t.label.ord_le).Idx) (φ₁ : f.Φ Y) :
    ∫⁻ v, (D.fieldDensity 𝔫 r s ρ Y (φ₁, v) : ℝ≥0∞)
      ∂Measure.piDiracOn {b : ρ.fieldBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1
        (haar G) ≤ 1 := by
  by_cases hY : Y ∈ ρ.treated \ ρ.first
  · simpa only [fieldDensity, hY, ↓reduceDIte] using
      D.lintegral_relicDensity_relicBlock_le_one 𝔫 r s (mem_sdiff.1 hY).1
        (hρ _ (mem_sdiff.1 hY).1) φ₁
  · simp [fieldDensity, hY]

/-- **The fields of a component whose old rests lie in a set of finite measure have finite
measure** (Core, `thm:r-operation`(v), `eq:r-term`): the old fields carry `τ_Y`, under which the
old rests in `R'` and the Haar distributed data of a block have finite measure, and the new
field the density `κ_Y` of mass at most `1` on each fibre (`lintegral_fieldDensity_le_one`). -/
theorem fieldMeasure_lt_top (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {Y : Finset (C.pi n t.label.ord_le).Idx} (hY : Y ∈ t.label.largeComponents) {κ : Type}
    [Fintype κ] {bond : κ → C.toScales.Bond} (B : f.HaarBlock ⟨Y, hY⟩ κ bond)
    {R' : Set B.factor.Rest} (hR'm : MeasurableSet R') (hR' : B.factor.restMeasure R' < ∞) :
    D.fieldMeasure 𝔫 r s ρ Y {φ : f.RField P ρ Y | (B.factor.equiv φ.1).2 ∈ R'} < ∞ := by
  set R₁ : Set (f.Φ Y) := B.factor.equiv ⁻¹' (Set.univ ×ˢ R')
  have hR₁m : MeasurableSet R₁ := B.factor.equiv.measurable (MeasurableSet.univ.prod hR'm)
  -- the old fields whose rests lie in `R'` have finite measure for `τ_Y`
  have hR₁ : f.τ Y R₁ < ∞ := by
    rw [B.factor.measurePreserving_equiv.measure_preimage
      (MeasurableSet.univ.prod hR'm).nullMeasurableSet, Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) hR'
  have hset : {φ : f.RField P ρ Y | (B.factor.equiv φ.1).2 ∈ R'} = R₁ ×ˢ Set.univ := by
    ext φ
    simp [R₁]
  rw [hset, fieldMeasure, withDensity_apply _ (hR₁m.prod .univ), refMeasure,
    ← Measure.prod_restrict, Measure.restrict_univ]
  calc _ ≤ ∫⁻ φ₁ in R₁, ∫⁻ v, (D.fieldDensity 𝔫 r s ρ Y (φ₁, v) : ℝ≥0∞)
          ∂Measure.piDiracOn {b : ρ.fieldBonds P Y | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1
            (haar G) ∂f.τ Y :=
        lintegral_prod_le _
    _ ≤ ∫⁻ _ in R₁, 1 ∂f.τ Y :=
        lintegral_mono fun φ₁ ↦ D.lintegral_fieldDensity_le_one 𝔫 r s hρ Y φ₁
    _ < ∞ := by rwa [setLIntegral_one]

end Fields

section Blocks

variable [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) {ρ : t.label.RChoice}
  {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}

/-- **The block of an untreated component in the term of the operation has rests of finite
measure** on a set `U` of fields of the new term if the block of the component in the old term has
them on a set `U₀` of fields which give the old fields of the component at the fields of `U`: the
rest gains the new field `V_n` on the bonds with a new field, with a probability measure. -/
theorem isRestFiniteOn_rHaarBlock {Y : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.largeComponents}
    (hY : Y.1 ∉ ρ.treated)
    {B : f.HaarBlock ⟨Y.1, ((D.mem_largeComponents_rCoreTerm hL 𝔫 r s c 𝔱).1 Y.2).1⟩ κ bond}
    (hb : ∀ k, (bond k).1 < n) {U₀ : Set t.Field} (hB : B.IsRestFiniteOn U₀)
    {U : Set (f.RSpace P hL ρ)}
    (hU : ∀ y ∈ U, ∃ x ∈ U₀,
      (f.split x).2 ⟨Y.1, ((D.mem_largeComponents_rCoreTerm hL 𝔫 r s c 𝔱).1 Y.2).1⟩ =
        (y.2 Y).1) :
    (D.rHaarBlock hL 𝔫 r s c 𝔱 hY B hb).IsRestFiniteOn U := by
  apply Measure.PiFactor.isRestFiniteOn_comp_iff.2
  · refine (hB.prod (R' := Set.univ) (measure_lt_top _ _)).mono ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hU y hy
    exact ⟨⟨x, hx, hxy⟩, Set.mem_univ _⟩
  · -- the measure-preserving proof of the factor, which the unifier leaves open
    rw [D.rCoreForm_τ_of_notMem_treated hL 𝔫 r s c 𝔱 fun h ↦ hY (mem_sdiff.1 h).1]
    exact .id _

/-- **The empty block of a component of the second class in the term of the operation has rests
of finite measure** on a set `U` of fields of the new term if a block of the component in the old
term has them on a set `U₀` of fields which give the old fields of the component at the fields of
`U`: its rest is all the fields of the component, whose measure is finite where the old rests lie
in a set of finite measure (`fieldMeasure_lt_top`). -/
theorem isRestFiniteOn_empty_rCoreForm (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {Y : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.largeComponents} [IsEmpty κ] {κ₀ : Type}
    [Fintype κ₀] {bond₀ : κ₀ → C.toScales.Bond}
    {B : f.HaarBlock ⟨Y.1, ((D.mem_largeComponents_rCoreTerm hL 𝔫 r s c 𝔱).1 Y.2).1⟩ κ₀ bond₀}
    {U₀ : Set t.Field} (hB : B.IsRestFiniteOn U₀) {U : Set (f.RSpace P hL ρ)}
    (hU : ∀ y ∈ U, ∃ x ∈ U₀,
      (f.split x).2 ⟨Y.1, ((D.mem_largeComponents_rCoreTerm hL 𝔫 r s c 𝔱).1 Y.2).1⟩ =
        (y.2 Y).1) :
    (HaarBlock.empty : (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).HaarBlock Y κ bond).IsRestFiniteOn U := by
  obtain ⟨R', hR'm, hR', hR'U⟩ := HaarBlock.isRestFiniteOn_iff.1 hB
  refine HaarBlock.isRestFiniteOn_empty_iff.2 ((measure_mono ?_).trans_lt
    (D.fieldMeasure_lt_top 𝔫 r s hρ _ B hR'm hR'))
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxy⟩ := hU y hy
  change (B.factor.equiv (y.2 Y).1).2 ∈ R'
  exact hxy ▸ hR'U x hx

end Blocks

end DensityTerm.ComponentForm.ROperationData

/-! ### The terms of `𝐑ϱ` -/

namespace Density

open DensityTerm.ComponentForm

variable [NeZero N] {ϱ : Density C G n} {F : ∀ i, (ϱ.term i).ComponentForm} {P : ROperationParams}
  {J : Set ϱ.Index} {D : ∀ i : J, (F i).ROperationData P} {S : ϱ.ComponentSets} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}

/-- **Where the integrand of a term of `𝐑ϱ` does not vanish, the integrand of the term of `ϱ` does
not vanish at a field with the same old fields of the components of the new term** (Core,
`lem:r-term`): the field `oldPoint y β` of a coordinate `β` of the integrals over the first class
(`ROperationData.exists_ne_zero_of_rIntegrand_ne_zero`,
`ROperationData.split_oldPoint_snd_of_notMem`). -/
theorem exists_integrand_ne_zero_of_integrand_rCoreMeanOn_ne_zero
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) {y : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).Field}
    (h : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).integrand y ≠ 0) :
    ∃ x, (ϱ.term p.1).integrand x ≠ 0 ∧
      ∀ Y : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.largeComponents,
        ((F p.1).split x).2 ⟨Y.1, (Label.mem_largeComponents_rLabel
          (hLR := C.lt_L_mul_R_of_le_L hL n)).1 Y.2 |>.1⟩ = (y.2 Y).1 := by
  obtain ⟨β, hβ⟩ := (D p.1).exists_ne_zero_of_rIntegrand_ne_zero 𝔫 _ s (left_ne_zero_of_mul h)
  exact ⟨_, hβ, fun Y ↦ (D p.1).split_oldPoint_snd_of_notMem y β _
    ((Label.mem_largeComponents_rLabel (hLR := C.lt_L_mul_R_of_le_L hL n)).1 Y.2).2⟩

/-- **The blocks of the components of a term of `𝐑ϱ` which the operation builds have rests of
finite measure on the support of the integrand** (Core, `def:r-operation`, `thm:r-operation`(v))
if the blocks `b` of the term of `ϱ` have them on the support of its integrand: an untreated
component by `ROperationData.isRestFiniteOn_rHaarBlock`, a component of the second class by
`ROperationData.isRestFiniteOn_empty_rCoreForm`, at the fields of
`exists_integrand_ne_zero_of_integrand_rCoreMeanOn_ne_zero`. -/
theorem isRestFiniteOn_rCoreMeanComponentHaarBlockOn (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    (b : ∀ Y, (F p.1).HaarBlock Y ((ϱ.term p.1).label.componentHaarBonds Y.1) fun k ↦ k.1)
    (hb : ∀ Y, (b Y).IsRestFiniteOn (Function.support (ϱ.term p.1).integrand))
    (Y : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.largeComponents) :
    (rCoreMeanComponentHaarBlockOn p b Y).IsRestFiniteOn
      (Function.support ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).integrand) := by
  have hU : ∀ y ∈ Function.support ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).integrand,
      ∃ x ∈ Function.support (ϱ.term p.1).integrand,
        ((F p.1).split x).2 ⟨Y.1, (Label.mem_largeComponents_rLabel
          (hLR := C.lt_L_mul_R_of_le_L hL n)).1 Y.2 |>.1⟩ = (y.2 Y).1 := fun y hy ↦
    let ⟨x, hx, hxy⟩ := exists_integrand_ne_zero_of_integrand_rCoreMeanOn_ne_zero p hy
    ⟨x, hx, hxy Y⟩
  unfold rCoreMeanComponentHaarBlockOn
  split_ifs with hYt
  · have : IsEmpty (((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.componentHaarBonds Y.1) :=
      Finset.isEmpty_coe_sort.2
        (Label.componentHaarBonds_rLabel_of_mem_treated _ (C.lt_L_mul_R_of_le_L hL n) hYt)
    exact (D p.1).isRestFiniteOn_empty_rCoreForm hL 𝔫 _ s c 𝔱 (bond := fun k ↦ k.1)
      p.2.2.treatsSmallOld (hb _) hU
  · exact (((D p.1).isRestFiniteOn_rHaarBlock hL 𝔫 _ s c 𝔱 hYt _ (hb _) hU).mulIntegrand
      _ _).comap _ _ _

/-- **The operation keeps blocks in local form whose rests are of finite measure on the support of
the integrand** (Core, `def:r-operation`, `thm:r-operation`(v), `lem:stage-coordinates`;
`isLocalOn_rCoreMeanComponentHaarBlockOn`, `isRestFiniteOn_rCoreMeanComponentHaarBlockOn`). -/
theorem hasRestFiniteComponentHaarBlocks_rCoreMeanFormOn
    (h : ∀ i : J, (F i).HasRestFiniteComponentHaarBlocks)
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).HasRestFiniteComponentHaarBlocks := fun Y ↦ by
  choose B hBl hBr using h p.1
  exact ⟨_, isLocalOn_rCoreMeanComponentHaarBlockOn p B hBl Y,
    isRestFiniteOn_rCoreMeanComponentHaarBlockOn p B hBr Y⟩

end Density

end WilsonLoop

end CoreLean
