module

public import CoreLean.WilsonLoop.Core.RIntegratedLaw

/-!
# The densities of the components under the r-operation

The measure of a term `τ_t` is the product of the measures `τ_X` of its components times their
densities `w_X(V_n, φ_X)`, which read `V_n` within half a cube of `𝗋_n` of `X` only (Core,
`def:density`(iv) and the remark after it).  The r-operation integrates out the old fields of the
components of the first class and draws `V_n` anew on the boxes of the treated components (Core,
`thm:r-operation`(v), `eq:r-term`).  Over a field of the new term, the density of the measure of
`τ_t` at the old field is the product of two factors:

* the densities of the components of the first class (`firstWeight`), which are integrated with
  their old fields and go into the integrand of the new term `T'_n(X)` ("an integral with respect to
  a positive measure");
* the densities of the components which the new label keeps (`keptWeight`), which become the
  densities of their measures in the new term ("the measure of `Y` in the new term is the product of
  … the measure of `T'_n(Y)`").

The density of a kept component `Y` reads the old field `V_n` near `Y`.  On the box of `Y`, if `Y`
is of the second class, the old field is a function of the old fields of `Y` (`keptBlock`);
elsewhere near `Y` it is the new field, because the boxes of the other treated components lie at the
distance `10 M R_n a_n` from `Y` (`Label.IsSmallOld.disjoint_bondsMeeting_treatedBox_bondsNear`).

## Main definitions

* `DensityTerm.ComponentForm.ROperationData.keptBlock`: the old field near a kept component, from
  the new field and the old fields of the component.
* `DensityTerm.ComponentForm.ROperationData.keptWeight`: the density of a kept component in the new
  term; `keptDensity`, their product at a field of the new term.
* `DensityTerm.ComponentForm.ROperationData.firstWeight`: the densities of the first class at the
  old field; `firstDensity`, its product with the density of the integrals over the first class.

## Main statements

* `Label.IsSmallOld.disjoint_bondsMeeting_treatedBox_bondsNear`: no bond with an end in the box of
  a small old component is within half a cube of `𝗋_n` of a set off the component.
* `DensityTerm.ComponentForm.ROperationData.weightAt_oldPoint`: the density of `τ_t` at the old
  field is `firstWeight` times `keptDensity`, where the density of the integrals does not vanish.
* `DensityTerm.ComponentForm.ROperationData.lawDensity_eq`: the density of the law of the old fields
  is `firstDensity` times `keptDensity`.

## References

* Core, `def:density`(iv), `thm:r-operation`(v), `lem:reduced-regions`(ii).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

/-! ### The boxes are far from the other components -/

namespace Label

variable {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **No bond with an end in the box `Λ_X` of a small old component is within half a cube of `𝗋_n`
of a set off `X`** (Core, `lem:reduced-regions`(ii), the remark after `def:density`): the box is at
the distance `10 M R_n a_n` from the complement of `X`, and the cubes of `𝗋_n` have the side
`M R_n a_n`.  So the density of another component does not read `V_n` on the box. -/
theorem IsSmallOld.disjoint_bondsMeeting_treatedBox_bondsNear (hX : ℓ.IsSmallOld P X)
    {Y : Finset (Site C.size)} (hY : Disjoint ((C.pi n ℓ.ord_le).unionSites X) Y) :
    Disjoint (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X) : Set (Fin 4 × Site (C.cellNum n)))
      (C.bondsNear n ℓ.ord_le Y) := by
  rw [Set.disjoint_left]
  rintro b hb ⟨⟨x, hx, hbx⟩, ⟨x', hx', hbx'⟩⟩
  have hd := hX.distGE_treatedBox_compl
  have hs := (C.r n ℓ.ord_le).side_pos
  rw [CubeSystem.r_side] at hbx hbx' hs
  rcases Scales.mem_bondsMeeting.1 (mem_coe.1 hb) with h | h
  · have := hd _ h x (mem_compl.2 fun h' ↦ disjoint_left.1 hY h' hx)
    omega
  · have := hd _ h x' (mem_compl.2 fun h' ↦ disjoint_left.1 hY h' hx')
    omega

end Label

variable {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm.ROperationData

variable {t : DensityTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) {hL : 28 ≤ C.L} {ρ : t.label.RChoice}

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

/-! ### The densities of the kept components -/

variable (ρ) in
open Classical in
/-- **The old field `V_n` near a component `Y`, from the new field `V` and the old fields `φ` of
`Y`**: on the bonds of `Y` with a new field which are not Haar distributed in the old label (the
bonds of the box of `Y`, `Label.RChoice.fieldBonds_eq`) the old field, a function of the old fields
of `Y` (`ComponentForm.rest_congr`); elsewhere the new field. -/
def keptBlock {Y : Finset (C.pi n t.label.ord_le).Idx} (hY : Y ∈ t.label.largeComponents)
    (V : GField G (C.cellNum n)) (φ : f.Φ Y) : GField G (C.cellNum n) :=
  GField.glue (ρ.fieldBonds P Y \ t.haarBonds)
    (GField.restrict _ (f.rest (Function.update D.base ⟨Y, hY⟩ φ))) V

variable (ρ) in
@[fun_prop]
theorem measurable_keptBlock {Y : Finset (C.pi n t.label.ord_le).Idx}
    (hY : Y ∈ t.label.largeComponents) :
    Measurable fun p : GField G (C.cellNum n) × f.Φ Y ↦ D.keptBlock ρ hY p.1 p.2 := by
  classical
  have hu : Measurable fun p : GField G (C.cellNum n) × f.Φ Y ↦
      Function.update D.base ⟨Y, hY⟩ p.2 :=
    (measurable_update D.base (a := ⟨Y, hY⟩)).comp measurable_snd
  exact (GField.measurable_glue _).comp
    (((GField.measurable_restrict _).comp (f.measurable_rest.comp hu)).prodMk measurable_fst)

/-- `keptBlock` is the new field off the bonds of the box. -/
theorem keptBlock_of_notMem {Y : Finset (C.pi n t.label.ord_le).Idx}
    (hY : Y ∈ t.label.largeComponents) (V : GField G (C.cellNum n)) (φ : f.Φ Y)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∉ ρ.fieldBonds P Y \ t.haarBonds) :
    D.keptBlock ρ hY V φ b.1 b.2 = V b.1 b.2 :=
  GField.glue_of_notMem hb

open Classical in
/-- `keptBlock` is the old field, a function of the old fields of `Y`, on the bonds of the box. -/
theorem keptBlock_of_mem {Y : Finset (C.pi n t.label.ord_le).Idx}
    (hY : Y ∈ t.label.largeComponents) (V : GField G (C.cellNum n)) (φ : f.Φ Y)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ρ.fieldBonds P Y \ t.haarBonds) :
    D.keptBlock ρ hY V φ b.1 b.2 = f.rest (Function.update D.base ⟨Y, hY⟩ φ) b.1 b.2 := by
  rw [keptBlock, GField.glue_of_mem hb]
  rfl

variable (hL)

/-- **The density of a component `Y` which the new label keeps, in the new term** (Core,
`thm:r-operation`(v), `def:density`(iv)): the density `w_Y` of `τ_t` at the old field near `Y`
(`keptBlock`) and the old fields of `Y`. -/
def keptWeight (Y : ℓ⁺.largeComponents) (V : GField G (C.cellNum n)) (φ : f.RField P ρ Y) : ℝ≥0 :=
  f.weight Y.1
    (D.keptBlock ρ (Label.mem_largeComponents_rLabel.1 Y.2).1 V φ.1) φ.1

@[fun_prop]
theorem measurable_keptWeight (Y : ℓ⁺.largeComponents) :
    Measurable fun p : GField G (C.cellNum n) × f.RField P ρ Y ↦ D.keptWeight hL Y p.1 p.2 :=
  (f.measurable_weight _).comp
    (((D.measurable_keptBlock ρ _).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.fst)

/-- At fixed fields of the component the density of a kept component is bounded. -/
theorem keptWeight_bounded (Y : ℓ⁺.largeComponents) (φ : f.RField P ρ Y) :
    ∃ B : ℝ≥0, ∀ V, D.keptWeight hL Y V φ ≤ B :=
  (f.weight_bounded _ φ.1).imp fun _ h _ ↦ h _

/-- **The density of a kept component reads the new field `V_n` within half a cube of `𝗋_n` of the
component only.** -/
theorem keptWeight_congr (Y : ℓ⁺.largeComponents) {V V' : GField G (C.cellNum n)}
    (φ : f.RField P ρ Y)
    (h : ∀ b ∈ C.bondsNear n t.label.ord_le ((C.pi n t.label.ord_le).unionSites Y.1),
      V b.1 b.2 = V' b.1 b.2) :
    D.keptWeight hL Y V φ = D.keptWeight hL Y V' φ := by
  refine f.weight_congr _ _ _ _ fun b hb ↦ ?_
  by_cases hbB : b ∈ ρ.fieldBonds P Y.1 \ t.haarBonds
  · rw [keptBlock_of_mem _ _ _ _ hbB, keptBlock_of_mem _ _ _ _ hbB]
  · rw [keptBlock_of_notMem _ _ _ _ hbB, keptBlock_of_notMem _ _ _ _ hbB, h b hb]

variable {hL}

/-- **The product of the densities of the kept components** at a field of the new term: the density
of the measure of the new term (Core, `def:density`(iv), `thm:r-operation`(v)). -/
def keptDensity (y : f.RSpace P hL ρ) : ℝ≥0 :=
  ∏ Y : ℓ⁺.largeComponents, D.keptWeight hL Y (D.rBlock y) (y.2 Y)

variable (hL ρ) in
@[fun_prop]
theorem measurable_keptDensity : Measurable (D.keptDensity (hL := hL) (ρ := ρ)) :=
  Finset.measurable_prod _ fun Y _ ↦ (D.measurable_keptWeight hL Y).comp
    ((D.measurable_rBlock hL ρ).prodMk ((measurable_pi_apply Y).comp measurable_snd))

/-! ### The densities of the first class -/

/-- **The densities of the components of the first class at the old field** over a field of the new
term and the coordinates of the integrals (Core, `thm:r-operation`(v)): they are integrated with
the old fields, in the integrand of the new term. -/
def firstWeight (y : f.RSpace P hL ρ) (β : D.RCoord ρ) : ℝ≥0 :=
  ∏ X : ρ.first, f.weight X.1 (t.toBlock (D.oldPoint y β))
    ((f.split (D.oldPoint y β)).2 ⟨X.1, ρ.first_subset_largeComponents X.2⟩)

variable (hL ρ) in
@[fun_prop]
theorem measurable_firstWeight :
    Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.firstWeight p.1 p.2 := by
  have ho := D.measurable_oldPoint hL ρ
  refine Finset.measurable_prod _ fun X _ ↦ ?_
  have hs : Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦
      (f.split (D.oldPoint p.1 p.2)).2 ⟨X.1, ρ.first_subset_largeComponents X.2⟩ :=
    (measurable_pi_apply _).comp (measurable_snd.comp (f.split.measurable.comp ho))
  exact (f.measurable_weight X.1).comp ((t.measurable_toBlock.comp ho).prodMk hs)

/-- **The density of the law of the old fields of the first class**: the density of the integrals
over the first class at the new field times the densities of the first class at the old field. -/
def firstDensity (y : f.RSpace P hL ρ) (β : D.RCoord ρ) : ℝ≥0 :=
  D.density (D.rBlock y) β * D.firstWeight y β

variable (hL ρ) in
@[fun_prop]
theorem measurable_firstDensity :
    Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.firstDensity p.1 p.2 :=
  (D.measurable_density_rBlock hL ρ).mul (D.measurable_firstWeight hL ρ)

theorem density_ne_zero_of_firstDensity_ne_zero {y : f.RSpace P hL ρ} {β : D.RCoord ρ}
    (h : D.firstDensity y β ≠ 0) : D.density (D.rBlock y) β ≠ 0 :=
  left_ne_zero_of_mul h

/-! ### The density of `τ_t` at the old field -/

/-- **The density of a kept component at the old field is its density in the new term**, where the
density of the integrals over the first class does not vanish: near the component the old field is
the new one off its box (`toBlock_oldPoint_eq`,
`Label.IsSmallOld.disjoint_bondsMeeting_treatedBox_bondsNear`), and on its box a function of its old
fields. -/
theorem weight_toBlock_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab) {y : f.RSpace P hL ρ}
    {β : D.RCoord ρ} (hβ : D.density (D.rBlock y) β ≠ 0) (Y : ℓ⁺.largeComponents) :
    f.weight Y.1 (t.toBlock (D.oldPoint y β))
        ((f.split (D.oldPoint y β)).2 ⟨Y.1, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩) =
      D.keptWeight hL Y (D.rBlock y) (y.2 Y) := by
  classical
  obtain ⟨hY, hYf⟩ := Label.mem_largeComponents_rLabel.1 Y.2
  have hφ : (f.split (D.oldPoint y β)).2 ⟨Y.1, hY⟩ = (y.2 Y).1 := by
    rw [oldPoint, split_fibrePoint]
    exact RFields.joinAt_of_notMem y.2
      (fun X hX ↦ (D.firstIntegral hX).point (D.rArg ⟨X, hX⟩ (D.rBlock y) β)) hY hYf
  rw [hφ]
  refine f.weight_congr _ _ _ _ fun b hb ↦ ?_
  by_cases hbB : b ∈ ρ.fieldBonds P Y.1 \ t.haarBonds
  · rw [keptBlock_of_mem _ _ _ _ hbB, oldPoint, toBlock_fibrePoint,
      GField.glue_of_notMem (mem_sdiff.1 hbB).2]
    refine f.rest_congr ⟨Y.1, hY⟩ _ _ ?_ b
      (mem_sdiff.2 ⟨ρ.fieldBonds_subset_regionBonds (mem_sdiff.1 hbB).1, (mem_sdiff.1 hbB).2⟩)
    rw [Function.update_self]
    exact RFields.joinAt_of_notMem _ _ hY hYf
  rw [keptBlock_of_notMem _ _ _ _ hbB]
  refine D.toBlock_oldPoint_eq hD y β hβ fun X hX hbX ↦ ?_
  by_cases hXY : X = Y.1
  · subst hXY
    refine hbB (mem_sdiff.2 ⟨?_, disjoint_left.1 (hρ _ hX).disjoint_treatedBoxBonds_haarBonds hbX⟩)
    rw [Label.RChoice.fieldBonds_eq hX (hρ _ hX)]
    exact mem_union_left _ hbX
  · exact Set.disjoint_left.1 ((hρ X hX).disjoint_bondsMeeting_treatedBox_bondsNear
      (Label.disjoint_unionSites_of_mem_largeComponents (ρ.treated_subset hX) hY hXY))
      (mem_coe.2 hbX) hb

/-- **The density of `τ_t` at the old field is the product of the densities of the first class and
of the kept components** (Core, `thm:r-operation`(v)), where the density of the integrals over the
first class does not vanish. -/
theorem weightAt_oldPoint (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab) {y : f.RSpace P hL ρ}
    {β : D.RCoord ρ} (hβ : D.density (D.rBlock y) β ≠ 0) :
    f.weightAt (D.oldPoint y β) = D.firstWeight y β * D.keptDensity y := by
  rw [weightAt, totalWeight, ← (Equiv.ofBijective _
    (Label.RChoice.bijective_largeComponents (ρ := ρ) (hL := hL))).prod_comp,
    Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun Y _ ↦ ?_)
  simp only [Equiv.ofBijective_apply, Sum.elim_inr]
  exact D.weight_toBlock_oldPoint hρ hD hβ Y

/-- **The density of the law of the old fields is the density of the first class times the density
of the measure of the new term** (Core, `thm:r-operation`(v)). -/
theorem lawDensity_eq (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab) (y : f.RSpace P hL ρ)
    (β : D.RCoord ρ) : D.lawDensity y β = D.firstDensity y β * D.keptDensity y := by
  by_cases hβ : D.density (D.rBlock y) β = 0
  · rw [lawDensity, firstDensity, hβ, zero_mul, zero_mul, zero_mul]
  · rw [lawDensity, weightAt_oldPoint D hρ hD hβ, firstDensity, mul_assoc]

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean
