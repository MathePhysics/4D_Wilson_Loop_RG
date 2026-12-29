module

public import CoreLean.WilsonLoop.Core.ComponentIntegral
public import CoreLean.WilsonLoop.Core.ComponentMass
public import CoreLean.WilsonLoop.Core.LabelExtension
public import CoreLean.WilsonLoop.Core.StageLocality

/-!
# The fields of the old region of a treated component

The measure of a small and old component `X` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:component-measure`) contains the factor `χ_{h,1/2}(F) λ_h(dF)` of the fields of the old region:
`λ_h` is the integral of the positive measure `τ⁰(v, dξ)` of the component `Z_h ∩ X` of the region of
large fields of the label of the order `h` against the Haar measure of the field `v` at scale `h` on
the bonds with an end in `Ω_h ∩ W_h^{∼1}`, restricted to `I_h(Z) = 1`: the tests of the cubes near `Z`
do not vanish.  This file defines this factor.

## Main definitions

* `Label.oldHaarBonds`: the bonds of the scale `h` on which `F` is Haar distributed.
* `Label.OldRegionFields`: the fields of the old region with the measure `τ⁰`, and the data which
  they give; `Label.OldRegionFields.ofComponentForm`: those of a term of the order `h`.
* `Label.OldRegionFields.fieldMeasure` (`λ_h`), `Label.OldRegionFields.measure`
  (`χ_{h,1/2} λ_h`), with the test function `Label.boxHalfFactorAt`.

## Main statements

* `Label.IsSmallOld.oldHaarBonds_subset_haarBonds`: if `ℓ` arises in `X` from a label of the order
  `h` (`Label.ExtendsIn`), then the bonds `oldHaarBonds` are Haar distributed bonds of that label.
* `Label.OldRegionFields.measure_le`: `χ_{h,1/2} λ_h ≤ λ_h`.  Both measures are σ-finite.

## Implementation notes

* **The old region is data** (`OldRegionFields`).  The label of the order `h` of the Core is a label
  of an earlier density, whose term carries `τ⁰`; a label of the order `n` does not contain it.
  `ofComponentForm` takes it from the component form of a term of the order `h`, in which the
  measures `τ_Z` are free of the relic terms already (`Core/ComponentForm.lean`).  It takes the
  product over the components of `Z_h` in `X`; for a small and old `X` this is one component, since
  `Z_h ∩ X` is a box (`def:treated-components`(ii)).
* **The gauge of `F`.**  `F` is the field in the gauge of `def:box-fluctuation`(iv).  The test
  `χ_{h,1/2}` is therefore read at `F` itself (`boxHalfFactorAt`), not at its gauge transform.

## References

* Core, `def:component-measure`, `def:box-fluctuation`(iv), (v), `def:density`(iv).
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

namespace Label

variable (ℓ : Label C n)

/-! ### The Haar distributed bonds of the old region -/

/-- The order `h = n - N` is at most the number of scales. -/
theorem oldOrder_le_k (ℓ : Label C n) (P : OperationParams) : P.oldOrder n ≤ C.k :=
  (Nat.sub_le _ _).trans ℓ.ord_le

section Bonds

variable (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The bonds of `T^{(h)}` on which the field `F` of `λ_h` is Haar distributed** (Core,
`def:component-measure`): those with an end in `Ω_h ∩ W_h^{∼1}` (operations of `𝗋_{h+1}`) which meet
no relic region of the scale `h`.  As in `Label.haarBonds`, the field on the bonds of a relic region
`(Y, h)` belongs to the fields of the component of `Z_h`. -/
def oldHaarBonds : Finset (Fin 4 × Site (C.cellNum (P.oldOrder n))) :=
  C.bondsMeeting _ (ℓ.oldOrder_le_k P) (ℓ.Ω (P.oldOrder n) ∩ ℓ.oldNbhd X (P.oldOrder n) 1) \
    (ℓ.relicsAt (P.oldOrder n)).biUnion fun r ↦ C.bondsMeeting _ (ℓ.oldOrder_le_k P) r.2

variable {ℓ P X}

/-- **The bonds `oldHaarBonds` are Haar distributed bonds of the label of the order `h`** from which
`ℓ` arises in `X`: in `X` the two labels have the same domain `Ω_h` and the same relic regions of
the scale `h`, and both ends of a bond with an end in `W_h^{∼1}` lie in `W_h^{∼2} ⊆ X`. -/
theorem IsSmallOld.oldHaarBonds_subset_haarBonds (hX : ℓ.IsSmallOld P X)
    {ℓ₀ : Label C (P.oldOrder n)} (h : ℓ.ExtendsIn ℓ₀ ((C.pi n ℓ.ord_le).unionSites X)) :
    ℓ.oldHaarBonds P X ⊆ ℓ₀.haarBonds := fun b hb ↦ by
  obtain ⟨hb, hr⟩ := mem_sdiff.1 hb
  have hW : ∀ {k}, k ≤ 10 → ℓ.oldNbhd X (P.oldOrder n) k ⊆ (C.pi n ℓ.ord_le).unionSites X :=
    hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt
  refine ℓ₀.mem_haarBonds.2 ⟨Scales.bondsMeeting_mono (fun x hx ↦ ?_) hb, fun h' ↦ ?_⟩
  · obtain ⟨hxΩ, hxW⟩ := mem_inter.1 hx
    exact (h.mem_Ω_iff le_rfl (hW (by omega) hxW)).1 hxΩ
  · -- a relic region of `ℓ₀` which the bond meets has a point in `X`, so it is one of `ℓ`
    obtain ⟨r, hr₀, hrm, hbr⟩ := ℓ₀.mem_relicBonds.1 h'
    have hb₂ := Scales.mem_bondsWithin.1 (bondsMeeting_oldNbhd_subset_bondsWithin
      (ℓ.oldOrder_le_k P) (Nat.le_succ _) 1 (Scales.bondsMeeting_mono inter_subset_right hb))
    have hrX : ¬ Disjoint r.2 ((C.pi n ℓ.ord_le).unionSites X) := by
      rcases Scales.mem_bondsMeeting.1 hbr with hx | hx
      exacts [not_disjoint_iff.2 ⟨_, hx, hW (by omega) hb₂.1⟩,
        not_disjoint_iff.2 ⟨_, hx, hW (by omega) hb₂.2⟩]
    exact hr (mem_biUnion.2 ⟨r, mem_relicsAt.2 ⟨(h.relics r hrm.le hrX).2 hr₀, hrm⟩, hbr⟩)

end Bonds

/-! ### The fields and their measure -/

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

variable (G) in
/-- **The fields of the old region of a component** (Core, `def:component-measure`): the fields of
the component `Z_h ∩ X` of the region of large fields of the label of the order `h`, with the
measure `τ⁰`, and the data which they and the field at scale `h` on the bonds `oldHaarBonds` give
(the variable `F`, `def:box-fluctuation`(v)).

**Debt.**  The structure does not say that the fields come from the ancestor of the order `h` of the
term of the label `ℓ`; for instance `Φ = Unit`, `τ = 0` satisfies it.  So no statement may take an
`OldRegionFields` existentially: it must be `OldRegionFields.ofComponentForm` of the ancestor. -/
structure OldRegionFields where
  /-- The fields of the component `Z_h ∩ X`. -/
  Φ : Type
  [measurableSpace : MeasurableSpace Φ]
  /-- The reference measure of the fields of `Z_h ∩ X`: `τ⁰_{Z_h ∩ X}` has the density `density`. -/
  τ : Measure Φ
  [sigmaFinite : SigmaFinite τ]
  /-- The density of `τ⁰(v, dξ)` with respect to `τ`, times the indicator of `I_h(Z) = 1`, as a function
  of the field `v` at scale `h` on the bonds `oldHaarBonds` and of the fields `ξ`. -/
  density : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × Φ → ℝ≥0
  measurable_density : Measurable density
  /-- The data `F` of the label of the order `h` near the old region, in the gauge of
  `def:box-fluctuation`(iv). -/
  data : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × Φ → Data G C.toScales
  measurable_data : Measurable data
  /-- On the Haar distributed bonds the data at scale `h` are the field at scale `h`. -/
  data_apply : ∀ p (b : ℓ.oldHaarBonds P.toOperationParams X),
    data p (P.oldOrder n) b.1.1 b.1.2 = p.1 b

attribute [instance] OldRegionFields.measurableSpace OldRegionFields.sigmaFinite

variable [CompactSpace G.carrier]

/-- **The test function `χ_{h,1/2}(F)`** (Core, `def:box-fluctuation`(v)) as a function of the data
`F` in the gauge of (iv); `Label.boxHalfFactor` is this function of the gauged data
(`boxHalfFactor_eq_boxHalfFactorAt`). -/
def boxHalfFactorAt (F : Data G C.toScales) : ℝ :=
  softChi 𝔫.κs (2 * ℓ.boxHalfTest P X 𝔫 F / 𝔫.ε (P.oldOrder n))

theorem boxHalfFactor_eq_boxHalfFactorAt (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    ℓ.boxHalfFactor P X 𝔫 R W₀ W =
      ℓ.boxHalfFactorAt P X 𝔫 (ℓ.boxGaugedData P.toOperationParams X R W₀ W) :=
  rfl

theorem measurable_boxHalfFactorAt : Measurable (ℓ.boxHalfFactorAt P X 𝔫) :=
  (measurable_softChi _).comp (((ℓ.measurable_boxHalfTest P X 𝔫).const_mul 2).div_const _)

variable {ℓ P X}

/-- **The measure `λ_h`** (Core, `def:component-measure`): the integral of `τ⁰(v, dξ)` against the Haar
measure of the field `v` at scale `h` on the bonds `oldHaarBonds`, restricted to `I_h(Z) = 1`. -/
def OldRegionFields.fieldMeasure (O : ℓ.OldRegionFields G P X) :
    Measure ((ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ) :=
  ((Measure.pi fun _ ↦ haar G).prod O.τ).withDensity fun p ↦ (O.density p : ℝ≥0∞)

/-- **The measure `χ_{h,1/2}(F) λ_h(dF)` of the old region** (Core, `def:component-measure`). -/
def OldRegionFields.measure (O : ℓ.OldRegionFields G P X) :
    Measure ((ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ) :=
  O.fieldMeasure.withDensity fun F ↦ ENNReal.ofReal (ℓ.boxHalfFactorAt P X 𝔫 (O.data F))

instance (O : ℓ.OldRegionFields G P X) : SigmaFinite O.fieldMeasure :=
  SigmaFinite.withDensity _

instance (O : ℓ.OldRegionFields G P X) : SigmaFinite (O.measure 𝔫) :=
  SigmaFinite.withDensity_ofReal _

theorem OldRegionFields.measurable_boxHalfFactorAt_data (O : ℓ.OldRegionFields G P X) :
    Measurable fun F ↦ ℓ.boxHalfFactorAt P X 𝔫 (O.data F) :=
  (ℓ.measurable_boxHalfFactorAt P X 𝔫).comp O.measurable_data

/-- **`χ_{h,1/2} λ_h ≤ λ_h`**: the test function takes its values in `[0, 1]`. -/
theorem OldRegionFields.measure_le (O : ℓ.OldRegionFields G P X) :
    O.measure 𝔫 ≤ O.fieldMeasure := by
  refine (withDensity_mono (ae_of_all _ fun F ↦ ?_)).trans withDensity_one.le
  exact ENNReal.ofReal_le_one.2 (softChi_mem_Icc _ _).2

/-! ### The fields of a term of the order `h` -/

/-- The field of a term of the order `h` at which its data and densities are read: the values `p` of the
field at scale `h` on the bonds `oldHaarBonds` and of the fields of the components in `X`, the field
`1` on the other Haar distributed bonds, and the values `base` of the fields of the other components. -/
def oldRegionPoint {t : CoreTerm C G (P.oldOrder n)} (f : t.ComponentForm) (base : f.Fields)
    (p : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × ∀ Z : {Z : t.label.largeComponents //
      (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X}, f.Φ Z.1) : t.Field :=
  f.fibrePoint
    (fun Z ↦ if h : (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X
      then p.2 ⟨Z, h⟩ else base Z)
    fun b ↦ if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X then p.1 ⟨b, h⟩ else 1

theorem measurable_oldRegionPoint {t : CoreTerm C G (P.oldOrder n)} (f : t.ComponentForm)
    (base : f.Fields) : Measurable (oldRegionPoint (ℓ := ℓ) (P := P) (X := X) f base) := by
  have h₁ : Measurable fun (φ : ∀ Z : {Z : t.label.largeComponents //
      (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X}, f.Φ Z.1)
      (Z : t.label.largeComponents) ↦
      if h : (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X
      then φ ⟨Z, h⟩ else base Z := by
    refine .of_eval fun Z ↦ ?_
    split_ifs with h
    exacts [measurable_pi_apply _, measurable_const]
  have h₂ : Measurable fun (V : ℓ.oldHaarBonds P.toOperationParams X → G.carrier)
      (b : t.haarBonds) ↦
      if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X then V ⟨b, h⟩ else 1 := by
    refine .of_eval fun b ↦ ?_
    split_ifs with h
    exacts [measurable_pi_apply _, measurable_const]
  exact f.measurable_fibrePoint.comp ((h₁.comp measurable_snd).prodMk (h₂.comp measurable_fst))

/-- **The fields of the old region from a term of the order `h`** (Core, `def:component-measure`):
the fields of the components `Z` of its region `Z_h` of large fields in `X` with the measures `τ` of its
component form (`DensityTerm.ComponentForm`), the density `∏_Z w_Z` where the tests of the cubes near
each `Z` do not vanish (`CoreTerm.massDensity`), and the data of the term.  They are read at the
field `1` on the other Haar distributed bonds and at the values `base` of the fields of the other
components.

The label of the term is one from which `ℓ` arises in `X` (`hA`): it has the sets and the relic
regions of `ℓ` up to the scale `h` in `X`.

**Debt.**  The Core takes the ancestor of the order `h` of the term of `ℓ`.  The hypothesis `hA`
compares the labels only; that the term itself is the ancestor, with its measures `τ` and its data,
is not asked, since a term of a density does not record its history. -/
def OldRegionFields.ofComponentForm {t : CoreTerm C G (P.oldOrder n)} (f : t.ComponentForm)
    (hf : f.StateLocal) (H : HistoryTests C G) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hA : ℓ.ExtendsIn t.label ((C.pi n ℓ.ord_le).unionSites X)) (base : f.Fields) :
    ℓ.OldRegionFields G P X where
  Φ := ∀ Z : {Z : t.label.largeComponents //
    (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X}, f.Φ Z.1
  τ := Measure.pi fun Z ↦ f.τ Z.1
  density p := ∏ Z, if H.regionTest (P.oldOrder n) t.label.ord_le
    (t.label.densityTestRegion ∩ t.label.testNbhd Z.1) (t.toBlock (oldRegionPoint f base p)) = 0
      then 0 else f.weight Z.1 (t.toBlock (oldRegionPoint f base p)) (p.2 Z)
  measurable_density := by
    have h₀ := t.measurable_toBlock.comp (measurable_oldRegionPoint (ℓ := ℓ) (P := P) (X := X) f base)
    exact Finset.measurable_fun_prod _ fun Z _ ↦ Measurable.ite
      (measurableSet_eq_fun ((H.measurable_regionTest _ _ _).comp h₀) measurable_const)
      measurable_const ((f.measurable_weight Z.1).comp
        (h₀.prodMk ((measurable_pi_apply Z).comp measurable_snd)))
  data p := t.data (oldRegionPoint f base p)
  measurable_data := t.measurable_data.comp (measurable_oldRegionPoint f base)
  data_apply p b := by
    rw [hf.data_self, oldRegionPoint, DensityTerm.ComponentForm.toBlock_fibrePoint,
      GField.glue_of_mem (hX.oldHaarBonds_subset_haarBonds hA b.2), dite_eq_left b.2]

end Label

end WilsonLoop

end CoreLean
