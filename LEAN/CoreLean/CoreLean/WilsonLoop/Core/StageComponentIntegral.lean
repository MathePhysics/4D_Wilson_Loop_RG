module

public import CoreLean.WilsonLoop.Core.ComponentIntegralChangeOfVariables
public import CoreLean.WilsonLoop.Core.ComponentNearData
public import CoreLean.WilsonLoop.Core.StageChainEnds
public import CoreLean.WilsonLoop.Core.StageChainLocalData
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ProdProdProdComm

/-!
# The integral of a component in the coordinates of the stages

The integral `𝐓'_n(X)` over the old fields of a small and old component `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:r-operation`(v), `lem:stage-coordinates`(iii)) is
the composite of the stages `h, …, n - 1` of the operation, from the variables of the level `n` to
the data of the stages (`Label.IsSmallOld.stageChain`), at fixed values of the fields which the
stages do not integrate.  This file builds it as a `DensityTerm.ComponentForm.ComponentIntegral`
and proves that it is a change of variables.

* **The variables.**  The argument `W` of the integral, the field on the bonds of `X` off its box,
  is the field on the slab and the Haar field near `X` (`Label.offBoxEquiv`).  The coordinates `β`
  are the variables of the level `n` other than the field on the slab (`Label.stageOtherSpace`) and
  the rest of the Haar block of the data of the stages (`HaarBlock.stageOldFieldsEquiv`).
* **The parameters.**  The Haar field near `X` and the rest of the block are the fields which the
  stages do not integrate: the chain starts from the local data `V₀ = localData (W_near, r)` of
  these parameters (`HaarBlock.localData`), which at the field of the term are the data of the label
  where the stages read them (`HaarBlock.IsLocalOn.stageChain_data_eq`).
* **The old fields.**  `point (W, β)` puts the image of the chain at the level `h`, the data of the
  stages, together with the rest `r` (`HaarBlock.stageOldFieldsEquiv`).
* **The density** is the product of the densities of the stages on the domain of the chain
  (`stageChainDomain`, `stageChainWeight`), cut off to a measurable set `R` of parameters.

## Main definitions

* `CoreLean.WilsonLoop.Label.offBoxEquiv`: the field off the box as the field on the slab and the
  Haar field near `X`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.componentIntegral`: the integral of the
  component in the coordinates of the stages.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock.IsRestFiniteOn`: the rests of a block
  lie in a set of finite measure on a set of fields.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock.stageCarrier`: the old fields near `X`
  which the integral reaches: parameters in `R`, data of the stages in the image of the chain.

## Main statements

* `MinimiserConstants.IsStageNumbers.isChangeOfVariables_componentIntegral`: the integral is a
  change of variables onto `stageCarrier` (`eq:stage-jacobian`): `isChangeOfVariables_stageChain`
  at each value of the parameters, integrated over them
  (`IsStageNumbers.isChangeOfVariables_stageChain_prodMk`), and transported to the variables of the
  integral and to the old fields by measure-preserving equivalences.
* `DensityTerm.ComponentForm.HaarBlock.IsLocalOn.nearFields_mem_stageCarrier`: the old fields near
  `X` at a field of the term are in `stageCarrier` if its parameters are in `R` and the data of the
  stages are in the image of the composite at the data of the label: for a block in local form on
  the layers which meet `X`, the composite reads the data of the label as the local data of the
  parameters (`IsLocalOn.stageChainDomain_data_eq`).

## Implementation notes

The cut-off `R` of the parameters is the Lean form of the Core's restriction of the outer variables
to balls.  The Core integrates over all the old fields of `X` (`thm:r-operation`(v): the field
`B'`, the stage coordinates `B_j`, the outer variables `A'_j`, the fields of the order `h`), and so
does `ComponentIntegral`: the rest of the block is among the coordinates.  The outer variables
carry the Lebesgue measure on all of `LieSpace`, and the Core restricts `dA'_j` to the balls
`g_j ‖A'(b)‖ ≤ a_8/2` (`def:step-operation`; in the Lean, the integrand vanishes outside
`outerPreDomain`).  Here this restriction is a cut-off of the density to a measurable set `R` of
parameters (the Haar field near `X` and the rest), given with the integral; a block whose rests of
the support of the integrand lie in a set of finite measure (`HaarBlock.IsRestFiniteOn`) has
such a set.

The integral does not depend on `x₀` and `c₀` in `localData`: for a block in local form, the
composite of the stages, its domain and its density read the local data only where they are the
data of the label (`IsLocalOn.stageChain_data_eq`), and every parameter is the parameter of a field
of the term.

## References

* Core, `thm:r-operation`(v), `lem:stage-coordinates`(iii), `eq:stage-jacobian`,
  `def:successive-sequences`(ii), `def:component-measure`.
-/

@[expose] public section

open Finset MeasureTheory Function

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

/-! ### The field off the box: the slab and the Haar field near `X` -/

section OffBox

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The bonds of `X` off its box are those of the slab and the Haar distributed ones.** -/
theorem offBoxBonds_eq_slabBonds_union_nearHaarBonds :
    ℓ.offBoxBonds P X = ℓ.slabBonds P X ∪ ℓ.nearHaarBonds P X := by
  ext b
  rw [mem_union, mem_slabBonds, mem_nearHaarBonds]
  tauto

theorem disjoint_slabBonds_nearHaarBonds : Disjoint (ℓ.slabBonds P X) (ℓ.nearHaarBonds P X) :=
  disjoint_slabBonds_haarBonds.mono_right inter_subset_right

variable (ℓ P X) (G : GaugeGroup N)

/-- **The field on the bonds of `X` off its box as the field on the slab and the Haar field near
`X`** (`offBoxBonds_eq_slabBonds_union_nearHaarBonds`). -/
def offBoxEquiv : (ℓ.offBoxBonds P X → G.carrier) ≃ᵐ
    (ℓ.slabBonds P X → G.carrier) × (ℓ.nearHaarBonds P X → G.carrier) :=
  MeasurableEquiv.piFinsetUnionSplit (α := fun _ ↦ G.carrier)
    offBoxBonds_eq_slabBonds_union_nearHaarBonds disjoint_slabBonds_nearHaarBonds

variable {ℓ P X G}

@[simp]
theorem offBoxEquiv_apply_fst (W : ℓ.offBoxBonds P X → G.carrier) (b : ℓ.slabBonds P X) :
    (ℓ.offBoxEquiv P X G W).1 b = W ⟨b, slabBonds_subset_offBoxBonds b.2⟩ :=
  rfl

@[simp]
theorem offBoxEquiv_apply_snd (W : ℓ.offBoxBonds P X → G.carrier) (b : ℓ.nearHaarBonds P X) :
    (ℓ.offBoxEquiv P X G W).2 b = W ⟨b, (mem_inter.1 b.2).1⟩ :=
  rfl

/-- **The splitting of the field off the box preserves the Haar measures.** -/
theorem measurePreserving_offBoxEquiv [CompactSpace G.carrier] :
    MeasurePreserving (ℓ.offBoxEquiv P X G) (Measure.pi fun _ ↦ haar G)
      ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G)) :=
  measurePreserving_piFinsetUnionSplit (fun _ ↦ haar G) _ _

end OffBox

/-! ### The variables of the level `n` other than the field on the slab -/

section Other

variable {C : CubeSystem} {j : ℕ} (ℓ : Label C (j + 1)) (P : ROperationParams)
  (X : Finset (C.pi (j + 1) ℓ.ord_le).Idx) {G : GaugeGroup N} (hG : G.LieInput)

/-- **The variables of the level `n` other than the field on the slab**
(`IsSmallOld.stageSlabEquiv`): the averages of `𝖼(D_j)` off the slab and the coordinates `B_j`. -/
abbrev stageOtherSpace : Type :=
  (i : ↥(ℓ.stageChainIndex P.toOperationParams X
    (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) \ ℓ.slabIndex P X)) →
      FieldOrCoord G hG C.toScales.Bond i.1

/-- The measure of the variables of the level `n` other than the field on the slab. -/
abbrev stageOtherMeasure [CompactSpace G.carrier] : Measure (ℓ.stageOtherSpace P X hG) :=
  Measure.pi fun i ↦ fieldOrCoordMeasure G hG C.toScales.Bond i.1

end Other

end Label

/-! ### Blocks whose rests are bounded on a set of fields -/

namespace DensityTerm.ComponentForm.HaarBlock

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}
  {t : CoreTerm C G n} {f : t.ComponentForm} {X : t.label.largeComponents} {κ : Type} [Fintype κ]
  {bond : κ → C.toScales.Bond}

/-- **The rests of a block lie in a set of finite measure on a set `s` of fields** (Core,
`def:step-operation`, `thm:r-operation`(v)): the rests of the old fields of `X` at the fields of `s`
lie in a measurable set of finite measure.  For `s` the support of the integrand of a term of the
construction, it is the restriction of the outer variables `A'_j`, the coordinates of the rest with
an infinite measure, to the balls `g_j ‖A'(b)‖ ≤ a_8/2`. -/
def IsRestFiniteOn (B : f.HaarBlock X κ bond) (s : Set t.Field) : Prop :=
  ∃ R', MeasurableSet R' ∧ B.factor.restMeasure R' < ⊤ ∧
    ∀ y ∈ s, (B.factor.equiv ((f.split y).2 X)).2 ∈ R'

variable {B : f.HaarBlock X κ bond} {s s' : Set t.Field}

theorem IsRestFiniteOn.mono (h : B.IsRestFiniteOn s') (hs : s ⊆ s') : B.IsRestFiniteOn s :=
  let ⟨R', hR'm, hR', hR's⟩ := h
  ⟨R', hR'm, hR', fun y hy ↦ hR's y (hs hy)⟩

/-- The rests of a block whose rest measure is finite lie in a set of finite measure on every set
of fields. -/
theorem isRestFiniteOn_of_isFiniteMeasure [IsFiniteMeasure B.factor.restMeasure]
    (s : Set t.Field) : B.IsRestFiniteOn s :=
  ⟨Set.univ, MeasurableSet.univ, measure_lt_top _ _, fun _ _ ↦ Set.mem_univ _⟩

end DensityTerm.ComponentForm.HaarBlock

/-! ### The equivalences of the variables -/

namespace DensityTerm.ComponentForm.HaarBlock

open Label

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {j : ℕ}
  {t : CoreTerm C G (j + 1)} {f : t.ComponentForm} {P : ROperationParams}
  {X : t.label.largeComponents}
  (B : f.HaarBlock X (t.label.stageHaarIndex P.toOperationParams X)
    (t.label.stageHaarBond P.toOperationParams X))
  (hX : t.label.IsSmallOld P.toOperationParams X) (hℓ : t.label.IsolatedRelics) (hG : G.LieInput)

/-- **The variables of the integral as the parameters and the variables of the level `n`**:
`(W, (o, r))` becomes `((W_near, r), y)`, with `y` the variables of the level `n` whose field on
the slab is `W_slab` and whose others are `o` (`offBoxEquiv`, `stageSlabEquiv`). -/
def stageVarEquiv :
    (t.label.offBoxBonds P X → G.carrier) × (t.label.stageOtherSpace P X hG × B.factor.Rest) ≃ᵐ
      ((t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest) ×
        t.label.stageChainSpace P.toOperationParams X hG
          (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) :=
  ((MeasurableEquiv.prodCongr (t.label.offBoxEquiv P X G) (.refl _)).trans
    (MeasurableEquiv.prodProdProdComm.trans MeasurableEquiv.prodComm)).trans
      (MeasurableEquiv.prodCongr (.refl _) (hX.stageSlabEquiv hG hℓ).symm)

theorem stageVarEquiv_apply
    (p : (t.label.offBoxBonds P X → G.carrier) × (t.label.stageOtherSpace P X hG × B.factor.Rest)) :
    B.stageVarEquiv hX hℓ hG p = (((t.label.offBoxEquiv P X G p.1).2, p.2.2),
      (hX.stageSlabEquiv hG hℓ).symm ((t.label.offBoxEquiv P X G p.1).1, p.2.1)) :=
  rfl

/-- **The splitting of the variables of the integral preserves the measures.** -/
theorem measurePreserving_stageVarEquiv :
    MeasurePreserving (B.stageVarEquiv hX hℓ hG)
      ((Measure.pi fun _ ↦ haar G).prod
        ((t.label.stageOtherMeasure P X hG).prod B.factor.restMeasure))
      (((Measure.pi fun _ ↦ haar G).prod B.factor.restMeasure).prod
        (t.label.stageChainMeasure P.toOperationParams X hG
          (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))))) :=
  ((MeasurableEquiv.measurePreserving_prodCongr measurePreserving_offBoxEquiv
    (MeasurePreserving.id _)).trans ((measurePreserving_prodProdProdComm _ _ _ _).trans
      Measure.measurePreserving_swap)).trans
    (MeasurableEquiv.measurePreserving_prodCongr (MeasurePreserving.id _)
      ((hX.measurePreserving_stageSlabEquiv hG hℓ).symm _))

/-- **The parameters and the variables of the level `h` as the old fields near `X`**:
`((W_near, r), y)` becomes `(W_near, φ_X)`, with `φ_X` the old fields of `X` whose data of the
stages are `y` and whose rest is `r` (`stageOldFieldsEquiv`). -/
def stageNearEquiv :
    ((t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest) ×
        t.label.stageChainSpace P.toOperationParams X hG (P.oldOrder (j + 1)) ≃ᵐ
      f.NearFields P X :=
  MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (.refl _)
    (MeasurableEquiv.prodComm.trans (B.stageOldFieldsEquiv hX hG).symm))

theorem stageNearEquiv_apply
    (q : ((t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest) ×
      t.label.stageChainSpace P.toOperationParams X hG (P.oldOrder (j + 1))) :
    B.stageNearEquiv hX hG q = (q.1.1, (B.stageOldFieldsEquiv hX hG).symm (q.2, q.1.2)) :=
  rfl

/-- **The identification of the old fields near `X` preserves the measures.** -/
theorem measurePreserving_stageNearEquiv :
    MeasurePreserving (B.stageNearEquiv hX hG)
      (((Measure.pi fun _ ↦ haar G).prod B.factor.restMeasure).prod
        (t.label.stageChainMeasure P.toOperationParams X hG (P.oldOrder (j + 1))))
      ((Measure.pi fun _ ↦ haar G).prod (f.τ X)) :=
  (measurePreserving_prodAssoc _ _ _).trans
    (MeasurableEquiv.measurePreserving_prodCongr (MeasurePreserving.id _)
      (Measure.measurePreserving_swap.trans
        ((B.measurePreserving_stageOldFieldsEquiv hX hG).symm _)))

variable (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (x₀ : t.Field)
  (c₀ : t.label.stageHaarIndex P.toOperationParams X → G.carrier)
  (R : Set ((t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest))

/-- **The old fields of `X` at a point of the integral in the coordinates of the stages** (Core,
`thm:r-operation`(v), `lem:stage-coordinates`(iii)): at the field `W` off the box and the
coordinates `(o, r)`, the composite of the stages at the local data of the parameters
`(W_near, r)`, applied to the variables of the level `n` with the field `W_slab` on the slab and
the others `o`, gives the data of the stages; with the rest `r` of the block they are the old
fields of `X`. -/
def stagePoint (p : (t.label.offBoxBonds P X → G.carrier) ×
    (t.label.stageOtherSpace P X 𝔫.cubeTest.hG × B.factor.Rest)) : f.Φ X :=
  (B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG).symm
    (hX.stageChain hL 𝔫 (B.localData P x₀ c₀ (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG p).1) 0
      (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG p).2, (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG p).1.2)

/-- **The density of the integral in the coordinates of the stages** (Core, `eq:stage-jacobian`):
the product of the densities of the stages on the domain of the composite, at the local data of
the parameters, where the parameters lie in `R`, and `0` elsewhere. -/
def stageJacobian (p : (t.label.offBoxBonds P X → G.carrier) ×
    (t.label.stageOtherSpace P X 𝔫.cubeTest.hG × B.factor.Rest)) : ℝ≥0∞ :=
  ((B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG ⁻¹' (R ×ˢ Set.univ)).indicator
    ((uncurry fun q ↦ (hX.stageChainDomain hL 𝔫 (B.localData P x₀ c₀ q)).indicator
      (hX.stageChainWeight hL 𝔫 (B.localData P x₀ c₀ q))) ∘ B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG))
    p

theorem stageJacobian_ne_top (p : (t.label.offBoxBonds P X → G.carrier) ×
    (t.label.stageOtherSpace P X 𝔫.cubeTest.hG × B.factor.Rest)) :
    B.stageJacobian hX hℓ hL 𝔫 x₀ c₀ R p ≠ ∞ := by
  unfold stageJacobian
  by_cases h : p ∈ B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG ⁻¹' (R ×ˢ Set.univ)
  · rw [Set.indicator_of_mem h, comp_apply, uncurry]
    by_cases h' : (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG p).2 ∈
        hX.stageChainDomain hL 𝔫 (B.localData P x₀ c₀ (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG p).1)
    · rw [Set.indicator_of_mem h']
      exact hX.stageChainWeight_ne_top hL 𝔫 _ _
    · rw [Set.indicator_of_notMem h']
      exact ENNReal.zero_ne_top
  · rw [Set.indicator_of_notMem h]
    exact ENNReal.zero_ne_top

/-- The density of the integral in the coordinates of the stages is monotone in the cut-off. -/
theorem stageJacobian_mono {R R' : Set ((t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest)}
    (h : R ⊆ R') :
    B.stageJacobian hX hℓ hL 𝔫 x₀ c₀ R ≤ B.stageJacobian hX hℓ hL 𝔫 x₀ c₀ R' :=
  Set.indicator_le_indicator_of_subset (Set.preimage_mono (Set.prod_mono h subset_rfl))
    fun _ ↦ zero_le

/-- **The old fields near `X` which the integral in the coordinates of the stages reaches**: those
whose parameters (the Haar field near `X` and the rest of the block) lie in `R`, and whose data of
the stages lie in the image of the domain of the composite at the local data of the parameters. -/
def stageCarrier : Set (f.NearFields P X) :=
  {φ | (φ.1, (B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG φ.2).2) ∈ R ∧
    (B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG φ.2).1 ∈
      hX.stageChain hL 𝔫 (B.localData P x₀ c₀ (φ.1, (B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG φ.2).2))
        0 '' hX.stageChainDomain hL 𝔫
          (B.localData P x₀ c₀ (φ.1, (B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG φ.2).2))}

theorem stageCarrier_eq_image :
    B.stageCarrier hX hL 𝔫 x₀ c₀ R = B.stageNearEquiv hX 𝔫.cubeTest.hG ''
      ({q | q.2 ∈ hX.stageChain hL 𝔫 (B.localData P x₀ c₀ q.1) 0 ''
        hX.stageChainDomain hL 𝔫 (B.localData P x₀ c₀ q.1)} ∩ R ×ˢ Set.univ) := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  ext φ
  exact and_comm.trans (and_congr Iff.rfl (and_iff_left trivial).symm)

/-- **The variables of the level `h` among the old fields of `X` are the data of the label** on the
bonds of the data of the stages (`stageOldFieldsEquiv_fst_apply`), as a point of these
variables. -/
theorem stageOldFieldsEquiv_split_fst (x : t.Field) :
    (B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG ((f.split x).2 X)).1 =
      (hX.stageOldEquiv 𝔫.cubeTest.hG).symm
        fun k ↦ (t.data x).toBond (t.label.stageHaarBond P.toOperationParams X k) := by
  change (hX.stageOldEquiv 𝔫.cubeTest.hG).symm (B.factor.equiv ((f.split x).2 X)).1 = _
  congr 1
  funext k
  exact (B.data_eq x k).symm

variable {B hL 𝔫}

/-- **The domain of the composite of the stages at the data of the label is that at the local
data** (`IsLocalOn.stageChain_data_eq`, `IsLocalOn.stageStepSet_data_eq`). -/
theorem IsLocalOn.stageChainDomain_data_eq (hs : f.StateLocal) (hc : f.ComponentLocal)
    (hl : B.IsLocalOn (t.label.componentLayerBonds X)) (x : t.Field) :
    hX.stageChainDomain hL 𝔫 (t.data x) =
      hX.stageChainDomain hL 𝔫 (B.localData P x₀ c₀ (B.localParam P x)) := by
  unfold Label.IsSmallOld.stageChainDomain
  rw [hl.stageChain_data_eq hs hc hX hL 𝔫 x₀ c₀ x, hl.stageStepSet_data_eq hs hc hX hL 𝔫 x₀ c₀ x]

/-- **The old fields near `X` at a field of the term are reached by the integral in the
coordinates of the stages** if its parameters lie in `R` and the data of the label on the bonds of
the data of the stages lie in the image of the composite at the data of the label: the composite
reads the data of the label as the local data of the parameters (`IsLocalOn.stageChain_data_eq`). -/
theorem IsLocalOn.nearFields_mem_stageCarrier (hs : f.StateLocal) (hc : f.ComponentLocal)
    (hl : B.IsLocalOn (t.label.componentLayerBonds X)) {x : t.Field}
    (hR : B.localParam P x ∈ R)
    (himg : (hX.stageOldEquiv 𝔫.cubeTest.hG).symm
        (fun k ↦ (t.data x).toBond (t.label.stageHaarBond P.toOperationParams X k)) ∈
      hX.stageChain hL 𝔫 (t.data x) 0 '' hX.stageChainDomain hL 𝔫 (t.data x)) :
    f.nearFields P X x ∈ B.stageCarrier hX hL 𝔫 x₀ c₀ R := by
  refine ⟨hR, ?_⟩
  rw [hl.stageChainDomain_data_eq hX x₀ c₀ hs hc, hl.stageChain_data_eq hs hc hX hL 𝔫 x₀ c₀ x,
    ← B.stageOldFieldsEquiv_split_fst hX 𝔫 x] at himg
  exact himg

end DensityTerm.ComponentForm.HaarBlock

/-! ### The integral of a component in the coordinates of the stages -/

namespace MinimiserConstants

open Label DensityTerm.ComponentForm DensityTerm.ComponentForm.HaarBlock

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {j : ℕ} {t : CoreTerm C G (j + 1)}
  {f : t.ComponentForm} {P : ROperationParams} {X : t.label.largeComponents}
  (hN : K.IsStageNumbers hr hG eMc c 𝔫 P (j + 1)) (hc : K.IsStageConstant hr hG c)
  (B : f.HaarBlock X (t.label.stageHaarIndex P.toOperationParams X)
    (t.label.stageHaarBond P.toOperationParams X))
  (hX : t.label.IsSmallOld P.toOperationParams X) (hℓ : t.label.IsolatedRelics) (hL : 28 ≤ C.L)
  (x₀ : t.Field) (c₀ : t.label.stageHaarIndex P.toOperationParams X → G.carrier)
  {R : Set ((t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest)}

/-- **The integral `𝐓'_n(X)` of a small and old component in the coordinates of the stages** (Core,
`thm:r-operation`(v), `lem:stage-coordinates`(iii), `eq:stage-jacobian`): the coordinates are the
variables of the level `n` other than the field on the slab and the rest of the Haar block of the
data of the stages, with the product of their measures; the old fields are those of `stagePoint`,
the image of the composite of the stages at the local data of the parameters; the density is the
product of the densities of the stages on the domain of the composite (`stageJacobian`), cut off to
the parameters in `R`, the Core's balls of the outer variables (implementation notes).  It does not
depend on `x₀` and `c₀` for a block in local form (implementation notes). -/
def IsStageNumbers.componentIntegral (hR : MeasurableSet R) : f.ComponentIntegral P X where
  Coord := t.label.stageOtherSpace P X 𝔫.cubeTest.hG × B.factor.Rest
  ν := (t.label.stageOtherMeasure P X 𝔫.cubeTest.hG).prod B.factor.restMeasure
  point := B.stagePoint hX hℓ hL 𝔫 x₀ c₀
  measurable_point := (B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG).symm.measurable.comp <|
    ((hN.measurable_stageChain_uncurry hc hX hL (m := 0) (Nat.zero_le _)).comp
      (((B.measurable_localData P x₀ c₀).comp measurable_fst).prodMk measurable_snd |>.comp
        (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG).measurable)).prodMk
      (measurable_snd.comp (measurable_fst.comp (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG).measurable))
  dens p := (B.stageJacobian hX hℓ hL 𝔫 x₀ c₀ R p).toNNReal
  measurable_dens := ENNReal.measurable_toNNReal.comp <| Measurable.indicator
    (((hN.measurable_stageChainDensity_uncurry hc hX hL).uncurry_comp_left
      (B.measurable_localData P x₀ c₀)).comp (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG).measurable)
    ((B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG).measurable (hR.prod MeasurableSet.univ))

include hN hc in
/-- The old fields which the integral in the coordinates of the stages reaches are a Borel set. -/
theorem IsStageNumbers.measurableSet_stageCarrier (hR : MeasurableSet R) :
    MeasurableSet (B.stageCarrier hX hL 𝔫 x₀ c₀ R) := by
  rw [stageCarrier_eq_image]
  exact (B.stageNearEquiv hX 𝔫.cubeTest.hG).measurableSet_image.2 <|
    (MeasurableSet.setOf_mem_prod_comp
      (s := fun V ↦ hX.stageChain hL 𝔫 V 0 '' hX.stageChainDomain hL 𝔫 V)
      (hN.measurableSet_stageChainImage_uncurry hc hX hL)
      (B.measurable_localData P x₀ c₀)).inter (hR.prod MeasurableSet.univ)

/-- **The integral of a component in the coordinates of the stages is a change of variables onto
`stageCarrier`** (Core, `thm:r-operation`(v), `lem:stage-coordinates`(iii), `eq:stage-jacobian`):
`(W, β) ↦ (W_near, φ_X(W, β))` carries `J(W, β) dW dν(β)` to the product of the Haar measure near
`X` and of `τ_X`, restricted to the old fields whose parameters lie in `R` and whose data of the
stages lie in the image of the composite.  It is `isChangeOfVariables_stageChain` at each value of
the parameters, integrated over them (`isChangeOfVariables_stageChain_prodMk`), and transported by
the identifications of the variables (`stageVarEquiv`) and of the old fields (`stageNearEquiv`). -/
theorem IsStageNumbers.isChangeOfVariables_componentIntegral (hR : MeasurableSet R) :
    (hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR).IsChangeOfVariables
      (B.stageCarrier hX hL 𝔫 x₀ c₀ R) := by
  have hT := MeasurableSet.setOf_mem_prod_comp
    (s := fun V ↦ hX.stageChain hL 𝔫 V 0 '' hX.stageChainDomain hL 𝔫 V)
    (hN.measurableSet_stageChainImage_uncurry hc hX hL) (B.measurable_localData P x₀ c₀)
  have h1 := hN.isChangeOfVariables_stageChain_prodMk hc hX hL
    (κ := ((Measure.pi fun _ ↦ haar G).prod B.factor.restMeasure).restrict R)
    (B.measurable_localData P x₀ c₀)
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict hT] at h1
  have h2 := h1.transport (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG).measurableEmbedding
    (B.measurePreserving_stageVarEquiv hX hℓ 𝔫.cubeTest.hG)
    (B.stageNearEquiv hX 𝔫.cubeTest.hG).measurableEmbedding
    (B.measurePreserving_stageNearEquiv hX 𝔫.cubeTest.hG)
  rw [Measure.isChangeOfVariables_restrict_iff_indicator
    ((B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG).measurable (hR.prod MeasurableSet.univ))] at h2
  rw [ComponentIntegral.isChangeOfVariables_iff (hN.measurableSet_stageCarrier hc B hX hL x₀ c₀ hR),
    stageCarrier_eq_image]
  exact h2.congr_density (ae_of_all _ fun p ↦
    (ENNReal.coe_toNNReal (B.stageJacobian_ne_top hX hℓ hL 𝔫 x₀ c₀ R p)).symm)

/-- **The mass of the integral in the coordinates of the stages is monotone in the cut-off**: the
density is the indicator of the cut-off times a density which does not depend on it. -/
theorem IsStageNumbers.mass_componentIntegral_mono {R' : Set ((t.label.nearHaarBonds P X →
    G.carrier) × B.factor.Rest)} (hR : MeasurableSet R) (hR' : MeasurableSet R') (h : R ⊆ R')
    (W : t.label.offBoxBonds P X → G.carrier) :
    (hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR).mass W ≤
      (hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR').mass W :=
  lintegral_mono fun _ ↦ ENNReal.coe_le_coe.2 <| ENNReal.toNNReal_mono
    (B.stageJacobian_ne_top hX hℓ hL 𝔫 x₀ c₀ R' _) (B.stageJacobian_mono hX hℓ hL 𝔫 x₀ c₀ h _)

end MinimiserConstants

end WilsonLoop

end CoreLean
