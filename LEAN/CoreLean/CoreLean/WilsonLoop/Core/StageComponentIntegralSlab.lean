module

public import CoreLean.WilsonLoop.Core.AveragedData
public import CoreLean.WilsonLoop.Core.StageChainImage
public import CoreLean.WilsonLoop.Core.StageComponentIntegral

/-!
# The integral of a component in the coordinates of the stages lies over the field on the slab

The integral `𝐓'_n(X)` of a small and old component `X` in the coordinates of the stages
(`MinimiserConstants.IsStageNumbers.componentIntegral`; Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:r-operation`(v), `lem:stage-coordinates`) fixes the
field `W` on the bonds of `X` off its box, and the old fields of `X` which it gives lie over the
field `V_n` on the slab (`ComponentIntegral.IsOverSlab`; Core, `eq:preparatory-field`).

On the domain of the composite of the stages, the image of a point at the level `h + m` has the
fields of the successive data `V^{(m)}` of the data `V` of the label which it gives
(`IsStageNumbers.stageChain_mem_stageChainFieldSet`): the averages `W` of a stage are those of the
field `Ψ(W, g_j B)` which it gives (`thm:fluctuation-coordinates`(i)).  So the field on the slab,
a variable of the level `n`, is the datum of `V^{(n-h)}` there, which for data that are averages off
the domains of the label (`CoreTerm.HasAveragedData`) is the datum `V_n` of the label, the block
field.

## Main statements

* `Label.IsSmallOld.stageSlabEquiv_symm_apply_slab`,
  `Label.IsSmallOld.stageSlabEquiv_symm_apply_of_notMem_slab`: the field on the slab and the other
  variables among the variables of the level `n`.
* `MinimiserConstants.IsStageNumbers.isOverSlab_componentIntegral`: the integral of a component in
  the coordinates of the stages lies over the field on the slab, for a term whose state is local,
  whose data are averages off the domains, and a Haar block in local form.

## References

* Core, `eq:preparatory-field`, `lem:stage-coordinates`, `thm:fluctuation-coordinates`(i),
  `def:successive-sequences`(ii), `thm:r-operation`(v).
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label.IsSmallOld

variable {C : CubeSystem} {j : ℕ} {ℓ : Label C (j + 1)} {P : ROperationParams}
  {X : Finset (C.pi (j + 1) ℓ.ord_le).Idx} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The field on the slab among the variables of the level `n`**: the variable of a bond of the
slab, at the field `w` on the slab and the other variables `o`, is `w` there. -/
theorem stageSlabEquiv_symm_apply_slab (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hℓ : ℓ.IsolatedRelics) (w : ℓ.slabBonds P X → G.carrier)
    (o : (i : ↥(ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) \ ℓ.slabIndex P X)) →
        FieldOrCoord G hG C.toScales.Bond i.1)
    {b : Fin 4 × Site (C.cellNum (j + 1))} (hb : b ∈ ℓ.slabBonds P X)
    (hbi : .inl ⟨j + 1, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1)))) :
    ((hX.stageSlabEquiv hG hℓ).symm (w, o) ⟨.inl ⟨j + 1, b⟩, hbi⟩ : G.carrier) = w ⟨b, hb⟩ :=
  congrArg (fun z ↦ z.1 ⟨b, hb⟩) ((hX.stageSlabEquiv hG hℓ).apply_symm_apply (w, o))

/-- **The other variables of the level `n`**: the variable of an index off the slab, at the field
`w` on the slab and the other variables `o`, is `o` there. -/
theorem stageSlabEquiv_symm_apply_of_notMem_slab (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hℓ : ℓ.IsolatedRelics) (w : ℓ.slabBonds P X → G.carrier)
    (o : (i : ↥(ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) \ ℓ.slabIndex P X)) →
        FieldOrCoord G hG C.toScales.Bond i.1)
    (i : ↥(ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) \ ℓ.slabIndex P X)) :
    (hX.stageSlabEquiv hG hℓ).symm (w, o) ⟨i.1, (mem_sdiff.1 i.2).1⟩ = o i :=
  congrArg (fun z ↦ z.2 i) ((hX.stageSlabEquiv hG hℓ).apply_symm_apply (w, o))

end Label.IsSmallOld

namespace MinimiserConstants

open Label DensityTerm.ComponentForm DensityTerm.ComponentForm.HaarBlock

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {j : ℕ} {t : CoreTerm C G (j + 1)}
  {f : t.ComponentForm} {P : ROperationParams} {X : t.label.largeComponents}
  (hN : K.IsStageNumbers hr hG eMc c 𝔫 P (j + 1)) (hc : K.IsStageConstant hr hG c)
  {B : f.HaarBlock X (t.label.stageHaarIndex P.toOperationParams X)
    (t.label.stageHaarBond P.toOperationParams X)}
  (hX : t.label.IsSmallOld P.toOperationParams X) (hℓ : t.label.IsolatedRelics) (hL : 28 ≤ C.L)
  (x₀ : t.Field) (c₀ : t.label.stageHaarIndex P.toOperationParams X → G.carrier)
  {R : Set ((t.label.nearHaarBonds P X → G.carrier) × B.factor.Rest)}

/-- **The integral of a component in the coordinates of the stages lies over the field on the
slab** (Core, `eq:preparatory-field`, `lem:stage-coordinates`, `thm:r-operation`(v)): where its
density does not vanish, the field `V_n` on the slab of old fields of `X` which it gives is the
field `W` from which it starts there.  Let `x` be a field of the term with these old fields of
`X` and with the parameters of the point.  The composite of the stages reads the data `V` of the
label at `x` as the local data of the parameters (`IsLocalOn.stageChain_data_eq`); going up the
stages, the variables of the level `n` have the fields of `V^{(n-h)}`
(`IsStageNumbers.stageChain_mem_stageChainFieldSet`), which is `V` for data that are averages off
the domains (`Label.HasAveragedData.stageData_eq`); and the datum `V_n` on the slab is the block
field there (`CoreTerm.HasAveragedData.data_self`), which off the Haar bonds is the field of the
components (`ComponentForm.toBlock_eq`). -/
theorem IsStageNumbers.isOverSlab_componentIntegral (hR : MeasurableSet R) (hs : f.StateLocal)
    (hcl : f.ComponentLocal) (hl : B.IsLocalOn (t.label.componentLayerBonds X))
    (ht : t.HasAveragedData 𝔫.cubeTest.hr) :
    (hN.componentIntegral hc B hX hℓ hL x₀ c₀ hR).IsOverSlab := by
  classical
  intro p hp φ hφ b hb
  set q := B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG p
  -- where the density does not vanish, the variables of the level `n` are in the domain
  have hJ : B.stageJacobian hX hℓ hL 𝔫 x₀ c₀ R p ≠ 0 := (ENNReal.toNNReal_ne_zero.1
    (show (B.stageJacobian hX hℓ hL 𝔫 x₀ c₀ R p).toNNReal ≠ 0 from hp)).1
  have hdom : q.2 ∈ hX.stageChainDomain hL 𝔫 (B.localData P x₀ c₀ q.1) := by
    refine Set.mem_of_indicator_ne_zero (f := hX.stageChainWeight hL 𝔫 (B.localData P x₀ c₀ q.1))
      fun h ↦ hJ ?_
    exact Set.indicator_apply_eq_zero.2 fun _ ↦ h
  -- a field of the term with the old fields `φ` and the parameters of the point
  set h' : t.haarBonds → G.carrier := fun b ↦
    if hb : b.1 ∈ t.label.nearHaarBonds P X then q.1.1 ⟨b.1, hb⟩ else 1
  set x := f.split.symm (h', φ)
  have hsx : f.split x = (h', φ) := f.split.apply_symm_apply _
  have hold : B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG (φ X) =
      (hX.stageChain hL 𝔫 (B.localData P x₀ c₀ q.1) 0 q.2, q.1.2) := by
    rw [hφ]
    exact (B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG).apply_symm_apply _
  have hpar : B.localParam P x = q.1 := by
    refine Prod.ext (funext fun b ↦ ?_) ?_
    · simp only [localParam, nearFields, hsx, h', dite_eq_left b.2]
    · change (B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG ((f.split x).2 X)).2 = _
      rw [hsx, hold]
  -- the composite of the stages at the data `V` of the label at `x`
  have hch := hl.stageChain_data_eq hs hcl hX hL 𝔫 x₀ c₀ x
  have hdom' := hl.stageChainDomain_data_eq (hL := hL) (𝔫 := 𝔫) hX x₀ c₀ hs hcl x
  rw [hpar] at hch hdom'
  have h₀ : hX.stageChain hL 𝔫 (t.data x) 0 q.2 ∈
      t.label.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder (j + 1))
        (t.data x) := by
    have h := B.stageOldFieldsEquiv_split_fst hX 𝔫 x
    rw [hsx, hold] at h
    dsimp only at h
    rw [hch, h]
    exact hX.stageOldEquiv_symm_mem_stageChainFieldSet _ _
  rw [← hdom'] at hdom
  have htop := hN.stageChain_mem_stageChainFieldSet hc hX hL (t.data x) hdom h₀ le_rfl
  rw [hX.stageChain_self, ((ht.hasAveragedData x).stageData_eq)] at htop
  -- the field on the slab
  have hbi : .inl ⟨j + 1, b⟩ ∈ t.label.stageChainIndex P.toOperationParams X
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) :=
    hX.slabIndex_subset_stageChainIndex hℓ (mem_map_of_mem _ (mem_map_of_mem (C.bondMk _) hb))
  have hslab : ((hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ).symm
      ((t.label.offBoxEquiv P X G p.1).1, p.2.1) ⟨.inl ⟨j + 1, b⟩, hbi⟩ : G.carrier) =
        (t.data x).toBond ⟨j + 1, b⟩ :=
    htop _ hbi
  rw [hX.stageSlabEquiv_symm_apply_slab _ hℓ _ _ hb, offBoxEquiv_apply_fst] at hslab
  have hb' : b ∉ t.haarBonds := disjoint_left.1 disjoint_slabBonds_haarBonds hb
  refine Eq.trans ?_ hslab.symm
  rw [Data.toBond_apply, ht.data_self, f.toBlock_eq, hsx]
  exact (GField.glue_of_notMem hb').symm

end MinimiserConstants

end WilsonLoop

end CoreLean
