module

public import CoreLean.WilsonLoop.Core.StageChainContinuity
public import CoreLean.WilsonLoop.Core.StageComponentIntegral

/-!
# The integral of a component over the old fields is continuous in the field off the box

The integral `Π^Θ_X` of a component of the operation (Core, `thm:r-operation`(v)) reads the new
field `V_n` through its restriction `W` to the bonds of `X` off the box.  In the coordinates of the
stages (`IsStageNumbers.componentIntegral`) the old fields and the density are the composite of the
stages and its density, at the local data of the Haar field near `X` and of the rest `r` of the
block.  This file proves that they are continuous in `W` at fixed coordinates, on the domain of the
composite.

**This is `lem:stage-coordinates`(iii) with the data as a parameter, which the Core does not state**
(see `Core/StageReferenceContinuity.lean`); the Supplement's `S-prop:flat-values` needs it, for the
continuity in the new field of a term which the operation forms by integrating over the old fields.

The rest of the block is a point of a measurable space without a topology, so the continuity is
stated at a fixed rest; the coordinates and the rest are the variables of integration.

## Main statements

* `DensityTerm.ComponentForm.HaarBlock.exists_continuous_eqOn_localData`: on the bonds `𝖣_X` the
  local data at a fixed rest are continuous data of the Haar field near `X`.
* `MinimiserConstants.IsStageNumbers.continuousOn_stagePoint`: the data of the old fields.
* `MinimiserConstants.IsStageNumbers.continuousOn_stageJacobian`: the density.

## References

* Core, `thm:r-operation`(v), `lem:stage-coordinates`(iii), `eq:stage-jacobian`,
  `def:component-measure`, `def:density`(iv); Supplement `S-prop:flat-values`.
-/

@[expose] public section

open Finset Function MeasurableEquiv

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open DensityTerm.ComponentForm

variable {N : ℕ} {G : GaugeGroup N}

open Label Label.IsSmallOld DensityTerm.ComponentForm.HaarBlock

/-! ### The local data -/

section LocalData

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n}
  {f : t.ComponentForm} {P : ROperationParams} {X : t.label.largeComponents} {κ : Type} [Fintype κ]
  {bond : κ → C.toScales.Bond}

/-- **On the bonds `𝖣_X` the local data of a block at a fixed rest are continuous data of the Haar
field near `X`** (Core, `def:density`(iv)): below the layer `n` they do not read this field, which
is on the layer `n` a part of the block field. -/
theorem DensityTerm.ComponentForm.HaarBlock.exists_continuous_eqOn_localData
    (B : f.HaarBlock X κ bond) (hs : f.StateLocal) (hc : f.ComponentLocal) (x₀ : t.Field)
    (c₀ : κ → G.carrier) (r : B.factor.Rest) :
    ∃ d : (t.label.nearHaarBonds P X → G.carrier) → Data G C.toScales, Continuous d ∧
      ∀ w, Set.EqOn (d w).toBond (B.localData P x₀ c₀ (w, r)).toBond (t.label.dataBonds X) := by
  classical
  refine ⟨fun w ↦ .ofBond fun b ↦ if b ∈ t.label.dataBonds X then
    (B.localData P x₀ c₀ (w, r)).toBond b else 1, ?_, fun w b hb ↦ ite_eq_left hb⟩
  refine continuous_pi fun j ↦ continuous_pi fun μ ↦ continuous_pi fun y ↦ ?_
  change Continuous fun w ↦ if (⟨j, μ, y⟩ : C.toScales.Bond) ∈ t.label.dataBonds X then
    (B.localData P x₀ c₀ (w, r)).toBond ⟨j, μ, y⟩ else 1
  split_ifs with hb
  swap
  · exact continuous_const
  obtain ⟨hj, hjn, hb'⟩ :=
    Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 (Label.dataBonds_subset_bondsUpTo hb)
  set x := fun w ↦ f.ofNearFields P X x₀ (w, B.factor.equiv.symm (c₀, r))
  have hx (w w') : (f.split (x w)).2 = (f.split (x w')).2 := by simp [x, ofNearFields]
  change Continuous fun w ↦ t.data (x w) j μ y
  rcases hjn.eq_or_lt with rfl | hjn
  · -- the block field, of which the Haar field near `X` is a part
    have hw : Continuous fun w ↦ (f.split (x w)).1 := by
      simp only [x, ofNearFields, split_fibrePoint]
      refine continuous_pi fun b ↦ ?_
      split_ifs
      exacts [continuous_apply _, continuous_const]
    have h : Continuous fun w ↦ GField.glue t.haarBonds (f.split (x w)).1
        (f.rest (f.split (x 1)).2) :=
      (GField.continuous_glue _).comp (hw.prodMk continuous_const)
    refine ((continuous_apply y).comp ((continuous_apply μ).comp h)).congr fun w ↦ ?_
    simp only [hs.data_self, f.toBlock_eq, hx w 1, comp_apply]
  · -- the data below read the components only
    refine continuous_const.congr (f := fun _ ↦ t.data (x 1) j μ y) fun w ↦ ?_
    refine hc.data_eq (x 1) (x w) j hjn (μ, y) (Label.dataBonds_subset_termDataBonds hb)
      fun Y _ ↦ ?_
    exact congrFun (hx 1 w) Y

end LocalData

/-! ### The splittings of the variables -/

theorem Label.continuous_offBoxEquiv {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} : Continuous (ℓ.offBoxEquiv P X G) :=
  (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)

/-! ### The old fields and the density -/

section Congr

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  (𝔫 : StageNumbers C G) {V₀ V₀' : Data G C.toScales}

/-- **The domain of the composite of the stages reads the data on the bonds `stageDataReadBonds` of
the stages only.** -/
theorem Label.IsSmallOld.stageChainDomain_congr
    (h : ∀ m hm, Set.EqOn V₀.toBond V₀'.toBond (hX.stageDataReadBonds hL m hm)) :
    hX.stageChainDomain hL 𝔫 V₀ = hX.stageChainDomain hL 𝔫 V₀' := by
  unfold stageChainDomain
  rw [stageChain_congr 𝔫 h, show hX.stageStepSet hL 𝔫 V₀ = hX.stageStepSet hL 𝔫 V₀' from
    funext fun m ↦ stageStepSet_congr 𝔫 (h m)]

/-- **The density of the composite of the stages reads the data on the bonds `stageDataReadBonds` of
the stages only.** -/
theorem Label.IsSmallOld.stageChainWeight_congr
    (h : ∀ m hm, Set.EqOn V₀.toBond V₀'.toBond (hX.stageDataReadBonds hL m hm)) :
    hX.stageChainWeight hL 𝔫 V₀ = hX.stageChainWeight hL 𝔫 V₀' := by
  unfold stageChainWeight
  rw [stageChain_congr 𝔫 h, show hX.stageStepWeight hL 𝔫 V₀ = hX.stageStepWeight hL 𝔫 V₀' from
    funext fun m ↦ stageStepWeight_congr 𝔫 (h m)]

end Congr

/-- **The variables of the integral at fixed coordinates and rest `β` are continuous in the field
`W` off the box**: the data at which the stages read the local data, and the variables of the level
`n`. -/
theorem DensityTerm.ComponentForm.HaarBlock.exists_continuous_eqOn_stageVarEquiv
    [CompactSpace G.carrier] {C : CubeSystem} {j : ℕ} {t : CoreTerm C G (j + 1)}
    {f : t.ComponentForm} {P : ROperationParams} {X : t.label.largeComponents}
    (B : f.HaarBlock X (t.label.stageHaarIndex P.toOperationParams X)
      (t.label.stageHaarBond P.toOperationParams X))
    (hs : f.StateLocal) (hc : f.ComponentLocal) (hX : t.label.IsSmallOld P.toOperationParams X)
    (hℓ : t.label.IsolatedRelics) (hL : 28 ≤ C.L) (hG : G.LieInput) (x₀ : t.Field)
    (c₀ : t.label.stageHaarIndex P.toOperationParams X → G.carrier)
    (β : t.label.stageOtherSpace P X hG × B.factor.Rest) :
    ∃ q : (t.label.offBoxBonds P X → G.carrier) → Data G C.toScales ×
        t.label.stageChainSpace P.toOperationParams X hG
          (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))),
      Continuous q ∧ ∀ W, (q W).2 = (B.stageVarEquiv hX hℓ hG (W, β)).2 ∧
        ∀ m hm, Set.EqOn (B.localData P x₀ c₀ (B.stageVarEquiv hX hℓ hG (W, β)).1).toBond
          (q W).1.toBond (hX.stageDataReadBonds hL m hm) := by
  obtain ⟨d, hd, hdB⟩ := B.exists_continuous_eqOn_localData (P := P) hs hc x₀ c₀ β.2
  have hW := Label.continuous_offBoxEquiv (G := G) (ℓ := t.label) (P := P) (X := X)
  refine ⟨fun W ↦ (d (t.label.offBoxEquiv P X G W).2, (hX.stageSlabEquiv hG hℓ).symm
    ((t.label.offBoxEquiv P X G W).1, β.1)), (hd.comp (continuous_snd.comp hW)).prodMk
      ((Label.IsSmallOld.continuous_stageSlabEquiv_symm hG hX hℓ).comp
        ((continuous_fst.comp hW).prodMk continuous_const)), fun W ↦ ⟨rfl, fun m hm ↦ ?_⟩⟩
  exact ((hdB _).mono fun b hb ↦ (hX.stageDataReadBonds_subset hL hm hb).1.2).symm

namespace MinimiserConstants

variable [CompactSpace G.carrier] [NeZero N] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {j : ℕ} {t : CoreTerm C G (j + 1)} {f : t.ComponentForm}
  {P : ROperationParams} {X : t.label.largeComponents}
  {B : f.HaarBlock X (t.label.stageHaarIndex P.toOperationParams X)
    (t.label.stageHaarBond P.toOperationParams X)}
  (hN : K.IsStageNumbers hr hG eMc c 𝔫 P (j + 1)) (hc : K.IsStageConstant hr hG c)
  (ha : 2 * P.aStar ≤ K.a₁v) (hs : f.StateLocal) (hcl : f.ComponentLocal)
  (hX : t.label.IsSmallOld P.toOperationParams X) (hℓ : t.label.IsolatedRelics) (hL : 28 ≤ C.L)
  (x₀ : t.Field) (c₀ : t.label.stageHaarIndex P.toOperationParams X → G.carrier)
include hN hc ha hs hcl

/-- **The data of the old fields are continuous in the field off the box** (Core,
`thm:r-operation`(v), `lem:stage-coordinates`(iii)), at fixed coordinates and rest `β`, on the
domain of the composite of the stages. -/
theorem IsStageNumbers.continuousOn_stagePoint
    (β : t.label.stageOtherSpace P X 𝔫.cubeTest.hG × B.factor.Rest) :
    ContinuousOn (fun W ↦ (B.stageOldFieldsEquiv hX 𝔫.cubeTest.hG
        (B.stagePoint hX hℓ hL 𝔫 x₀ c₀ (W, β))).1)
      {W | (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).2 ∈ hX.stageChainDomain hL 𝔫
        (B.localData P x₀ c₀ (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).1)} := by
  obtain ⟨q, hq, hqB⟩ :=
    B.exists_continuous_eqOn_stageVarEquiv hs hcl hX hℓ hL 𝔫.cubeTest.hG x₀ c₀ β
  have he W := stageChain_congr 𝔫 (hqB W).2
  have hd W := stageChainDomain_congr 𝔫 (hqB W).2
  refine ((hN.continuousOn_stageChain_uncurry hc ha hX hL (m := 0) (Nat.zero_le _)).comp
    hq.continuousOn fun W hW ↦ ?_).congr fun W _ ↦ ?_
  · rw [Set.mem_ofPred_eq, ← hd W, (hqB W).1]
    exact hW
  · simp only [stagePoint, apply_symm_apply, he W, comp_apply, uncurry, (hqB W).1]

/-- **The density of the integral is continuous in the field off the box** (Core,
`eq:stage-jacobian`), at fixed coordinates and rest `β`, on the domain of the composite of the
stages, for a cut-off which does not read the field near `X`. -/
theorem IsStageNumbers.continuousOn_stageJacobian (R' : Set B.factor.Rest)
    (β : t.label.stageOtherSpace P X 𝔫.cubeTest.hG × B.factor.Rest) :
    ContinuousOn (fun W ↦ B.stageJacobian hX hℓ hL 𝔫 x₀ c₀ (Set.univ ×ˢ R') (W, β))
      {W | (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).2 ∈ hX.stageChainDomain hL 𝔫
        (B.localData P x₀ c₀ (B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG (W, β)).1)} := by
  obtain ⟨q, hq, hqB⟩ :=
    B.exists_continuous_eqOn_stageVarEquiv hs hcl hX hℓ hL 𝔫.cubeTest.hG x₀ c₀ β
  have he W := stageChainWeight_congr 𝔫 (hqB W).2
  have hd W := stageChainDomain_congr 𝔫 (hqB W).2
  by_cases hβ : β.2 ∈ R'
  · refine ((hN.continuousOn_stageChainWeight_uncurry hc ha hX hL).comp
      hq.continuousOn fun W hW ↦ ?_).congr fun W hW ↦ ?_
    · rw [Set.mem_ofPred_eq, ← hd W, (hqB W).1]
      exact hW
    · rw [stageJacobian, Set.indicator_of_mem (by exact ⟨⟨trivial, hβ⟩, trivial⟩), comp_apply,
        uncurry, Set.indicator_of_mem (by exact hW), he W, comp_apply, uncurry, (hqB W).1]
  · refine (continuousOn_const (c := (0 : ℝ≥0∞))).congr fun W _ ↦ ?_
    have h : (W, β) ∉ B.stageVarEquiv hX hℓ 𝔫.cubeTest.hG ⁻¹' ((Set.univ ×ˢ R') ×ˢ Set.univ) :=
      fun h ↦ hβ h.1.2
    exact Set.indicator_of_notMem h _

end MinimiserConstants

end WilsonLoop

end CoreLean
