module

public import CoreLean.WilsonLoop.Core.StageChainEnds
public import CoreLean.WilsonLoop.Core.StageReadLayerBonds

/-!
# The chain of the stages at the data of the label, through the fields which it does not integrate

The stages `j = h, …, n - 1` of the operation `𝐑` on a small and old component `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`) form a chain of changes of
variables (`Label.IsSmallOld.stageChain`) which reads the fixed fields from data `V₀` overwritten by
the variables which each stage keeps.  The stage `h + m` reads `V₀` itself only on the bonds which
it reads (`stageReadBonds`) and which no kept variable overwrites (`stageDataReadBonds`): the
fields "of the term other than `V^{(m)}_j` on `𝖻(D_j)`" of the Core.

These bonds are bonds of the layers of the label which meet `X`, in `𝖣_X`, and not bonds of the data
of the stages (`stageDataReadBonds_subset`): an average of an earlier stage which the stage reads is
a kept variable, and so is a datum of a later stage.  For a Haar block of the data of the stages in
local form on these layers (`HaarBlock.IsLocalOn`), the data of the label there are the local data
`localData` of the Haar field near `X` and of the rest of the block (`localParam`).  So the chain at
the data of the label is the chain at these local data (`HaarBlock.IsLocalOn.stageChain_data_eq`):
the fields which the stages read are functions of the fields which they do not integrate, the
parameters of the change of variables.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.stageDataReadBonds`: the bonds at which the stage `h + m`
  reads the data `V₀` of the chain.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock.localParam`: the Haar field near `X` and
  the rest of a block, the parameters of the local data.

## Main statements

* `Label.IsSmallOld.stageStep_congr`, `stageStepSet_congr`, `stageStepWeight_congr`,
  `stageChain_congr`: the stages read `V₀` on `stageDataReadBonds` only.
* `Label.IsSmallOld.stageDataReadBonds_subset`: these bonds are bonds of the layers of the label
  which meet `X`, in `𝖣_X`, off the bonds of the data of the stages.
* `HaarBlock.localParam_congr`: the parameters do not read the coordinates of the block.
* `HaarBlock.IsLocalOn.stageChain_data_eq`, `stageStepSet_data_eq`, `stageStepWeight_data_eq`: the
  chain at the data of the label is the chain at the local data of its parameters.

## References

* Core, `lem:stage-coordinates`, `def:successive-sequences`(ii), `def:preparatory-tests`,
  `thm:r-operation`(v), `def:component-measure`.
-/

@[expose] public section

open Finset MeasureTheory Function

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Data overwritten by variables -/

namespace Data

variable {G : GaugeGroup N} {hG : G.LieInput} {S : Scales}

/-- **Overwriting carries agreement off the overwritten bonds to agreement.** -/
theorem eqOn_overwrite {V₀ V₀' : Data G S} {A : Finset (S.Bond ⊕ S.Bond)} {B : Set S.Bond}
    (h : Set.EqOn V₀.toBond V₀'.toBond (B \ {b | .inl b ∈ A}))
    (x : (i : A) → FieldOrCoord G hG S.Bond i.1) :
    Set.EqOn (V₀.overwrite A x).toBond (V₀'.overwrite A x).toBond B := fun b hb ↦ by
  by_cases hA : .inl b ∈ A
  · rw [toBond_overwrite_of_mem _ _ hA, toBond_overwrite_of_mem _ _ hA]
  · rw [toBond_overwrite_of_notMem _ _ hA, toBond_overwrite_of_notMem _ _ hA]
    exact h ⟨hb, hA⟩

end Data

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-! ### The bonds at which a stage reads the data of the chain -/

/-- **The bonds at which the stage `h + m` reads the data `V₀` of the chain** (Core,
`lem:stage-coordinates`, "the fields of the term other than `V^{(m)}_j` on `𝖻(D_j)`"): the bonds
which it reads (`stageReadBonds`) and which no variable that it keeps overwrites
(`stageKeptIndex`). -/
def stageDataReadBonds (m : ℕ) (hm : P.oldOrder n + m < n) : Set C.toScales.Bond :=
  hX.stageReadBonds hL m hm \
    {b | .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm}

variable {hX hL} {V₀ V₀' : Data G C.toScales} {m : ℕ}

/-- **The domain of a stage reads `V₀` on `stageDataReadBonds` only.** -/
theorem stageStepDomain_congr (hm : P.oldOrder n + m < n)
    (h : Set.EqOn V₀.toBond V₀'.toBond (hX.stageDataReadBonds hL m hm)) :
    hX.stageStepDomain hL 𝔫 hm V₀ = hX.stageStepDomain hL 𝔫 hm V₀' := by
  ext q
  simp only [stageStepDomain, Set.mem_ofPred_eq,
    hX.dependsOnBonds_stageCoordinateDomain hL 𝔫 (Data.eqOn_overwrite h q.1)]

/-- **The map of a stage reads `V₀` on `stageDataReadBonds` only.** -/
theorem stageStepMap_congr (hm : P.oldOrder n + m < n)
    (h : Set.EqOn V₀.toBond V₀'.toBond (hX.stageDataReadBonds hL m hm)) :
    hX.stageStepMap hL 𝔫 hm V₀ = hX.stageStepMap hL 𝔫 hm V₀' := by
  simp only [stageStepMap, hX.dependsOnBonds_stageMap hL 𝔫 (Data.eqOn_overwrite h _)]
  rw [stageStepDomain_congr 𝔫 hm h]

/-- **The density of a stage reads `V₀` on `stageDataReadBonds` only.** -/
theorem stageStepDensity_congr (hm : P.oldOrder n + m < n)
    (h : Set.EqOn V₀.toBond V₀'.toBond (hX.stageDataReadBonds hL m hm)) :
    hX.stageStepDensity hL 𝔫 hm V₀ = hX.stageStepDensity hL 𝔫 hm V₀' := by
  simp only [stageStepDensity, hX.dependsOnBonds_stageDensity hL 𝔫 (Data.eqOn_overwrite h _)]
  rw [stageStepDomain_congr 𝔫 hm h]

/-- **A stage on the variables of the chain reads `V₀` on `stageDataReadBonds` only.** -/
theorem stageStep_congr
    (h : ∀ hm, Set.EqOn V₀.toBond V₀'.toBond (hX.stageDataReadBonds hL m hm)) :
    hX.stageStep hL 𝔫 V₀ m = hX.stageStep hL 𝔫 V₀' m := by
  unfold stageStep
  split_ifs with hm
  · rw [stageStepMap_congr 𝔫 hm (h hm)]
  · rfl

/-- **The domain of a stage on the variables of the chain reads `V₀` on `stageDataReadBonds`
only.** -/
theorem stageStepSet_congr
    (h : ∀ hm, Set.EqOn V₀.toBond V₀'.toBond (hX.stageDataReadBonds hL m hm)) :
    hX.stageStepSet hL 𝔫 V₀ m = hX.stageStepSet hL 𝔫 V₀' m := by
  unfold stageStepSet
  split_ifs with hm
  · rw [stageStepDomain_congr 𝔫 hm (h hm)]
  · rfl

/-- **The density of a stage on the variables of the chain reads `V₀` on `stageDataReadBonds`
only.** -/
theorem stageStepWeight_congr
    (h : ∀ hm, Set.EqOn V₀.toBond V₀'.toBond (hX.stageDataReadBonds hL m hm)) :
    hX.stageStepWeight hL 𝔫 V₀ m = hX.stageStepWeight hL 𝔫 V₀' m := by
  unfold stageStepWeight
  split_ifs with hm
  · rw [stageStepDensity_congr 𝔫 hm (h hm)]
  · rfl

/-- **The composite of the stages reads `V₀` on the bonds `stageDataReadBonds` of the stages
only.** -/
theorem stageChain_congr
    (h : ∀ m hm, Set.EqOn V₀.toBond V₀'.toBond (hX.stageDataReadBonds hL m hm)) :
    hX.stageChain hL 𝔫 V₀ = hX.stageChain hL 𝔫 V₀' := by
  unfold stageChain
  rw [show hX.stageStep hL 𝔫 V₀ = hX.stageStep hL 𝔫 V₀' from
    funext fun m ↦ stageStep_congr 𝔫 (h m)]

/-! ### Where the stages read the data of the chain -/

variable (hX hL) in
/-- **The bonds at which a stage reads the data of the chain are bonds of the layers of the label
which meet `X`, in `𝖣_X`, and not bonds of the data of the stages** (Core,
`lem:stage-coordinates`(i), `def:successive-sequences`(ii)).  A bond which the stage `j = h + m`
reads is a bond of these layers or an average on `𝖼(D_i)` of an earlier stage `i < j`
(`stageReadBonds_subset`); such an average is not a field of `𝖻(D_{i+1})`, which the stage does
not read, so it is free, a kept variable.  A bond of the data of the stages lies in `𝖻(D_i)` with
an end in `Ω_i`; the stage reads no bond of `𝖻(D_i)` for `i ≤ j`, and for `i > j` it is a kept
variable: it is a field of the stage `i`, not an average of the stage `i - 1`, which has no end in
`Ω_i`. -/
theorem stageDataReadBonds_subset (hm : P.oldOrder n + m < n) :
    hX.stageDataReadBonds hL m hm ⊆
      (ℓ.componentLayerBonds X ∩ ℓ.dataBonds X) \
        Set.range (ℓ.stageHaarBond P.toOperationParams X) := by
  rintro b ⟨hb, hbk⟩
  simp only [Set.mem_ofPred_eq] at hbk
  refine ⟨⟨?_, hX.stageReadBonds_subset_dataBonds hL m hm hb⟩, ?_⟩
  · refine (hX.stageReadBonds_subset hL m hm hb).resolve_right fun h ↦ hbk ?_
    simp only [Set.mem_iUnion] at h
    obtain ⟨i, hi, hhi, hij, c, hc, rfl⟩ := h
    have hcf : c ∈ ℓ.stageFreeCoarseBonds P.toOperationParams X i hi := by
      unfold stageFreeCoarseBonds
      split_ifs with hi'
      · refine mem_sdiff.2 ⟨hc, fun hcf ↦ ?_⟩
        exact Set.disjoint_left.1 (hX.disjoint_stageReadBonds_stageVariableBonds hL
          (show i + 1 ≤ P.oldOrder n + m by omega) hi') hb ⟨c, hcf, rfl⟩
      · exact hc
    refine mem_sdiff.2 ⟨inl_mk_mem_stageChainIndex.2 ?_, ?_⟩
    · rw [stageChainBonds]
      refine mem_union_right _ ?_
      split_ifs with h₁
      · exact hcf
      · exact absurd ⟨hhi, by omega, hi⟩ h₁
    · simp only [stageInIndex, inl_mem_disjSum]
      exact Scales.mk_notMem_map_bondMk (by omega)
  · rintro ⟨⟨⟨i, hi⟩, c, hc⟩, rfl⟩
    change (⟨i, c⟩ : C.toScales.Bond) ∈ hX.stageReadBonds hL m hm at hb
    change Sum.inl (⟨i, c⟩ : C.toScales.Bond) ∉
      ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm at hbk
    obtain ⟨hhi, hin⟩ := mem_Ico.1 hi
    obtain ⟨hcf, hcΩ⟩ := mem_inter.1 hc
    rcases le_or_gt i (P.oldOrder n + m) with hij | hij
    · exact Set.disjoint_left.1 (hX.disjoint_stageReadBonds_stageVariableBonds hL hij hin) hb
        ⟨c, hcf, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    refine hbk (mem_sdiff.2 ⟨inl_mk_mem_stageChainIndex.2 ?_, ?_⟩)
    · rw [stageChainBonds]
      refine mem_union_left _ ?_
      split_ifs with h₁ h₂
      · exact hcf
      · exact mem_sdiff.2 ⟨hcf, fun hcc ↦ (mem_stageCoarseBonds.1 hcc).2 hcΩ⟩
      · exact absurd ⟨by omega, hin⟩ h₁
    · simp only [stageInIndex, inl_mem_disjSum]
      rcases eq_or_ne i (P.oldOrder n + m) with rfl | hij'
      · exact fun hcc ↦ (mem_stageCoarseBonds.1 (Scales.mk_mem_map_bondMk.1 hcc)).2 hcΩ
      · exact Scales.mk_notMem_map_bondMk (show i + 1 ≠ P.oldOrder n + m + 1 by omega)

end Label.IsSmallOld

/-! ### The chain at the data of the label -/

namespace DensityTerm.ComponentForm.HaarBlock

variable {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {X : t.label.largeComponents}
  {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}

variable (P) in
/-- **The parameters of the local data of a block** at a field `x` of the term: the Haar field near
`X` and the rest of the block (`localData`). -/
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

variable {B : f.HaarBlock X (t.label.stageHaarIndex P.toOperationParams X)
    (t.label.stageHaarBond P.toOperationParams X)}
  (hs : f.StateLocal) (hc : f.ComponentLocal) (hX : t.label.IsSmallOld P.toOperationParams X)
  (hl : B.IsLocalOn (t.label.componentLayerBonds X)) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (x₀ : t.Field) (c₀ : t.label.stageHaarIndex P.toOperationParams X → G.carrier) (x : t.Field)

include hs hc hl in
/-- **The data of the label agree with the local data where the stages read them** (Core,
`lem:stage-coordinates`; the remark after `def:preparatory-tests`): on the bonds at which a stage
reads the data of the chain (`stageDataReadBonds_subset`), for a block of the data of the stages
in local form on the layers which meet `X` (`IsLocalOn.data_eqOn_localData`). -/
theorem IsLocalOn.eqOn_data_stageDataReadBonds (m : ℕ) (hm : P.oldOrder n + m < n) :
    Set.EqOn (t.data x).toBond (B.localData P x₀ c₀ (B.localParam P x)).toBond
      (hX.stageDataReadBonds hL m hm) :=
  ((hl.mono Set.inter_subset_left).data_eqOn_localData hs hc hX Set.inter_subset_right x₀ c₀
    x).mono (hX.stageDataReadBonds_subset hL hm)

include hs hc hl in
/-- **The chain of the stages at the data of the label is the chain at the local data of its
parameters** (Core, `lem:stage-coordinates`, `thm:r-operation`(v)): the stages read the data of
the label as functions of the Haar field near `X` and of the rest of the Haar block of the data of
the stages, the fields which they do not integrate. -/
theorem IsLocalOn.stageChain_data_eq :
    hX.stageChain hL 𝔫 (t.data x) = hX.stageChain hL 𝔫 (B.localData P x₀ c₀ (B.localParam P x)) :=
  Label.IsSmallOld.stageChain_congr 𝔫
    (hl.eqOn_data_stageDataReadBonds hs hc hX hL x₀ c₀ x)

include hs hc hl in
/-- **The domains of the stages at the data of the label are those at the local data.** -/
theorem IsLocalOn.stageStepSet_data_eq :
    hX.stageStepSet hL 𝔫 (t.data x) =
      hX.stageStepSet hL 𝔫 (B.localData P x₀ c₀ (B.localParam P x)) :=
  funext fun _ ↦ Label.IsSmallOld.stageStepSet_congr 𝔫
    (hl.eqOn_data_stageDataReadBonds hs hc hX hL x₀ c₀ x _)

include hs hc hl in
/-- **The densities of the stages at the data of the label are those at the local data.** -/
theorem IsLocalOn.stageStepWeight_data_eq :
    hX.stageStepWeight hL 𝔫 (t.data x) =
      hX.stageStepWeight hL 𝔫 (B.localData P x₀ c₀ (B.localParam P x)) :=
  funext fun _ ↦ Label.IsSmallOld.stageStepWeight_congr 𝔫
    (hl.eqOn_data_stageDataReadBonds hs hc hX hL x₀ c₀ x _)

end DensityTerm.ComponentForm.HaarBlock

end WilsonLoop

end CoreLean
