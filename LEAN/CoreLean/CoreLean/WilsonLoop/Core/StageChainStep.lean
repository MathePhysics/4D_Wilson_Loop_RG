module

public import CoreLean.WilsonLoop.Core.StageChainVariables
public import CoreLean.WilsonLoop.Core.StageMapMeasurability
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ChangeOfVariablesChain
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableSpace.FinsetPiCongr
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableSpace.PiFinsetDisjSum

/-!
# The stages of the operation on a small and old component as a chain of changes of variables

The stages `j = h, …, n - 1` of the operation `𝐑` on a small and old component `X` (Core,
`sec:preparatory`, `lem:stage-coordinates`) are composed downwards.  The stage `j = h + m` takes the
averages `W` on `𝖼(D_j)` and the coordinates `B_j` on `D*_j` and gives the field `Ψ(W, g_j B_j)` on
`𝖻(D_j)` (`eq:preparatory-field`); the other variables are kept, and the stage reads them as fixed
fields.  This file writes the stages as the steps of a chain of changes of variables
(`MeasureTheory.Measure.isChangeOfVariables_chain`) on the variables of
`Core/StageChainVariables.lean`, and states that their composite carries the measure of the
variables of the integral of the component, with the product of the densities of the stages, to the
product Haar measure of the old fields (`thm:r-operation`(v), `lem:stage-coordinates`(iii)).

## Main definitions

* `CoreLean.WilsonLoop.FieldOrCoord`: the values of the variables, a gauge field on a bond
  (`Sum.inl`) or a coordinate in `𝔤` (`Sum.inr`), and `fieldOrCoordMeasure`: the Haar measure and
  the Lebesgue measure.
* `CoreLean.WilsonLoop.Label.stageChainSpace`: the variables of the chain at a level, with the
  product measure `stageChainMeasure`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageStep`: the stage `h + m` as a map from the variables of
  the level `h + m + 1` to those of the level `h + m`; `stageStepDomain` and `stageStepDensity`:
  its domain and its density.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageChain`: the composite of the stages.

## Main statements

* `MinimiserConstants.IsStageNumbers.isChangeOfVariables_stageChain`: the composite of the stages
  carries the measure of the variables of the integral of the component on the domain of the chain,
  with the product of the densities of the stages, to the product Haar measure of the old fields on
  the image (`thm:r-operation`(v), `lem:stage-coordinates`(iii)).

## Implementation notes

The stage reads the fixed fields from data `V₀` overwritten by the kept variables
(`stageChainData`): the parameters of the step `piFinsetUnionSkew`.  Off its domain the map of a
stage is continued by a constant (`IsChangeOfVariables.piecewise`), so that it is Borel; this does
not change the change of variables.  Beyond the last stage the steps and the composites are
constants (`Function.chainComp`).

## References

* Core, `def:successive-sequences`, `lem:stage-coordinates`, `thm:r-operation`(v).
-/

@[expose] public section

open Finset MeasureTheory Function

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ}

/-! ### The values of the variables -/

section FieldOrCoord

variable (G : GaugeGroup N) (hG : G.LieInput) (ι : Type*)

/-- **The values of a variable of the chain of the stages**: a gauge field on a bond, indexed by
`Sum.inl`, or a coordinate in `𝔤`, indexed by `Sum.inr`. -/
def FieldOrCoord : ι ⊕ ι → Type :=
  Sum.elim (fun _ ↦ G.carrier) (fun _ ↦ LieSpace hG)

instance : ∀ i, MeasurableSpace (FieldOrCoord G hG ι i)
  | .inl _ => inferInstanceAs (MeasurableSpace G.carrier)
  | .inr _ => inferInstanceAs (MeasurableSpace (LieSpace hG))

instance : ∀ i, Inhabited (FieldOrCoord G hG ι i)
  | .inl _ => ⟨(1 : G.carrier)⟩
  | .inr _ => inferInstanceAs (Inhabited (LieSpace hG))

variable [CompactSpace G.carrier]

/-- **The measure of a variable of the chain**: the Haar measure for a gauge field, the Lebesgue
measure for a coordinate. -/
def fieldOrCoordMeasure : ∀ i, Measure (FieldOrCoord G hG ι i)
  | .inl _ => haar G
  | .inr _ => (volume : Measure (LieSpace hG))

instance : ∀ i, SigmaFinite (fieldOrCoordMeasure G hG ι i)
  | .inl _ => inferInstanceAs (SigmaFinite (haar G))
  | .inr _ => inferInstanceAs (SigmaFinite (volume : Measure (LieSpace hG)))

end FieldOrCoord

/-! ### Data overwritten by variables -/

namespace Data

variable {G : GaugeGroup N} {hG : G.LieInput} {S : Scales}

/-- **Data overwritten by the gauge fields of some variables**: the variable at a bond `b` indexed
by `Sum.inl b ∈ A`, and `V₀` at the other bonds. -/
def overwrite (V₀ : Data G S) (A : Finset (S.Bond ⊕ S.Bond))
    (x : (i : A) → FieldOrCoord G hG S.Bond i.1) : Data G S :=
  ofBond fun b ↦ if h : .inl b ∈ A then x ⟨.inl b, h⟩ else V₀.toBond b

theorem toBond_overwrite_of_mem (V₀ : Data G S) {A : Finset (S.Bond ⊕ S.Bond)}
    (x : (i : A) → FieldOrCoord G hG S.Bond i.1) {b : S.Bond} (h : .inl b ∈ A) :
    (V₀.overwrite A x).toBond b = x ⟨.inl b, h⟩ :=
  dite_eq_left h

theorem toBond_overwrite_of_notMem (V₀ : Data G S) {A : Finset (S.Bond ⊕ S.Bond)}
    (x : (i : A) → FieldOrCoord G hG S.Bond i.1) {b : S.Bond} (h : .inl b ∉ A) :
    (V₀.overwrite A x).toBond b = V₀.toBond b :=
  dite_eq_right h

/-- **Data overwritten by variables are Borel in the variables.** -/
theorem measurable_overwrite (V₀ : Data G S) (A : Finset (S.Bond ⊕ S.Bond)) :
    Measurable (V₀.overwrite (hG := hG) A) := by
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun μ ↦ measurable_pi_iff.2 fun y ↦ ?_
  by_cases h : .inl ⟨i, μ, y⟩ ∈ A
  · rw [show (fun x ↦ V₀.overwrite A x i μ y) = fun x ↦ (x ⟨_, h⟩ : G.carrier) from
      funext fun x ↦ V₀.toBond_overwrite_of_mem x h]
    exact measurable_pi_apply _
  · rw [show (fun x ↦ V₀.overwrite A x i μ y) = fun _ ↦ V₀.toBond ⟨i, μ, y⟩ from
      funext fun x ↦ V₀.toBond_overwrite_of_notMem x h]
    exact measurable_const

end Data

/-! ### The variables of the chain -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx) {G : GaugeGroup N} (hG : G.LieInput)

/-- **The variables of the chain of the stages at the level `s`** (`stageChainIndex`). -/
abbrev stageChainSpace (s : ℕ) : Type :=
  (i : ℓ.stageChainIndex P X s) → FieldOrCoord G hG C.toScales.Bond i.1

/-- **The measure of the variables of the chain at a level**: the product of the Haar measures of
the gauge fields and of the Lebesgue measures of the coordinates. -/
def stageChainMeasure [CompactSpace G.carrier] (s : ℕ) : Measure (ℓ.stageChainSpace P X hG s) :=
  Measure.pi fun i ↦ fieldOrCoordMeasure G hG C.toScales.Bond i.1

instance [CompactSpace G.carrier] (s : ℕ) : SigmaFinite (ℓ.stageChainMeasure P X hG s) := by
  unfold stageChainMeasure; infer_instance

/-! ### A stage as a step of the chain -/

namespace IsSmallOld

open MeasurableEquiv Measure

variable [CompactSpace G.carrier] {ℓ} {P : ROperationParams} {X}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ}
  (hm : P.oldOrder n + m < n)

/-- **The variables which the stage `j = h + m` takes, as its averages `W` and coordinates `B`**
on the bonds of `𝖼(D_j)` and of `D*_j` (`stageCoordinateSets`). -/
def stageInEquiv :
    ((i : ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm) →
        FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) ≃ᵐ
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ×
        ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
          LieSpace 𝔫.cubeTest.hG) :=
  (piFinsetDisjSum (FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond) _ _).trans
    (prodCongr (piFinsetMap (fun _ ↦ G.carrier) (C.bondMk _) _)
      ((piFinsetMap (fun _ ↦ LieSpace 𝔫.cubeTest.hG) (C.bondMk _) _).trans
        ((piFinsetMap (fun _ ↦ LieSpace 𝔫.cubeTest.hG)
          (C.unitBond _ (hm.trans_le ℓ.ord_le)).toEmbedding _).symm.trans
          (finsetPiCongr _ (starBonds_stageCoordinateSets _ hm).symm))))

/-- **The variables which the stage `j = h + m` gives, as its field** on the bonds of `𝖻(D_j)`
(`stageCoordinateSets`). -/
def stageOutEquiv :
    ((i : ℓ.stageOutIndex P.toOperationParams X (P.oldOrder n + m) hm) →
        FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) ≃ᵐ
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine → G.carrier) :=
  (piFinsetMap (FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond) Embedding.inl _).trans
    ((piFinsetMap (fun _ ↦ G.carrier) (C.bondMk _) _).trans
      ((piFinsetMap (fun _ ↦ G.carrier)
          (C.unitBond _ (hm.trans_le ℓ.ord_le)).toEmbedding _).symm.trans
        (finsetPiCongr _ (hX.fine_stageCoordinateSets _ hm).symm)))

variable (V₀ : Data G C.toScales)

/-- **The domain of the stage `j = h + m` as a step of the chain**: the kept variables `p` and the
taken variables `w` such that `w`, as averages and coordinates, lies in the domain of the
coordinates of the stage at the data `V₀` overwritten by `p` (`stageCoordinateDomain`). -/
def stageStepDomain :
    Set (((i : ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm) →
        FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) ×
      ((i : ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm) →
        FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1)) :=
  {q | stageInEquiv 𝔫 hm q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm (V₀.overwrite _ q.1)}

open Classical in
/-- **The stage `j = h + m` as a step of the chain**: at the kept variables `p`, the taken variables
`w` go to the field `Ψ(W, g_j B)` of the stage (`stageMap`) at the data `V₀` overwritten by `p`, on
the domain `stageStepDomain`; a constant off it (`Set.piecewise`), so that it is Borel
(`Measurable.piecewise_of_restrict`). -/
def stageStepMap :
    ((i : ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) →
    ((i : ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) →
    (i : ℓ.stageOutIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1 :=
  curry <| (hX.stageStepDomain hL 𝔫 hm V₀).piecewise
    (fun q ↦ (hX.stageOutEquiv 𝔫 hm).symm
      (hX.stageMap hL 𝔫 m hm (V₀.overwrite _ q.1) (stageInEquiv 𝔫 hm q.2)))
    fun _ ↦ default

open Classical in
/-- **The density of the stage `j = h + m` as a step of the chain**: the density of the coordinates
of the stage (`stageDensity`) at the data `V₀` overwritten by the kept variables, on the domain
`stageStepDomain`; zero off it. -/
def stageStepDensity :
    ((i : ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) →
    ((i : ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) → ℝ≥0∞ :=
  curry <| (hX.stageStepDomain hL 𝔫 hm V₀).piecewise
    (fun q ↦ ENNReal.ofReal
      (hX.stageDensity hL 𝔫 m hm (V₀.overwrite _ q.1) (stageInEquiv 𝔫 hm q.2)))
    0

/-- **The stage `h + m` on the variables of the chain**: from those of the level `h + m + 1` to
those of the level `h + m`, keeping the variables `stageKeptIndex` and replacing those it takes by
those it gives (`piFinsetUnionSkew`); a constant beyond the last stage. -/
def stageStep (m : ℕ) :
    ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1)) →
      ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) :=
  if hm : P.oldOrder n + m < n then
    piFinsetUnionSkew (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
      (ℓ.stageChainIndex_eq hm) (ℓ.disjoint_stageKeptIndex_stageInIndex hm)
      (ℓ.disjoint_stageKeptIndex_stageOutIndex hm) (hX.stageStepMap hL 𝔫 hm V₀)
  else default

/-- **The domain of the stage `h + m` on the variables of the chain** (`stageStepDomain`); empty
beyond the last stage. -/
def stageStepSet (m : ℕ) :
    Set (ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))) :=
  if hm : P.oldOrder n + m < n then
    Equiv.piFinsetUnionSplit (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
      (ℓ.disjoint_stageKeptIndex_stageInIndex hm) ⁻¹' hX.stageStepDomain hL 𝔫 hm V₀
  else ∅

/-- **The density of the stage `h + m` on the variables of the chain** (`stageStepDensity`); zero
beyond the last stage. -/
def stageStepWeight (m : ℕ) :
    ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1)) → ℝ≥0∞ :=
  if hm : P.oldOrder n + m < n then
    uncurry (hX.stageStepDensity hL 𝔫 hm V₀) ∘
      Equiv.piFinsetUnionSplit (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
        (ℓ.disjoint_stageKeptIndex_stageInIndex hm)
  else 0

/-- **The composite of the stages** `h + m, …, n - 1`: from the variables of the integral of the
component, at the level `n = h + (n - h)`, to those of the level `h + m`; at `m = 0`, to the old
fields of the component (`Function.chainComp`). -/
def stageChain :
    ∀ m, ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (n - P.oldOrder n)) →
      ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) :=
  chainComp (X := fun m ↦ ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
    (hX.stageStep hL 𝔫 V₀) (n - P.oldOrder n)

end IsSmallOld

end Label

/-! ### The composite of the stages is a change of variables -/

namespace MinimiserConstants

open Label Label.IsSmallOld Measure

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {C : CubeSystem}
  {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The composite of the stages carries the measure of the variables of the integral of the
component with the product of the densities of the stages to the product Haar measure of the old
fields** (Core, `thm:r-operation`(v), `lem:stage-coordinates`(iii) at the stages `h, …, n - 1`):
on the domain of the chain (`chainDomain`), with the density
`∏_{h ≤ j < n} g_j^{𝖽 #D*_j} 𝒥_j`, to the product of the Haar measures of the fields of the level
`h` on the image.  The stage `j` reads the fixed fields from `V₀` overwritten by the variables of
the chain which it keeps. -/
theorem IsStageNumbers.isChangeOfVariables_stageChain (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (V₀ : Data G C.toScales) :
    IsChangeOfVariables (hX.stageChain hL 𝔫 V₀ 0)
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
        (P.oldOrder n + (n - P.oldOrder n))).restrict
          (chainDomain (X := fun m ↦
            ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
            (hX.stageChain hL 𝔫 V₀) (hX.stageStepSet hL 𝔫 V₀) 0))
      (fun x ↦ ∏ k ∈ range (n - P.oldOrder n),
        hX.stageStepWeight hL 𝔫 V₀ k (hX.stageChain hL 𝔫 V₀ (k + 1) x))
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + 0)).restrict
        (hX.stageChain hL 𝔫 V₀ 0 ''
          chainDomain (X := fun m ↦
            ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m))
            (hX.stageChain hL 𝔫 V₀) (hX.stageStepSet hL 𝔫 V₀) 0)) := by
  -- the steps of the proof: the chain of changes of variables, each stage a change of some of the
  -- variables which keeps the others, and the measurability of the stages in the fixed fields
  have _ := @isChangeOfVariables_chain_of_standardBorel.{0}
  have _ := @isChangeOfVariables_piFinsetUnionSkew_of_standardBorel.{0, 0}
  have _ := @injOn_piFinsetUnionSkew.{0, 0}
  have _ := @Measurable.piecewise_of_restrict.{0, 0}
  have _ := @IsChangeOfVariables.piecewise.{0, 0}
  have _ := @IsStageNumbers.isChangeOfVariables
  have _ := @IsStageNumbers.measurable_stageMap_comp.{0}
  have _ := @IsStageNumbers.measurable_stageDensity_comp.{0}
  have _ := @IsSmallOld.measurableSet_stageCoordinateDomain_uncurry
  have _ := @measurePreserving_piFinsetDisjSum.{0, 0, 0}
  have _ := @measurePreserving_piFinsetMap.{0, 0, 0}
  sorry

end MinimiserConstants

end WilsonLoop

end CoreLean
