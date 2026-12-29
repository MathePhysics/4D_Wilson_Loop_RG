module

public import CoreLean.WilsonLoop.Core.StageChainVariables
public import CoreLean.WilsonLoop.GaugeGroup.LieSpaceOpNorm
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
`Core/StageChainVariables.lean`.  That their composite carries the measure of the variables of the
integral of the component, with the product of the densities of the stages, to the product Haar
measure of the old fields (`thm:r-operation`(v), `lem:stage-coordinates`(iii)) is
`MinimiserConstants.IsStageNumbers.isChangeOfVariables_stageChain`, in
`Core/StageChainChangeOfVariables.lean`.

## Main definitions

* `CoreLean.WilsonLoop.FieldOrCoord`: the values of the variables, a gauge field on a bond
  (`Sum.inl`) or a coordinate in `𝔤` (`Sum.inr`), with the topology of `G` or of `𝔤`, for which
  it is a Borel space, and `fieldOrCoordMeasure`: the Haar measure and the Lebesgue measure;
  `fieldOrCoordBall`: the values whose coordinates lie in given balls, of finite measure
  (`fieldOrCoordMeasure_fieldOrCoordBall_lt_top`).
* `CoreLean.WilsonLoop.Label.stageChainSpace`: the variables of the chain at a level, with the
  product measure `stageChainMeasure`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageStep`: the stage `h + m` as a map from the variables of
  the level `h + m + 1` to those of the level `h + m`; `stageStepDomain` and `stageStepDensity`:
  its domain and its density.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageChain`: the composite of the stages;
  `stageChainDomain` and `stageChainWeight`: its domain and its density.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.measurePreserving_stageInEquiv`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.measurePreserving_stageOutEquiv`: the reindexings of the
  variables of a stage preserve the measures.
* `CoreLean.WilsonLoop.Label.IsSmallOld.eqOn_stageStepMap`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.eqOn_stageStepDensity`: on its domain a stage is the field
  `Ψ(W, g_j B)` of the stage, with its density.

## Implementation notes

The stage reads the fixed fields from data `V₀` overwritten by the kept variables
(`Data.overwrite`): the parameters of the step `piFinsetUnionSkew`.  Off its domain the map of a
stage is continued by a constant (`Set.piecewise`), so that it is Borel; this does not change the
change of variables, since on a restricted source the map and the density matter on the domain
only (`IsChangeOfVariables.congr_map_restrict` and `congr_density_restrict`, with
`eqOn_stageStepMap` and `eqOn_stageStepDensity`).  Beyond the last stage the steps and the
composites are constants (`Function.chainComp`).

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

/-- The values of the variables are standard Borel: `G` is compact metrizable, `𝔤` is
finite-dimensional.  So are the variables of the chain, finitely many. -/
instance : ∀ i, StandardBorelSpace (FieldOrCoord G hG ι i)
  | .inl _ => inferInstanceAs (StandardBorelSpace G.carrier)
  | .inr _ => inferInstanceAs (StandardBorelSpace (LieSpace hG))

/-- **The topology of the values of a variable of the chain of the stages**: that of the gauge
group for a gauge field, that of `𝔤` for a coordinate. -/
instance FieldOrCoord.instTopologicalSpace : ∀ i, TopologicalSpace (FieldOrCoord G hG ι i)
  | .inl _ => inferInstanceAs (TopologicalSpace G.carrier)
  | .inr _ => inferInstanceAs (TopologicalSpace (LieSpace hG))

/-- The σ-algebra of the values of a variable of the chain is the Borel σ-algebra. -/
instance FieldOrCoord.instBorelSpace : ∀ i, BorelSpace (FieldOrCoord G hG ι i)
  | .inl _ => inferInstanceAs (BorelSpace G.carrier)
  | .inr _ => inferInstanceAs (BorelSpace (LieSpace hG))

end FieldOrCoord

section FieldOrCoordBall

variable (G : GaugeGroup N) (hG : G.LieInput) {ι : Type*}

/-- **The values of the variables whose coordinates lie in balls**: a gauge field is free, a
coordinate at the index `b` lies in the closed operator-norm ball of radius `ρ b`
(`LieSpace.opClosedBall`). -/
def fieldOrCoordBall (ρ : ι → ℝ) : ∀ i, Set (FieldOrCoord G hG ι i)
  | .inl _ => Set.univ
  | .inr b => LieSpace.opClosedBall hG (ρ b)

variable {G hG}

/-- The sets of values `fieldOrCoordBall` are Borel. -/
theorem measurableSet_fieldOrCoordBall (ρ : ι → ℝ) :
    ∀ i, MeasurableSet (fieldOrCoordBall G hG ρ i)
  | .inl _ => MeasurableSet.univ
  | .inr _ => LieSpace.measurableSet_opClosedBall

/-- **The balls of the coordinates have finite measure**, and so has the Haar measure of the gauge
fields. -/
theorem fieldOrCoordMeasure_fieldOrCoordBall_lt_top [CompactSpace G.carrier] (ρ : ι → ℝ) :
    ∀ i, fieldOrCoordMeasure G hG ι i (fieldOrCoordBall G hG ρ i) < ⊤
  | .inl _ => measure_lt_top (haar G) _
  | .inr b => LieSpace.volume_opClosedBall_lt_top (ρ b)

end FieldOrCoordBall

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

/-- **Overwriting carries agreement off the overwritten bonds to agreement.** -/
theorem eqOn_toBond_overwrite {V₀ V₀' : Data G S} {A : Finset (S.Bond ⊕ S.Bond)} {B : Set S.Bond}
    (h : Set.EqOn V₀.toBond V₀'.toBond (B \ {b | .inl b ∈ A}))
    (x : (i : A) → FieldOrCoord G hG S.Bond i.1) :
    Set.EqOn (V₀.overwrite A x).toBond (V₀'.overwrite A x).toBond B := fun b hb ↦ by
  by_cases hA : .inl b ∈ A
  · rw [toBond_overwrite_of_mem _ _ hA, toBond_overwrite_of_mem _ _ hA]
  · rw [toBond_overwrite_of_notMem _ _ hA, toBond_overwrite_of_notMem _ _ hA]
    exact h ⟨hb, hA⟩

/-- **Data overwritten by variables are Borel in the data and the variables jointly.** -/
theorem measurable_overwrite_uncurry (A : Finset (S.Bond ⊕ S.Bond)) :
    Measurable (uncurry fun V₀ : Data G S ↦ V₀.overwrite (hG := hG) A) := by
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun μ ↦ measurable_pi_iff.2 fun y ↦ ?_
  by_cases h : .inl ⟨i, μ, y⟩ ∈ A
  · rw [show (fun q ↦ uncurry (fun V₀ : Data G S ↦ V₀.overwrite (hG := hG) A) q i μ y) =
        fun q ↦ (q.2 ⟨_, h⟩ : G.carrier) from funext fun q ↦ q.1.toBond_overwrite_of_mem q.2 h]
    exact (measurable_pi_apply _).comp measurable_snd
  · rw [show (fun q ↦ uncurry (fun V₀ : Data G S ↦ V₀.overwrite (hG := hG) A) q i μ y) =
        fun q ↦ q.1 i μ y from funext fun q ↦ q.1.toBond_overwrite_of_notMem q.2 h]
    exact ((measurable_fst.eval (a := i)).eval (a := μ)).eval (a := y)

/-- **Data overwritten by variables are Borel in the variables**
(`measurable_overwrite_uncurry`). -/
theorem measurable_overwrite (V₀ : Data G S) (A : Finset (S.Bond ⊕ S.Bond)) :
    Measurable (V₀.overwrite (hG := hG) A) :=
  (measurable_overwrite_uncurry A).comp (measurable_prodMk_left (x := V₀))

/-- **The data are countably separated**, as a countable product of standard Borel spaces.  Instance
search finds it only slowly through the products with the data. -/
instance : MeasurableSpace.CountablySeparated (Data G S) :=
  MeasurableSpace.countablySeparated_of_separatesPoints

end Data

/-! ### The variables of the chain -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx) {G : GaugeGroup N} (hG : G.LieInput)

/-- **The variables of the chain of the stages at the level `s`** (`stageChainIndex`). -/
abbrev stageChainSpace (s : ℕ) : Type :=
  (i : ℓ.stageChainIndex P X s) → FieldOrCoord G hG C.toScales.Bond i.1

/-- **The variables of the stage `j`**: those which it keeps (`stageKeptIndex`), which it reads as
fixed fields, and those which it takes (`stageInIndex`), its averages and coordinates. -/
abbrev stageStepSpace (j : ℕ) (hj : j < n) : Type :=
  ((i : ℓ.stageKeptIndex P X j hj) → FieldOrCoord G hG C.toScales.Bond i.1) ×
    ((i : ℓ.stageInIndex P X j hj) → FieldOrCoord G hG C.toScales.Bond i.1)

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

/-- **The reindexing of the variables which a stage takes preserves the measures**: the product of
the Haar measures of the averages and of the Lebesgue measures of the coordinates. -/
theorem measurePreserving_stageInEquiv :
    MeasurePreserving (stageInEquiv 𝔫 hm)
      (Measure.pi fun i : ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm ↦
        fieldOrCoordMeasure G 𝔫.cubeTest.hG C.toScales.Bond i.1)
      ((Measure.pi fun _ ↦ haar G).prod volume) :=
  (measurePreserving_piFinsetDisjSum _).trans <| measurePreserving_prodCongr
    (measurePreserving_piFinsetMap fun _ ↦ haar G)
    ((measurePreserving_piFinsetMap fun _ ↦ volume).trans
      (((measurePreserving_piFinsetMap fun _ ↦ volume).symm _).trans
        (measurePreserving_finsetPiCongr
          (fun s : Finset _ ↦ Measure.pi fun _ : s ↦ (volume : Measure (LieSpace 𝔫.cubeTest.hG)))
          _)))

/-- **The reindexing of the variables which a stage gives preserves the product Haar measures.** -/
theorem measurePreserving_stageOutEquiv :
    MeasurePreserving (hX.stageOutEquiv 𝔫 hm)
      (Measure.pi fun i : ℓ.stageOutIndex P.toOperationParams X (P.oldOrder n + m) hm ↦
        fieldOrCoordMeasure G 𝔫.cubeTest.hG C.toScales.Bond i.1)
      (Measure.pi fun _ ↦ haar G) :=
  (measurePreserving_piFinsetMap _).trans <| (measurePreserving_piFinsetMap fun _ ↦ haar G).trans
    (((measurePreserving_piFinsetMap fun _ ↦ haar G).symm _).trans
      (measurePreserving_finsetPiCongr (fun s : Finset _ ↦ Measure.pi fun _ : s ↦ haar G) _))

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

/-- **The domain of the composite of the stages**: the variables of the integral of the component
whose images pass through the domains of all the stages (`Function.chainDomain`). -/
def stageChainDomain :
    Set (ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n))) :=
  chainDomain (X := fun m ↦ ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
    (P.oldOrder n + m)) (hX.stageChain hL 𝔫 V₀) (hX.stageStepSet hL 𝔫 V₀) 0

/-- **The density of the composite of the stages** (Core, `eq:stage-jacobian` at the stages
`h, …, n - 1`): the product of the densities of the stages along the chain. -/
def stageChainWeight
    (x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n))) : ℝ≥0∞ :=
  ∏ k ∈ range (n - P.oldOrder n), hX.stageStepWeight hL 𝔫 V₀ k (hX.stageChain hL 𝔫 V₀ (k + 1) x)

/-- **The density of a stage is finite**: it is the density of `eq:stage-jacobian` on the domain
of the stage, and `0` off it. -/
theorem stageStepWeight_ne_top (m : ℕ)
    (y : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))) :
    hX.stageStepWeight hL 𝔫 V₀ m y ≠ ∞ := by
  unfold stageStepWeight
  split_ifs with hm
  · simp only [Function.comp_apply, uncurry, stageStepDensity, Function.curry_apply]
    unfold Set.piecewise
    split_ifs <;> simp
  · simp

/-- **The density of the composite of the stages is finite.** -/
theorem stageChainWeight_ne_top
    (x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n))) :
    hX.stageChainWeight hL 𝔫 V₀ x ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ ↦ hX.stageStepWeight_ne_top hL 𝔫 V₀ _ _

/-- Before the last stage, the step `m` of the chain changes the variables which the stage
`h + m` takes and keeps the others (`piFinsetUnionSkew`). -/
theorem stageStep_of_lt (hm : P.oldOrder n + m < n) :
    hX.stageStep hL 𝔫 V₀ m =
      piFinsetUnionSkew (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
        (ℓ.stageChainIndex_eq hm) (ℓ.disjoint_stageKeptIndex_stageInIndex hm)
        (ℓ.disjoint_stageKeptIndex_stageOutIndex hm) (hX.stageStepMap hL 𝔫 hm V₀) :=
  dite_eq_left hm

/-- Before the last stage, the domain of the step `m` of the chain is the domain of the stage
`h + m`, read through the splitting of the variables into the kept and the taken ones. -/
theorem stageStepSet_of_lt (hm : P.oldOrder n + m < n) :
    hX.stageStepSet hL 𝔫 V₀ m =
      Equiv.piFinsetUnionSplit (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
        (ℓ.disjoint_stageKeptIndex_stageInIndex hm) ⁻¹' hX.stageStepDomain hL 𝔫 hm V₀ :=
  dite_eq_left hm

/-- Before the last stage, the density of the step `m` of the chain is the density of the stage
`h + m`, read through the splitting of the variables into the kept and the taken ones. -/
theorem stageStepWeight_of_lt (hm : P.oldOrder n + m < n) :
    hX.stageStepWeight hL 𝔫 V₀ m =
      uncurry (hX.stageStepDensity hL 𝔫 hm V₀) ∘
        Equiv.piFinsetUnionSplit (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
          (ℓ.disjoint_stageKeptIndex_stageInIndex hm) :=
  dite_eq_left hm

/-- The composite of no stage is the identity. -/
@[simp]
theorem stageChain_self : hX.stageChain hL 𝔫 V₀ (n - P.oldOrder n) = id :=
  chainComp_self _ _

/-- The composite of the stages `h + m, …, n - 1` is the stage `h + m` after those of the stages
`h + m + 1, …, n - 1`. -/
theorem stageChain_of_lt {m : ℕ} (hm : m < n - P.oldOrder n) :
    hX.stageChain hL 𝔫 V₀ m = hX.stageStep hL 𝔫 V₀ m ∘ hX.stageChain hL 𝔫 V₀ (m + 1) :=
  chainComp_of_lt _ hm

/-- **On its domain, the stage `j = h + m` is the field `Ψ(W, g_j B)` of the stage**, at the data
`V₀` overwritten by the kept variables `p`, through the reindexings of its variables. -/
theorem eqOn_stageStepMap
    (p : (i : ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) :
    Set.EqOn (hX.stageStepMap hL 𝔫 hm V₀ p) ((hX.stageOutEquiv 𝔫 hm).symm ∘
        hX.stageMap hL 𝔫 m hm (V₀.overwrite _ p) ∘ stageInEquiv 𝔫 hm)
      (Prod.mk p ⁻¹' hX.stageStepDomain hL 𝔫 hm V₀) := fun w hw ↦ by
  classical
  simp only [stageStepMap, Function.curry_apply, Set.piecewise, Set.mem_preimage.1 hw, ite_true]
  rfl

/-- **On its domain, the density of the stage `j = h + m` is that of the coordinates of the
stage**, at the data `V₀` overwritten by the kept variables `p`. -/
theorem eqOn_stageStepDensity
    (p : (i : ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) :
    Set.EqOn (hX.stageStepDensity hL 𝔫 hm V₀ p) ((fun q ↦ ENNReal.ofReal
        (hX.stageDensity hL 𝔫 m hm (V₀.overwrite _ p) q)) ∘ stageInEquiv 𝔫 hm)
      (Prod.mk p ⁻¹' hX.stageStepDomain hL 𝔫 hm V₀) := fun w hw ↦ by
  classical
  simp only [stageStepDensity, Function.curry_apply, Set.piecewise, Set.mem_preimage.1 hw, ite_true]
  rfl

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
