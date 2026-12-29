module

public import CoreLean.WilsonLoop.Core.BoxDenominator
public import CoreLean.WilsonLoop.Core.OperationFactorsTerm
public import CoreLean.WilsonLoop.Core.RIntegratedFields
public import CoreLean.WilsonLoop.Core.ROperationLift
public import CoreLean.WilsonLoop.Core.TermConstruction

/-!
# The new term of an operation

Core (`BALABAN_CORE.tex`), `thm:r-operation`(i), (v), `def:density`(iv). The operation `𝐑` keeps, after the exponentiation, one term for every term `τ_t` and every choice, for each small and old
component, between the second class with an orientation and no treatment. Its label is the label of the operation; its fields are the Haar distributed field `V_n` and the fields of the components of the
new label (`RSpace`); its measure has a density for every component, which may read `V_n` near the component.

* `ComponentForm.RWeights`: the densities of the components of the new label.
* `ROperationData.rNewDensityTerm`, `rNewDensityForm`: the labelled term with these densities, and its component form.
* `ROperationData.rNewTerm`, `rNewForm`: the term with its state; the fields of the components of the second class are pending variables.
* `BoundaryFamily.mapPending`, `RelicTerm.mapPending`: the old terms as functions of the new pending variables.
* `ROperationData.IsKept`: the parts of the state of the new term which are those of the old one: the functions `φ_j` on the untreated components, the relic terms of the regions in them, and the old
  fields under the history set.
* `ROperationData.IsOperationWeights`: the densities of `thm:r-operation`(v). An untreated component keeps its density, with the mean of `1 - P_X` over the orientations if the operation may treat it. For a component
  `Y` of the second class the density is that of the old fields times `(1 - χ_n(Y^{∼-6})) k^r_Y Π_Y / 384`; the product `Π_Y` contains `χ_{n,Λ}`.

The fields of a component of the second class are its old fields and `V_n` on its bonds, where the Core has the coordinates of the stages in the place of the old fields. The coordinates are functions of
these fields, so the two measures correspond, with the Jacobian in the exponent of the Core.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A family of boundary terms read at the images of other pending variables** under a map `φ`. -/
def BoundaryFamily.mapPending {s : ℕ} [NeZero s] {π : CubeGrid s} {j : ℕ} {P P' : Type*} (B : BoundaryFamily N π j P) (φ : P' → P) : BoundaryFamily N π j P' where
  width := B.width
  range := B.range
  support := B.support
  domain X F p := B.domain X F (φ p)
  toFun X q F p := B.toFun X q F (φ p)

/-- A relic term read at the images of other pending variables under a map `φ`. -/
def RelicTerm.mapPending {P P' : Type*} {m : ℕ} {hm : m ≤ C.k} (T : RelicTerm N C P m hm) (φ : P' → P) : RelicTerm N C P' m hm where
  cube := T.cube
  term := BoundaryFamily.mapPending T.term φ

namespace DensityTerm.ComponentForm

variable {t : DensityTerm C G n} (f : t.ComponentForm) (P : ROperationParams) (ρ : t.label.RChoice)

/-- **The densities of the components of the new label**: Borel functions of the field `V_n` and of the fields of the component, bounded at fixed fields, which read `V_n` within half a cube of `𝗋_n` of the
component only. -/
structure RWeights where
  /-- The density of a component. -/
  weight : ∀ Y, GField G (C.cellNum n) → f.RField P ρ Y → ℝ≥0
  measurable_weight : ∀ Y, Measurable fun p : GField G (C.cellNum n) × f.RField P ρ Y => weight Y p.1 p.2
  weight_bounded : ∀ Y φ, ∃ B : ℝ≥0, ∀ V, weight Y V φ ≤ B
  weight_congr : ∀ Y (V V' : GField G (C.cellNum n)) φ,
    (∀ b ∈ C.bondsNear n t.label.ord_le ((C.pi n t.label.ord_le).unionSites Y), V b.1 b.2 = V' b.1 b.2) → weight Y V φ = weight Y V' φ

namespace ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {f P} (D : f.ROperationData P) (hL : 28 ≤ C.L) (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) {ρ}

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

variable {hL} in
/-- The density of the new term with respect to its reference measure. -/
def rWeightTotal (w : f.RWeights P ρ) (y : f.RSpace P hL ρ) : ℝ≥0 := ∏ Y : ℓ⁺.largeComponents, w.weight Y (D.rBlock y) (y.2 Y)

/-- **The labelled term after the operation** with the densities `w` of the components and an integrand (Core, `def:density`(iv), `thm:r-operation`(v)). -/
def rNewDensityTerm (w : f.RWeights P ρ) (F : f.RSpace P hL ρ → ℂ) (hF : Measurable F) : DensityTerm C G n where
  Field := f.RSpace P hL ρ
  measure := (f.rRefMeasure P hL ρ r).withDensity fun y => (D.rWeightTotal w y : ℝ≥0∞)
  toBlock := D.rBlock
  measurable_toBlock := D.measurable_rBlock _ ρ
  integrand := F
  measurable_integrand := hF
  label := t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

/-- **The component form of the term after the operation**: its fields are the Haar distributed field `V_n` and the fields of the components of the new label. -/
def rNewDensityForm (w : f.RWeights P ρ) (F : f.RSpace P hL ρ → ℂ) (hF : Measurable F) : (D.rNewDensityTerm hL r w F hF).ComponentForm where
  Φ Y := f.RField P ρ Y
  τ Y := f.refMeasure P ρ r Y
  weight := w.weight
  measurable_weight := w.measurable_weight
  weight_bounded := w.weight_bounded
  weight_congr := w.weight_congr
  split := MeasurableEquiv.refl _
  measurePreserving_split := MeasurePreserving.id _
  rest := D.rRest _
  measurable_rest := D.measurable_rRest _ ρ
  toBlock_eq _ := rfl
  rest_congr Y _ _ h _ hb := D.rRest_congr _ ρ Y h (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2

end ROperationData

end DensityTerm.ComponentForm

namespace DensityTerm.ComponentForm.ROperationData

attribute [local irreducible] Label.rLabel

variable [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} (D : f.ROperationData P) (hL : 28 ≤ C.L)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (c : DensityConstants C G) {ρ : t.label.RChoice}

/-- **The pending variables of the new term** (Core, `def:label`, `thm:r-operation`(v)): those of the old term, and the fields of the components of the second class. -/
abbrev RPending (f : t.ComponentForm) (P : ROperationParams) (ρ : t.label.RChoice) : Type :=
  t.Pending × ∀ Y : ↥(ρ.treated \ ρ.first), f.RField P ρ Y

/-- The pending variables of the new term at its fields. -/
def rPending (y : f.RSpace P hL ρ) : RPending f P ρ :=
  (t.pending (D.basePoint y), fun Y => y.2 ⟨Y, Label.mem_largeComponents_rLabel.2 ⟨ρ.treated_subset (mem_sdiff.1 Y.2).1, (mem_sdiff.1 Y.2).2⟩⟩)

theorem measurable_rPending : Measurable (D.rPending hL (ρ := ρ)) :=
  (t.measurable_pending.comp (D.measurable_basePoint hL ρ)).prodMk (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_snd)

/-- **The new term of the operation** (Core, `thm:r-operation`(i), (v)), for a choice without a first class, with the densities `w` of the components, the function `F` under the operation, the action `𝒜`, and the
history set `S`. Its data are the new data of the old ones, its background is that of the new label
at them, and its fluctuation fields are the old ones. Its weight (`CoreTerm.weight`) is `1`, as that
of `rCoreTerm`: the densities are those `w` of the components. -/
def rNewTerm (w : f.RWeights P ρ) (F : f.RSpace P hL ρ → ℂ) (hF : Measurable F) (𝒜 : TermAction N C (RPending f P ρ)) (S : Set (f.RSpace P hL ρ)) (hS : MeasurableSet S) : CoreTerm C G n :=
  let T := D.rNewDensityTerm hL r w F hF
  let data : T.Field → Data G C.toScales := fun y => ρ.newData (t.data (D.basePoint y)) (D.rBlock y)
  have hdata : Measurable data := (t.measurable_data.comp (D.measurable_basePoint hL ρ)).rChoice_newData ρ T.measurable_toBlock
  CoreTerm.ofComponents T (RPending f P ρ) 𝒜 data (fun y => T.label.background c.cubeTest c.historyTests.𝔱 (data y)) (fun y => t.fluct (D.basePoint y)) (D.rPending hL)
    (fun y => (t.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryFields c.boundaryParams (T.label.backgroundField c.cubeTest c.historyTests.𝔱 (data y)))
    hdata ((T.label.measurable_background _ _).comp hdata) (t.measurable_fluct.comp (D.measurable_basePoint hL ρ)) (D.measurable_rPending hL)
    ((Label.Formation.measurable_boundaryFields _).comp ((T.label.measurable_backgroundField _
        _).comp hdata)) (t.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)) S hS 1 measurable_one

/-- The component form of the new term. -/
def rNewForm (w : f.RWeights P ρ) (F : f.RSpace P hL ρ → ℂ) (hF : Measurable F) (𝒜 : TermAction N C (RPending f P ρ)) (S : Set (f.RSpace P hL ρ)) (hS : MeasurableSet S) :
    (D.rNewTerm hL r c w F hF 𝒜 S hS).ComponentForm :=
  D.rNewDensityForm hL r w F hF

section State

variable (w : f.RWeights P ρ) (F : f.RSpace P hL ρ → ℂ) (hF : Measurable F) (𝒜 : TermAction N C (RPending f P ρ)) (S : Set (f.RSpace P hL ρ)) (hS : MeasurableSet S)

variable (y : f.RSpace P hL ρ)

/-- The data of the new term are the new data of the old ones. -/
theorem data_rNewTerm : (D.rNewTerm hL r c w F hF 𝒜 S hS).data y = ρ.newData (t.data (D.basePoint y)) (D.rBlock y) :=
  rfl

theorem state_rNewTerm : (D.rNewTerm hL r c w F hF 𝒜 S hS).state y =
    ⟨(D.rNewTerm hL r c w F hF 𝒜 S hS).data y, (D.rNewTerm hL r c w F hF 𝒜 S hS).background y, t.fluct (D.basePoint y), D.rPending hL y,
      (D.rNewTerm hL r c w F hF 𝒜 S hS).boundaryField y⟩ :=
  rfl

/-- The fluctuation fields of the new term are the old ones. -/
theorem fluct_rNewTerm : (D.rNewTerm hL r c w F hF 𝒜 S hS).fluct y = t.fluct (D.basePoint y) :=
  (CoreTerm.fluct_apply _ _).trans (congrArg (·.fluct) (D.state_rNewTerm hL r c w F hF 𝒜 S hS y))

/-- The pending variables of the new term are the old ones and the fields of the components of the second class. -/
theorem pending_rNewTerm : (D.rNewTerm hL r c w F hF 𝒜 S hS).pending y = D.rPending hL y :=
  (CoreTerm.pending_apply _ _).trans (congrArg (·.pending) (D.state_rNewTerm hL r c w F hF 𝒜 S hS y))

end State

/-- **What the new term keeps of the old one** (Core, `thm:r-operation`(iv), (v), `def:history`(iii)(a)), for a choice without a first class. -/
structure IsKept (𝒜 : TermAction N C (RPending f P ρ)) (S : Set (f.RSpace P hL ρ)) : Prop where
  /-- The functions `φ_j` of the position-dependent coupling are the old ones on the untreated components. -/
  cutoff : ∀ Y ∈ t.label.largeComponents, Y ∉ ρ.treated → ∀ j ≤ n, ∀ x ∈ (C.pi n t.label.ord_le).unionSites Y, 𝒜.cutoff j x = t.action.cutoff j x
  /-- The relic terms of the regions which stay are the old ones, functions of the old pending variables. -/
  relic : ∀ q (hq : q ∈ t.label.relics), ¬ q.2 ⊆ ρ.region → 𝒜.relic q (t.label.relic_scale_le_k hq) = (t.relicTerm q hq).mapPending Prod.fst
  /-- The old fields under a field of the history set lie in the old history set. -/
  history : ∀ y ∈ S, D.basePoint y ∈ t.history

/-- **The densities of the components after the operation** (Core, `thm:r-operation`(v), `def:r-operation`(ii), (iv)), with the numbers `𝔫` of the stages and the smallness `s` of the boxes. -/
structure IsOperationWeights (𝔫 : StageNumbers C G) (s : ℝ) (w : f.RWeights P ρ) : Prop where
  /-- An untreated component which the operation may treat has the mean of the factors `1 - P_X`. -/
  untreated : ∀ (y : f.RSpace P hL ρ) (Y : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents), Y.1 ∈ ρ.treatable → Y.1 ∉ ρ.treated →
    (w.weight Y (D.rBlock y) (y.2 Y) : ℝ) = f.weight Y (t.toBlock (D.basePoint y)) (y.2 Y).1 * (384⁻¹ * ∑ R : SignedPerm (Fin 4), (1 - t.operationAverageFactor P hL 𝔫 Y R s (D.basePoint y)))
  /-- A component which the operation may not treat keeps its density. -/
  kept : ∀ (y : f.RSpace P hL ρ) (Y : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents), Y.1 ∉ ρ.treatable →
    w.weight Y (D.rBlock y) (y.2 Y) = f.weight Y (t.toBlock (D.basePoint y)) (y.2 Y).1
  /-- A component of the second class has the factor `1 - χ_n(Y^{∼-6})`, the cut-offs of its box, and the tests of the stages. -/
  second : ∀ (y : f.RSpace P hL ρ) (Y : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents), Y.1 ∈ ρ.treated →
    (w.weight Y (D.rBlock y) (y.2 Y) : ℝ) = f.weight Y (t.toBlock (D.basePoint y)) (y.2 Y).1 *
      (384⁻¹ * (1 - t.label.componentTest Y 𝔫.toHistoryTests (D.rBlock y)) * t.label.boxDensityCutoff P Y 𝔫 (r Y) s (D.rBlock y) * t.operationTestFactor P hL 𝔫 Y (r Y) s (D.basePoint y))

end DensityTerm.ComponentForm.ROperationData

end CoreLean.WilsonLoop

end
