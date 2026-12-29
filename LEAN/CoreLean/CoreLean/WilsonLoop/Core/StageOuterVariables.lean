module

public import CoreLean.WilsonLoop.Core.OuterVariables
public import CoreLean.WilsonLoop.Core.StageGaugeGroups

/-!
# The groups of the stages on the outer variables, and joint invariance

`lem:stage-invariance` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) lets the group `𝒢_j`
of a stage of the operation `𝐑` act on every field of a term by the transformation `ũ` of `T^{(0)}`:
"on `V_i` by its restriction to `T^{(i)}` and on `A'_i` by its adjoint action at the starting site".
The action on the data `V_i` is `Label.stageGaugeTransform`.  This file adds the action on the outer
variables `A'_i` and the invariance of a function under the two together, and proves that the
products of the operation are jointly invariant: they read an outer variable through the norms of
its values only (`χ^{(j)}_cpl`), and these do not change under the adjoint action of `G`.

## Main definitions

* `CoreLean.WilsonLoop.Label.stageOuterTransform`: the action of `u ∈ 𝒢_j` on the outer variables.
* `CoreLean.WilsonLoop.Label.IsStageJointInvariant`: a function of the data and the outer variables
  is invariant under the joint action of `𝒢_j`.
* `CoreLean.WilsonLoop.DependsOnNorms`: a function of a `1`-form depends on the norms of its values
  only.

## Main statements

* `Label.stageOuterTransform_apply_of_lt`, `Label.stageOuterTransform_apply_of_eq_one`: the action
  is trivial on `A'_i`, `i > j`, and at the bonds at whose starting site `ũ` is `1`.
* `Label.IsStageJointInvariant.of_isStageInvariant`: a function invariant in the data at fixed outer
  variables, and in the outer variables at fixed data, is jointly invariant.
* `Label.IsSmallOld.dependsOnNorms_stageWeight`, `.dependsOnNorms_stageGaugeAverage`: `𝗀_j ψ_j` and
  `θ̄_j` depend on the norms of the outer variable only.
* `Label.IsSmallOld.isStageJointInvariant_operationProduct`,
  `.isStageJointInvariant_operationGaugeProduct_of_ne`,
  `.isStageJointInvariant_operationAverageProduct_of_ne`: the products of the operation in a
  component, and those of the other components, are jointly invariant.

## Implementation notes

* **Where the action on `A'_i` is not trivial.**  The outer variable `A'_i` is a field on bonds
  which meet `Ω_{i+1} \ Λ_{i+1}`.  By an argument on paper from `lem:preparatory-geometry`, not
  formalised, `ũ` is `1` at the starting sites of these bonds in `X` unless `n₀ ≤ i < j`; so the
  action matters for the stages `n₀ < j < n` only.  The definition does not use this: it lets `ũ`
  act on all the outer variables, as the Core does.

## References

* Core, `lem:stage-invariance` and its proof, `lem:r-decomposition` and its proof,
  `lem:preparatory-geometry`, `def:preparatory-tests`(iv), `def:r-operation`(i).
-/

@[expose] public section

open MeasureTheory Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Functions of the norms of a form -/

/-- **A function of a `1`-form depends on the norms of its values only**: it takes the same value at
forms whose values have the same norms bond by bond.  This is how the factors of the operation read
the outer variables (Core, `def:preparatory-tests`(iv)), and the adjoint action of `G` does not
change such a function (Core, the proof of `lem:stage-invariance`(iii): "the norms in
`χ_cpl^{(i)}` are unchanged"). -/
def DependsOnNorms {m : ℕ} {α : Type*} (F : Form1 N m → α) : Prop :=
  F.FactorsThrough fun A μ y ↦ ‖A μ y‖

namespace DependsOnNorms

variable {m : ℕ} {α : Type*} {F : Form1 N m → α}

theorem of_forall (h : ∀ A A' : Form1 N m, (∀ μ y, ‖A μ y‖ = ‖A' μ y‖) → F A = F A') :
    DependsOnNorms F :=
  fun A A' hA ↦ h A A' fun μ y ↦ congrFun₂ hA μ y

protected theorem eq (h : DependsOnNorms F) {A A' : Form1 N m} (hA : ∀ μ y, ‖A μ y‖ = ‖A' μ y‖) :
    F A = F A' :=
  h (funext₂ hA)

theorem const (a : α) : DependsOnNorms fun _ : Form1 N m ↦ a :=
  fun _ _ _ ↦ rfl

end DependsOnNorms

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-! ### The action of `𝒢_j` on the outer variables -/

/-- **The action of `u ∈ 𝒢_j` on the outer variables** (Core, `lem:stage-invariance`): the adjoint
action at the starting sites of the transformation `ũ` of `T^{(0)}` (`stageBlockGauge`,
`Scales.adLatticeForms`), `A'_i(b) ↦ Ad_{ũ(b₋)} A'_i(b)`; with `stageGaugeTransform` on the data it
is the action of `𝒢_j` on the fields which the factors of the operation read. -/
def stageOuterTransform (j : ℕ) (hj : j < n) (u : ℓ.stageGaugeSites P X j hj → G.carrier)
    (A : (i : ℕ) → Form1 N (C.cellNum i)) : (i : ℕ) → Form1 N (C.cellNum i) :=
  C.adLatticeForms (fun x ↦ (ℓ.stageBlockGauge P X j hj u x : GLN)) A

variable {ℓ P X} {j : ℕ} {hj : j < n}

/-- **The action on `A'_i` is trivial at a bond at whose starting site `ũ` is `1`.** -/
theorem stageOuterTransform_apply_of_eq_one {u : ℓ.stageGaugeSites P X j hj → G.carrier}
    (A : (i : ℕ) → Form1 N (C.cellNum i)) {i : ℕ} (hi : i ≤ C.k) {μ : Fin 4}
    {y : Site (C.cellNum i)} (h : ℓ.stageBlockGauge P X j hj u ((C.cells i hi).centre y) = 1) :
    ℓ.stageOuterTransform P X j hj u A i μ y = A i μ y :=
  Scales.adLatticeForms_apply_of_eq_one A hi (congrArg Subtype.val h)

/-- **On the scales `i > j` the action is trivial.** -/
theorem stageOuterTransform_apply_of_lt (u : ℓ.stageGaugeSites P X j hj → G.carrier)
    (A : (i : ℕ) → Form1 N (C.cellNum i)) {i : ℕ} (hji : j < i) :
    ℓ.stageOuterTransform P X j hj u A i = A i := by
  rcases le_or_gt i C.k with hi | hi
  · funext μ y
    exact stageOuterTransform_apply_of_eq_one A hi (stageBlockGauge_centre_of_lt u hji hi y)
  · exact Scales.adLatticeForms_of_lt _ _ hi

@[simp]
theorem stageOuterTransform_one (A : (i : ℕ) → Form1 N (C.cellNum i)) :
    ℓ.stageOuterTransform P X j hj (1 : ℓ.stageGaugeSites P X j hj → G.carrier) A = A := by
  rw [stageOuterTransform, stageBlockGauge_one]
  exact Scales.adLatticeForms_one A

/-- `𝒢_j` acts on the outer variables: `(A^v)^u = A^{uv}`. -/
theorem stageOuterTransform_stageOuterTransform (u v : ℓ.stageGaugeSites P X j hj → G.carrier)
    (A : (i : ℕ) → Form1 N (C.cellNum i)) :
    ℓ.stageOuterTransform P X j hj u (ℓ.stageOuterTransform P X j hj v A) =
      ℓ.stageOuterTransform P X j hj (u * v) A := by
  rw [stageOuterTransform, stageOuterTransform, stageOuterTransform,
    Scales.adLatticeForms_adLatticeForms, stageBlockGauge_mul]
  rfl

/-- **`𝒢_j` preserves the norms of the values of the outer variables.** -/
@[simp]
theorem norm_stageOuterTransform_apply (u : ℓ.stageGaugeSites P X j hj → G.carrier)
    (A : (i : ℕ) → Form1 N (C.cellNum i)) (i : ℕ) (μ : Fin 4) (y : Site (C.cellNum i)) :
    ‖ℓ.stageOuterTransform P X j hj u A i μ y‖ = ‖A i μ y‖ :=
  Scales.norm_adLatticeForms_apply _ A i μ y

/-- **The action of `𝒢_j` on the outer variables is a Borel function** of `u ∈ 𝒢_j` and the outer
variables together. -/
@[fun_prop]
theorem _root_.Measurable.stageOuterTransform {α : Type*} [MeasurableSpace α]
    {u : α → ℓ.stageGaugeSites P X j hj → G.carrier} {A : α → (i : ℕ) → Form1 N (C.cellNum i)}
    (hu : Measurable u) (hA : Measurable A) :
    Measurable fun a ↦ ℓ.stageOuterTransform P X j hj (u a) (A a) :=
  ((measurable_stageBlockGauge (ℓ := ℓ) (P := P) (X := X) j hj).comp hu).adLatticeForms hA

/-! ### Joint invariance -/

variable (ℓ P X) in
/-- **A function of the data and the outer variables is invariant under the joint action of `𝒢_j`**
(Core, `lem:stage-invariance`: `𝒢_j` acts "on every field of the term" by `ũ`):
`F(V^ũ, A'^ũ) = F(V, A')`. -/
def IsStageJointInvariant {α : Type*} (j : ℕ) (hj : j < n)
    (F : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → α) : Prop :=
  ∀ (u : ℓ.stageGaugeSites P X j hj → G.carrier) (V : Data G C.toScales)
    (A : (i : ℕ) → Form1 N (C.cellNum i)),
    F (ℓ.stageGaugeTransform P X j hj u V) (ℓ.stageOuterTransform P X j hj u A) = F V A

/-- **A function which is invariant in the data at fixed outer variables, and in the outer variables
at fixed data, is jointly invariant.** -/
theorem IsStageJointInvariant.of_isStageInvariant {α : Type*}
    {F : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → α}
    (h : ∀ A, ℓ.IsStageInvariant P X j hj (F · A))
    (hA : ∀ (u : ℓ.stageGaugeSites P X j hj → G.carrier) V A,
      F V (ℓ.stageOuterTransform P X j hj u A) = F V A) :
    ℓ.IsStageJointInvariant P X j hj F :=
  fun u V A ↦ (h _ u V).trans (hA u V A)

/-- A function of the data alone is jointly invariant iff it is invariant. -/
theorem isStageJointInvariant_iff_isStageInvariant {α : Type*} {F : Data G C.toScales → α} :
    ℓ.IsStageJointInvariant P X j hj (fun V _ ↦ F V) ↔ ℓ.IsStageInvariant P X j hj F :=
  ⟨fun h u V ↦ h u V 0, fun h u V _ ↦ h u V⟩

theorem isStageJointInvariant_const {α : Type*} (a : α) :
    ℓ.IsStageJointInvariant P X (G := G) j hj fun _ _ ↦ a :=
  fun _ _ _ ↦ rfl

theorem IsStageJointInvariant.comp {α β : Type*}
    {F : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → α}
    (h : ℓ.IsStageJointInvariant P X j hj F) (g : α → β) :
    ℓ.IsStageJointInvariant P X j hj fun V A ↦ g (F V A) :=
  fun u V A ↦ congrArg g (h u V A)

/-- A function of two jointly invariant functions is jointly invariant. -/
theorem IsStageJointInvariant.comp₂ {α β γ : Type*}
    {F : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → α}
    {F' : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → β}
    (h : ℓ.IsStageJointInvariant P X j hj F) (h' : ℓ.IsStageJointInvariant P X j hj F')
    (g : α → β → γ) : ℓ.IsStageJointInvariant P X j hj fun V A ↦ g (F V A) (F' V A) :=
  fun u V A ↦ by simp only [h u V A, h' u V A]

theorem IsStageJointInvariant.mul {α : Type*} [Mul α]
    {F F' : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → α}
    (h : ℓ.IsStageJointInvariant P X j hj F) (h' : ℓ.IsStageJointInvariant P X j hj F') :
    ℓ.IsStageJointInvariant P X j hj (F * F') :=
  h.comp₂ h' (· * ·)

/-- A finite product of jointly invariant functions is jointly invariant. -/
theorem IsStageJointInvariant.finset_prod {ι α : Type*} [CommMonoid α] (s : Finset ι)
    {F : ι → Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → α}
    (h : ∀ i ∈ s, ℓ.IsStageJointInvariant P X j hj (F i)) :
    ℓ.IsStageJointInvariant P X j hj fun V A ↦ ∏ i ∈ s, F i V A :=
  fun u V A ↦ prod_congr rfl fun i hi ↦ h i hi u V A

/-! ### The factors of the operation read the norms of the outer variables -/

/-- `χ^{(j)}_cpl` depends on the norms of the outer variable only. -/
theorem dependsOnNorms_stageOuterTest [CompactSpace G.carrier] {𝔫 : StageNumbers C G} :
    DependsOnNorms (ℓ.stageOuterTest X 𝔫 j hj) :=
  .of_forall fun A A' h ↦ by simp only [stageOuterTest, h]

namespace IsSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **`𝗀_j ψ_j` depends on the norms of the outer variable only.** -/
theorem dependsOnNorms_stageWeight (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    DependsOnNorms (hX.stageWeight hL 𝔫 m hm V) :=
  .of_forall fun A A' h ↦ by
    simp only [stageWeight, stageTestFactor, dependsOnNorms_stageOuterTest.eq h]

/-- **`θ̄_j` depends on the norms of the outer variable only.**  So the average over `𝒢_j` of
`𝗀_j ψ_j` at the transformed fields may be formed at the outer variable itself, as
`stageGaugeAverage` is. -/
theorem dependsOnNorms_stageGaugeAverage (m : ℕ) (hm : P.oldOrder n + m < n)
    (V : Data G C.toScales) : DependsOnNorms (hX.stageGaugeAverage hL 𝔫 m hm V) :=
  .of_forall fun A A' h ↦ by
    simp only [stageGaugeAverage, (hX.dependsOnNorms_stageWeight hL 𝔫 m hm _).eq h]

/-- **A product of the operation does not change under the action of `𝒢_j` on the outer variables**,
if its functions of the stages depend on the norms of the outer variables only; `Y` is the component
of the group. -/
theorem operationProduct_stageOuterTransform {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    (hF : ∀ m hm V, DependsOnNorms (F m hm V)) (R : SignedPerm (Fin 4)) (s : ℝ)
    (u : ℓ.stageGaugeSites P.toOperationParams Y j hj → G.carrier) (V : Data G C.toScales)
    (A : (i : ℕ) → Form1 N (C.cellNum i)) :
    hX.operationProduct hL 𝔫 F R s V (ℓ.stageOuterTransform P.toOperationParams Y j hj u A) =
      hX.operationProduct hL 𝔫 F R s V A := by
  simp only [operationProduct]
  congr 2
  exact prod_congr rfl fun m _ ↦
    congrArg _ ((hF _ _ _).eq (norm_stageOuterTransform_apply u A _))

/-- **A product of the operation of a component is invariant under the joint action of a group
`𝒢_j`, if it is invariant in the data at fixed outer variables and its functions of the stages
depend on the norms of the outer variables only**; `Y` is the component of the group. -/
theorem isStageJointInvariant_operationProduct {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    (hF : ∀ m hm V, DependsOnNorms (F m hm V)) {R : SignedPerm (Fin 4)} {s : ℝ}
    (h : ∀ A, ℓ.IsStageInvariant P.toOperationParams Y j hj (hX.operationProduct hL 𝔫 F R s · A)) :
    ℓ.IsStageJointInvariant P.toOperationParams Y j hj (hX.operationProduct hL 𝔫 F R s) :=
  .of_isStageInvariant h fun u V A ↦ hX.operationProduct_stageOuterTransform hL 𝔫 hF R s u V A

variable {Y : Finset (C.pi n ℓ.ord_le).Idx}

include hX in
/-- **`Π^Θ_Y` of a small and old component `Y ≠ X` is invariant under the joint action of the groups
`𝒢_j` of `X`** (Core, the proof of `lem:r-decomposition`): at fixed outer variables it is
`isStageInvariant_operationGaugeProduct_of_ne`. -/
theorem isStageJointInvariant_operationGaugeProduct_of_ne
    (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y) (R : SignedPerm (Fin 4)) (s : ℝ) :
    ℓ.IsStageJointInvariant P.toOperationParams X j hj (hY.operationGaugeProduct hL 𝔫 R s) :=
  hY.isStageJointInvariant_operationProduct hL 𝔫 (F := hY.stageWeight hL 𝔫)
    (hY.dependsOnNorms_stageWeight hL 𝔫)
    (hX.isStageInvariant_operationGaugeProduct_of_ne hL 𝔫 hY hXY R s)

include hX in
/-- **`P_Y` of a small and old component `Y ≠ X` is invariant under the joint action of the groups
`𝒢_j` of `X`** (Core, the proof of `lem:r-decomposition`): at fixed outer variables it is
`isStageInvariant_operationAverageProduct_of_ne`. -/
theorem isStageJointInvariant_operationAverageProduct_of_ne
    (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y) (R : SignedPerm (Fin 4)) (s : ℝ) :
    ℓ.IsStageJointInvariant P.toOperationParams X j hj (hY.operationAverageProduct hL 𝔫 R s) :=
  hY.isStageJointInvariant_operationProduct hL 𝔫 (F := hY.stageGaugeAverage hL 𝔫)
    (hY.dependsOnNorms_stageGaugeAverage hL 𝔫)
    (hX.isStageInvariant_operationAverageProduct_of_ne hL 𝔫 hY hXY R s)

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
