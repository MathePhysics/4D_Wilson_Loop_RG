module

public import CoreLean.WilsonLoop.Core.MinimiserSettingLocalised
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.MinimiserSupport
public import CoreLean.WilsonLoop.Core.BoxLastTest
public import CoreLean.WilsonLoop.Core.StageCellGauge

/-!
# The invariance under the gauge fixings of the stages

The gauge fixing `𝗀_j` of the stage `j - h` of the operation `𝐑` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:preparatory`) is inserted by `lem:gauge-fixing`
into an integrand which is invariant under the group `𝒢_j` of the gauge transformations of `T^{(j)}`
which are `id` outside `𝖯'_j`.  `lem:stage-invariance` states the invariance: (i) the localised
minimal configurations move with the transformation `ũ` of `T^{(0)}` which is `u(x_j)` on the block
`B^j(x_j)` of a point `x_j ∈ 𝖯'_j`, (ii) the measure of the term is invariant, and (iii) the
functions of the cascade and the factors of the other stages are invariant.  This file defines the
invariance, specifies the hypotheses for uniqueness and covariance on the localised sequences
of the stages, and states (i) and (iii).

## Main definitions

* `CoreLean.WilsonLoop.Label.IsStageInvariant`: a function of the data is invariant under `𝒢_j`,
  acting by `Label.stageGaugeTransform`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.StagesMinimal` bundles the hypotheses for uniqueness
  and covariance (`DomainSeq.MinimiserUniquenessHyp`) on the localised sequences of all stages.
* `CoreLean.WilsonLoop.Label.BoxHalfMinimal`: the same on the sequence localised to
  `Y_h = W_h^{∼3}` of `def:box-fluctuation`(v).  Not needed for (iii), which holds by locality
  (`Core/BoxStageInvariance.lean`); used for the invariance of `f_{h,1/2}` under all gauge
  transformations (`Core/BoxFactorCovariance.lean`), and for `prop:last-tests` and
  `lem:two-minimisers`, where `U_{h,1/2}` must be the minimal configuration.
* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.stageSupport`: `X ∩ W⁺` as a support of the
  localised sequences of the stages.

## Main statements

* `CoreLean.WilsonLoop.Label.IsStageInvariant.comp₂`: invariance is preserved by the operations on
  the values (`.mul`, `.add`, `.smul`, `.finset_prod`).
* `CoreLean.WilsonLoop.Label.isStageInvariant_stageData_apply_of_lt`: the functions of the fields of
  the scales above `j` are invariant under `𝒢_j`.
* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.stagesMinimal`: in the setting of
  `thm:minimiser` for the tests, the hypotheses `StagesMinimal` hold, with the number `B₃` of the
  theorem.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalData_stageGaugeTransform_of_lt`: the localised
  data of the sequence `l` do not see `𝒢_j` for `j < h + l`, since `Ω^{(l)}_{j+1} = Ω''_{j+1}`
  contains the support of `ũ` (`stageBlockGauge_eq_one_of_notMem`); hence
  `.cascadeFunction_stageGaugeTransform_of_lt`, `.stageFactor_stageGaugeTransform_of_le`,
  `.stageWeight_stageGaugeTransform_of_lt`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_stageGaugeTransform`:
  `lem:stage-invariance`(i) for the localised configurations, the case of `ũ` of the covariance
  under the gauge transformations of `T^{(0)}` (`Core/StageCellGauge.lean`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.cascadeFunction_stageGaugeTransform`,
  `.stageFactor_stageGaugeTransform`, `.stageWeight_stageGaugeTransform_of_gt`: the functions of
  the stages are invariant as functions of `V^{(l)}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_cascadeFunction`,
  `.isStageInvariant_stageFactor`, `.isStageInvariant_stageWeight`: `lem:stage-invariance`(iii)
  for the functions of the cascade, the factors `φ_l` and the weights `𝗀_i ψ_i`, `i ≠ j`, for all
  `j < n` and all `l`.  The cases which do not rest on (i) need no hypothesis of `thm:minimiser`
  (`χ^{(l)}_X` for `j < h + l`, `φ_l` for `j ≤ h + l`, `𝗀_i ψ_i` for `j < i`:
  `.isStageInvariant_cascadeFunction_of_lt`, `.isStageInvariant_stageFactor_of_le`,
  `.isStageInvariant_stageWeight_of_lt`); `𝗀_i ψ_i` for `j > i` is
  `.isStageInvariant_stageWeight_of_gt`.

## Implementation notes

* **The action of `𝒢_j`** is by the transformation `ũ` of `T^{(0)}` on all scales, as in the Core
  (`Label.stageGaugeTransform`).  With it, `𝒢_j` commutes with the passage to the successive data
  (`Label.stageData_stageGaugeTransform`, proved), so that the functions of the data of the label
  which read them through `V^{(l)}` are invariant as soon as they are invariant as functions of
  `V^{(l)}`.
* **`lem:stage-invariance`(ii)** concerns the measure of a term and the terms of its effective
  action at its background.  The group `𝒢_j` acts on the fields of the term, whose space is the
  abstract type `DensityTerm.Field`; the action on it is not defined in Lean, so (ii) is stated
  as a hypothesis on the term, `CoreTerm.StageGaugeAction` (`Core/StageGaugeAction.lean`), where
  the averaging of the proof of `lem:r-decomposition` uses it.
  For the functions of the data of the label (`CoreTerm.data`), which is how the factors of the
  operation read the fields, the invariance is `IsStageInvariant`.
* **`lem:stage-invariance`(i) in part.**  (i) is stated for the configurations `U^{(l)}_{n,X}`
  localised to `X` only; the torus minimiser `U(V)` and the minimisers of the cubes are not stated.
* **`lem:stage-invariance`(iii) in part.**  The invariance of `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}` is
  stated in `Core/StageGaugeGroups.lean` (`Label.IsSmallOld.isStageInvariant_boxFactor`); the
  factors of the box are defined in `Core/OperationFactors.lean`.
* **The hypotheses** of (i) and (iii) are `DomainSeq.MinimiserUniquenessHyp` for the localised
  sequence whose minimiser occurs in each statement (sequence `l` for `χ^{(l)}_X`, sequence `l + 1`
  for `φ_l` and `𝗀ψ_l`). The group need only be compact (`[CompactSpace G.carrier]`).
  `StagesMinimal` bundles these hypotheses for all the stages.  The conditions
  `M₁ ≤ M_c` and `M ≥ L² M_c` on the block sizes, on which (i) rests, are carried by the numbers
  (`StageNumbers`).
  In the setting of `thm:minimiser` for the tests, `X` is a support since it is a union of the
  cubes which the localised sequences read (`HistoryTests.MinimiserSetting.stageSupport`).
  `MinimiserConstants.IsMinimalOrbit.minimiserHyp` then gives the full `DomainSeq.MinimiserHyp`
  on each sequence. `HistoryTests.MinimiserSetting.stagesMinimal` projects the hypotheses for
  uniqueness and covariance, and `HistoryTests.MinimiserSetting.boxHalfMinimal` gives those on the
  sequence of the box.
* The statements hold for all `j < n`, although `lem:stage-invariance` is stated for `h ≤ j < n`;
  the statements which rest on (i) are for `j ≥ h + l ≥ h` only.  For `j < h` the group acts
  trivially (`stageBlockGauge_eq_one_of_lt_oldOrder`: `D_j = ∅`).

## References

* Core, `lem:stage-invariance`, `lem:gauge-fixing`, `lem:problem-covariance`,
  `lem:axial-representative`, `lem:preparatory-geometry`, `lem:r-decomposition`, `lem:average`,
  `thm:minimiser`, `thm:support`, `def:r-operation`(i).
-/

@[expose] public section

open MeasureTheory Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx) {G : GaugeGroup N}

/-! ### Invariance under `𝒢_j` -/

/-- **A function of the data is invariant under `𝒢_j`** (Core, `lem:stage-invariance`): its value
does not change under the action `stageGaugeTransform` of `u ∈ 𝒢_j`. -/
def IsStageInvariant {α : Type*} (j : ℕ) (hj : j < n) (F : Data G C.toScales → α) : Prop :=
  ∀ (u : ℓ.stageGaugeSites P X j hj → G.carrier) (W : Data G C.toScales),
    F (ℓ.stageGaugeTransform P X j hj u W) = F W

variable {ℓ P X} {j : ℕ} {hj : j < n}

theorem isStageInvariant_const {α : Type*} (a : α) :
    ℓ.IsStageInvariant P X (G := G) j hj fun _ ↦ a :=
  fun _ _ ↦ rfl

theorem IsStageInvariant.comp {α β : Type*} {F : Data G C.toScales → α}
    (h : ℓ.IsStageInvariant P X j hj F) (g : α → β) : ℓ.IsStageInvariant P X j hj (g ∘ F) :=
  fun u W ↦ congrArg g (h u W)

/-- A function of two invariant functions is invariant. -/
theorem IsStageInvariant.comp₂ {α β γ : Type*} {F : Data G C.toScales → α}
    {F' : Data G C.toScales → β} (h : ℓ.IsStageInvariant P X j hj F)
    (h' : ℓ.IsStageInvariant P X j hj F') (g : α → β → γ) :
    ℓ.IsStageInvariant P X j hj fun W ↦ g (F W) (F' W) :=
  fun u W ↦ by simp only [h u W, h' u W]

theorem IsStageInvariant.mul {α : Type*} [Mul α] {F F' : Data G C.toScales → α}
    (h : ℓ.IsStageInvariant P X j hj F) (h' : ℓ.IsStageInvariant P X j hj F') :
    ℓ.IsStageInvariant P X j hj (F * F') :=
  h.comp₂ h' (· * ·)

theorem IsStageInvariant.add {α : Type*} [Add α] {F F' : Data G C.toScales → α}
    (h : ℓ.IsStageInvariant P X j hj F) (h' : ℓ.IsStageInvariant P X j hj F') :
    ℓ.IsStageInvariant P X j hj (F + F') :=
  h.comp₂ h' (· + ·)

theorem IsStageInvariant.smul {α β : Type*} [SMul α β] {F : Data G C.toScales → α}
    {F' : Data G C.toScales → β} (h : ℓ.IsStageInvariant P X j hj F)
    (h' : ℓ.IsStageInvariant P X j hj F') : ℓ.IsStageInvariant P X j hj (F • F') :=
  h.comp₂ h' (· • ·)

/-- A finite product of invariant functions is invariant. -/
theorem IsStageInvariant.finset_prod {ι α : Type*} [CommMonoid α] (s : Finset ι)
    {F : ι → Data G C.toScales → α} (h : ∀ i ∈ s, ℓ.IsStageInvariant P X j hj (F i)) :
    ℓ.IsStageInvariant P X j hj fun W ↦ ∏ i ∈ s, F i W :=
  fun u W ↦ prod_congr rfl fun i hi ↦ h i hi u W

/-- **A function of the field of a scale `i > j` of the successive data is invariant under
`𝒢_j`**: `ũ` is `id` at the centres of the cells of `T^{(i)}` (`stageGaugeTransform_apply_of_lt`),
and `𝒢_j` commutes with the passage to the successive data (`stageData_stageGaugeTransform`). -/
theorem isStageInvariant_stageData_apply_of_lt [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {α : Type*} {i : ℕ} (hji : j < i) (m : ℕ)
    (g : GField G (C.cellNum i) → α) :
    ℓ.IsStageInvariant P X j hj fun V ↦ g (ℓ.stageData P X hr V m i) :=
  fun u V ↦ by
    dsimp only
    rw [stageData_stageGaugeTransform, stageGaugeTransform_apply_of_lt u _ hji]

/-! ### Uniqueness and covariance on the localised sequences -/

section BoxHalf

variable [CompactSpace G.carrier] (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
  (𝔫 : StageNumbers C G)

variable (ℓ) in
/-- **Hypotheses for uniqueness and covariance on the sequence of the box** (Core,
`def:box-fluctuation`(v), `thm:minimiser`(i), (ii) with `thm:support`). At the numbers `𝔫` and
`B₃`, the sequence of order `h` localised to `Y_h = W_h^{∼3}` (`boxHalfSeq`) with support `Y_h ∩ W⁺`
satisfies `DomainSeq.MinimiserUniquenessHyp`. Then `U_{h,1/2}` is the minimal configuration of
`def:box-fluctuation`(v). -/
def BoxHalfMinimal [NeZero N] (B₃ : ℝ) : Prop :=
  (ℓ.boxHalfSeq P X 𝔫).MinimiserUniquenessHyp 𝔫.cubeTest.hr (ℓ.boxHalfSites P X)
    𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃

end BoxHalf

namespace IsSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **Hypotheses for uniqueness and covariance on all stages** (Core, `thm:minimiser`(i), (ii)
with `thm:support` and `lem:axial-representative`). At the numbers `𝔫` and `B₃`, every sequence
`{Ω^{(m)}_i ∩ Ω_i(X)}` localised to `X` with support `X` satisfies
`DomainSeq.MinimiserUniquenessHyp`. These hypotheses hold in the setting of `thm:minimiser`
for the tests (`HistoryTests.MinimiserSetting.stagesMinimal`). -/
def StagesMinimal [NeZero N] (B₃ : ℝ) : Prop :=
  ∀ m, (hX.stageLocalSeq hL 𝔫 m).MinimiserUniquenessHyp 𝔫.cubeTest.hr
    (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃

/-! ### The sequences of the later stages -/

omit [CompactSpace G.carrier] in
/-- **`ũ` is `id` off `Ω''_{j+1}`**: it is `u` on the blocks of order one of `T^{(j)}` of the
points of `𝖯_j ⊂ D_j ⊂ Ω''_{j+1}`, which is a union of cells of `T^{(j+1)}`: the case
`Z = Ω''_{j+1}` of `stageBlockGauge_eq_one_of_notMem_of_isUnion`. -/
theorem stageBlockGauge_eq_one_of_notMem (hX : ℓ.IsSmallOld P.toOperationParams X) {j : ℕ}
    {hj : j < n} (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) {x : Site C.size}
    (hx : x ∉ ℓ.reducedΩ P.toOperationParams X (j + 1)) :
    ℓ.stageBlockGauge P.toOperationParams X j hj u x = 1 :=
  stageBlockGauge_eq_one_of_notMem_of_isUnion
    ((hX.isUnion_reducedΩ (hj.trans_le ℓ.ord_le)).of_dvd (C.cells_side_dvd_pi _))
    (fun _ hy ↦ (mem_sdiff.1 (mem_inter.1 (mem_inter.1 hy).1).2).1) u hx

omit [CompactSpace G.carrier] in
/-- **`ũ` is `id` at both ends of the bonds of the layers `i ≤ j` of the sequences `l` with
`j < h + l`** (Core, the proof of `lem:stage-invariance`(i), (iii)): such a bond has no end in
`Ω^{(l)}_{i+1} = Ω''_{i+1}`, which contains `Ω''_{j+1}` and with it the support of `ũ`
(`stageBlockGauge_eq_one_of_notMem`). -/
theorem stageBlockGauge_centre_eq_one_of_mem_layerBonds {l j : ℕ} {hj : j < n}
    (hjl : j < P.oldOrder n + l) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    {i : ℕ} (hi : i ≤ C.k) (hij : i ≤ j) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageSeq hL l).layerBonds i hi) :
    ℓ.stageBlockGauge P.toOperationParams X j hj u ((C.cells i hi).centre b.2) = 1 ∧
      ℓ.stageBlockGauge P.toOperationParams X j hj u ((C.cells i hi).centre (b.2 + unit _ b.1)) =
        1 := by
  have hsub : ℓ.reducedΩ P.toOperationParams X (j + 1) ⊆ (hX.stageSeq hL l).Ω (i + 1) := by
    rw [← stageΩ_of_le (by omega : j + 1 ≤ P.oldOrder n + l)]
    exact (hX.stageSeq hL l).Ω_anti (by omega)
  obtain ⟨-, h₁, h₂⟩ := (hX.stageSeq hL l).mem_layerBonds.1 hb
  exact ⟨stageBlockGauge_eq_one_of_notMem hX u fun h ↦ h₁ (hsub h),
    stageBlockGauge_eq_one_of_notMem hX u fun h ↦ h₂ (hsub h)⟩

/-- **The localised data of the sequence `l` do not see `𝒢_j` for `j < h + l`** (Core, the proof of
`lem:stage-invariance`(iii)): `Ω^{(l)}_{j+1} = Ω''_{j+1}` contains the support of `ũ`
(`stageBlockGauge_eq_one_of_notMem`), so that `ũ` is `id` at both ends of the bonds of the layers
`i ≤ j` of the sequence `l`; the action is trivial on the scales `i > j`, the scale `n` among
them. -/
theorem stageLocalData_stageGaugeTransform_of_lt {l j : ℕ} {hj : j < n}
    (hjl : j < P.oldOrder n + l) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    (W : Data G C.toScales) :
    hX.stageLocalData hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.stageLocalData hL 𝔫 l W := by
  funext i
  by_cases hi : i ≤ C.k
  swap
  · rw [hX.stageLocalData_of_not_le hL 𝔫 hi, hX.stageLocalData_of_not_le hL 𝔫 hi]
  funext μ y
  by_cases hb : (μ, y) ∈ (hX.stageSeq hL l).layerBonds i hi
  · rw [hX.stageLocalData_of_mem hL 𝔫 hi hb, hX.stageLocalData_of_mem hL 𝔫 hi hb]
    rcases lt_or_ge j i with hji | hij
    · rw [stageGaugeTransform_apply_of_lt u W hji]
    · obtain ⟨h₁, h₂⟩ := hX.stageBlockGauge_centre_eq_one_of_mem_layerBonds hL hjl u hi hij hb
      exact Data.gauge_apply_eq_self W hi h₁ h₂
  · rw [hX.stageLocalData_of_notMem hL 𝔫 hi hb, hX.stageLocalData_of_notMem hL 𝔫 hi hb,
      stageGaugeTransform_apply_of_lt u W hj]

theorem isStageRegular_stageGaugeTransform_of_lt {l : ℕ} (hjl : j < P.oldOrder n + l)
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales) :
    hX.IsStageRegular hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) ↔
      hX.IsStageRegular hL 𝔫 l W := by
  rw [IsStageRegular, IsStageRegular, hX.stageLocalData_stageGaugeTransform_of_lt hL 𝔫 hjl]

theorem stageMinimiser_stageGaugeTransform_of_lt {l : ℕ} (hjl : j < P.oldOrder n + l)
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales) :
    hX.stageMinimiser hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.stageMinimiser hL 𝔫 l W := by
  rw [stageMinimiser, stageMinimiser, hX.stageLocalData_stageGaugeTransform_of_lt hL 𝔫 hjl]

/-- **`χ^{(l)}_X` does not see `𝒢_j` for `j < h + l`**, as a function of `V^{(l)}`. -/
theorem cascadeFunction_stageGaugeTransform_of_lt {l : ℕ} (hjl : j < P.oldOrder n + l)
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales) :
    hX.cascadeFunction hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.cascadeFunction hL 𝔫 l W := by
  classical
  simp only [cascadeFunction, cascadeTest, hX.isStageRegular_stageGaugeTransform_of_lt hL 𝔫 hjl,
    hX.stageMinimiser_stageGaugeTransform_of_lt hL 𝔫 hjl]

/-- **`φ_l` does not see `𝒢_j` for `j ≤ h + l`**, as a function of `V^{(l)}`: it reads the
sequence `l + 1`. -/
theorem stageFactor_stageGaugeTransform_of_le {l : ℕ} (hl : P.oldOrder n + l < n)
    (hjl : j ≤ P.oldOrder n + l) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    (W : Data G C.toScales) :
    hX.stageFactor hL 𝔫 l hl (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.stageFactor hL 𝔫 l hl W := by
  classical
  simp only [stageFactor, stageRegularIndicator, stageNext_stageGaugeTransform,
    hX.cascadeFunction_stageGaugeTransform_of_lt hL 𝔫 (l := l + 1) (j := j) (by omega),
    hX.stageLocalData_stageGaugeTransform_of_lt hL 𝔫 (l := l + 1) (j := j) (by omega)]

/-- **`V^{(i)}_X` does not see `𝒢_j` for `j < i = h + l`**, as a function of `V^{(l)}`. -/
theorem stageReferenceField_stageGaugeTransform_of_lt {l : ℕ} (hl : P.oldOrder n + l < n)
    (hjl : j < P.oldOrder n + l) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    (W : Data G C.toScales) :
    hX.stageReferenceField hL 𝔫 l hl (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.stageReferenceField hL 𝔫 l hl W := by
  simp only [stageReferenceField, stageNext_stageGaugeTransform,
    hX.stageMinimiser_stageGaugeTransform_of_lt hL 𝔫 (l := l + 1) (j := j) (by omega),
    hX.stageLocalData_stageGaugeTransform_of_lt hL 𝔫 (l := l + 1) (j := j) (by omega)]

/-- **`χ'_i` does not see `𝒢_j` for `j < i = h + l`**, as a function of `V^{(l)}`. -/
theorem stageDeviationTest_stageGaugeTransform_of_lt {l : ℕ} (hl : P.oldOrder n + l < n)
    (hjl : j < P.oldOrder n + l) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    (W : Data G C.toScales) :
    hX.stageDeviationTest hL 𝔫 l hl (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.stageDeviationTest hL 𝔫 l hl W := by
  rw [stageDeviationTest, stageDeviationTest, stageDeviation, stageDeviation,
    stageNext_stageGaugeTransform,
    hX.isStageRegular_stageGaugeTransform_of_lt hL 𝔫 (l := l + 1) (j := j) (by omega),
    stageGaugeTransform_apply_of_lt u W hjl,
    hX.stageReferenceField_stageGaugeTransform_of_lt hL 𝔫 hl hjl]

/-- **`χ'^{(i)}` does not see `𝒢_j` for `j < i = h + l`**, as a function of `V^{(l)}`. -/
theorem stageCoordinateTest_stageGaugeTransform_of_lt {l : ℕ} (hl : P.oldOrder n + l < n)
    (hjl : j < P.oldOrder n + l) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    (W : Data G C.toScales) :
    hX.stageCoordinateTest hL 𝔫 l hl (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.stageCoordinateTest hL 𝔫 l hl W := by
  rw [stageCoordinateTest, stageCoordinateTest,
    hX.stageDeviationTest_stageGaugeTransform_of_lt hL 𝔫 hl hjl,
    stageGaugeTransform_apply_of_lt u W hjl,
    hX.stageReferenceField_stageGaugeTransform_of_lt hL 𝔫 hl hjl]

/-- **`𝗀_i ψ_i` does not see `𝒢_j` for `j < i = h + l`**, as a function of `V^{(l)}` at a fixed
outer variable: it reads the field `V^{(l)}_i`, on which the action is trivial, and the sequence
`l + 1`. -/
theorem stageWeight_stageGaugeTransform_of_lt {l : ℕ} (hl : P.oldOrder n + l < n)
    (hjl : j < P.oldOrder n + l) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    (W : Data G C.toScales) (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    hX.stageWeight hL 𝔫 l hl (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) A =
      hX.stageWeight hL 𝔫 l hl W A := by
  rw [stageWeight, stageWeight, stageTestFactor, stageTestFactor, stageGaugeFixing,
    stageGaugeFixing, stageGaugeTransform_apply_of_lt u W hjl,
    hX.stageDeviationTest_stageGaugeTransform_of_lt hL 𝔫 hl hjl,
    hX.stageCoordinateTest_stageGaugeTransform_of_lt hL 𝔫 hl hjl]

/-- **`lem:stage-invariance`(iii), the functions of the cascade, for `j < h + l`** (Core):
`χ^{(l)}_X`, as a function of the data of the label (through `V^{(l)}`), is invariant under `𝒢_j`
(`stageData_stageGaugeTransform`, `cascadeFunction_stageGaugeTransform_of_lt`). -/
theorem isStageInvariant_cascadeFunction_of_lt {l : ℕ} (hjl : j < P.oldOrder n + l) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.cascadeFunction hL 𝔫 l (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) :=
  fun u V ↦ by
    dsimp only
    rw [stageData_stageGaugeTransform, hX.cascadeFunction_stageGaugeTransform_of_lt hL 𝔫 hjl]

/-- **`lem:stage-invariance`(iii), the factors `φ_l`, for `j ≤ h + l`** (Core): `φ_l`, as a function
of the data of the label (through `V^{(l)}`), is invariant under `𝒢_j`
(`stageFactor_stageGaugeTransform_of_le`). -/
theorem isStageInvariant_stageFactor_of_le {l : ℕ} (hl : P.oldOrder n + l < n)
    (hjl : j ≤ P.oldOrder n + l) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageFactor hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) :=
  fun u V ↦ by
    dsimp only
    rw [stageData_stageGaugeTransform, hX.stageFactor_stageGaugeTransform_of_le hL 𝔫 hl hjl]

/-- **`lem:stage-invariance`(iii), the weights of the later stages** (Core): for a stage `l` with
`j < i = h + l`, the weight `𝗀_i ψ_i`, as a function of the data of the label (through `V^{(l)}`) at
a fixed outer variable `A'_i`, is invariant under `𝒢_j`
(`stageWeight_stageGaugeTransform_of_lt`). -/
theorem isStageInvariant_stageWeight_of_lt {l : ℕ} (hl : P.oldOrder n + l < n)
    (hjl : j < P.oldOrder n + l) (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageWeight hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) A :=
  fun u V ↦ by
    dsimp only
    rw [stageData_stageGaugeTransform, hX.stageWeight_stageGaugeTransform_of_lt hL 𝔫 hl hjl]

/-! ### `lem:stage-invariance` -/

variable {hX hL 𝔫} [NeZero N]

omit [CompactSpace G.carrier] [NeZero N] in
/-- **`ũ` is constant on the blocks of the points of `T^{(n)}` off `X \ Ω_n`**: it is `1` there. -/
theorem stageBlockGauge_centre_of_notMem (hX : ℓ.IsSmallOld P.toOperationParams X) {j : ℕ}
    {hj : j < n} (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) {x : Site C.size}
    (hx : x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) :
    ℓ.stageBlockGauge P.toOperationParams X j hj u
        ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) =
      ℓ.stageBlockGauge P.toOperationParams X j hj u x := by
  refine (stageBlockGauge_centre_of_lt u hj _ _).trans (Eq.symm ?_)
  by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
  · exact stageBlockGauge_eq_one_of_mem_Ω u <|
      ℓ.toDomainSeq.Ω_anti hj (by_contra fun h ↦ hx (mem_sdiff.2 ⟨hxX, h⟩))
  · exact hX.stageBlockGauge_eq_one_of_notMem_unionSites u hxX

/-- **`lem:stage-invariance`(i), for the localised configurations** (Core): for the sequence `l`
with `h + l ≤ j`, data `W` at which `U^{(l)}_{n,X}` is defined, and `u ∈ 𝒢_j`, the localised
configuration of the transformed data is `U^{(l)}_{n,X}(W)^{ũ}`.  This is `stageMinimiser_gauge`
for `ũ`, which is constant on the blocks of the determining partition: "its blocks are refined by
those of `T^{(j)}`" up to the scale `j`, and `ũ` is `1` on `Ω_{j+1}`, which contains the blocks of
the scales above `j`. -/
theorem stageMinimiser_stageGaugeTransform {l : ℕ} {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 l).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (j : ℕ) (hj : j < n)
    (hlj : P.oldOrder n + l ≤ j) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    {W : Data G C.toScales} (hW : hX.IsStageRegular hL 𝔫 l W) :
    hX.stageMinimiser hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      (hX.stageMinimiser hL 𝔫 l W).gauge (ℓ.stageBlockGauge P.toOperationParams X j hj u) := by
  refine (stageMinimiser_gauge H (fun _ hx ↦ hX.stageBlockGauge_centre_of_notMem u hx) hW).trans
    (congrArg _ (funext fun x ↦ ?_))
  set D := hX.stageLocalSeq hL 𝔫 l
  refine (congrArg _ (D.bc_toDomSeq_eq_centre_cubeOf x)).trans ?_
  rcases le_or_gt (D.toDomSeq.sc x) j with h | h
  · exact stageBlockGauge_centre_cubeOf _ h u x
  · refine (stageBlockGauge_centre_of_lt u h _ _).trans (stageBlockGauge_eq_one_of_mem_Ω u ?_).symm
    have := DomainSeq.localisedSeq_Ω_subset (j + 1)
      (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x (j + 1)).2 h))
    rwa [stageSeq_Ω, stageΩ_of_gt (by omega)] at this

/-! ### The functions of the stages as functions of `V^{(l)}` -/

/-- **`χ^{(l)}_X` is invariant under `𝒢_j`**, as a function of `V^{(l)}`, for every `j < n`
(`cascadeFunction_gauge`). -/
theorem cascadeFunction_stageGaugeTransform {l : ℕ} {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 l).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (j : ℕ) (hj : j < n) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    (W : Data G C.toScales) :
    hX.cascadeFunction hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.cascadeFunction hL 𝔫 l W :=
  cascadeFunction_gauge H (fun _ _ hx ↦
    hX.stageBlockGauge_centre_of_notMem u fun h ↦ (mem_sdiff.1 h).2 hx) W

/-- **`φ_l = χ^{(l+1)}_X 𝟏^{(l+1)}_X` is invariant under `𝒢_j`**, as a function of `V^{(l)}`, for
every `j < n` (`stageFactor_gauge`). -/
theorem stageFactor_stageGaugeTransform {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (hl : P.oldOrder n + l < n) (j : ℕ) (hj : j < n)
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales) :
    hX.stageFactor hL 𝔫 l hl (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      hX.stageFactor hL 𝔫 l hl W :=
  stageFactor_gauge H' hl (fun _ _ hx ↦
    hX.stageBlockGauge_centre_of_notMem u fun h ↦ (mem_sdiff.1 h).2 hx) W

/-- **`𝗀_i ψ_i` is invariant under `𝒢_j`, `i = h + l < j`**, as a function of `V^{(l)}` at a fixed
outer variable (`stageWeight_gauge`): "for `i < j` the transformation is constant on each block of
the fixing at `i`" (`stageBlockGauge_centre_cubeOf`). -/
theorem stageWeight_stageGaugeTransform_of_gt {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (hl : P.oldOrder n + l < n) {j : ℕ} {hj : j < n} (hlj : P.oldOrder n + l < j)
    (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier) (W : Data G C.toScales)
    (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    hX.stageWeight hL 𝔫 l hl (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) A =
      hX.stageWeight hL 𝔫 l hl W A :=
  stageWeight_gauge H' hl
    (fun _ _ hx ↦ hX.stageBlockGauge_centre_of_notMem u fun h ↦ (mem_sdiff.1 h).2 hx)
    (fun x _ ↦ (stageBlockGauge_centre_cubeOf _ hlj u x).trans
      (stageBlockGauge_centre_cubeOf _ hlj.le u x).symm) W A

/-! ### `lem:stage-invariance`(iii) -/

/-- **`lem:stage-invariance`(iii), the functions of the cascade** (Core): `χ^{(l)}_X`, as a function
of the data of the label (through `V^{(l)}`), is invariant under `𝒢_j`, for every `j < n` and every
`l`.  It reads the sequence `l` only; with `stageData_stageGaugeTransform` this is
`cascadeFunction_stageGaugeTransform`, from (i) (`stageMinimiser_stageGaugeTransform`) for
`j ≥ h + l`; for `j < h + l` it needs no hypothesis (`isStageInvariant_cascadeFunction_of_lt`). -/
theorem isStageInvariant_cascadeFunction {l : ℕ} {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 l).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (j : ℕ) (hj : j < n) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.cascadeFunction hL 𝔫 l (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) :=
  fun u V ↦ by
    dsimp only
    rw [stageData_stageGaugeTransform, cascadeFunction_stageGaugeTransform H j hj]

/-- **`lem:stage-invariance`(iii), the factors `φ_l`** (Core): `φ_l = χ^{(l+1)}_X 𝟏^{(l+1)}_X`, as a
function of the data of the label (through `V^{(l)}`), is invariant under `𝒢_j`, for every `j < n`
and every stage `l`.  It reads the sequences `l` and `l + 1`, the sequence `l` through
`V^{(l+1)} = stageNext V^{(l)}` only; with `stageData_stageGaugeTransform` this is
`stageFactor_stageGaugeTransform`, from (i) for the sequence `l + 1` for `j > h + l`; for
`j ≤ h + l` it needs no hypothesis (`isStageInvariant_stageFactor_of_le`). -/
theorem isStageInvariant_stageFactor {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (j : ℕ) (hj : j < n) (hl : P.oldOrder n + l < n) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageFactor hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) :=
  fun u V ↦ by
    dsimp only
    rw [stageData_stageGaugeTransform, stageFactor_stageGaugeTransform H' hl j hj]

/-- **`lem:stage-invariance`(iii), the weights of the earlier stages** (Core): for a stage `l` with
`i = h + l < j`, the weight `𝗀_i ψ_i`, as a function of the data of the label (through `V^{(l)}`) at
a fixed outer variable `A'_i`, is invariant under `𝒢_j`.  It reads the field `V^{(l)}_i` and the
sequence `l + 1`.  On the scale `i` the action is the transform by `ũ`, constant on the blocks of
`T^{(j)}` and so on the blocks of order one of `T^{(i)}` which `𝗀_i` reads; `V^{(i)}_X` moves with
it by (i) for the sequence `l + 1`. -/
theorem isStageInvariant_stageWeight_of_gt {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (hl : P.oldOrder n + l < n) (hlj : P.oldOrder n + l < j)
    (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageWeight hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) A :=
  fun u V ↦ by
    dsimp only
    rw [stageData_stageGaugeTransform, stageWeight_stageGaugeTransform_of_gt H' hl hlj u]

/-- **`lem:stage-invariance`(iii), the weights of the other stages** (Core): for `j < n` and a stage
`l` with `i = h + l ≠ j`, the weight `𝗀_i ψ_i` of the stage `l` (`stageWeight`), as a function of
the data of the label (through `V^{(l)}`) at a fixed outer variable `A'_i`, is invariant under
`𝒢_j`.  It reads the sequences `l` and `l + 1`, the sequence `l` through the field `V^{(l)}_i` and
`V^{(l+1)} = stageNext V^{(l)}` only: `isStageInvariant_stageWeight_of_lt` for `j < i` and
`isStageInvariant_stageWeight_of_gt` for `j > i`. -/
theorem isStageInvariant_stageWeight {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (j : ℕ) (hj : j < n) (hl : P.oldOrder n + l < n) (hlj : P.oldOrder n + l ≠ j)
    (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageWeight hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) A := by
  rcases lt_or_gt_of_ne hlj with h | h
  exacts [isStageInvariant_stageWeight_of_gt H' hl h A,
    hX.isStageInvariant_stageWeight_of_lt hL 𝔫 hl h A]

end IsSmallOld

end Label

/-! ### The hypotheses of `thm:minimiser` on the stages, in its setting for the tests -/

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {𝔫 : StageNumbers C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {n : ℕ} {ℓ : Label C n}

section Support

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **`X ∩ W⁺` as a support of the localised sequences of the stages** (Core, the remark after
`def:minimal-sequence` and `def:localised-sequence`, `def:successive-sequences`(iii) and the
convention after it): in the setting of `thm:minimiser` for the tests, `X`, a union of cubes of
`π_n`, is a support of the `m`-th sequence localised to it (`MinimiserSetting.localisedSupport`),
for the numbers `M₁`, `R₂` of `K`, and `W⁺` is one of the sequence of the label, which has the same
first domain. -/
def stageSupport (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (m : ℕ) : (hX.stageLocalSeq hL 𝔫 m).Support K.eM₁ hS.eM₁_le K.R₂ :=
  have hg : 𝔫.cubeTest.eMc + 1 ≤ C.eM := (Nat.le_succ _).trans 𝔫.eMc_add_two_le
  let W' : (hX.stageLocalSeq hL 𝔫 m).Support K.eM₁ hS.eM₁_le K.R₂ := hS.localisedSupport
      hS.eMc_eq.ge hS.cubeTest_M₁_pos
    (hg := hg.trans (C.eM_le_mT.trans (Nat.le_add_right ..)))
    ((CubeGrid.isUnion_unionSites X).of_dvd
      (Scales.grid_side_dvd _ _ (hg.trans (Nat.le_add_right ..))))
  have hW := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  { sites := ℓ.componentSupport X
    isUnion := by
      obtain ⟨W, hW⟩ := hW
      exact W'.isUnion.inter (hW ▸ W.isUnion)
    mem_of_dinf_le := fun x y hy hxy ↦ by
      obtain ⟨W, hW⟩ := hW
      exact Label.mem_componentSupport.2 ⟨W'.mem_of_dinf_le x y hy hxy, hW ▸ W.mem_of_dinf_le x y
          ((hX.stageΩ_one m).subset (mem_inter.1 hy).1) hxy⟩ }

/-- The sites of the support `stageSupport` are those of `X ∩ W⁺`. -/
@[simp]
theorem stageSupport_sites (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (m : ℕ) :
    (hS.stageSupport hX hL m).sites = ℓ.componentSupport X :=
  rfl

/-- **The hypotheses of `thm:minimiser` hold for the localised sequences of the stages on `X ∩ W⁺`**
(Core, `def:successive-sequences`(iii), `thm:support`), in the setting of `thm:minimiser` for the
tests: `U^{(m)}_{n,X}` is the minimiser of its data (`Label.IsSmallOld.stageMinimiser_eq`). -/
theorem minimiserHyp_stageLocalSeq (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (m : ℕ) :
    (hX.stageLocalSeq hL 𝔫 m).MinimiserHyp 𝔫.cubeTest.hr (ℓ.componentSupport X)
      𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v K.B₃ :=
  hS.minimiserHyp hS.eMc_eq.ge _ (hS.stageSupport hX hL m)

end Support

/-- **The test setting gives uniqueness and covariance hypotheses for every stage** (Core,
`def:successive-sequences`(iii), `thm:minimiser`, `thm:support`), with the number `B₃` of the
theorem (`minimiserHyp_stageLocalSeq`). -/
theorem stagesMinimal {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) : hX.StagesMinimal hL 𝔫 K.B₃ :=
  fun m ↦ (hS.minimiserHyp_stageLocalSeq hX hL m).toMinimiserUniquenessHyp

/-- **`Y_h ∩ W⁺`, `Y_h = W_h^{∼3}`, as a support of the sequence of the box** (Core,
`def:box-fluctuation`(v)): in the setting of `thm:minimiser` for the tests, `Y_h`, a union of cubes
of `𝗋_{h+1}`, is a support of the sequence localised to it (`MinimiserSetting.localisedSupport`),
for the numbers `M₁`, `R₂` of `K`, and `W⁺` is one of the sequence of the label. -/
def boxHalfSupport {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P.toOperationParams X) :
    (ℓ.boxHalfSeq P X 𝔫).Support K.eM₁ hS.eM₁_le K.R₂ :=
  have hg : 𝔫.cubeTest.eMc + 1 ≤ C.eM := (Nat.le_succ _).trans 𝔫.eMc_add_two_le
  let W' : (ℓ.boxHalfSeq P X 𝔫).Support K.eM₁ hS.eM₁_le K.R₂ :=
    hS.localisedSupport hS.eMc_eq.ge hS.cubeTest_M₁_pos
      (hg := hg.trans (C.eM_le_mT.trans (Nat.le_add_right ..)))
      (((Label.isUnion_oldNbhd hX.oldOrder_lt 3).of_dvd (C.pi_side_dvd_r _)).of_dvd
        (Scales.grid_side_dvd _ _ (hg.trans (Nat.le_add_right ..))))
  have hW := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  { sites := ℓ.boxHalfSites P X
    isUnion := by
      obtain ⟨W, hW⟩ := hW
      exact W'.isUnion.inter (hW ▸ W.isUnion)
    mem_of_dinf_le := fun x y hy hxy ↦ by
      obtain ⟨W, hW⟩ := hW
      exact mem_inter.2 ⟨W'.mem_of_dinf_le x y hy hxy,
        hW ▸ W.mem_of_dinf_le x y (DomainSeq.localisedSeq_Ω_subset 1 hy) hxy⟩ }

/-- The sites of the support `boxHalfSupport` are those of `W_h^{∼3} ∩ W⁺`. -/
@[simp]
theorem boxHalfSupport_sites {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P.toOperationParams X) :
    (hS.boxHalfSupport hX).sites = ℓ.boxHalfSites P X :=
  rfl

/-- **The test setting gives the uniqueness and covariance hypotheses for the sequence of the box**
(Core, `def:box-fluctuation`(v), `thm:minimiser`, `thm:support`), with the number `B₃` of the
theorem, on the support `Y_h ∩ W⁺` (`MinimiserSetting.boxHalfSupport`). -/
theorem boxHalfMinimal {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (hX : ℓ.IsSmallOld P.toOperationParams X) :
    ℓ.BoxHalfMinimal P X 𝔫 K.B₃ :=
  (hS.minimiserHyp hS.eMc_eq.ge _ (hS.boxHalfSupport hX)).toMinimiserUniquenessHyp

end HistoryTests.MinimiserSetting

end WilsonLoop

end CoreLean
