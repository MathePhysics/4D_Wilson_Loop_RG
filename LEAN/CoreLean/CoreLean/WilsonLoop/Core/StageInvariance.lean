module

public import CoreLean.WilsonLoop.Core.AxialMinimiserCovariance
public import CoreLean.WilsonLoop.Core.OperationFactors
public import CoreLean.WilsonLoop.Core.StageLocality

@[expose] public section

/-!
# The invariance under the gauge fixings of the stages

The gauge fixing `𝗀_j` of the stage `j - h` of the operation `𝐑` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:preparatory`) is inserted by `lem:gauge-fixing`
into an integrand which is invariant under the group `𝒢_j` of the gauge transformations of `T^{(j)}`
which are `id` outside `𝖯'_j`.  `lem:stage-invariance` states the invariance: (i) the localised
minimal configurations move with the transformation `ũ` of `T^{(0)}` which is `u(x_j)` on the block
`B^j(x_j)` of a point `x_j ∈ 𝖯'_j`, (ii) the measure of the term is invariant, and (iii) the
functions of the cascade and the factors of the other stages are invariant.  This file defines the
invariance and the hypotheses of `thm:minimiser` on the localised sequences of the stages, and
states (i) and (iii).

## Main definitions

* `CoreLean.WilsonLoop.Label.IsStageInvariant`: a function of the data is invariant under `𝒢_j`,
  acting by `Label.stageGaugeTransform`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.StagesMinimal`: the hypotheses of `thm:minimiser`
  (`DomainSeq.MinimiserHyp`) on the localised sequences of all the stages.
* `CoreLean.WilsonLoop.Label.BoxHalfMinimal`: the same on the sequence localised to
  `Y_h = W_h^{∼3}` of `def:box-fluctuation`(v).

## Main statements

* `CoreLean.WilsonLoop.Label.IsStageInvariant.comp₂`: invariance is preserved by the operations on
  the values (`.mul`, `.add`, `.smul`, `.finset_prod`).
* `CoreLean.WilsonLoop.Label.isStageInvariant_stageData_apply_of_lt`: the functions of the fields of
  the scales above `j` are invariant under `𝒢_j`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.StagesMinimal.of_minimalOrbit`,
  `CoreLean.WilsonLoop.Label.BoxHalfMinimal.of_minimalOrbit`: the hypotheses follow from
  `MinimalOrbit`, the support conditions and the conditions on the numbers; `2L ≤ 27 M_c` follows
  from `M_c ≥ L` (`Scales.two_mul_L_le`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalData_stageGaugeTransform_of_lt`: the localised
  data of the sequence `l` do not see `𝒢_j` for `j < h + l`, since `Ω^{(l)}_{j+1} = Ω''_{j+1}`
  contains the support of `ũ` (`stageBlockGauge_eq_one_of_notMem`); hence
  `.cascadeFunction_stageGaugeTransform_of_lt`, `.stageFactor_stageGaugeTransform_of_le`,
  `.stageWeight_stageGaugeTransform_of_lt`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageMinimiser_stageGaugeTransform`:
  `lem:stage-invariance`(i) for the localised configurations (stated, not proved).
* `CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_cascadeFunction`,
  `.isStageInvariant_stageFactor`, `.isStageInvariant_stageWeight`: `lem:stage-invariance`(iii)
  for the functions of the cascade, the factors `φ_l` and the weights `𝗀_i ψ_i`, `i ≠ j`, for all
  `j < n` and all `l`.  The cases which do not rest on (i) are proved
  (`χ^{(l)}_X` for `j < h + l`, `φ_l` for `j ≤ h + l`, `𝗀_i ψ_i` for `j < i`:
  `.isStageInvariant_cascadeFunction_of_lt`, `.isStageInvariant_stageFactor_of_le`,
  `.isStageInvariant_stageWeight_of_lt`); the others are stated, not proved
  (`.isStageInvariant_cascadeFunction_of_ge`, `.isStageInvariant_stageFactor_of_gt`,
  `.isStageInvariant_stageWeight_of_gt`).

## Implementation notes

* **The action of `𝒢_j`** is by the transformation `ũ` of `T^{(0)}` on all scales
  (`Label.stageGaugeTransform`, where the reason is given): with the action on `V_j` alone of the
  Core, (i) and (iii) appear to fail for `n₀ < j < n` (deviation ledger, tentative).  With it,
  `𝒢_j` commutes with the passage to the successive data (`Label.stageData_stageGaugeTransform`,
  proved), so that the functions of the data of the label which read them through `V^{(l)}` are
  invariant as soon as they are invariant as functions of `V^{(l)}`.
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
  stated in `Core/StageGaugeGroups.lean` (`Label.IsSmallOld.isStageInvariant_boxFactor`), where the
  factors of the box are defined.
* **The hypotheses** of (i) and (iii) are `DomainSeq.MinimiserHyp` for the localised sequence which
  each statement reads through a minimiser (the sequence `l` for `χ^{(l)}_X`, the sequence `l + 1`
  for `φ_l` and `𝗀ψ_l`), with a compact connected group (`[CompactSpace G.carrier]`,
  `[ConnectedSpace G.carrier]`); `StagesMinimal` bundles them for all the stages.  The conditions
  `M₁ ≤ M_c` and `M ≥ L² M_c` on the block sizes, on which (i) rests, are carried by the numbers
  (`StageNumbers`).
  Of them only `MinimalOrbit` (`thm:minimiser` with (i′) for the localised sequences, at the
  numbers of the Core) is a debt of the kind carried by all the Core files.  The support conditions
  `ContainsLayerBlocks` and `ContainsΩOneBonds` are the conclusions of `thm:support`
  (`DomainSeq.localisedSeqSupport`) once `X` is shown to be a union of the cubes which the localised
  sequences read; that is not derived here.  The conditions on the numbers are hypotheses of
  `StagesMinimal.of_minimalOrbit`.
* The statements hold for all `j < n`, although `lem:stage-invariance` is stated for `h ≤ j < n`;
  the statements which rest on (i) are for `j ≥ h + l ≥ h` only.  For `j < h` the Lean set `𝖯'_j`
  is not known to be empty.

## References

* Core, `lem:stage-invariance`, `lem:gauge-fixing`, `lem:problem-covariance`,
  `lem:axial-representative`, `lem:preparatory-geometry`, `lem:r-decomposition`, `lem:average`,
  `thm:minimiser`, `thm:support`, `def:r-operation`(i).
-/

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

/-! ### The hypotheses of `thm:minimiser` on the localised sequences of the stages -/

section BoxHalf

variable [CompactSpace G.carrier] (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
  (𝔫 : StageNumbers C G)

variable (ℓ) in
/-- **The hypotheses of `thm:minimiser` on the sequence of the box** (Core,
`def:box-fluctuation`(v), `thm:minimiser`(i), (ii) with `thm:support`), at the numbers `𝔫` and a
number `B₃`: the sequence of the label localised to `Y_h = W_h^{∼3}`, of the order `h`
(`boxHalfSeq`), and the support `Y_h` satisfy `DomainSeq.MinimiserHyp`.  Under them `U_{h,1/2}` is
the minimal configuration of `def:box-fluctuation`(v). -/
def BoxHalfMinimal [NeZero N] (B₃ : ℝ) : Prop :=
  (ℓ.boxHalfSeq P X 𝔫).MinimiserHyp 𝔫.cubeTest.hr (ℓ.oldNbhd X (P.oldOrder n) 3) 𝔫.cubeTest.hG
    𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃

variable {P X 𝔫} in
/-- **The hypotheses of `thm:minimiser` on the sequence of the box** from `MinimalOrbit`, the
support conditions of `thm:support` and the conditions on the numbers, as
`IsSmallOld.StagesMinimal.of_minimalOrbit`. -/
theorem BoxHalfMinimal.of_minimalOrbit [NeZero N] {B₃ : ℝ} (he : 1 ≤ 𝔫.cubeTest.eMc)
    (ha₁ : 0 ≤ 𝔫.cubeTest.a₁v) (ha₀ : 0 ≤ 𝔫.cubeTest.a₀v)
    (hc : 𝔫.cubeTest.a₀v ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hWL : (ℓ.boxHalfSeq P X 𝔫).ContainsLayerBlocks (ℓ.oldNbhd X (P.oldOrder n) 3))
    (hW : (ℓ.boxHalfSeq P X 𝔫).ContainsΩOneBonds (ℓ.oldNbhd X (P.oldOrder n) 3))
    (H : MinimalOrbit 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃) :
    ℓ.BoxHalfMinimal P X 𝔫 B₃ :=
  ⟨C.two_mul_L_le (by norm_num) he, hWL, hW, H, ha₁, ha₀, hc⟩

end BoxHalf

namespace IsSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The hypotheses of `thm:minimiser` on the localised sequences of the stages** (Core,
`thm:minimiser`(i), (ii) with `thm:support` and `lem:axial-representative`), at the numbers `𝔫` and
a number `B₃`: for every `m`, the sequence `{Ω^{(m)}_i ∩ Ω_i(X)}` localised to `X` and the support
`X` satisfy `DomainSeq.MinimiserHyp`. -/
def StagesMinimal [NeZero N] (B₃ : ℝ) : Prop :=
  ∀ m, (hX.stageLocalSeq hL 𝔫 m).MinimiserHyp 𝔫.cubeTest.hr ((C.pi n ℓ.ord_le).unionSites X)
    𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃

variable {hX hL 𝔫} {B₃ : ℝ}

/-- **The hypotheses of `thm:minimiser` on the localised sequences of the stages** from
`MinimalOrbit`, the support conditions of `thm:support` and the conditions on the numbers: `M_c ≥ L`
(which gives `2L ≤ 27 M_c`), `a^v_1 ≥ 0` and `0 ≤ a^v_0 ≤ c₂`. -/
theorem StagesMinimal.of_minimalOrbit [NeZero N] (he : 1 ≤ 𝔫.cubeTest.eMc)
    (ha₁ : 0 ≤ 𝔫.cubeTest.a₁v) (ha₀ : 0 ≤ 𝔫.cubeTest.a₀v)
    (hc : 𝔫.cubeTest.a₀v ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hWL : ∀ m, (hX.stageLocalSeq hL 𝔫 m).ContainsLayerBlocks ((C.pi n ℓ.ord_le).unionSites X))
    (hW : ∀ m, (hX.stageLocalSeq hL 𝔫 m).ContainsΩOneBonds ((C.pi n ℓ.ord_le).unionSites X))
    (H : ∀ m, MinimalOrbit 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃) :
    hX.StagesMinimal hL 𝔫 B₃ :=
  fun m ↦ ⟨C.two_mul_L_le (by norm_num) he, hWL m, hW m, H m, ha₁, ha₀, hc⟩

/-! ### The sequences of the later stages -/

variable (hX hL 𝔫)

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
    · have hsub : ℓ.reducedΩ P.toOperationParams X (j + 1) ⊆ (hX.stageSeq hL l).Ω (i + 1) := by
        rw [← stageΩ_of_le (by omega : j + 1 ≤ P.oldOrder n + l)]
        exact (hX.stageSeq hL l).Ω_anti (by omega)
      obtain ⟨-, h₁, h₂⟩ := (hX.stageSeq hL l).mem_layerBonds.1 hb
      exact Data.gauge_apply_eq_self W hi
        (stageBlockGauge_eq_one_of_notMem hX u fun h ↦ h₁ (hsub h))
        (stageBlockGauge_eq_one_of_notMem hX u fun h ↦ h₂ (hsub h))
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

/-- **`lem:stage-invariance`(i), for the localised configurations** (Core): for the sequence `l`
with `h + l ≤ j`, data `W` at which `U^{(l)}_{n,X}` is defined, and `u ∈ 𝒢_j`, the localised
configuration of the transformed data is `U^{(l)}_{n,X}(W)^{ũ}`.  The argument is
`lem:problem-covariance` with the uniqueness of the minimal configuration in the axial gauge
(`DomainSeq.MinimiserHyp.axialMinimiser_gauge` with `stageMinimiser_eq`): `ũ` is constant on the
blocks of the layers `≤ j` (`stageBlockGauge`), the layers `> j` of the sequences `l` with
`h + l ≤ j` lie in `Ω_{j+1}`, where `ũ` is `id` at the centres of the cells
(`stageGaugeTransform_apply_of_lt`), so that the localised data of `W^{ũ}` are those of `W`
transformed by `ũ` (`cubeData_gauge` off the layers), and `ũ` preserves the axial gauge.

The Core's "a point of `𝖯'_j` is a point of the determining set of `U^{(l)}_{n,X}` in its layer
`j`" rests on the cut of `{Ω^{(l)}_i ∩ Ω_i(X)}` lying in the outer layers of `X`, off
`W_j^{∼8} ⊂ X^{∼-2}`: this is where the conditions `M₁ ≤ M_c` and `M ≥ L² M_c` of the numbers
(`StageNumbers.M₁_le`, `StageNumbers.eMc_add_two_le`; `eq:layer-condition`, `eq:block-size`) enter,
through `subset_minimalDomain_of_distGE_two_mul` and `lem:preparatory-geometry`(iv). -/
theorem stageMinimiser_stageGaugeTransform {l : ℕ} {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 l).MinimiserHyp 𝔫.cubeTest.hr ((C.pi n ℓ.ord_le).unionSites X)
      𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    [ConnectedSpace G.carrier] (j : ℕ) (hj : j < n)
    (hlj : P.oldOrder n + l ≤ j) (u : ℓ.stageGaugeSites P.toOperationParams X j hj → G.carrier)
    {W : Data G C.toScales} (hW : hX.IsStageRegular hL 𝔫 l W) :
    hX.stageMinimiser hL 𝔫 l (ℓ.stageGaugeTransform P.toOperationParams X j hj u W) =
      (hX.stageMinimiser hL 𝔫 l W).gauge (ℓ.stageBlockGauge P.toOperationParams X j hj u) := by
  sorry

/-- **`lem:stage-invariance`(iii), the functions of the cascade, for `j ≥ h + l`** (Core):
`χ^{(l)}_X`, as a function of the data of the label (through `V^{(l)}`), is invariant under `𝒢_j`.
It reads the sequence `l` only.  With `stageData_stageGaugeTransform` it is the invariance of
`χ^{(l)}_X` as a function of `V^{(l)}`; it follows from (i) (`stageMinimiser_stageGaugeTransform`)
and the invariance of the plaquette deviations under a gauge transformation of the minimiser
(`plaqDev_gauge`, with `SupportField.extend` of the transformed configuration). -/
theorem isStageInvariant_cascadeFunction_of_ge {l : ℕ} {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 l).MinimiserHyp 𝔫.cubeTest.hr ((C.pi n ℓ.ord_le).unionSites X)
      𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    [ConnectedSpace G.carrier]
    (hlj : P.oldOrder n + l ≤ j) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.cascadeFunction hL 𝔫 l (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) := by
  sorry

/-- **`lem:stage-invariance`(iii), the functions of the cascade** (Core): `χ^{(l)}_X`, as a function
of the data of the label (through `V^{(l)}`), is invariant under `𝒢_j`, for every `j < n` and every
`l`.  It reads the sequence `l` only: `isStageInvariant_cascadeFunction_of_lt` for `j < h + l` and
`isStageInvariant_cascadeFunction_of_ge` for `j ≥ h + l`. -/
theorem isStageInvariant_cascadeFunction {l : ℕ} {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 l).MinimiserHyp 𝔫.cubeTest.hr ((C.pi n ℓ.ord_le).unionSites X)
      𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    [ConnectedSpace G.carrier] (j : ℕ) (hj : j < n) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.cascadeFunction hL 𝔫 l (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) := by
  rcases lt_or_ge j (P.oldOrder n + l) with hjl | hjl
  exacts [hX.isStageInvariant_cascadeFunction_of_lt hL 𝔫 hjl,
    isStageInvariant_cascadeFunction_of_ge H hjl]

/-- **`lem:stage-invariance`(iii), the factors `φ_l`, for `j > h + l`** (Core):
`φ_l = χ^{(l+1)}_X 𝟏^{(l+1)}_X`, as a function of the data of the label (through `V^{(l)}`), is
invariant under `𝒢_j`.  It reads the sequence `l + 1` (through `V^{(l+1)} = stageNext V^{(l)}`); it
follows from (i) for the sequence `l + 1`. -/
theorem isStageInvariant_stageFactor_of_gt {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    [ConnectedSpace G.carrier]
    (hl : P.oldOrder n + l < n) (hlj : P.oldOrder n + l < j) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageFactor hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) := by
  sorry

/-- **`lem:stage-invariance`(iii), the factors `φ_l`** (Core): `φ_l = χ^{(l+1)}_X 𝟏^{(l+1)}_X`, as a
function of the data of the label (through `V^{(l)}`), is invariant under `𝒢_j`, for every `j < n`
and every stage `l`.  It reads the sequences `l` and `l + 1`, the sequence `l` through
`V^{(l+1)} = stageNext V^{(l)}` only: `isStageInvariant_stageFactor_of_le` for `j ≤ h + l` and
`isStageInvariant_stageFactor_of_gt` for `j > h + l`. -/
theorem isStageInvariant_stageFactor {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    [ConnectedSpace G.carrier] (j : ℕ) (hj : j < n)
    (hl : P.oldOrder n + l < n) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageFactor hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) := by
  rcases le_or_gt j (P.oldOrder n + l) with hjl | hjl
  exacts [hX.isStageInvariant_stageFactor_of_le hL 𝔫 hl hjl,
    isStageInvariant_stageFactor_of_gt H' hl hjl]

/-- **`lem:stage-invariance`(iii), the weights of the earlier stages** (Core): for a stage `l` with
`i = h + l < j`, the weight `𝗀_i ψ_i`, as a function of the data of the label (through `V^{(l)}`) at
a fixed outer variable `A'_i`, is invariant under `𝒢_j`.  It reads the field `V^{(l)}_i` and the
sequence `l + 1`.  On the scale `i` the action is the transform by `ũ`, constant on the blocks of
`T^{(j)}` and so on the blocks of order one of `T^{(i)}` which `𝗀_i` reads; `V^{(i)}_X` moves with
it by (i) for the sequence `l + 1`. -/
theorem isStageInvariant_stageWeight_of_gt {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    [ConnectedSpace G.carrier]
    (hl : P.oldOrder n + l < n) (hlj : P.oldOrder n + l < j)
    (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageWeight hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) A := by
  sorry

/-- **`lem:stage-invariance`(iii), the weights of the other stages** (Core): for `j < n` and a stage
`l` with `i = h + l ≠ j`, the weight `𝗀_i ψ_i` of the stage `l` (`stageWeight`), as a function of
the data of the label (through `V^{(l)}`) at a fixed outer variable `A'_i`, is invariant under
`𝒢_j`.  It reads the sequences `l` and `l + 1`, the sequence `l` through the field `V^{(l)}_i` and
`V^{(l+1)} = stageNext V^{(l)}` only: `isStageInvariant_stageWeight_of_lt` for `j < i` and
`isStageInvariant_stageWeight_of_gt` for `j > i`. -/
theorem isStageInvariant_stageWeight {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    [ConnectedSpace G.carrier] (j : ℕ) (hj : j < n)
    (hl : P.oldOrder n + l < n) (hlj : P.oldOrder n + l ≠ j)
    (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageWeight hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) A := by
  rcases lt_or_gt_of_ne hlj with h | h
  exacts [isStageInvariant_stageWeight_of_gt H' hl h A,
    hX.isStageInvariant_stageWeight_of_lt hL 𝔫 hl h A]

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
