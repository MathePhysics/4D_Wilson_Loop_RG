module

public import CoreLean.WilsonLoop.Core.BoxStageInvariance
public import CoreLean.WilsonLoop.Core.StageAverageGauge

/-!
# The invariance of `θ̄_j` and `P_X` under the groups of the stages

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-density`) replaces,
in a small and old component `X`, the gauge fixings `𝗀_j ψ_j` of the stages by their averages
`θ̄_j` over the groups `𝒢_j` of `lem:stage-invariance`.  The first assertion of
`lem:r-decomposition` is that `θ̄_j` and `P_X` are invariant under the groups `𝒢_i`, `h ≤ i < n`.
This file proves it from `lem:stage-invariance`(iii) and the invariance of `θ̄_j` under the gauge
transformations of `T^{(0)}` (`Core/StageAverageGauge.lean`).  The bounds which make the factors of
the operation integrable (`Label.stageGaugeFixingBound`,
`Label.IsSmallOld.operationGaugeProduct_le`) are in `Core/OperationFactors.lean`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_stageGaugeAverage`: `θ̄_i` is invariant
  under every `𝒢_j` (`lem:r-decomposition`, first assertion), from `lem:stage-invariance`(iii);
  `.isStageInvariant_stageGaugeAverage_self`: under its own group, without hypotheses.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_boxFluctuationFactor`,
  `.isStageInvariant_boxFactor`: `χ' χ_{h,1/2}` and `φ_Λ` are invariant
  (`lem:stage-invariance`(iii)), by locality (`Core/BoxStageInvariance.lean`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_operationProduct`,
  `.isStageInvariant_operationAverageProduct`: `P_X` is invariant (`lem:r-decomposition`, first
  assertion), under the uniqueness and covariance hypotheses of `IsSmallOld.StagesMinimal`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isStageInvariant_operationGaugeProduct_of_ne`,
  `.isStageInvariant_operationAverageProduct_of_ne`: `Π^Θ_Y` and `P_Y` of another component `Y`
  are invariant under the groups `𝒢_j` of `X`, for every `j < n`, since they read the data on the
  bonds `𝖣_Y` only (`Label.dataBonds`), which the groups of `X` fix.

## Implementation notes

* **The groups do not commute.**  With the action by `ũ` on all scales (`Label.stageGaugeTransform`)
  the transformations of two groups `𝒢_i`, `𝒢_j`, `i < j`, do not commute.  The Core uses that they
  normalise each other and that the conjugation preserves the Haar measure of `𝒢_i`.  Here the
  invariance of `θ̄_i` under `𝒢_j` is the case `w = ũ_j` of its invariance under a gauge
  transformation `w` of `T^{(0)}` (`IsSmallOld.stageGaugeAverage_gauge`), whose change of variables
  `u'(y) = w(c_{i+1}(y))⁻¹ u(y) w(y)` is this conjugation for `i < j` and the right translation for
  `i = j`.
* **The box.**  The tests `χ'` and `χ_{h,1/2}` read the data in the gauge of
  `def:box-fluctuation`(iv), which is unique only if `Λ_X` does not wrap around the torus
  (`IsSmallOld.existsUnique_isBoxTreeGauge`).  Their invariance needs no such hypothesis: `𝒢_j`
  fixes the data on the tree `T^r_0`, so that the gauge is the same transformation, unique or not,
  and the tests read no data which `𝒢_j` moves (`Core/BoxStageInvariance.lean`).
* **The other components.**  The invariance of `Π^Θ_Y` and `P_Y` under the groups of `X ≠ Y` is
  locality (`Core/StageLocality.lean`, `Core/OperationLocality.lean`): it needs neither the freeness
  `def:treated-components`(v) nor a commutation of the groups of `X` and `Y`, only that distinct
  components are disjoint, and no hypothesis that `Λ_Y` does not wrap around the torus.
* **The range of `j`.**  All the invariances are stated for every `j < n` (the Core states
  `h ≤ j < n`); for `j < h` the group `𝒢_j` acts trivially.

## References

* Core, `lem:r-decomposition` and its proof, `lem:stage-invariance`, `def:r-operation`(i),
  `eq:operation-factors`, `eq:preparatory-gauge`, `lem:gauge-fixing`, `def:box-fluctuation`(v),
  `def:treated-components`(v).
-/

@[expose] public section

open MeasureTheory Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

namespace IsSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-! ### The invariance of `θ̄_j` -/

/-- **`θ̄_j` is invariant under its own group `𝒢_j`** (Core, `lem:r-decomposition`, proof: "by the
invariance of the Haar measure of `𝒢_i`"), as a function of the data of the label, with no
hypothesis on the minimisers: `θ̄_j(W^v) = ∫ (𝗀_j ψ_j)(W^{uv}) du = θ̄_j(W)` for `W = V^{(m)}`. -/
theorem isStageInvariant_stageGaugeAverage_self (m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    ℓ.IsStageInvariant P.toOperationParams X (P.oldOrder n + m) hm fun V ↦
      hX.stageGaugeAverage hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) A :=
  fun v V ↦ by
    simp only [stageGaugeAverage, stageData_stageGaugeTransform,
      stageGaugeTransform_stageGaugeTransform]
    exact integral_mul_right_eq_self (fun u ↦ hX.stageWeight hL 𝔫 m hm
      (ℓ.stageGaugeTransform P.toOperationParams X _ hm u
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) A) v

/-- **`θ̄_i` is invariant under every group `𝒢_j`, `j < n`** (Core, `lem:r-decomposition`, the first
assertion): `ũ` of `𝒢_j` has the same value at the points of `T^{(i)}` of a block of a point of
`T^{(i+1)}`, for `i < j` since it is constant on the blocks of `T^{(j)}`, for `i > j` since it is
`1` there, and for `i = j` outside `W_j^{∼5}`, where it is `1` (`stageGaugeAverage_gauge`).  The
case `i = j` needs no hypothesis on the minimisers (`isStageInvariant_stageGaugeAverage_self`). -/
theorem isStageInvariant_stageGaugeAverage [NeZero N] {l : ℕ} {B₃ : ℝ}
    (H' : (hX.stageLocalSeq hL 𝔫 (l + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (j : ℕ) (hj : j < n) (hl : P.oldOrder n + l < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + l))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.stageGaugeAverage hL 𝔫 l hl (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V l) A := by
  intro v V
  dsimp only
  rw [stageData_stageGaugeTransform]
  refine stageGaugeAverage_gauge H' hl
    (fun _ _ hx ↦ hX.stageBlockGauge_centre_of_notMem v fun h ↦ (mem_sdiff.1 h).2 hx)
    (fun x _ hx5 ↦ ?_) _ A
  rcases lt_trichotomy (P.oldOrder n + l) j with h | rfl | h
  · exact (stageBlockGauge_centre_cubeOf _ h v x).trans
      (stageBlockGauge_centre_cubeOf _ h.le v x).symm
  · exact (stageBlockGauge_centre_of_lt v (Nat.lt_succ_self _) _ _).trans
      ((stageBlockGauge_centre_cubeOf _ le_rfl v x).trans
        (stageBlockGauge_eq_one_of_notMem_oldNbhd v hx5)).symm
  · exact (stageBlockGauge_centre_of_lt v (by omega) _ _).trans
      (stageBlockGauge_centre_of_lt v h _ _).symm

/-! ### The invariance of `φ_Λ` -/

/-- **`lem:stage-invariance`(iii), the factor `χ' χ_{h,1/2}` of `φ_Λ`** (Core): for every
`j < n`, `χ' χ_{h,1/2}`, as a function of the data of the label (through `V^{(N)}`), is invariant
under `𝒢_j`.

* **The argument.**  `𝒢_j` commutes with the passage to `V^{(N)}`
  (`stageData_stageGaugeTransform`), and fixes the data on every bond which `χ' χ_{h,1/2}` reads
  (`boxFluctuationFactor_stageGaugeTransform`, `Core/BoxStageInvariance.lean`): the field `V_n`,
  the bonds of `𝐁₀`, which are bonds of the layers of the last sequence, the bonds of `T^r_0`, and
  the bonds within `W_h^{∼2}`.  The Core's argument ("formed from the plaquettes of the
  configurations and from the regularity of the data, which are invariant by (i)") is not needed.
* **Stronger than (iii).**  (iii) states the invariance of the product `χ_{n,Λ} χ' χ_{h,1/2}` for
  `h ≤ j < n`; this states it for `χ' χ_{h,1/2}` alone and for every `j < n`, with no hypothesis
  that `Λ_X` does not wrap around the torus and no hypothesis of `thm:minimiser` on the sequence
  localised to `Y_h`: the data on `T^r_0` are fixed, so that the gauge of `def:box-fluctuation`(iv),
  unique or not, does not change.  The case `n₀ < j < n` needs no separate argument. -/
theorem isStageInvariant_boxFluctuationFactor {j : ℕ} {hj : j < n} (R : SignedPerm (Fin 4))
    (s : ℝ) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.boxFluctuationFactor hL 𝔫 R s
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) := fun u V ↦ by
  dsimp only
  rw [stageData_stageGaugeTransform]
  exact hX.boxFluctuationFactor_stageGaugeTransform hL 𝔫 R s u _

/-- **`lem:stage-invariance`(iii), the factor of the box `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}`** (Core): for
every `j < n`, `φ_Λ`, as a function of the data of the label (through `V^{(N)}`), is invariant under
`𝒢_j`.  `χ_{n,Λ}` is a function of `V_n` (`isStageInvariant_stageData_apply_of_lt`);
`χ' χ_{h,1/2}` is `isStageInvariant_boxFluctuationFactor`.  The Core states it for `h ≤ j < n`. -/
theorem isStageInvariant_boxFactor {j : ℕ} {hj : j < n} (R : SignedPerm (Fin 4)) (s : ℝ) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.boxFactor hL 𝔫 R s (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) :=
  (isStageInvariant_stageData_apply_of_lt 𝔫.cubeTest.hr hj P.depth
    (ℓ.boxTestFactorAt P X 𝔫)).mul
    (hX.isStageInvariant_boxFluctuationFactor hL 𝔫 R s)

/-! ### The invariance of `P_X` -/

/-- **The products of the operation are invariant under `𝒢_j`, `j < n`, if their functions of the
stages are** (Core, `lem:r-decomposition`, proof): `χ^{(0)}_X`, `φ_m` and `φ_Λ` are, by
`lem:stage-invariance`(iii), under the uniqueness and covariance hypotheses of `StagesMinimal`. -/
theorem isStageInvariant_operationProduct [NeZero N] {B₃ : ℝ} (H : hX.StagesMinimal hL 𝔫 B₃)
    {j : ℕ} {hj : j < n}
    {F : (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
      Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ}
    (R : SignedPerm (Fin 4)) (s : ℝ) (A : (j : ℕ) → Form1 N (C.cellNum j))
    (hF : ∀ m (hm : P.oldOrder n + m < n), ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      F m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.operationProduct hL 𝔫 F R s V A :=
  ((isStageInvariant_cascadeFunction (H 0) j hj).mul
    (IsStageInvariant.finset_prod (univ : Finset (Fin P.depth)) fun m _ ↦
      (isStageInvariant_stageFactor (H (m + 1)) j hj (hX.isActive.oldOrder_add_lt m.2)).mul
        (hF m (hX.isActive.oldOrder_add_lt m.2)))).mul
    (hX.isStageInvariant_boxFactor hL 𝔫 R s)

/-- **`P_X` is invariant under the groups `𝒢_j`, `j < n`** (Core, `lem:r-decomposition`, the first
assertion, for `h ≤ j < n`): its factors `χ^{(0)}_X`, `φ_m`, `φ_Λ` (`lem:stage-invariance`(iii))
and `θ̄_{h+m}` (`isStageInvariant_stageGaugeAverage`) are invariant under the uniqueness and
covariance hypotheses of `StagesMinimal`. -/
theorem isStageInvariant_operationAverageProduct [NeZero N] {B₃ : ℝ}
    (H : hX.StagesMinimal hL 𝔫 B₃) {j : ℕ} {hj : j < n} (R : SignedPerm (Fin 4)) (s : ℝ)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hX.operationAverageProduct hL 𝔫 R s V A :=
  hX.isStageInvariant_operationProduct hL 𝔫 H R s A fun m hm ↦
    hX.isStageInvariant_stageGaugeAverage hL 𝔫 (H (m + 1)) j hj hm _

/-! ### The groups of the other components -/

variable {Y : Finset (C.pi n ℓ.ord_le).Idx}

omit [CompactSpace G.carrier] in
include hX in
/-- **A function which reads the data on the bonds within a second small and old component `Y` only,
up to the scale `n`, is invariant under the groups `𝒢_j` of `X`**, for every `j < n` (Core, the
proof of `lem:r-decomposition`: "the groups of different components acting on different bonds";
`IsSmallOld.apply_stageGaugeTransform_eq_of_dependsOnBonds`). -/
theorem isStageInvariant_of_dependsOnBonds {α : Type*} {F : Data G C.toScales → α}
    (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y) {j : ℕ} {hj : j < n}
    (hF : Data.DependsOnBonds F (C.bondsUpTo n ((C.pi n ℓ.ord_le).unionSites Y))) :
    ℓ.IsStageInvariant P.toOperationParams X j hj F :=
  hX.apply_stageGaugeTransform_eq_of_dependsOnBonds hF hY hXY

include hX in
/-- **`Π^Θ_Y` of a small and old component `Y ≠ X` is invariant under the groups `𝒢_j` of the small
and old component `X`**, for every `j < n` (Core, `lem:r-decomposition`, proof: "the groups of
different components acting on different bonds").  The transformations `ũ` of `𝒢_j` of `X` are
`1` off `X`, and distinct components are disjoint (`IsSmallOld.disjoint_unionSites`), so they fix
the data on the bonds within `Y`
(`IsSmallOld.eqOn_stageGaugeTransform_bondsUpTo_unionSites`); `Π^Θ_Y` reads
the data there only (`dependsOnBonds_operationProduct`, `dependsOnBonds_stageWeight`), whether or
not `Λ_Y` wraps around the torus.  The freeness `def:treated-components`(v) is not used, and the
Core's range `h ≤ j` is not needed. -/
theorem isStageInvariant_operationGaugeProduct_of_ne (hY : ℓ.IsSmallOld P.toOperationParams Y)
    (hXY : X ≠ Y) {j : ℕ} {hj : j < n} (R : SignedPerm (Fin 4)) (s : ℝ)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hY.operationGaugeProduct hL 𝔫 R s V A :=
  hX.isStageInvariant_of_dependsOnBonds hY hXY <|
    (hY.dependsOnBonds_operationProduct hL 𝔫 (hY.dependsOnBonds_stageWeight hL 𝔫) R s A).mono
      dataBonds_subset_bondsUpTo

include hX in
/-- **`P_Y` of a small and old component `Y ≠ X` is invariant under the groups `𝒢_j` of the small
and old component `X`**, for every `j < n` (Core, `lem:r-decomposition`, proof: "the groups of
different components acting on different bonds"), as
`isStageInvariant_operationGaugeProduct_of_ne`: the averages `θ̄^Y_i` read the data on `𝖣_Y` only,
since `𝗀_iψ_i` does and agreement on a set of bonds survives a common gauge transformation
(`dependsOnBonds_stageGaugeAverage`); no commutation of the groups of `X` and `Y` is
needed. -/
theorem isStageInvariant_operationAverageProduct_of_ne (hY : ℓ.IsSmallOld P.toOperationParams Y)
    (hXY : X ≠ Y) {j : ℕ} {hj : j < n} (R : SignedPerm (Fin 4)) (s : ℝ)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    ℓ.IsStageInvariant P.toOperationParams X j hj fun V ↦
      hY.operationAverageProduct hL 𝔫 R s V A :=
  hX.isStageInvariant_of_dependsOnBonds hY hXY <|
    (hY.dependsOnBonds_operationProduct hL 𝔫 (hY.dependsOnBonds_stageGaugeAverage hL 𝔫) R s A).mono
      dataBonds_subset_bondsUpTo

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
