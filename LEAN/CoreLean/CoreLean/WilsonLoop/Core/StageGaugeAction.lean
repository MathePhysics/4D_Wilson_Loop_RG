module

public import CoreLean.WilsonLoop.Core.OperationFactorsTerm
public import CoreLean.WilsonLoop.Core.OperationLocality
public import CoreLean.WilsonLoop.Core.StageOuterVariables
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.Averaging

/-!
# The groups of the stages on the fields of a term, and the averaging of the gauge fixings

The proof of `lem:r-decomposition` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) replaces,
under the integral against a term `τ_t`, the gauge fixings `𝗀_j ψ_j` of the stages of a small and
old component `X` by their averages `θ̄_j` over the groups `𝒢_j`, one stage after the other:
`∫ f F Q 𝗀_j ψ_j = ∫ f F Q θ̄_j` for every `Q` invariant under `𝒢_j`, since the measure of the term
and its density `F` are invariant under `𝒢_j` (`lem:stage-invariance`(ii)), and so is `f(V_n)`.
Applied to `j = h, …, n - 1` in turn it gives `∫ f F Q Π^Θ_X = ∫ f F Q P_X`.

This file states `lem:stage-invariance`(ii) for a term (`CoreTerm.StageGaugeAction`), proves the
replacement of one stage (`CoreTerm.StageGaugeAction.integral_stageWeight_smul_eq`) and of a whole
component (`CoreTerm.integral_operationGaugeProduct_smul_eq`).

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.StageGaugeAction`: `lem:stage-invariance`(ii) for a term: a jointly
  measurable family of maps of the fields, indexed by the group `𝒢_j`, which preserve the measure,
  the density (at almost every field) and the block field, and move by `ũ` the data of the label
  (on the bonds `𝖣` where the term has them, `Label.termDataBonds`), the outer variables (by the
  adjoint action) and the pending variables.
* `CoreTerm.StageGaugeAction.mulIntegrand`: the same maps for the term with a further factor of the
  density which they preserve.
* `CoreTerm.IsStageGaugeInvariant`, `CoreTerm.IsStagesGaugeInvariant`: such a family exists, for one
  stage of one component, and for all the stages of the small and old components of a set `S`, those
  on which the operation acts.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stagePartialAverageWeight`,
  `.operationPartialAverageProduct`: the product `Π^Θ_X` with the gauge fixings of the first `k`
  stages averaged, from `Π^Θ_X` (`k = 0`) to `P_X` (`k = N`); `.operationPartialAverageCofactor`:
  the product without the function of the stage `k`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.StageInvarianceSetting` bundles the hypotheses for
  uniqueness and covariance on the stages of one small and old component. `.RDecompositionSetting`
  adds measurability of the box factor for `lem:r-decomposition`.

## Main statements

* `CoreTerm.isStagesGaugeInvariant_of_not_isActive`: the invariance asks nothing at the orders at
  which no component can be small and old.
* `CoreTerm.isStageGaugeInvariant_mulIntegrand`, `CoreTerm.isStagesGaugeInvariant_mulIntegrand`: the
  invariance of a term with a further factor, if there are maps of the term which preserve it;
  `CoreTerm.IsStagesGaugeInvariant.mulIntegrand_of_eq_comp`: for a factor which is a function of the
  data on `𝖣` and the outer variables invariant under the joint action
  (`Label.IsStageJointInvariant`).
* `Label.IsSmallOld.dependsOnBonds_operationPartialAverageCofactor`: the cofactor reads the data on
  the bonds `𝖣_X` only.
* `CoreTerm.StageGaugeAction.integral_smul_eq_integral_average_smul`: a weight may be replaced
  by its average over `𝒢_j` under the integral of an invariant function.
* `CoreTerm.StageGaugeAction.integral_stageWeight_smul_eq`: `∫ 𝗀_j ψ_j • Φ = ∫ θ̄_j • Φ` for every
  integrable `Φ` invariant under `𝒢_j` (the proof of `lem:r-decomposition`, one stage).
* `CoreTerm.integral_operationGaugeProduct_smul_eq`: `∫ Π^Θ_X • Φ = ∫ P_X • Φ` for every integrable
  `Φ` invariant under the groups of `X` (the proof of `lem:r-decomposition`, one component).
* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting.stageInvarianceSetting`,
  `.rDecompositionSetting`: the hypotheses in one component hold in the setting of `thm:minimiser`
  for the tests, the second if the factor of the box is a Borel function.

## Implementation notes

* **(ii) is a hypothesis.**  The fields of a term are an abstract type (`DensityTerm.Field`), on
  which the action of `𝒢_j` is not defined in Lean; the chain which constructs the terms will define
  it, by `ũ` on every field (`Label.stageGaugeTransform` on the data of the label,
  `Label.stageOuterTransform` on the outer variables).  Until then (ii) enters as the named
  hypothesis `IsStagesGaugeInvariant` (deviation ledger #477, assumed).  An action of the group of
  the label on the fields gives it (`Core/StageGaugeActionOfLabel.lean`).  `StageGaugeAction` holds
  the first clause of (ii) and the facts of transport which the Core takes from the definition of
  `𝒢_j`; the second clause, on the effective action at the background, is not needed and not
  included.
* **The data are moved where the term has them.**  The Core lets `𝒢_j` act by `ũ` on every field of
  the term, whose fields are those on the layers of the label.  The state of a term has a value at
  every bond of every scale; at a bond of the scale `j` with an end in `Ω_{j+1}` it is a value
  without meaning, which the maps do not transform by `ũ` in general.  So `data_act` compares the
  data on the bonds `𝖣` of the scales `j ≤ n` with no end in `Ω_{j+1}` (`Label.termDataBonds`).
  It is the set for which the locality of the functions of the operation is proved
  (`Core/StageLocality.lean`, `Core/OperationLocality.lean`).  A function of the data is therefore
  invariant under the maps if it is invariant under `ũ` and reads the data on `𝖣` only
  (`Label.ReadsTermData`).
* **`𝖣` is larger than the layers.**  It contains the layers, and also the bonds of the scale
  `i ≥ 1` with no end in `Ω_i`, where the data of the run are averages of those of the scale
  `i - 1`.  The Core has no field of the term there, so to ask for the transformation by `ũ` there
  goes beyond (ii); it is to follow for the terms of the run from the covariance of the averages.
* **No group laws.**  The replacement uses that each map preserves the measure and that the family
  is jointly measurable, not that it is an action: `StageGaugeAction` asks neither
  `act 1 = id` nor `act (u * v) = act u ∘ act v`, so that it is weaker than asking for an action
  of `𝒢_j`.
* **The outer variables move with the data**, by the adjoint action of `ũ` at the starting sites, as
  the Core lets `𝒢_j` act "on every field of the term".  A family of maps which moves the data and
  fixes the outer variables need not exist for a nonabelian `G` and `n₀ < j < n`: the density is
  covariant under the two together only.  So a function of the data and the outer variables is
  invariant under the maps if it is invariant under the joint action
  (`Label.IsStageJointInvariant`); invariance in the data at fixed outer variables is not enough.
  The factors of the operation have both, as they read the outer variables through the norms of
  their values only (`Label.IsSmallOld.isStageJointInvariant_operationProduct`).
* **The pending variables** of a term are an abstract type (`CoreTerm.Pending`), so their action is
  part of the structure (`pendingAct`); it is the identity where they are not moved.  No factor of
  the operation reads them.
* **The functions under the integral** are general: `Φ` is any integrable function of the fields
  invariant under the maps, such as `F · f(V_n)` times invariant factors of the other components.

## References

* Core, `lem:r-decomposition` and its proof, `lem:stage-invariance`(ii), (iii),
  `def:r-operation`(i), `eq:operation-factors`, `lem:gauge-fixing`.
-/

@[expose] public section

open MeasureTheory Finset Function

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The products with the first stages averaged -/

namespace Label

namespace IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The functions of the stages after the first `k` replacements** (Core, the proof of
`lem:r-decomposition`, "applying this to `j = h, …, n - 1` in turn"): the average `θ̄_{h+m}` for
the stages `m < k`, the weight `𝗀_{h+m} ψ_{h+m}` for the others. -/
def stagePartialAverageWeight (k m : ℕ) (hm : P.oldOrder n + m < n) :
    Data G C.toScales → Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ :=
  if m < k then hX.stageGaugeAverage hL 𝔫 m hm else hX.stageWeight hL 𝔫 m hm

theorem stagePartialAverageWeight_of_lt {k m : ℕ} (hmk : m < k) (hm : P.oldOrder n + m < n) :
    hX.stagePartialAverageWeight hL 𝔫 k m hm = hX.stageGaugeAverage hL 𝔫 m hm :=
  ite_eq_left hmk

theorem stagePartialAverageWeight_of_le {k m : ℕ} (hkm : k ≤ m) (hm : P.oldOrder n + m < n) :
    hX.stagePartialAverageWeight hL 𝔫 k m hm = hX.stageWeight hL 𝔫 m hm :=
  ite_eq_right hkm.not_gt

theorem measurable_stagePartialAverageWeight (k m : ℕ) (hm : P.oldOrder n + m < n) :
    Measurable fun p : Data G C.toScales × Form1 N (C.cellNum (P.oldOrder n + m)) ↦
      hX.stagePartialAverageWeight hL 𝔫 k m hm p.1 p.2 := by
  unfold stagePartialAverageWeight
  split_ifs
  exacts [hX.measurable_stageGaugeAverage hL 𝔫 m hm, hX.measurable_stageWeight hL 𝔫 m hm]

/-- The functions of the stages are in `[0, max 1 z_j^{-(L⁴-1)#𝖯_j}]`: `θ̄_j ∈ [0, 1]` and
`0 ≤ 𝗀_j ψ_j ≤ z_j^{-(L⁴-1)#𝖯_j}`. -/
theorem stagePartialAverageWeight_mem_Icc (k m : ℕ) (hm : P.oldOrder n + m < n)
    (W : Data G C.toScales) (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    hX.stagePartialAverageWeight hL 𝔫 k m hm W A ∈ Set.Icc 0
      (max 1 (ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) hm)) := by
  unfold stagePartialAverageWeight
  split_ifs
  · obtain ⟨h0, h1⟩ := hX.stageGaugeAverage_mem_Icc hL 𝔫 m hm W A
    exact ⟨h0, h1.trans (le_max_left _ _)⟩
  · exact ⟨mul_nonneg (stageGaugeFixing_nonneg _ hm W)
      (hX.stageTestFactor_mem_Icc hL 𝔫 m hm W A).1,
      (hX.stageWeight_le hL 𝔫 m hm W A).trans (le_max_right _ _)⟩

/-- **The product `Π^Θ_X` with the gauge fixings of the first `k` stages averaged** (Core, the
proof of `lem:r-decomposition`):
`χ^{(0)}_X ∏_{m<k} φ_m θ̄_{h+m} ∏_{k≤m<N} φ_m 𝗀_{h+m} ψ_{h+m} · φ_Λ`.
It is `Π^Θ_X` for `k = 0` and `P_X` for `k ≥ N`. -/
def operationPartialAverageProduct (k : ℕ) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) : ℝ :=
  hX.operationProduct hL 𝔫 (hX.stagePartialAverageWeight hL 𝔫 k) R s V A

@[simp]
theorem operationPartialAverageProduct_zero :
    hX.operationPartialAverageProduct hL 𝔫 0 = hX.operationGaugeProduct hL 𝔫 := by
  funext R s V A
  exact congrArg (hX.operationProduct hL 𝔫 · R s V A)
    (funext₂ fun m hm ↦ hX.stagePartialAverageWeight_of_le hL 𝔫 m.zero_le hm)

theorem operationPartialAverageProduct_of_depth_le {k : ℕ} (hk : P.depth ≤ k) :
    hX.operationPartialAverageProduct hL 𝔫 k = hX.operationAverageProduct hL 𝔫 := by
  funext R s V A
  simp only [operationPartialAverageProduct, operationAverageProduct, operationProduct]
  congr 2
  exact prod_congr rfl fun m _ ↦ by rw [hX.stagePartialAverageWeight_of_lt hL 𝔫 (m.2.trans_le hk)]

theorem measurable_operationPartialAverageProduct (k : ℕ) {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ℓ.IsBoxMeasurable P X 𝔫 R s) :
    Measurable fun p : Data G C.toScales × ((j : ℕ) → Form1 N (C.cellNum j)) ↦
      hX.operationPartialAverageProduct hL 𝔫 k R s p.1 p.2 :=
  hX.measurable_operationProduct hL 𝔫 (hX.measurable_stagePartialAverageWeight hL 𝔫 k) H

theorem operationPartialAverageProduct_nonneg (k : ℕ) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    0 ≤ hX.operationPartialAverageProduct hL 𝔫 k R s V A :=
  hX.operationProduct_nonneg hL 𝔫
    (fun m hm W A ↦ (hX.stagePartialAverageWeight_mem_Icc hL 𝔫 k m hm W A).1) R s V A

/-- `H_k ≤ ∏_{m<N} max 1 z_{h+m}^{-(L⁴-1)#𝖯_{h+m}}`. -/
theorem operationPartialAverageProduct_le (k : ℕ) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationPartialAverageProduct hL 𝔫 k R s V A ≤
      ∏ m : Fin P.depth, max 1 (ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫
        (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)) :=
  hX.operationProduct_le hL 𝔫 (hX.stagePartialAverageWeight_mem_Icc hL 𝔫 k) R s V A

/-- **The cofactor of the stage `k`**: the product `H_k` with the function `1` at the stage `k`.
It is the common factor of `H_k = q_k · 𝗀_{h+k} ψ_{h+k}` and `H_{k+1} = q_k · θ̄_{h+k}`, and it is
invariant under `𝒢_{h+k}` (`isStageInvariant_operationPartialAverageCofactor`). -/
def operationPartialAverageCofactor (k : ℕ) (R : SignedPerm (Fin 4)) (s : ℝ)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) : ℝ :=
  hX.operationProduct hL 𝔫
    (fun m hm ↦ if m = k then fun _ _ ↦ 1 else hX.stagePartialAverageWeight hL 𝔫 k m hm) R s V A

theorem measurable_operationPartialAverageCofactor (k : ℕ) {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ℓ.IsBoxMeasurable P X 𝔫 R s) :
    Measurable fun p : Data G C.toScales × ((j : ℕ) → Form1 N (C.cellNum j)) ↦
      hX.operationPartialAverageCofactor hL 𝔫 k R s p.1 p.2 :=
  hX.measurable_operationProduct hL 𝔫 (fun m hm ↦ by
    split_ifs
    exacts [measurable_const, hX.measurable_stagePartialAverageWeight hL 𝔫 k m hm]) H

/-- **`H_k = q_k · 𝗀_{h+k} ψ_{h+k}`.** -/
theorem operationPartialAverageProduct_eq_mul {k : ℕ} (hk : k < P.depth) (R : SignedPerm (Fin 4))
    (s : ℝ) (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationPartialAverageProduct hL 𝔫 k R s V A =
      hX.operationPartialAverageCofactor hL 𝔫 k R s V A *
        hX.stageWeight hL 𝔫 k (hX.isActive.oldOrder_add_lt hk)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V k) (A (P.oldOrder n + k)) := by
  rw [operationPartialAverageProduct, hX.operationProduct_eq_mul hL 𝔫 _ ⟨k, hk⟩,
    hX.stagePartialAverageWeight_of_le hL 𝔫 le_rfl]
  rfl

/-- **`H_{k+1} = q_k · θ̄_{h+k}`**: `H_k` and `H_{k+1}` differ at the stage `k` only. -/
theorem operationPartialAverageProduct_succ_eq_mul {k : ℕ} (hk : k < P.depth)
    (R : SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales)
    (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationPartialAverageProduct hL 𝔫 (k + 1) R s V A =
      hX.operationPartialAverageCofactor hL 𝔫 k R s V A *
        hX.stageGaugeAverage hL 𝔫 k (hX.isActive.oldOrder_add_lt hk)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V k) (A (P.oldOrder n + k)) := by
  rw [operationPartialAverageProduct, hX.operationProduct_eq_mul hL 𝔫 _ ⟨k, hk⟩,
    hX.stagePartialAverageWeight_of_lt hL 𝔫 k.lt_succ_self, operationPartialAverageCofactor]
  congr 2
  funext m hm
  split_ifs with hmk
  · rfl
  · simp only [stagePartialAverageWeight, Nat.lt_succ_iff_lt_or_eq, hmk, or_false]

/-! ### The hypotheses in a component -/

section Setting

variable [NeZero N]

/-- **The hypotheses of `lem:stage-invariance`(iii) in a small and old component `X`**, under which
the factors `χ^{(0)}_X`, `φ_m`, `φ_Λ` and `θ̄_j` of the operation are invariant under the groups of
`X` (`isStageInvariant_operationProduct`, `isStageInvariant_stageGaugeAverage`). Each localised
sequence satisfies `DomainSeq.MinimiserUniquenessHyp` at the same `B₃` (`StagesMinimal`, Core
`thm:minimiser`, deviation ledger #817). The setting for the tests gives these hypotheses
(`HistoryTests.MinimiserSetting.stageInvarianceSetting`). Invariance of `φ_Λ` follows by locality
even when `Λ_X` wraps around the torus and requires no `BoxHalfMinimal`
(`isStageInvariant_boxFactor`). -/
structure StageInvarianceSetting (B₃ : ℝ) : Prop where
  /-- Hypotheses for uniqueness and covariance on the localised stage sequences (#817). -/
  stagesMinimal : hX.StagesMinimal hL 𝔫 B₃

/-- **The hypotheses of `lem:r-decomposition` in a small and old component `X`**, with the isometry
`R` and the number `s` of its box. In addition to the uniqueness and covariance hypotheses
of `StageInvarianceSetting`, the box factor is a Borel function of the data (`IsBoxMeasurable`).
The Core assumes this implicitly (deviation ledger #629). -/
structure RDecompositionSetting (R : SignedPerm (Fin 4)) (s B₃ : ℝ) : Prop
    extends hX.StageInvarianceSetting hL 𝔫 B₃ where
  /-- The factor of the box is a Borel function of the data (#629). -/
  isBoxMeasurable : ℓ.IsBoxMeasurable P X 𝔫 R s

end Setting

/-- **The cofactor of the stage `k` is invariant under `𝒢_{h+k}`** (Core, the proof of
`lem:r-decomposition`: "with `Q` the product of the other factors of `Π^Θ_X` and of the functions
`θ̄_i` already introduced, which are invariant under `𝒢_j`"): `χ^{(0)}_X`, `φ_m` and `φ_Λ` by
`lem:stage-invariance`(iii), `θ̄_{h+m}`, `m < k`, by `isStageInvariant_stageGaugeAverage`, and
`𝗀_{h+m} ψ_{h+m}`, `m > k`, by `isStageInvariant_stageWeight_of_lt`. -/
theorem isStageInvariant_operationPartialAverageCofactor [NeZero N] [ConnectedSpace G.carrier]
    {B₃ : ℝ} (H : hX.StageInvarianceSetting hL 𝔫 B₃) {k : ℕ} (hk : P.oldOrder n + k < n)
    (R : SignedPerm (Fin 4)) (s : ℝ) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    ℓ.IsStageInvariant P.toOperationParams X (P.oldOrder n + k) hk fun V ↦
      hX.operationPartialAverageCofactor hL 𝔫 k R s V A := by
  refine hX.isStageInvariant_operationProduct hL 𝔫 H.stagesMinimal R s A fun m hm ↦ ?_
  by_cases hmk : m = k
  · rw [ite_eq_left hmk]
    exact isStageInvariant_const 1
  rw [ite_eq_right hmk]
  rcases lt_or_gt_of_ne hmk with hmk | hkm
  · rw [hX.stagePartialAverageWeight_of_lt hL 𝔫 hmk]
    exact hX.isStageInvariant_stageGaugeAverage hL 𝔫 (H.stagesMinimal (m + 1)) _ hk hm _
  · rw [hX.stagePartialAverageWeight_of_le hL 𝔫 hkm.le]
    exact hX.isStageInvariant_stageWeight_of_lt hL 𝔫 hm (Nat.add_lt_add_left hkm _) _

/-- The functions of the stages depend on the norms of the outer variable only. -/
theorem dependsOnNorms_stagePartialAverageWeight (k m : ℕ) (hm : P.oldOrder n + m < n)
    (V : Data G C.toScales) : DependsOnNorms (hX.stagePartialAverageWeight hL 𝔫 k m hm V) := by
  unfold stagePartialAverageWeight
  split_ifs
  exacts [hX.dependsOnNorms_stageGaugeAverage hL 𝔫 m hm V,
    hX.dependsOnNorms_stageWeight hL 𝔫 m hm V]

/-- The functions of the stages read the data on `𝖣_X` only. -/
theorem dependsOnBonds_stagePartialAverageWeight (k m : ℕ) (hm : P.oldOrder n + m < n)
    (A : Form1 N (C.cellNum (P.oldOrder n + m))) :
    Data.DependsOnBonds (fun W ↦ hX.stagePartialAverageWeight hL 𝔫 k m hm W A)
      (ℓ.dataBonds X) := by
  unfold stagePartialAverageWeight
  split_ifs
  exacts [hX.dependsOnBonds_stageGaugeAverage hL 𝔫 m hm A,
    hX.dependsOnBonds_stageWeight hL 𝔫 m hm A]

/-- **The cofactor of the stage `k` is invariant under the joint action of `𝒢_{h+k}`** on the data
and the outer variables (`isStageJointInvariant_operationProduct`; at fixed outer variables it is
`isStageInvariant_operationPartialAverageCofactor`). -/
theorem isStageJointInvariant_operationPartialAverageCofactor [NeZero N]
    [ConnectedSpace G.carrier] {B₃ : ℝ} (H : hX.StageInvarianceSetting hL 𝔫 B₃) {k : ℕ}
    (hk : P.oldOrder n + k < n) (R : SignedPerm (Fin 4)) (s : ℝ) :
    ℓ.IsStageJointInvariant P.toOperationParams X (P.oldOrder n + k) hk
      (hX.operationPartialAverageCofactor hL 𝔫 k R s) :=
  hX.isStageJointInvariant_operationProduct hL 𝔫
    (F := fun m hm ↦ if m = k then fun _ _ ↦ 1 else hX.stagePartialAverageWeight hL 𝔫 k m hm)
    (fun m hm V ↦ by
      split_ifs
      exacts [.const 1, hX.dependsOnNorms_stagePartialAverageWeight hL 𝔫 k m hm V])
    (hX.isStageInvariant_operationPartialAverageCofactor hL 𝔫 H hk R s)

/-- **The cofactor of the stage `k` reads the data on `𝖣_X` only** (Core, `def:r-operation`(i)): it
is a product of the operation (`dependsOnBonds_operationProduct`), with the functions `θ̄_j`,
`𝗀_j ψ_j` and `1` of the stages. -/
theorem dependsOnBonds_operationPartialAverageCofactor (k : ℕ)
    (R : SignedPerm (Fin 4)) (s : ℝ) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    Data.DependsOnBonds (fun V ↦ hX.operationPartialAverageCofactor hL 𝔫 k R s V A)
      (ℓ.dataBonds X) := by
  refine hX.dependsOnBonds_operationProduct hL 𝔫 (fun m hm A ↦ ?_) R s A
  split_ifs
  exacts [Data.dependsOnBonds_const 1, hX.dependsOnBonds_stagePartialAverageWeight hL 𝔫 k m hm A]

end IsSmallOld

end Label

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {𝔫 : StageNumbers C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The hypotheses of `lem:stage-invariance`(iii) hold in every small and old component in the
setting of `thm:minimiser` for the tests** (Core), at the number `B₃` of the theorem
(`stagesMinimal`). -/
theorem stageInvarianceSetting (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) :
    hX.StageInvarianceSetting hL 𝔫 K.B₃ :=
  ⟨hS.stagesMinimal hX hL⟩

/-- **The hypotheses of `lem:r-decomposition` in a small and old component hold in the setting of
`thm:minimiser` for the tests** (Core), at the number `B₃` of the theorem, if the factor of the box
is a Borel function of the data. -/
theorem rDecompositionSetting (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {R : SignedPerm (Fin 4)} {s : ℝ}
    (hB : ℓ.IsBoxMeasurable P X 𝔫 R s) : hX.RDecompositionSetting hL 𝔫 R s K.B₃ :=
  ⟨hS.stageInvarianceSetting hX hL, hB⟩

end HistoryTests.MinimiserSetting

/-! ### `lem:stage-invariance`(ii) on the fields of a term -/

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (t : CoreTerm C G n)

/-- **`lem:stage-invariance`(ii) for a term** (Core): the group `𝒢_j` of the stage `j` of the set
`X` of cubes, the transformations `u : 𝖯'_j → G` with the normalised Haar measure, acts on the
fields of the term, preserving its measure and its density `F`, and transforms every field by `ũ`:
the data `V_i` of the label by its restriction to `T^{(i)}` (`Label.stageGaugeTransform`), on the
bonds `𝖣` where the term has them (`Label.termDataBonds`), the outer variables `A'_i` by its adjoint
action at the starting site (`Label.stageOuterTransform`), and the pending variables by a
corresponding action (`pendingAct`).  It fixes the block field `V_n`.

`𝖣` contains the layers of the label, on which the Core has the data, and also the bonds of the
scale `i ≥ 1` with no end in `Ω_i`, where the data of the run are averages; on the latter `data_act`
asks for more than (ii) (see the implementation notes).

The structure holds the first clause of (ii), the invariance of the measure and of `F`, together
with the facts of transport which the Core takes from the definition of `𝒢_j`.  **The invariance of
`F` is asked at almost every field**, for each `u`.  This is the meaning of (ii): it speaks of the
density of the measure of the term with respect to the Haar measures of its fields, a class of
functions up to null sets.  The maps themselves, and what they do to the other fields of the term,
are asked at every field.  The second clause of (ii), on the effective action at the background, is
not needed by `lem:r-decomposition` and is not included.

It asks no group laws: a jointly measurable family of maps, each preserving the measure, is what
the averaging of the proof of `lem:r-decomposition` uses (`integral_stageWeight_smul_eq`), so the
hypothesis is weaker than asking for an action of `𝒢_j` in this respect.  The transport is asked of
the outer variables `t.outerVariables`, the values on the bonds of the lattices, and not of the
forms `t.fluct` on `T^{(0)}` which record them.  The type of the pending variables is abstract, so
`pendingAct` is part of the structure and no formula is asked for it; a term which records none
takes the identity.  The hypothesis itself is ours (deviation ledger #477, assumed): the chain which
constructs the terms is to provide it. -/
structure StageGaugeAction (P : OperationParams) (X : Finset (C.pi n t.label.ord_le).Idx)
    (j : ℕ) (hj : j < n) where
  /-- The map of the fields of `u ∈ 𝒢_j`. -/
  act : (t.label.stageGaugeSites P X j hj → G.carrier) → t.Field → t.Field
  measurable_act : Measurable (uncurry act)
  measurePreserving_act : ∀ u, MeasurePreserving (act u) t.measure t.measure
  /-- The density is invariant under each map, at almost every field: the density of the measure of
  the term with respect to the Haar measures of its fields is a class of functions up to null
  sets, so that this is what (ii) says. -/
  integrand_act : ∀ u, ∀ᵐ x ∂t.measure, t.integrand (act u x) = t.integrand x
  toBlock_act : ∀ u x, t.toBlock (act u x) = t.toBlock x
  /-- The maps transform the data by `ũ` on the bonds `𝖣` where the term has them (Core,
  `lem:stage-invariance`(ii), there on the layers of the label). -/
  data_act : ∀ u x, Set.EqOn (t.data (act u x)).toBond
    (t.label.stageGaugeTransform P X j hj u (t.data x)).toBond t.label.termDataBonds
  outerVariables_act : ∀ u x,
    t.outerVariables (act u x) = t.label.stageOuterTransform P X j hj u (t.outerVariables x)
  /-- The action of `u ∈ 𝒢_j` on the pending variables. -/
  pendingAct : (t.label.stageGaugeSites P X j hj → G.carrier) → t.Pending → t.Pending
  measurable_pendingAct : Measurable (uncurry pendingAct)
  pending_act : ∀ u x, t.pending (act u x) = pendingAct u (t.pending x)

/-- **The measure and the density of the term are invariant under the group `𝒢_j`** of the stage
`j` of `X` (Core, `lem:stage-invariance`(ii)): a `StageGaugeAction` exists. -/
def IsStageGaugeInvariant (P : OperationParams) (X : Finset (C.pi n t.label.ord_le).Idx)
    (j : ℕ) (hj : j < n) : Prop :=
  Nonempty (t.StageGaugeAction P X j hj)

/-- **`lem:stage-invariance`(ii) for all the stages of the components of a set `S`** (Core): the
measure and the density of the term are invariant under the groups `𝒢_j`, `h ≤ j < n`, of every
small and old component of its label in `S`, the components on which the operation acts.  This is
the hypothesis of `lem:r-decomposition` through which (ii) enters; the chain which constructs the
terms is to prove it (deviation ledger #477, assumed). -/
def IsStagesGaugeInvariant (P : ROperationParams)
    (S : Finset (Finset (C.pi n t.label.ord_le).Idx)) : Prop :=
  ∀ X ∈ S, t.label.IsSmallOld P.toOperationParams X → ∀ m (hm : P.oldOrder n + m < n),
    t.IsStageGaugeInvariant P.toOperationParams X (P.oldOrder n + m) hm

/-- **At the orders at which no component can be small and old, every term is invariant under the
groups of its stages** (Core, `def:treated-components`, the last sentence;
`OperationParams.IsActive`): there are no stages. -/
theorem isStagesGaugeInvariant_of_not_isActive {P : ROperationParams} (h : ¬P.IsActive C n)
    (S : Finset (Finset (C.pi n t.label.ord_le).Idx)) : t.IsStagesGaugeInvariant P S :=
  fun _ _ hX ↦ absurd hX.isActive h

namespace StageGaugeAction

variable {t} {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} {j : ℕ} {hj : j < n}
  (a : t.StageGaugeAction P X j hj)

attribute [simp] toBlock_act outerVariables_act pending_act

/-- **A function of the data on `𝖣`, the outer variables and the pending variables which is
invariant under the joint action of `𝒢_j` is invariant under the maps of the fields.** -/
theorem apply_act_pending {α : Type*}
    {g : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → t.Pending → α}
    (hg : ∀ u V A p, g (t.label.stageGaugeTransform P X j hj u V)
      (t.label.stageOuterTransform P X j hj u A) (a.pendingAct u p) = g V A p)
    (hgD : ∀ p, t.label.ReadsTermData (g · · p)) (u) (x : t.Field) :
    g (t.data (a.act u x)) (t.outerVariables (a.act u x)) (t.pending (a.act u x)) =
      g (t.data x) (t.outerVariables x) (t.pending x) := by
  rw [a.outerVariables_act, a.pending_act]
  exact (hgD _ _ (a.data_act u x)).trans (hg u _ _ _)

/-- **A function of the data on `𝖣` and the outer variables invariant under the joint action of
`𝒢_j` is invariant under the maps of the fields.** -/
theorem apply_act {α : Type*}
    {g : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → α}
    (hg : t.label.IsStageJointInvariant P X j hj g)
    (hgD : t.label.ReadsTermData g) (u) (x : t.Field) :
    g (t.data (a.act u x)) (t.outerVariables (a.act u x)) =
      g (t.data x) (t.outerVariables x) :=
  a.apply_act_pending (g := fun V A _ ↦ g V A) (fun u V A _ ↦ hg u V A) (fun _ ↦ hgD) u x

/-- **A function of the data on `𝖣` and the outer variables invariant under the joint action of
`𝒢_j`, on the fields (`labelFunction`), is invariant under the maps of the fields.** -/
theorem labelFunction_act {g : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → ℝ}
    (hg : t.label.IsStageJointInvariant P X j hj g)
    (hgD : t.label.ReadsTermData g) (u) (x : t.Field) :
    t.labelFunction g (a.act u x) = t.labelFunction g x :=
  t.labelFunction_apply_eq_of_comp (a.apply_act hg hgD u) x

/-- **The density times a function of the block field is invariant under the maps of the fields**,
at almost every field. -/
theorem integrand_smul_toBlock_act {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : GField G (C.cellNum n) → E) (u) :
    ∀ᵐ x ∂t.measure,
      t.integrand (a.act u x) • f (t.toBlock (a.act u x)) = t.integrand x • f (t.toBlock x) :=
  (a.integrand_act u).mono fun x hx ↦ by rw [hx, a.toBlock_act]

/-- **The density times a factor which a map of `𝒢_j` preserves where the density does not vanish is
invariant under the map**, at almost every field. -/
theorem integrand_mul_act {g : t.Field → ℂ} {u}
    (hga : ∀ᵐ x ∂t.measure, t.integrand x ≠ 0 → g (a.act u x) = g x) :
    ∀ᵐ x ∂t.measure, t.integrand (a.act u x) * g (a.act u x) = t.integrand x * g x := by
  filter_upwards [a.integrand_act u, hga] with x hx hg
  rw [hx]
  exact mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 hg)

/-- **The maps of the fields of a term with a further factor of its density** (Core,
`lem:stage-invariance`(ii); for the carried loop [WL] `def:dressed-loop`(iii)): the maps of `𝒢_j` of
a term are maps of `𝒢_j` of the term with its density `F` multiplied by a Borel `g`, if they
preserve `g` at almost every field where `F` does not vanish.  The factor changes only the density:
the measure, the block field, the data, the outer variables and the pending variables are those of
the term. -/
def mulIntegrand {g : t.Field → ℂ} (hg : Measurable g)
    (hga : ∀ u, ∀ᵐ x ∂t.measure, t.integrand x ≠ 0 → g (a.act u x) = g x) :
    (t.mulIntegrand g hg).StageGaugeAction P X j hj where
  act := a.act
  measurable_act := a.measurable_act
  measurePreserving_act := a.measurePreserving_act
  integrand_act u := a.integrand_mul_act (hga u)
  toBlock_act := a.toBlock_act
  data_act := a.data_act
  outerVariables_act := a.outerVariables_act
  pendingAct := a.pendingAct
  measurable_pendingAct := a.measurable_pendingAct
  pending_act := a.pending_act

variable [CompactSpace G.carrier] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A weight may be replaced by its average over `𝒢_j` under the integral of an invariant
function** (Core, the proof of `lem:r-decomposition`: "the integral of `f F Q 𝗀_j ψ_j` equals that
of `f F Q (𝗀_j ψ_j)(V^u)` for every `u ∈ 𝒢_j`, and the average over `u` gives, by Fubini's
theorem …"), for every weight `w` of the data on `𝖣` and the outer variables and every function `Φ`
of the fields invariant under each map at almost every field
(`MeasureTheory.integral_smul_eq_integral_integral_comp_smul`, `MeasureTheory.ae_ae_comp_eq_comm`).
The average is that of the weight at the data and the outer variables transformed together. -/
theorem integral_smul_eq_integral_average_smul
    (w : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → ℝ)
    (hwD : t.label.ReadsTermData w) {Φ : t.Field → E}
    (hΦm : AEStronglyMeasurable Φ t.measure) (hΦ : ∀ u, ∀ᵐ x ∂t.measure, Φ (a.act u x) = Φ x)
    (hwΦ : Integrable (fun x ↦ w (t.data x) (t.outerVariables x) • Φ x) t.measure) :
    ∫ x, w (t.data x) (t.outerVariables x) • Φ x ∂t.measure =
      ∫ x, (∫ u, w (t.label.stageGaugeTransform P X j hj u (t.data x))
          (t.label.stageOuterTransform P X j hj u (t.outerVariables x))
        ∂(Measure.pi fun _ ↦ haar G)) • Φ x ∂t.measure := by
  have hmap : ∀ᵐ u ∂(Measure.pi fun _ : t.label.stageGaugeSites P X j hj ↦ haar G),
      t.measure.map (a.act u) = t.measure :=
    .of_forall fun u ↦ (a.measurePreserving_act u).map_eq
  rw [integral_smul_eq_integral_integral_comp_smul (T := a.act)
    (w := fun x ↦ w (t.data x) (t.outerVariables x)) a.measurable_act hmap
    ((ae_ae_comp_eq_comm a.measurable_act hmap hΦm).1 (.of_forall hΦ)) hwΦ]
  simp only [outerVariables_act, hwD _ (a.data_act _ _)]

/-- **One stage of the replacement** (Core, the proof of `lem:r-decomposition`:
`∫ f F Q 𝗀_j ψ_j = ∫ f F Q θ̄_j`): under the integral of an integrable function `Φ` of the fields
invariant under `𝒢_j`, `j = h + m`, the weight `𝗀_j ψ_j` of the stage `m` of a small and old
component may be replaced by its average `θ̄_j` over `𝒢_j`.  The average `θ̄_j` is formed at the
outer variable `A'_j` itself; the averaging gives it at the transformed one, which is the same,
since `𝗀_j ψ_j` depends on the norms of its values only
(`Label.IsSmallOld.dependsOnNorms_stageWeight`).  The weight at the successive data reads the data
on `𝖣_X ⊆ 𝖣` only (`Label.IsSmallOld.dependsOnBonds_stageWeight`,
`.dependsOnBonds_comp_stageData`). -/
theorem integral_stageWeight_smul_eq {P : ROperationParams}
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ} {hm : P.oldOrder n + m < n}
    (a : t.StageGaugeAction P.toOperationParams X (P.oldOrder n + m) hm) {Φ : t.Field → E}
    (hΦm : AEStronglyMeasurable Φ t.measure) (hΦ : ∀ u, ∀ᵐ x ∂t.measure, Φ (a.act u x) = Φ x)
    (hwΦ : Integrable (fun x ↦ hX.stageWeight hL 𝔫 m hm
      (t.label.stageData P.toOperationParams X 𝔫.cubeTest.hr (t.data x) m)
      (t.outerVariables x (P.oldOrder n + m)) • Φ x) t.measure) :
    ∫ x, hX.stageWeight hL 𝔫 m hm
        (t.label.stageData P.toOperationParams X 𝔫.cubeTest.hr (t.data x) m)
        (t.outerVariables x (P.oldOrder n + m)) • Φ x ∂t.measure =
      ∫ x, hX.stageGaugeAverage hL 𝔫 m hm
        (t.label.stageData P.toOperationParams X 𝔫.cubeTest.hr (t.data x) m)
        (t.outerVariables x (P.oldOrder n + m)) • Φ x ∂t.measure := by
  rw [a.integral_smul_eq_integral_average_smul
    (fun V A ↦ hX.stageWeight hL 𝔫 m hm
      (t.label.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m)))
    (.of_dataBonds fun A ↦ hX.dependsOnBonds_comp_stageData subset_rfl
      (hX.dependsOnBonds_stageWeight hL 𝔫 m hm (A (P.oldOrder n + m))) m) hΦm hΦ hwΦ]
  simp only [Label.stageData_stageGaugeTransform, Label.IsSmallOld.stageGaugeAverage,
    (hX.dependsOnNorms_stageWeight hL 𝔫 m hm _).eq (Label.norm_stageOuterTransform_apply _ _ _)]

end StageGaugeAction

/-! ### The invariance of a term with a further factor -/

section MulIntegrand

variable {t} {g : t.Field → ℂ} (hg : Measurable g)

/-- **The invariance under `𝒢_j` of a term with a further factor of its density** (Core,
`lem:stage-invariance`(ii)): there are maps of `𝒢_j` of the term which preserve the factor `g` where
`F` does not vanish (`StageGaugeAction.mulIntegrand`). -/
theorem isStageGaugeInvariant_mulIntegrand {P : OperationParams}
    {X : Finset (C.pi n t.label.ord_le).Idx} {j : ℕ} {hj : j < n}
    (h : ∃ a : t.StageGaugeAction P X j hj, ∀ u, ∀ᵐ x ∂t.measure,
      t.integrand x ≠ 0 → g (a.act u x) = g x) :
    (t.mulIntegrand g hg).IsStageGaugeInvariant P X j hj :=
  have ⟨a, ha⟩ := h
  ⟨a.mulIntegrand hg ha⟩

variable {P : ROperationParams} {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}

/-- **The invariance under the groups of all the stages of a term with a further factor of its
density** (Core, `lem:stage-invariance`(ii); the counterpart for the stages of
`DensityTerm.ComponentForm.IsStepGaugeInvariant.mulIntegrand`): for every stage of every small and
old component in `S` there are maps of the term which preserve the factor where `F` does not vanish.
`IsStagesGaugeInvariant` of the term is not enough, as it does not say what its maps do to `g`. -/
theorem isStagesGaugeInvariant_mulIntegrand
    (h : ∀ X ∈ S, t.label.IsSmallOld P.toOperationParams X → ∀ m (hm : P.oldOrder n + m < n),
      ∃ a : t.StageGaugeAction P.toOperationParams X (P.oldOrder n + m) hm, ∀ u, ∀ᵐ x ∂t.measure,
        t.integrand x ≠ 0 → g (a.act u x) = g x) :
    (t.mulIntegrand g hg).IsStagesGaugeInvariant P S :=
  fun X hXS hX m hm ↦ isStageGaugeInvariant_mulIntegrand hg (h X hXS hX m hm)

/-- **A factor which is a jointly invariant function of the data on `𝖣` and the outer variables
keeps the invariance under the groups of the stages** (Core, `lem:stage-invariance`(ii)): if
`g = γ(V, A')` where `F` does not vanish, `γ` reads the data on `𝖣` only, and it is invariant under
the joint action of the groups `𝒢_j` of every small and old component on the data and the outer
variables (`Label.IsStageJointInvariant`).  Here
`IsStagesGaugeInvariant` of the term is enough: every `StageGaugeAction` preserves such a `g`
(`StageGaugeAction.apply_act`). -/
theorem IsStagesGaugeInvariant.mulIntegrand_of_eq_comp (h : t.IsStagesGaugeInvariant P S)
    {γ : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → ℂ}
    (hgγ : ∀ x, t.integrand x ≠ 0 → g x = γ (t.data x) (t.outerVariables x))
    (hγD : t.label.ReadsTermData γ)
    (hγ : ∀ X ∈ S, t.label.IsSmallOld P.toOperationParams X → ∀ m (hm : P.oldOrder n + m < n),
      t.label.IsStageJointInvariant P.toOperationParams X (P.oldOrder n + m) hm γ) :
    (t.mulIntegrand g hg).IsStagesGaugeInvariant P S :=
  isStagesGaugeInvariant_mulIntegrand hg fun X hXS hX m hm ↦
    have ⟨a⟩ := h X hXS hX m hm
    ⟨a, fun u ↦ (a.integrand_act u).mono fun x hax hx ↦ by
      rw [hgγ x hx, hgγ _ (hax.trans_ne hx), a.apply_act (hγ X hXS hX m hm) hγD]⟩

end MulIntegrand

/-! ### The replacement in one component -/

section Component

variable [CompactSpace G.carrier] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ROperationParams} {X : Finset (C.pi n t.label.ord_le).Idx}
  (hX : t.label.IsSmallOld P.toOperationParams X)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {R : SignedPerm (Fin 4)} {s : ℝ}

/-- `H_k • Φ` is integrable for an integrable `Φ`, under the hypotheses `IsBoxMeasurable`: `H_k` is
a bounded Borel function of the data and the outer variables. -/
theorem integrable_operationPartialAverageProduct_smul (H : t.label.IsBoxMeasurable P X 𝔫 R s)
    (k : ℕ) {Φ : t.Field → E} (hΦ : Integrable Φ t.measure) :
    Integrable (fun x ↦ hX.operationPartialAverageProduct hL 𝔫 k R s (t.data x)
      (t.outerVariables x) • Φ x) t.measure :=
  hΦ.smul_of_mem_Icc ((hX.measurable_operationPartialAverageProduct hL 𝔫 k H).comp
      (t.measurable_data.prodMk t.measurable_outerVariables)).aestronglyMeasurable
    (.of_forall fun _ ↦ ⟨hX.operationPartialAverageProduct_nonneg hL 𝔫 k R s _ _,
      hX.operationPartialAverageProduct_le hL 𝔫 k R s _ _⟩)

/-- **One stage of the replacement in a component**: `∫ H_k • Φ = ∫ H_{k+1} • Φ` for an integrable
`Φ` invariant under `𝒢_{h+k}`, since `H_k = q_k 𝗀_{h+k} ψ_{h+k}`, `H_{k+1} = q_k θ̄_{h+k}` and `q_k`
is invariant under `𝒢_{h+k}` (`StageGaugeAction.integral_stageWeight_smul_eq`). -/
theorem integral_operationPartialAverageProduct_succ_smul [NeZero N] [ConnectedSpace G.carrier]
    {B₃ : ℝ} (H : hX.RDecompositionSetting hL 𝔫 R s B₃) {k : ℕ} (hk : k < P.depth)
    (a : t.StageGaugeAction P.toOperationParams X (P.oldOrder n + k)
      (hX.isActive.oldOrder_add_lt hk)) {Φ : t.Field → E}
    (hΦ : ∀ u, ∀ᵐ x ∂t.measure, Φ (a.act u x) = Φ x)
    (hΦi : Integrable Φ t.measure) :
    ∫ x, hX.operationPartialAverageProduct hL 𝔫 k R s (t.data x) (t.outerVariables x) • Φ x
        ∂t.measure =
      ∫ x, hX.operationPartialAverageProduct hL 𝔫 (k + 1) R s (t.data x) (t.outerVariables x) •
        Φ x ∂t.measure := by
  have hsplit : ∀ x, hX.operationPartialAverageProduct hL 𝔫 k R s (t.data x)
      (t.outerVariables x) • Φ x = hX.stageWeight hL 𝔫 k (hX.isActive.oldOrder_add_lt hk)
        (t.label.stageData P.toOperationParams X 𝔫.cubeTest.hr (t.data x) k)
        (t.outerVariables x (P.oldOrder n + k)) •
      (hX.operationPartialAverageCofactor hL 𝔫 k R s (t.data x) (t.outerVariables x) • Φ x) :=
    fun x ↦ by rw [hX.operationPartialAverageProduct_eq_mul hL 𝔫 hk, mul_comm, mul_smul]
  have hsplit' : ∀ x, hX.operationPartialAverageProduct hL 𝔫 (k + 1) R s (t.data x)
      (t.outerVariables x) • Φ x = hX.stageGaugeAverage hL 𝔫 k (hX.isActive.oldOrder_add_lt hk)
        (t.label.stageData P.toOperationParams X 𝔫.cubeTest.hr (t.data x) k)
        (t.outerVariables x (P.oldOrder n + k)) •
      (hX.operationPartialAverageCofactor hL 𝔫 k R s (t.data x) (t.outerVariables x) • Φ x) :=
    fun x ↦ by rw [hX.operationPartialAverageProduct_succ_eq_mul hL 𝔫 hk, mul_comm, mul_smul]
  have hint := t.integrable_operationPartialAverageProduct_smul hX hL 𝔫 H.isBoxMeasurable k hΦi
  simp_rw [hsplit] at hint ⊢
  simp_rw [hsplit']
  refine a.integral_stageWeight_smul_eq hX hL 𝔫 ?_ (fun u ↦ (hΦ u).mono fun x hx ↦ ?_) hint
  · exact ((hX.measurable_operationPartialAverageCofactor hL 𝔫 k H.isBoxMeasurable).comp
      (t.measurable_data.prodMk t.measurable_outerVariables)).aestronglyMeasurable.smul hΦi.1
  rw [a.apply_act (hX.isStageJointInvariant_operationPartialAverageCofactor hL 𝔫
    H.toStageInvarianceSetting _ R s)
      (.of_dataBonds (hX.dependsOnBonds_operationPartialAverageCofactor hL 𝔫 k R s)), hx]

/-- **The replacement in one component** (Core, the proof of `lem:r-decomposition`: "applying this
to `j = h, …, n - 1` in turn … we obtain `∫ f F Π^Θ_X = ∫ f F P_X`, and the same with a further
product of invariant factors"): `∫ Π^Θ_X • Φ = ∫ P_X • Φ` for every integrable function `Φ` of the
fields invariant under the groups `𝒢_j`, `h ≤ j < n`, of a small and old component `X`, given (ii)
for these groups and the hypotheses `RDecompositionSetting` of the component. -/
theorem integral_operationGaugeProduct_smul_eq [NeZero N] [ConnectedSpace G.carrier]
    {B₃ : ℝ} (H : hX.RDecompositionSetting hL 𝔫 R s B₃)
    (a : ∀ m (hm : P.oldOrder n + m < n), t.StageGaugeAction P.toOperationParams X
      (P.oldOrder n + m) hm) {Φ : t.Field → E}
    (hΦ : ∀ m hm u, ∀ᵐ x ∂t.measure, Φ ((a m hm).act u x) = Φ x) (hΦi : Integrable Φ t.measure) :
    ∫ x, hX.operationGaugeProduct hL 𝔫 R s (t.data x) (t.outerVariables x) • Φ x ∂t.measure =
      ∫ x, hX.operationAverageProduct hL 𝔫 R s (t.data x) (t.outerVariables x) • Φ x
        ∂t.measure := by
  have key : ∀ k ≤ P.depth,
      ∫ x, hX.operationPartialAverageProduct hL 𝔫 0 R s (t.data x) (t.outerVariables x) • Φ x
        ∂t.measure =
      ∫ x, hX.operationPartialAverageProduct hL 𝔫 k R s (t.data x) (t.outerVariables x) • Φ x
        ∂t.measure := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk), t.integral_operationPartialAverageProduct_succ_smul hX hL 𝔫
        H hk (a k _) (hΦ k _) hΦi]
  simpa only [hX.operationPartialAverageProduct_zero hL 𝔫,
    hX.operationPartialAverageProduct_of_depth_le hL 𝔫 le_rfl] using key P.depth le_rfl

end Component

end CoreTerm

end WilsonLoop

end CoreLean
