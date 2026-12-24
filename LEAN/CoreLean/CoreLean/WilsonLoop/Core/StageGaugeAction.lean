module

public import CoreLean.WilsonLoop.Core.OperationFactorsTerm
public import CoreLean.WilsonLoop.Core.StageGaugeGroups
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.Averaging

@[expose] public section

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
  the density, the block field and the outer variables, and move the data of the label by `ũ`.
* `CoreTerm.IsStageGaugeInvariant`, `CoreTerm.IsStagesGaugeInvariant`: such a family exists, for one
  stage of one component, and for all the stages of all the small and old components.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stagePartialAverageWeight`,
  `.operationPartialAverageProduct`: the product `Π^Θ_X` with the gauge fixings of the first `k`
  stages averaged, from `Π^Θ_X` (`k = 0`) to `P_X` (`k = N`); `.operationPartialAverageCofactor`:
  the product without the function of the stage `k`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.StageInvarianceSetting`, `.RDecompositionSetting`: the
  hypotheses of `lem:stage-invariance`(iii) and of `lem:r-decomposition` in one small and old
  component.

## Main statements

* `CoreTerm.StageGaugeAction.integral_smul_eq_integral_average_smul`: a weight may be replaced
  by its average over `𝒢_j` under the integral of an invariant function.
* `CoreTerm.StageGaugeAction.integral_stageWeight_smul_eq`: `∫ 𝗀_j ψ_j • Φ = ∫ θ̄_j • Φ` for every
  integrable `Φ` invariant under `𝒢_j` (the proof of `lem:r-decomposition`, one stage).
* `CoreTerm.integral_operationGaugeProduct_smul_eq`: `∫ Π^Θ_X • Φ = ∫ P_X • Φ` for every integrable
  `Φ` invariant under the groups of `X` (the proof of `lem:r-decomposition`, one component).

## Implementation notes

* **(ii) is a hypothesis.**  The fields of a term are an abstract type (`DensityTerm.Field`), on
  which the action of `𝒢_j` is not defined in Lean; the chain which constructs the terms will
  define it, as `V ↦ V^ũ` on the data of the label, with `ũ` on all scales
  (`Label.stageGaugeTransform`).  Until then (ii) enters as the named hypothesis
  `IsStagesGaugeInvariant` (deviation ledger #477, assumed).  `StageGaugeAction` holds the first
  clause of (ii) and the facts of transport which the Core takes from the definition of `𝒢_j`; the
  second clause, on the effective action at the background, is not needed and not included.
* **No group laws.**  The replacement uses that each map preserves the measure and that the family
  is jointly measurable, not that it is an action: `StageGaugeAction` asks neither
  `act 1 = id` nor `act (u * v) = act u ∘ act v`, so that it is weaker than asking for an action
  of `𝒢_j`.  The data move by `ũ` on all scales (#518), which is the Core's action for `j ≤ n₀` and
  differs from it for `n₀ < j < n`, where the Core's claim (ii) is in doubt (#517, tentative).
* **The outer variables are fixed** by the maps, as the Core's `𝒢_j` acts on the fields `V_j` of
  the label only; the invariances of `lem:stage-invariance`(iii) are stated at fixed outer
  variables.
* **The functions under the integral** are general: `Φ` is any integrable function of the fields
  invariant under the maps, such as `F · f(V_n)` times invariant factors of the other components.

## References

* Core, `lem:r-decomposition` and its proof, `lem:stage-invariance`(ii), (iii),
  `def:r-operation`(i), `eq:operation-factors`, `lem:gauge-fixing`.
-/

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
`X` (`isStageInvariant_operationProduct`, `isStageInvariant_stageGaugeAverage`):
* the hypotheses of `thm:minimiser` on the localised sequences of the stages (`StagesMinimal`) and
  on the sequence of the box (`BoxHalfMinimal`), at one constant `B₃` (Core, l.5611; deviation
  ledger #817: of the kind of `MinimalOrbit`, carried by all the Core files);
* the box `Λ_X` does not wrap around the torus, which the Core assumes tacitly (#815, #481). -/
structure StageInvarianceSetting (B₃ : ℝ) : Prop where
  /-- The hypotheses of `thm:minimiser` on the localised sequences of the stages (#817). -/
  stagesMinimal : hX.StagesMinimal hL 𝔫 B₃
  /-- The hypotheses of `thm:minimiser` on the sequence of the box (#817). -/
  boxHalfMinimal : ℓ.BoxHalfMinimal P X 𝔫 B₃
  /-- The box `Λ_X` does not wrap around the torus (#815, #481). -/
  inShortBox : Cubes.InShortBox (ℓ.treatedBox P.toOperationParams X)

/-- **The hypotheses of `lem:r-decomposition` in a small and old component `X`**, with the isometry
`R` and the number `s` of its box: those of `lem:stage-invariance`(iii)
(`StageInvarianceSetting`), and the factor of the box is a Borel function of the data
(`IsBoxMeasurable`), which the Core assumes implicitly (deviation ledger #629). -/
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
  refine hX.isStageInvariant_operationProduct hL 𝔫 H.stagesMinimal H.boxHalfMinimal H.inShortBox
    (Nat.le_add_right _ _) R s A
    fun m hm ↦ ?_
  by_cases hmk : m = k
  · rw [ite_eq_left hmk]
    exact isStageInvariant_const 1
  rw [ite_eq_right hmk]
  rcases lt_or_gt_of_ne hmk with hmk | hkm
  · rw [hX.stagePartialAverageWeight_of_lt hL 𝔫 hmk]
    exact hX.isStageInvariant_stageGaugeAverage hL 𝔫 (H.stagesMinimal (m + 1)) _ hk hm _
  · rw [hX.stagePartialAverageWeight_of_le hL 𝔫 hkm.le]
    exact hX.isStageInvariant_stageWeight_of_lt hL 𝔫 hm (Nat.add_lt_add_left hkm _) _

end IsSmallOld

end Label

/-! ### `lem:stage-invariance`(ii) on the fields of a term -/

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (t : CoreTerm C G n)

/-- **`lem:stage-invariance`(ii) for a term** (Core): the group `𝒢_j` of the stage `j` of the set
`X` of cubes, the transformations `u : 𝖯'_j → G` with the normalised Haar measure, acts on the
fields of the term, preserving its measure and its density `F`, and transforms the data of the label
by `ũ` (`Label.stageGaugeTransform`); it fixes the block field `V_n` and the outer variables.

The structure holds the first clause of (ii), the invariance of the measure and of `F`, together
with the facts of transport which the Core takes from the definition of `𝒢_j` (the data move by
`ũ`; `V_n` and the outer variables are fixed).  The second clause of (ii), on the effective action
at the background, is not needed by `lem:r-decomposition` and is not included.

It asks no group laws: a jointly measurable family of maps, each preserving the measure, is what
the averaging of the proof of `lem:r-decomposition` uses (`integral_stageWeight_smul_eq`), so the
hypothesis is weaker than asking for an action of `𝒢_j` in this respect.  The data move by `ũ` on
all scales (deviation ledger #518; `Label.stageGaugeTransform`), which is the Core's action for
`j ≤ n₀` and differs from it for `n₀ < j < n`, where the Core's claim (ii) is in doubt (#517,
tentative).  The hypothesis itself is ours (#477, assumed): the chain which constructs the terms is
to provide it. -/
structure StageGaugeAction (P : OperationParams) (X : Finset (C.pi n t.label.ord_le).Idx)
    (j : ℕ) (hj : j < n) where
  /-- The map of the fields of `u ∈ 𝒢_j`. -/
  act : (t.label.stageGaugeSites P X j hj → G.carrier) → t.Field → t.Field
  measurable_act : Measurable (uncurry act)
  measurePreserving_act : ∀ u, MeasurePreserving (act u) t.measure t.measure
  integrand_act : ∀ u x, t.integrand (act u x) = t.integrand x
  toBlock_act : ∀ u x, t.toBlock (act u x) = t.toBlock x
  data_act : ∀ u x, t.data (act u x) = t.label.stageGaugeTransform P X j hj u (t.data x)
  outerVariables_act : ∀ u x, t.outerVariables (act u x) = t.outerVariables x

/-- **The measure and the density of the term are invariant under the group `𝒢_j`** of the stage
`j` of `X` (Core, `lem:stage-invariance`(ii)): a `StageGaugeAction` exists. -/
def IsStageGaugeInvariant (P : OperationParams) (X : Finset (C.pi n t.label.ord_le).Idx)
    (j : ℕ) (hj : j < n) : Prop :=
  Nonempty (t.StageGaugeAction P X j hj)

/-- **`lem:stage-invariance`(ii) for all the stages of all the small and old components** (Core):
the measure and the density of the term are invariant under the groups `𝒢_j`, `h ≤ j < n`, of
every small and old component of its label.  This is the hypothesis of `lem:r-decomposition`
through which (ii) enters; the chain which constructs the terms is to prove it (deviation ledger
#477, assumed; the data move by `ũ` on all scales, #518). -/
def IsStagesGaugeInvariant (P : ROperationParams) : Prop :=
  ∀ X, t.label.IsSmallOld P.toOperationParams X → ∀ m (hm : P.oldOrder n + m < n),
    t.IsStageGaugeInvariant P.toOperationParams X (P.oldOrder n + m) hm

namespace StageGaugeAction

variable {t} {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} {j : ℕ} {hj : j < n}
  (a : t.StageGaugeAction P X j hj)

attribute [simp] integrand_act toBlock_act data_act outerVariables_act

/-- **A function of the data and the outer variables invariant under `𝒢_j` is invariant under
the maps of the fields.** -/
theorem apply_act {α : Type*}
    {g : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → α}
    (hg : ∀ A, t.label.IsStageInvariant P X j hj (g · A)) (u) (x : t.Field) :
    g (t.data (a.act u x)) (t.outerVariables (a.act u x)) =
      g (t.data x) (t.outerVariables x) := by
  rw [a.data_act, a.outerVariables_act]
  exact hg _ u _

/-- **A function of the data and the outer variables invariant under `𝒢_j`, on the fields
(`labelFunction`), is invariant under the maps of the fields.** -/
theorem labelFunction_act {g : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → ℝ}
    (hg : ∀ A, t.label.IsStageInvariant P X j hj (g · A)) (u) (x : t.Field) :
    t.labelFunction g (a.act u x) = t.labelFunction g x :=
  t.labelFunction_apply_eq_of_comp (a.apply_act hg u) x

/-- **The density times a function of the block field is invariant under the maps of the
fields.** -/
theorem integrand_smul_toBlock_act {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : GField G (C.cellNum n) → E) (u) (x : t.Field) :
    t.integrand (a.act u x) • f (t.toBlock (a.act u x)) = t.integrand x • f (t.toBlock x) := by
  simp

variable [CompactSpace G.carrier] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A weight may be replaced by its average over `𝒢_j` under the integral of an invariant
function** (Core, the proof of `lem:r-decomposition`: "the integral of `f F Q 𝗀_j ψ_j` equals that
of `f F Q (𝗀_j ψ_j)(V^u)` for every `u ∈ 𝒢_j`, and the average over `u` gives, by Fubini's
theorem …"), for every weight `w` of the data and the outer variables and every function `Φ` of
the fields invariant under the maps (`MeasureTheory.integral_smul_eq_integral_integral_comp_smul`).
-/
theorem integral_smul_eq_integral_average_smul
    (w : Data G C.toScales → ((i : ℕ) → Form1 N (C.cellNum i)) → ℝ) {Φ : t.Field → E}
    (hΦ : ∀ u x, Φ (a.act u x) = Φ x)
    (hwΦ : Integrable (fun x ↦ w (t.data x) (t.outerVariables x) • Φ x) t.measure) :
    ∫ x, w (t.data x) (t.outerVariables x) • Φ x ∂t.measure =
      ∫ x, (∫ u, w (t.label.stageGaugeTransform P X j hj u (t.data x)) (t.outerVariables x)
        ∂(Measure.pi fun _ ↦ haar G)) • Φ x ∂t.measure := by
  rw [integral_smul_eq_integral_integral_comp_smul (ν := Measure.pi fun _ ↦ haar G)
    (T := a.act) (w := fun x ↦ w (t.data x) (t.outerVariables x)) a.measurable_act
    (.of_forall fun u ↦ (a.measurePreserving_act u).map_eq)
    (.of_forall fun x ↦ .of_forall fun u ↦ hΦ u x) hwΦ]
  simp only [data_act, outerVariables_act]

/-- **One stage of the replacement** (Core, the proof of `lem:r-decomposition`:
`∫ f F Q 𝗀_j ψ_j = ∫ f F Q θ̄_j`): under the integral of an integrable function `Φ` of the fields
invariant under `𝒢_j`, `j = h + m`, the weight `𝗀_j ψ_j` of the stage `m` of a small and old
component may be replaced by its average `θ̄_j` over `𝒢_j`. -/
theorem integral_stageWeight_smul_eq {P : ROperationParams}
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ} {hm : P.oldOrder n + m < n}
    (a : t.StageGaugeAction P.toOperationParams X (P.oldOrder n + m) hm) {Φ : t.Field → E}
    (hΦ : ∀ u x, Φ (a.act u x) = Φ x)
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
      (t.label.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m))) hΦ hwΦ]
  simp only [Label.stageData_stageGaugeTransform, Label.IsSmallOld.stageGaugeAverage]

end StageGaugeAction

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
      (hX.isActive.oldOrder_add_lt hk)) {Φ : t.Field → E} (hΦ : ∀ u x, Φ (a.act u x) = Φ x)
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
  refine a.integral_stageWeight_smul_eq hX hL 𝔫 (fun u x ↦ ?_) hint
  rw [a.apply_act (g := hX.operationPartialAverageCofactor hL 𝔫 k R s)
    (hX.isStageInvariant_operationPartialAverageCofactor hL 𝔫 H.toStageInvarianceSetting _ R s), hΦ]

/-- **The replacement in one component** (Core, the proof of `lem:r-decomposition`: "applying this
to `j = h, …, n - 1` in turn … we obtain `∫ f F Π^Θ_X = ∫ f F P_X`, and the same with a further
product of invariant factors"): `∫ Π^Θ_X • Φ = ∫ P_X • Φ` for every integrable function `Φ` of the
fields invariant under the groups `𝒢_j`, `h ≤ j < n`, of a small and old component `X`, given (ii)
for these groups and the hypotheses `RDecompositionSetting` of the component. -/
theorem integral_operationGaugeProduct_smul_eq [NeZero N] [ConnectedSpace G.carrier]
    {B₃ : ℝ} (H : hX.RDecompositionSetting hL 𝔫 R s B₃)
    (a : ∀ m (hm : P.oldOrder n + m < n), t.StageGaugeAction P.toOperationParams X
      (P.oldOrder n + m) hm) {Φ : t.Field → E}
    (hΦ : ∀ m hm u x, Φ ((a m hm).act u x) = Φ x) (hΦi : Integrable Φ t.measure) :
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
