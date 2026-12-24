module

public import CoreLean.WilsonLoop.Core.StageGaugeAction
public import CoreLean.WilsonLoop.Core.TermResample

@[expose] public section

/-!
# The decomposition of a term: `lem:r-decomposition`

For every term `τ_t` of a density of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) and every
set `𝒳` of small and old components of its label, the operation `𝐑` forms the term `τ_{t,𝒳}`,
the density of `τ_t` times `Π^Θ_X` for `X ∈ 𝒳` and `1 - P_X` for the small and old components
`X ∉ 𝒳` (`CoreTerm.rDecompositionTerm`).  `lem:r-decomposition` states that `τ_t` and
`∑_𝒳 τ_{t,𝒳}` have the same image under the map to the field `V_n`.

Its proof replaces, in each component, `Π^Θ_X` by `P_X` under the integral, which is
`CoreTerm.integral_operationGaugeProduct_smul_eq` (`Core/StageGaugeAction.lean`), also with a
further product of invariant factors of the other components; then the product over the small and
old components of `Π^Θ_X + (1 - P_X)`, expanded into the sum over `𝒳`, integrates `f F` to `∫ f F`.
This file proves it, in the form of the complex measures of the terms
(`CoreTerm.sum_complexIntegral_rDecompositionTerm`), with the image measures and the masses for the
positive terms as corollaries.

The first assertion of `lem:r-decomposition`, `θ̄_j, P_X ∈ [0, 1]` and their invariance under the
groups `𝒢_i`, is `Label.IsSmallOld.stageGaugeAverage_mem_Icc`,
`Label.IsSmallOld.operationAverageProduct_mem_Icc`,
`Label.IsSmallOld.isStageInvariant_stageGaugeAverage` and
`Label.IsSmallOld.isStageInvariant_operationAverageProduct` (`Core/StageGaugeGroups.lean`).

## Main definitions

* `CoreLean.WilsonLoop.Label.IsRDecompositionSetting`: the hypotheses of `lem:r-decomposition` on
  the small and old components of a label, `Label.IsSmallOld.RDecompositionSetting` in each:
  those of `thm:minimiser` on the localised sequences of the stages and of the box, a box `Λ_X`
  which does not wrap around the torus, and the measurability of the factor of the box.

## Main statements

* `CoreTerm.StageGaugeAction.operationGaugeFactor_act_of_ne`,
  `.operationAverageFactor_act_of_ne`: the factors of the other components are invariant under
  the groups of a component.
* `CoreTerm.integral_operationGaugeFactor_smul_eq`: `∫ Π^Θ_X • Φ = ∫ P_X • Φ` on the fields of a
  term, for every integrable `Φ` invariant under the groups of the component `X`.
* `CoreTerm.integral_prod_operationGaugeFactor_add_one_sub_smul`:
  `∫ ∏_{X ∈ S} (Π^Θ_X + (1 - P_X)) • Φ = ∫ Φ` for every set `S` of small and old components and
  every integrable `Φ` invariant under their groups.
* `CoreTerm.sum_complexIntegral_rDecompositionTerm`: **`lem:r-decomposition`**,
  `∑_𝒳 ∫ f d𝐓[τ_{t,𝒳}] = ∫ f d𝐓[τ_t]`; `CoreTerm.sum_complexMeasure_rDecompositionTerm`: the same
  for the complex measures; `CoreTerm.sum_toMeasure_rDecompositionTerm`,
  `CoreTerm.sum_mass_rDecompositionTerm`: the image measures and the masses of a positive term of
  finite mass.

## Implementation notes

* **The complex form.**  The Core states the lemma for the images of the measures; the operation
  `𝐑` is defined for complex measures, and `eq:r-integrals` is stated for the integrals of bounded
  Borel functions.  The main statement is for the integrals against the complex measures
  `𝐓[τ] = π_*(F τ)` (`ExpansionTerm.complexIntegral`) of every `f` for which `F · f(V_n)` is
  integrable, in particular every bounded strongly measurable `f` for an integrable `F`
  (`ExpansionTerm.integrable_smul_comp_toBlock`); the image measures follow for the positive terms.
* **The hypotheses.**  (ii) of `lem:stage-invariance` is the hypothesis
  `CoreTerm.IsStagesGaugeInvariant` (the action of `𝒢_j` on the fields of a term is not defined in
  Lean; deviation ledger #477, #518).  The hypotheses of `thm:minimiser` (#817), the box which does
  not wrap (#815, #481) and the measurability of the factor of the box (#629) are bundled in
  `Label.IsSmallOld.RDecompositionSetting`, in each component, and `Label.IsRDecompositionSetting`
  for all of them.  The invariance of the factors of the other components is proved
  (`Label.IsSmallOld.isStageInvariant_operationGaugeProduct_of_ne`, by locality).  What remains
  open is `lem:stage-invariance`(iii) (`Label.IsSmallOld.isStageInvariant_cascadeFunction_of_ge`,
  `.isStageInvariant_stageFactor_of_gt`, `.isStageInvariant_stageWeight_of_gt`,
  `Core/StageInvariance.lean`) and the invariance of `φ_Λ` under the groups of its own component
  (`Label.IsSmallOld.isStageInvariant_boxFluctuationFactor`, `Core/StageGaugeGroups.lean`): four
  named theorems with `sorry`.
* **`F` integrable**: the terms of the Core are finite measures.

## References

* Core, `lem:r-decomposition` and its proof, `def:r-operation`(i), (ii), `lem:stage-invariance`,
  `lem:r-integrals`, `eq:r-integrals`, `def:density`(iv).
-/

open MeasureTheory Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The hypotheses of `lem:r-decomposition` on the small and old components of a label** (Core):
`IsSmallOld.RDecompositionSetting` in every small and old component `X`, with the isometry `r X`
and the number `s` of its box, and one constant `B₃` of `thm:minimiser` (Core, l.5611): the
hypotheses of `thm:minimiser` on the stages and the box (deviation ledger #817), a box `Λ_X` which
does not wrap around the torus (#815, #481), and the measurability of the factor of the box
(#629). -/
def IsRDecompositionSetting (ℓ : Label C n) (P : ROperationParams) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (B₃ : ℝ) : Prop :=
  ∀ X (hX : ℓ.IsSmallOld P.toOperationParams X), hX.RDecompositionSetting hL 𝔫 (r X) s B₃

end Label

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)

/-! ### The factors of the other components -/

namespace StageGaugeAction

variable {t} {P : ROperationParams} (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  {X : Finset (C.pi n t.label.ord_le).Idx} {j : ℕ} {hj : j < n}
  (a : t.StageGaugeAction P.toOperationParams X j hj)

/-- **A product of the operation on the fields is invariant under the maps of `𝒢_j` if it is
invariant as a function of the data.** -/
theorem operationFactor_act
    (F : (Y : Finset (C.pi n t.label.ord_le).Idx) → t.label.IsSmallOld P.toOperationParams Y →
      (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
        Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ)
    {Y : Finset (C.pi n t.label.ord_le).Idx} {R : SignedPerm (Fin 4)} {s : ℝ}
    (hF : ∀ (hY : t.label.IsSmallOld P.toOperationParams Y) A,
      t.label.IsStageInvariant P.toOperationParams X j hj fun V ↦
        hY.operationProduct hL 𝔫 (F Y hY) R s V A)
    (u) (x : t.Field) :
    t.operationFactor P hL 𝔫 F Y R s (a.act u x) = t.operationFactor P hL 𝔫 F Y R s x := by
  by_cases hY : t.label.IsSmallOld P.toOperationParams Y
  · simp only [t.operationFactor_of_isSmallOld P hL 𝔫 F hY]
    exact a.labelFunction_act (hF hY) u x
  · simp only [t.operationFactor_of_not_isSmallOld P hL 𝔫 F hY, Pi.zero_apply]

/-- **`Π^Θ_Y` of a small and old component `Y ≠ X` is invariant under the maps of the groups
`𝒢_j` of `X`, for every `j < n`** (Core, the proof of `lem:r-decomposition`: "the groups of
different components acting on different bonds";
`Label.IsSmallOld.isStageInvariant_operationGaugeProduct_of_ne`). -/
theorem operationGaugeFactor_act_of_ne (hX : t.label.IsSmallOld P.toOperationParams X)
    {Y : Finset (C.pi n t.label.ord_le).Idx} (hXY : X ≠ Y)
    (R : SignedPerm (Fin 4)) (s : ℝ) (u) (x : t.Field) :
    t.operationGaugeFactor P hL 𝔫 Y R s (a.act u x) = t.operationGaugeFactor P hL 𝔫 Y R s x :=
  a.operationFactor_act hL 𝔫 (fun _ hY ↦ hY.stageWeight hL 𝔫)
    (fun hY A ↦ hX.isStageInvariant_operationGaugeProduct_of_ne hL 𝔫 hY hXY R s A) u x

/-- **`P_Y` of a small and old component `Y ≠ X` is invariant under the maps of the groups
`𝒢_j` of `X`, for every `j < n`** (Core, the proof of `lem:r-decomposition`;
`Label.IsSmallOld.isStageInvariant_operationAverageProduct_of_ne`). -/
theorem operationAverageFactor_act_of_ne (hX : t.label.IsSmallOld P.toOperationParams X)
    {Y : Finset (C.pi n t.label.ord_le).Idx} (hXY : X ≠ Y)
    (R : SignedPerm (Fin 4)) (s : ℝ) (u) (x : t.Field) :
    t.operationAverageFactor P hL 𝔫 Y R s (a.act u x) = t.operationAverageFactor P hL 𝔫 Y R s x :=
  a.operationFactor_act hL 𝔫 (fun _ hY ↦ hY.stageGaugeAverage hL 𝔫)
    (fun hY A ↦ hX.isStageInvariant_operationAverageProduct_of_ne hL 𝔫 hY hXY R s A) u x

end StageGaugeAction

/-! ### The replacement in one component, on the fields of a term -/

section Component

variable (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  {X : Finset (C.pi n t.label.ord_le).Idx} {R : SignedPerm (Fin 4)} {s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : t.Field → E}

/-- `Π^Θ_X • Φ` is integrable for an integrable `Φ`: `Π^Θ_X` is bounded
(`bddAbove_range_operationGaugeFactor`). -/
theorem integrable_operationGaugeFactor_smul (hΦ : Integrable Φ t.measure) :
    Integrable (fun x ↦ t.operationGaugeFactor P hL 𝔫 X R s x • Φ x) t.measure :=
  hΦ.smul_of_nonneg_of_bddAbove (t.measurable_operationGaugeFactor P hL 𝔫).aestronglyMeasurable
    (t.operationGaugeFactor_nonneg P hL 𝔫) (t.bddAbove_range_operationGaugeFactor P hL 𝔫)

/-- `P_X • Φ` is integrable for an integrable `Φ`: `P_X ∈ [0, 1]`. -/
theorem integrable_operationAverageFactor_smul (hΦ : Integrable Φ t.measure) :
    Integrable (fun x ↦ t.operationAverageFactor P hL 𝔫 X R s x • Φ x) t.measure :=
  hΦ.smul_of_mem_Icc (t.measurable_operationAverageFactor P hL 𝔫).aestronglyMeasurable
    (.of_forall (t.operationAverageFactor_mem_Icc P hL 𝔫))

/-- `(1 - P_X) • Φ` is integrable for an integrable `Φ`. -/
theorem integrable_one_sub_operationAverageFactor_smul (hΦ : Integrable Φ t.measure) :
    Integrable (fun x ↦ (1 - t.operationAverageFactor P hL 𝔫 X R s x) • Φ x) t.measure := by
  simp only [sub_smul, one_smul]
  exact hΦ.sub (t.integrable_operationAverageFactor_smul P hL 𝔫 hΦ)

/-- **The replacement in one component, on the fields of a term** (Core, the proof of
`lem:r-decomposition`): `∫ Π^Θ_X • Φ = ∫ P_X • Φ` for every integrable function `Φ` of the fields
invariant under the maps `a` of the groups `𝒢_j`, `h ≤ j < n`, of a small and old component `X`,
under the hypotheses `RDecompositionSetting` of the component;
`integral_operationGaugeProduct_smul_eq` for the factors on the fields
(`operationGaugeFactor_eq`, `operationAverageFactor_eq`). -/
theorem integral_operationGaugeFactor_smul_eq [NeZero N] [ConnectedSpace G.carrier]
    (hX : t.label.IsSmallOld P.toOperationParams X) {B₃ : ℝ}
    (H : hX.RDecompositionSetting hL 𝔫 R s B₃)
    (a : ∀ m (hm : P.oldOrder n + m < n), t.StageGaugeAction P.toOperationParams X
      (P.oldOrder n + m) hm)
    (hΦ : ∀ m hm u x, Φ ((a m hm).act u x) = Φ x) (hΦi : Integrable Φ t.measure) :
    ∫ x, t.operationGaugeFactor P hL 𝔫 X R s x • Φ x ∂t.measure =
      ∫ x, t.operationAverageFactor P hL 𝔫 X R s x • Φ x ∂t.measure := by
  simp only [t.operationGaugeFactor_eq P hL 𝔫 hX H.isBoxMeasurable,
    t.operationAverageFactor_eq P hL 𝔫 hX H.isBoxMeasurable]
  exact t.integral_operationGaugeProduct_smul_eq hX hL 𝔫 H a hΦ hΦi

end Component

/-! ### The replacement in all the components -/

variable (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **`∏_{X ∈ S} (Π^Θ_X + (1 - P_X))` is bounded** on the fields of a term. -/
theorem bddAbove_range_prod_operationGaugeFactor_add_one_sub
    (S : Finset (Finset (C.pi n t.label.ord_le).Idx)) :
    BddAbove (Set.range fun x ↦ ∏ X ∈ S, (t.operationGaugeFactor P hL 𝔫 X (r X) s x +
      (1 - t.operationAverageFactor P hL 𝔫 X (r X) s x))) := by
  choose c hc using fun X ↦
    t.bddAbove_range_operationGaugeFactor P hL 𝔫 (X := X) (R := r X) (s := s)
  refine ⟨∏ X ∈ S, (c X + 1), Set.forall_mem_range.2 fun x ↦ prod_le_prod₀
    (fun X _ ↦ add_nonneg (t.operationGaugeFactor_nonneg P hL 𝔫 x)
      (t.one_sub_operationAverageFactor_mem_Icc P hL 𝔫 x).1)
    fun X _ ↦ add_le_add (hc X (Set.mem_range_self x))
      (t.one_sub_operationAverageFactor_mem_Icc P hL 𝔫 x).2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∏_{X ∈ S} (Π^Θ_X + (1 - P_X)) • Φ` is integrable for an integrable `Φ`. -/
theorem integrable_prod_operationGaugeFactor_add_one_sub_smul
    (S : Finset (Finset (C.pi n t.label.ord_le).Idx)) {Φ : t.Field → E}
    (hΦ : Integrable Φ t.measure) :
    Integrable (fun x ↦ (∏ X ∈ S, (t.operationGaugeFactor P hL 𝔫 X (r X) s x +
      (1 - t.operationAverageFactor P hL 𝔫 X (r X) s x))) • Φ x) t.measure :=
  hΦ.smul_of_nonneg_of_bddAbove (Finset.measurable_fun_prod _ fun _ _ ↦
      (t.measurable_operationGaugeFactor P hL 𝔫).add
        (measurable_const.sub (t.measurable_operationAverageFactor P hL 𝔫))).aestronglyMeasurable
    (fun x ↦ prod_nonneg fun _ _ ↦ add_nonneg (t.operationGaugeFactor_nonneg P hL 𝔫 x)
      (t.one_sub_operationAverageFactor_mem_Icc P hL 𝔫 x).1)
    (t.bddAbove_range_prod_operationGaugeFactor_add_one_sub P hL 𝔫 r s S)

/-- **The replacement in all the components** (Core, the proof of `lem:r-decomposition`: "the
product over the small and old components of `Π^Θ_X + (1 - P_X)`, expanded into the sum over `𝒳`,
integrates `f F` to `∫ f F`"): `∫ ∏_{X ∈ S} (Π^Θ_X + (1 - P_X)) • Φ = ∫ Φ` for every set `S` of
small and old components and every integrable function `Φ` of the fields invariant under the maps
`a` of their groups.  By induction on `S`: in a component `X`, `Π^Θ_X` is replaced by `P_X`
(`integral_operationGaugeProduct_smul_eq`), the factors of the other components being invariant
under the groups of `X` (`StageGaugeAction.operationGaugeFactor_act_of_ne`), and
`P_X + (1 - P_X) = 1`. -/
theorem integral_prod_operationGaugeFactor_add_one_sub_smul [NeZero N]
    [ConnectedSpace G.carrier] {B₃ : ℝ} (hset : t.label.IsRDecompositionSetting P hL 𝔫 r s B₃)
    (a : ∀ X (_ : t.label.IsSmallOld P.toOperationParams X) m (hm : P.oldOrder n + m < n),
      t.StageGaugeAction P.toOperationParams X (P.oldOrder n + m) hm)
    {Φ : t.Field → E} (hΦ : ∀ X hX m hm u x, Φ ((a X hX m hm).act u x) = Φ x)
    (hΦi : Integrable Φ t.measure) {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (hS : S ⊆ t.smallOldComponents P) :
    ∫ x, (∏ X ∈ S, (t.operationGaugeFactor P hL 𝔫 X (r X) s x +
      (1 - t.operationAverageFactor P hL 𝔫 X (r X) s x))) • Φ x ∂t.measure =
      ∫ x, Φ x ∂t.measure := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert X S hXS ih =>
    have hX : t.label.IsSmallOld P.toOperationParams X :=
      Label.mem_smallOldComponents.1 (hS (mem_insert_self X S))
    have hS' : S ⊆ t.smallOldComponents P := (subset_insert X S).trans hS
    set Ψ : t.Field → E := fun x ↦ (∏ Y ∈ S, (t.operationGaugeFactor P hL 𝔫 Y (r Y) s x +
      (1 - t.operationAverageFactor P hL 𝔫 Y (r Y) s x))) • Φ x with hΨ
    have hΨi : Integrable Ψ t.measure :=
      t.integrable_prod_operationGaugeFactor_add_one_sub_smul P hL 𝔫 r s S hΦi
    -- `Ψ` is invariant under the groups of `X`: the factors of `S ∌ X` and `Φ` are
    have hΨ_act : ∀ m hm u x, Ψ ((a X hX m hm).act u x) = Ψ x := fun m hm u x ↦ by
      have hne : ∀ Y ∈ S, X ≠ Y := fun Y hY hXY ↦ hXS (hXY ▸ hY)
      simp only [hΨ, hΦ]
      congr 1
      refine prod_congr rfl fun Y hY ↦ ?_
      rw [(a X hX m hm).operationGaugeFactor_act_of_ne hL 𝔫 hX (hne Y hY),
        (a X hX m hm).operationAverageFactor_act_of_ne hL 𝔫 hX (hne Y hY)]
    calc ∫ x, (∏ Y ∈ insert X S, (t.operationGaugeFactor P hL 𝔫 Y (r Y) s x +
          (1 - t.operationAverageFactor P hL 𝔫 Y (r Y) s x))) • Φ x ∂t.measure
        = ∫ x, t.operationGaugeFactor P hL 𝔫 X (r X) s x • Ψ x +
            (1 - t.operationAverageFactor P hL 𝔫 X (r X) s x) • Ψ x ∂t.measure := by
          simp only [prod_insert hXS, hΨ, mul_smul, add_smul]
      _ = ∫ x, t.operationAverageFactor P hL 𝔫 X (r X) s x • Ψ x ∂t.measure +
          ∫ x, (1 - t.operationAverageFactor P hL 𝔫 X (r X) s x) • Ψ x ∂t.measure := by
          rw [integral_add (t.integrable_operationGaugeFactor_smul P hL 𝔫 hΨi)
            (t.integrable_one_sub_operationAverageFactor_smul P hL 𝔫 hΨi),
            t.integral_operationGaugeFactor_smul_eq P hL 𝔫 hX (hset X hX) (a X hX) hΨ_act hΨi]
      _ = ∫ x, Ψ x ∂t.measure := by
          rw [← integral_add (t.integrable_operationAverageFactor_smul P hL 𝔫 hΨi)
            (t.integrable_one_sub_operationAverageFactor_smul P hL 𝔫 hΨi)]
          simp only [← add_smul, add_sub_cancel, one_smul]
      _ = ∫ x, Φ x ∂t.measure := ih hS'

/-! ### `lem:r-decomposition` -/

/-- **The integral against the complex measure of `τ_{t,𝒳}`** is that of its factor times `F f`
against `τ_t`. -/
theorem complexIntegral_rDecompositionTerm (𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : GField G (C.cellNum n) → E) :
    (t.rDecompositionTerm P hL 𝔫 r s 𝒳).complexIntegral f =
      ∫ x, t.rDecompositionWeight P hL 𝔫 r s 𝒳 x • (t.integrand x • f (t.toBlock x))
        ∂t.measure := by
  change ∫ x : t.Field, (t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s 𝒳 x : ℂ)) •
    f (t.toBlock x) ∂t.measure = _
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_comm, mul_smul, Complex.coe_smul]


/-- **`lem:r-decomposition`** (Core): the terms `τ_{t,𝒳}`, `𝒳` running over the sets of small and
old components of the label of `τ_t`, sum to `τ_t` under the map to the field `V_n`, in the form of
the integrals against their complex measures: `∑_𝒳 ∫ f d𝐓[τ_{t,𝒳}] = ∫ f d𝐓[τ_t]` for every `f`
for which `F · f(V_n)` is integrable (every bounded strongly measurable `f` for an integrable `F`,
`ExpansionTerm.integrable_smul_comp_toBlock`).

The hypotheses: (ii) of `lem:stage-invariance` (`IsStagesGaugeInvariant`) and those of
`Label.IsRDecompositionSetting`, at every isometry `r` and every number `s`.  The invariance of the
factors of a component under the groups of another is proved
(`Label.IsSmallOld.isStageInvariant_operationGaugeProduct_of_ne`); the statement rests on four
theorems which are not yet proved: `lem:stage-invariance`(iii) (three, in
`Core/StageInvariance.lean`) and the invariance of `φ_Λ` under the groups of its own component
(`Label.IsSmallOld.isStageInvariant_boxFluctuationFactor`). -/
theorem sum_complexIntegral_rDecompositionTerm [NeZero N] [ConnectedSpace G.carrier] {B₃ : ℝ}
    (hset : t.label.IsRDecompositionSetting P hL 𝔫 r s B₃) (hG : t.IsStagesGaugeInvariant P)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : GField G (C.cellNum n) → E}
    (hFf : Integrable (fun x ↦ t.integrand x • f (t.toBlock x)) t.measure) :
    ∑ 𝒳 ∈ (t.smallOldComponents P).powerset,
      (t.rDecompositionTerm P hL 𝔫 r s 𝒳).complexIntegral f = t.complexIntegral f := by
  rw [sum_congr rfl fun 𝒳 _ ↦ t.complexIntegral_rDecompositionTerm P hL 𝔫 r s 𝒳 f,
    ← integral_finsetSum _ fun 𝒳 _ ↦ t.integrable_rDecompositionWeight_smul P hL 𝔫 r s 𝒳 hFf,
    ExpansionTerm.complexIntegral,
    ← t.integral_prod_operationGaugeFactor_add_one_sub_smul P hL 𝔫 r s hset
      (fun X hX m hm ↦ (hG X hX m hm).some)
      (fun X hX m hm ↦ (hG X hX m hm).some.integrand_smul_toBlock_act f) hFf subset_rfl]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [← sum_smul, t.sum_rDecompositionWeight P hL 𝔫 r s x]

/-- **`lem:r-decomposition` for the complex measures** (Core): `∑_𝒳 𝐓[τ_{t,𝒳}] = 𝐓[τ_t]`, for an
integrable density `F` (`sum_complexIntegral_rDecompositionTerm` at the indicators). -/
theorem sum_complexMeasure_rDecompositionTerm [NeZero N] [ConnectedSpace G.carrier] {B₃ : ℝ}
    (hset : t.label.IsRDecompositionSetting P hL 𝔫 r s B₃) (hG : t.IsStagesGaugeInvariant P)
    (hF : Integrable t.integrand t.measure) :
    ∑ 𝒳 ∈ (t.smallOldComponents P).powerset, (t.rDecompositionTerm P hL 𝔫 r s 𝒳).complexMeasure =
      t.complexMeasure := by
  ext A hA
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [← t.complexIntegral_indicator hF hA, sum_congr rfl fun 𝒳 _ ↦
    ((t.rDecompositionTerm P hL 𝔫 r s 𝒳).complexIntegral_indicator
      (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s 𝒳 hF) hA).symm]
  refine t.sum_complexIntegral_rDecompositionTerm P hL 𝔫 r s hset hG
    (t.integrable_smul_comp_toBlock hF (measurable_const.indicator hA).stronglyMeasurable
      (c := 1) fun W ↦ ?_)
  by_cases hW : W ∈ A <;> simp [hW]

/-- **`lem:r-decomposition`** (Core), the Core's image-measure form, for a positive term `τ_t` of
finite mass: the measures `τ_t` and `∑_𝒳 τ_{t,𝒳}` have the same image under the map to the field
`V_n`.  For every term it is `sum_complexMeasure_rDecompositionTerm`. -/
theorem sum_toMeasure_rDecompositionTerm [NeZero N] [ConnectedSpace G.carrier] {B₃ : ℝ}
    (hset : t.label.IsRDecompositionSetting P hL 𝔫 r s B₃) (hG : t.IsStagesGaugeInvariant P)
    (ht : t.IsPositive) (hm : t.mass ≠ ∞) :
    ∑ 𝒳 ∈ (t.smallOldComponents P).powerset, (t.rDecompositionTerm P hL 𝔫 r s 𝒳).toMeasure =
      t.toMeasure := by
  have hF : Integrable t.integrand t.measure := ht.integrable_iff.2 hm
  have hτ : ∀ 𝒳, (t.rDecompositionTerm P hL 𝔫 r s 𝒳).IsPositive :=
    fun 𝒳 ↦ t.isPositive_rDecompositionTerm P hL 𝔫 r s 𝒳 ht
  have hτm : ∀ 𝒳, (t.rDecompositionTerm P hL 𝔫 r s 𝒳).mass ≠ ∞ := fun 𝒳 ↦
    (hτ 𝒳).integrable_iff.1 (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s 𝒳 hF)
  have := t.isFiniteMeasure_toMeasure hm
  have (𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)) :=
    (t.rDecompositionTerm P hL 𝔫 r s 𝒳).isFiniteMeasure_toMeasure (hτm 𝒳)
  ext A hA
  have key := congrArg (· A) (t.sum_complexMeasure_rDecompositionTerm P hL 𝔫 r s hset hG hF)
  simp only [FunLike.coe_sum, Finset.sum_apply, (hτ _).complexMeasure_apply (hτm _) hA,
    ht.complexMeasure_apply hm hA, ← Complex.ofReal_sum, Complex.ofReal_inj, Measure.real] at key
  rw [FunLike.coe_sum, Finset.sum_apply, ← ENNReal.toReal_eq_toReal_iff'
    (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top _ A) (measure_ne_top _ A),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ A, key]

/-- **The masses** (Core, `lem:r-decomposition` at `f = 1`, which the proof of `lem:r-integrals`
uses for the total mass of `𝐑ϱ`): for a positive term `τ_t` of finite mass,
`∑_𝒳 mass τ_{t,𝒳} = mass τ_t`. -/
theorem sum_mass_rDecompositionTerm [NeZero N] [ConnectedSpace G.carrier] {B₃ : ℝ}
    (hset : t.label.IsRDecompositionSetting P hL 𝔫 r s B₃) (hG : t.IsStagesGaugeInvariant P)
    (ht : t.IsPositive) (hm : t.mass ≠ ∞) :
    ∑ 𝒳 ∈ (t.smallOldComponents P).powerset, (t.rDecompositionTerm P hL 𝔫 r s 𝒳).mass =
      t.mass := by
  have := congrArg (· Set.univ) (t.sum_toMeasure_rDecompositionTerm P hL 𝔫 r s hset hG ht hm)
  simpa only [FunLike.coe_sum, Finset.sum_apply, ExpansionTerm.toMeasure_apply_univ] using this

end CoreTerm

end WilsonLoop

end CoreLean
