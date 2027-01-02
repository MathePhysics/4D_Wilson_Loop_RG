module

public import CoreLean.WilsonLoop.Proof.LatticeRecord
public import CoreLean.WilsonLoop.Proof.RetainedOperationFactors
public import CoreLean.WilsonLoop.Proof.RunNumbers
import CoreLean.WilsonLoop.Core.FreshRIntegrals
import CoreLean.WilsonLoop.Proof.FreshKernel

/-!
# The law of the retained state after an operation — Core `thm:r-operation`, `lem:r-term`

Core `lem:r-term` gives the integrals of the functions of the new field `V_n` against a part of the
operation `𝐑`.  This file gives the integrals of the functions of the old field of the term and of
the new field `V_n`, and applies them to the retained state (`CoreTerm.retainedState`): the block
field, the live data and the outer variables on the outer bonds.

* **The part which keeps the old fields** (`CoreTerm.rOperationCoreTerm`).  It reads the old field
  at the base point (`CoreTerm.rOperationBase`), and every bounded function of the base point and of
  `V_n` is integrated as in `eq:r-term`.
* **The part with the first class integrated out** (`ROperationData.rCoreTerm`).  Here the old
  fields over a field of the new term are integrated over, so the formula holds for the functions
  which are the same at all of them.  The retained state after the operation is such a function for
  a term with lattice records (`ROperationData.operationState_oldPoint`).

So the two parts have the same law of the retained state, and this law is the image of that of the
old term under one kernel, `Label.operationKernel`.  Of the term it reads the label only.  It also
depends on the part (the orientations and the choice of the components) and on the numbers of the
operation: its parameters, the numbers of the stages with the couplings, and the smallness of the
boxes.

## Main definitions

* `Label.operationKernel`: the average of a function of the new retained state over the new field
  `V_n`, with all the factors of `eq:r-term`, as a function of the old retained state.

## Main statements

* `Label.integral_rComponentsTerm_base`, `Label.integral_rComponentsTerm_toList_base`: `eq:r-term`
  for the functions of the field of the term and of the new field `V_n`.
* `CoreTerm.integral_rOperationCoreTerm_base`, `CoreTerm.integral_retainedState_rOperationCoreTerm`:
  the same for the part which keeps the old fields, and for its retained state.
* `ROperationData.IsConstruction.integral_rIntegrand_smul_of_oldPoint`,
  `ROperationData.IsConstruction.integral_retainedState_rCoreTerm`: the same for the part with the
  first class integrated out.
* `ROperationData.IsConstruction.integral_retainedState_rCoreTerm_eq`,
  `ROperationData.IsConstruction.integral_weighted_retainedState_rCoreTerm_eq`: the two parts have
  the same law of the retained state.
* `Label.measurable_operationKernel`, `Label.exists_norm_operationKernel_le`: the kernel takes
  bounded measurable functions to bounded measurable functions.
* `CoreTerm.integral_retainedState_rOperationCoreTerm_eq_operationKernel`,
  `ROperationData.IsConstruction.integral_retainedState_rCoreTerm_eq_operationKernel`: the laws of
  the two parts through the kernel.
* `RunData.HasCoreNumbers.isBoxMeasurable`: for the numbers of a run the factors of the boxes are
  Borel, as the kernel form asks.

## References

* Core, `def:r-operation`, `lem:box-slice`, `lem:r-term`, `eq:r-term`, `lem:r-integrals` and the
  text after it, `thm:r-operation`(i), (iii), (iv), (v), `def:label`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace CoreLean.WilsonLoop

universe u

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The field of the term and the new field in a part of the operation -/

namespace Label

variable {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A weight of a part keeps the bound of a function. -/
private theorem norm_ofReal_smul_le {w c : ℝ} (hw : |w| ≤ 1) {e : E} (he : ‖e‖ ≤ c) :
    ‖(w : ℂ) • e‖ ≤ c := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans he

/-- **The integrals against the laws of the boxes of `insert X 𝒳`** (Core `lem:r-term`,
`eq:r-term`), with the weights of the two classes: those of the box of `X` inside those of the
boxes of `𝒳`. -/
theorem integral_componentsWeight_smul_boxResampleKernelProd_insert
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∉ 𝒳)
    (h𝒳 : ∀ Y ∈ insert X 𝒳, ℓ.IsSmallOld P.toOperationParams Y)
    {f : GField G (C.cellNum n) → E} (hf : StronglyMeasurable f) {c : ℝ} (hfc : ∀ W, ‖f W‖ ≤ c)
    (V : GField G (C.cellNum n)) :
    ∫ W, (ℓ.componentsWeight (insert X 𝒳) 𝒳₁ 𝔫.toHistoryTests W : ℂ) • f W
        ∂ℓ.boxResampleKernelProd P 𝔫 r s (insert X 𝒳) 𝒳₁ h𝒳 V =
      ∫ W, (ℓ.componentsWeight 𝒳 𝒳₁ 𝔫.toHistoryTests W : ℂ) •
          ∫ v, (ℓ.componentWeight X 𝔫.toHistoryTests (decide (X ∈ 𝒳₁))
              (GField.glue (ℓ.treatedBoxBonds P X) v W) : ℂ) •
            f (GField.glue (ℓ.treatedBoxBonds P X) v W)
            ∂ℓ.boxKernelAt P X 𝔫 (r X) s (decide (X ∈ 𝒳₁)) W
        ∂ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ (fun Y hY ↦ h𝒳 Y (mem_insert_of_mem hY)) V := by
  have hW : StronglyMeasurable fun W ↦
      (ℓ.componentsWeight (insert X 𝒳) 𝒳₁ 𝔫.toHistoryTests W : ℂ) • f W :=
    (Complex.measurable_ofReal.comp
      (ℓ.measurable_componentsWeight _ _ _)).stronglyMeasurable.smul hf
  rw [boxResampleKernelProd_insert _ _ _ _ _ _ hX,
    GField.integral_comp_resampleKernel _ _ _ hW (.of_bound hW.aestronglyMeasurable c
      (.of_forall fun W ↦ norm_ofReal_smul_le (ℓ.abs_componentsWeight_le_one _ _ _ W) (hfc W)))]
  refine integral_congr_ae (.of_forall fun W ↦ ?_)
  dsimp only
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  rw [componentsWeight_insert _ _ _ hX, componentsWeight_glue_treatedBoxBonds 𝒳₁ _
    (h𝒳 X (mem_insert_self _ _)) (fun Y hY ↦ h𝒳 Y (mem_insert_of_mem hY)) hX,
    Complex.ofReal_mul, mul_smul, smul_comm]

/-- **A part of `Π_{X ∈ 𝒳} 𝐑_X` on a term integrates a bounded function of the field of the term and
of the new field `V_n` as in `eq:r-term`** (Core `lem:r-term`), for a duplicate-free order `l` of a
set of small and old components and a term with an integrable integrand: the field of the term is
read at the projection `rComponentsTermBase`, and all the boxes are resampled at once with the laws
read at the old field.  For a function of `V_n` only this is
`Label.complexIntegral_rComponentsTerm`. -/
theorem integral_rComponentsTerm_base {l : List (Finset (C.pi n ℓ.ord_le).Idx)} (hl : l.Nodup)
    (hX : ∀ X ∈ l, ℓ.IsSmallOld P.toOperationParams X)
    (t : ExpansionTerm.{u} (GField G (C.cellNum n))) (hF : Integrable t.integrand t.measure)
    {h : t.Field → GField G (C.cellNum n) → E} (hh : StronglyMeasurable (Function.uncurry h))
    (hhc : ∃ c, ∀ x W, ‖h x W‖ ≤ c) :
    ∫ x, (ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).integrand x •
        h (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ t x) ((ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).toBlock x)
        ∂(ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t).measure =
      ∫ x, t.integrand x •
        ∫ W, (ℓ.componentsWeight l.toFinset 𝒳₁ 𝔫.toHistoryTests W : ℂ) • h x W
          ∂ℓ.boxResampleKernelProd P 𝔫 r s l.toFinset 𝒳₁
            (fun X hX' ↦ hX X (List.mem_toFinset.1 hX')) (t.toBlock x) ∂t.measure := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  induction l generalizing h with
  | nil =>
    simp only [List.toFinset_nil, boxResampleKernelProd_empty, componentsWeight_empty,
      Kernel.id_apply, Complex.ofReal_one, one_smul]
    refine integral_congr_ae (.of_forall fun x ↦ congrArg (t.integrand x • ·) ?_)
    exact (integral_dirac' (h x) _ (hh.comp_measurable measurable_prodMk_left)).symm
  | cons X l ih =>
    obtain ⟨c, hhc⟩ := hhc
    have hXl := (List.nodup_cons.1 hl).1
    have hX' : ∀ Y ∈ l, ℓ.IsSmallOld P.toOperationParams Y :=
      fun Y hY ↦ hX Y (List.mem_cons_of_mem X hY)
    set T := ℓ.rComponentsTerm P 𝔫 r s l 𝒳₁ t
    set B := ℓ.treatedBoxBonds P X
    set κ := ℓ.boxKernelAt P X 𝔫 (r X) s (decide (X ∈ 𝒳₁))
    set w := ℓ.componentWeight X 𝔫.toHistoryTests (decide (X ∈ 𝒳₁))
    have hw : Measurable w := ℓ.measurable_componentWeight X 𝔫.toHistoryTests _
    have hw₁ : ∀ W, |w W| ≤ 1 := ℓ.abs_componentWeight_le_one X 𝔫.toHistoryTests _
    -- the average over the values on the box of `X`
    let h' : t.Field → GField G (C.cellNum n) → E := fun x V ↦
      ∫ v, (w (GField.glue B v V) : ℂ) • h x (GField.glue B v V) ∂κ V
    have hh' : StronglyMeasurable (Function.uncurry h') := by
      have hglue : Measurable fun p : (t.Field × GField G (C.cellNum n)) × (B → G.carrier) ↦
          GField.glue B p.2 p.1.2 :=
        GField.measurable_glue_swap.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact StronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)
        (f := fun p : (t.Field × GField G (C.cellNum n)) × (B → G.carrier) ↦
          (w (GField.glue B p.2 p.1.2) : ℂ) • h p.1.1 (GField.glue B p.2 p.1.2))
        ((Complex.measurable_ofReal.comp (hw.comp hglue)).stronglyMeasurable.smul
          (hh.comp_measurable ((measurable_fst.comp measurable_fst).prodMk hglue)))
    have hhc' (x V) : ‖h' x V‖ ≤ max c 0 * κ.bound.toReal :=
      GField.norm_integral_glue_le κ (f := fun W ↦ (w W : ℂ) • h x W)
        (fun W ↦ norm_ofReal_smul_le (hw₁ W) (hhc x W)) V
    have hT : Integrable T.integrand T.measure := integrable_integrand_rComponentsTerm t hF
    have hbase := measurable_rComponentsTermBase (ℓ := ℓ) (P := P) (𝔫 := 𝔫) (r := r) (s := s) 𝒳₁ t l
    have hglue : Measurable fun p : T.Field × (B → G.carrier) ↦
        GField.glue B p.2 (T.toBlock p.1) := (T.resample B κ).measurable_toBlock
    have hint : Integrable (fun p : T.Field × (B → G.carrier) ↦
        T.integrand p.1 • (w (GField.glue B p.2 (T.toBlock p.1)) : ℂ) •
          h (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ t p.1) (GField.glue B p.2 (T.toBlock p.1)))
        (T.measure ⊗ₘ κ.comap T.toBlock T.measurable_toBlock) :=
      Integrable.smul_bdd (C := c) hT.comp_fst_compProd
        ((Complex.measurable_ofReal.comp (hw.comp hglue)).stronglyMeasurable.smul
          (hh.comp_measurable ((hbase.comp measurable_fst).prodMk hglue))).aestronglyMeasurable
        (.of_forall fun p ↦ norm_ofReal_smul_le (hw₁ _) (hhc _ _))
    calc _ = ∫ p, T.integrand p.1 • (w (GField.glue B p.2 (T.toBlock p.1)) : ℂ) •
          h (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ t p.1) (GField.glue B p.2 (T.toBlock p.1))
          ∂(T.measure ⊗ₘ κ.comap T.toBlock T.measurable_toBlock) :=
        integral_congr_ae (.of_forall fun p ↦ mul_smul _ _ _)
      _ = ∫ x, T.integrand x • h' (ℓ.rComponentsTermBase P 𝔫 r s l 𝒳₁ t x) (T.toBlock x)
          ∂T.measure := by
        rw [Measure.integral_compProd hint]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [Kernel.comap_apply]
        exact integral_smul _ _
      _ = _ := by
        rw [ih hl.of_cons hX' hh' ⟨_, hhc'⟩]
        refine integral_congr_ae (.of_forall fun x ↦ congrArg (t.integrand x • ·) ?_)
        simp only [List.toFinset_cons]
        exact (integral_componentsWeight_smul_boxResampleKernelProd_insert (by simpa using hXl) _
          (hh.comp_measurable measurable_prodMk_left) (hhc x) _).symm

/-- **A part of `Π_{X ∈ 𝒳} 𝐑_X` on a term, for the order `𝒳.toList`, integrates a bounded function
of the field of the term and of the new field `V_n` as in `eq:r-term`** (Core `lem:r-term`), the
order of `CoreTerm.rOperationTerm`. -/
theorem integral_rComponentsTerm_toList_base (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (h𝒳 : ∀ X ∈ 𝒳, ℓ.IsSmallOld P.toOperationParams X)
    (t : ExpansionTerm.{u} (GField G (C.cellNum n))) (hF : Integrable t.integrand t.measure)
    {h : t.Field → GField G (C.cellNum n) → E} (hh : StronglyMeasurable (Function.uncurry h))
    (hhc : ∃ c, ∀ x W, ‖h x W‖ ≤ c) :
    ∫ x, (ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).integrand x •
        h (ℓ.rComponentsTermBase P 𝔫 r s 𝒳.toList 𝒳₁ t x)
          ((ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).toBlock x)
        ∂(ℓ.rComponentsTerm P 𝔫 r s 𝒳.toList 𝒳₁ t).measure =
      ∫ x, t.integrand x • ∫ W, (ℓ.componentsWeight 𝒳 𝒳₁ 𝔫.toHistoryTests W : ℂ) • h x W
        ∂ℓ.boxResampleKernelProd P 𝔫 r s 𝒳 𝒳₁ h𝒳 (t.toBlock x) ∂t.measure := by
  simpa only [toList_toFinset] using integral_rComponentsTerm_base 𝒳.nodup_toList
    (fun X hX ↦ h𝒳 X (mem_toList.1 hX)) t hF hh hhc

end Label

/-! ### The part which keeps the old fields -/

namespace CoreTerm

variable [NeZero N] {t : CoreTerm C G n} {P : ROperationParams} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {ρ : t.label.RChoice}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The part of `𝐑` which keeps the old fields integrates a bounded function of the old field and
of the new field `V_n` as in `eq:r-term`** (Core `def:r-operation`, `lem:r-term`,
`thm:r-operation`(i)), for a term with an integrable integrand and a choice which treats small and
old components.  The old field is read at the base point (`rOperationBase`). -/
theorem integral_rOperationCoreTerm_base (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hF : Integrable t.integrand t.measure) (𝔱 : TransportRule G C.toScales)
    {h : t.Field → GField G (C.cellNum n) → E} (hh : StronglyMeasurable (Function.uncurry h))
    (hhc : ∃ k, ∀ x W, ‖h x W‖ ≤ k) :
    ∫ x, (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).integrand x •
        h (t.rOperationBase P hL 𝔫 r s ρ x) ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).toBlock x)
        ∂(t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).measure =
      ∫ x, (t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) • h x W
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x) ∂t.measure :=
  Label.integral_rComponentsTerm_toList_base ρ.treated hρ
    (t.rDecompositionTerm P hL 𝔫 r s ρ.treatable ρ.treated).toExpansionTerm
    (t.integrable_integrand_rDecompositionTerm P hL 𝔫 r s ρ.treatable ρ.treated hF) hh hhc

omit [CompactSpace G.carrier] [NeZero N] [NormedSpace ℂ E] in
/-- The retained state after the operation, as a function of the old field and of `V_n`, composed
with a strongly measurable function (Core `thm:r-operation`(i), (v)). -/
private theorem stronglyMeasurable_comp_operationState (t : CoreTerm C G n) (ρ : t.label.RChoice)
    (hLR : 27 < C.L * C.R n)
    {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → E}
    (hg : StronglyMeasurable g) :
    StronglyMeasurable (Function.uncurry fun (x : t.Field) (W : GField G (C.cellNum n)) ↦
      g (ρ.operationState hLR (t.retainedState x) W)) :=
  hg.comp_measurable ((ρ.measurable_operationState hLR).comp
    ((t.measurable_retainedState.comp measurable_fst).prodMk measurable_snd))

/-- **The law of the retained state of the part of `𝐑` which keeps the old fields** (Core
`def:r-operation`, `lem:r-term`, `thm:r-operation`(i), (v)), for a term with an integrable integrand
and a separated label, and a choice which treats small and old components. -/
theorem integral_retainedState_rOperationCoreTerm (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hsep : t.label.Separated) (hF : Integrable t.integrand t.measure)
    (𝔱 : TransportRule G C.toScales)
    {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → E}
    (hg : StronglyMeasurable g) (hgb : ∃ k, ∀ σ, ‖g σ‖ ≤ k) :
    ∫ x, (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).integrand x •
        g ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).retainedState x)
        ∂(t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).measure =
      ∫ x, (t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) •
            g (ρ.operationState (C.lt_L_mul_R_of_le_L hL n) (t.retainedState x) W)
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x)
        ∂t.measure := by
  obtain ⟨k, hk⟩ := hgb
  simp only [t.retainedState_rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ hsep]
  exact integral_rOperationCoreTerm_base hρ hF 𝔱
    (h := fun x W ↦ g (ρ.operationState (C.lt_L_mul_R_of_le_L hL n) (t.retainedState x) W))
    (t.stronglyMeasurable_comp_operationState ρ _ hg) ⟨k, fun _ _ ↦ hk _⟩

end CoreTerm

/-! ### The part with the first class integrated out -/

namespace DensityTerm.ComponentForm.ROperationData

open scoped ENNReal NNReal

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {ρ : t.label.RChoice}
  {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section OldField

variable {h : t.Field → GField G (C.cellNum n) → E}

/-- The integrand of `eq:r-term` is integrable over the new values on the boxes and the old fields,
for a bounded function of the old field and of `V_n` (`CoreTerm.boxIntegrand`). -/
private theorem integrable_boxIntegrand_field (hS : t.IsIntegratedOutSetting P S 𝔫 r s c)
    (hρS : ρ.treated ⊆ S) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hh : StronglyMeasurable (Function.uncurry h)) (hhc : ∃ k, ∀ x W, ‖h x W‖ ≤ k) :
    Integrable (fun q : (ρ.treatedBoxBonds P → G.carrier) × t.Field ↦
        t.boxIntegrand P hL 𝔫 r s ρ (h q.2) q)
      ((Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure) := by
  obtain ⟨k, hk⟩ := hhc
  have hW : Measurable fun q : (ρ.treatedBoxBonds P → G.carrier) × t.Field ↦
      GField.glue (ρ.treatedBoxBonds P) q.1 (t.toBlock q.2) :=
    (GField.measurable_glue _).comp (measurable_id.prodMap t.measurable_toBlock)
  refine ((hS.integrable_boxIntegrand (hL := hL) (g := fun _ ↦ (1 : ℂ)) hρS hρ
    stronglyMeasurable_const ⟨1, fun _ ↦ norm_one.le⟩).smul_bdd (C := k)
      (hh.comp_measurable (measurable_snd.prodMk hW)).aestronglyMeasurable
      (.of_forall fun q ↦ hk _ _)).congr (.of_forall fun q ↦ ?_)
  exact (smul_assoc _ _ _).trans (congrArg (_ • ·) ((smul_assoc _ _ _).trans
    (congrArg (_ • ·) (one_smul ℂ _))))

variable (hc : D.IsConstruction S hL 𝔫 s) (hρS : ρ.treated ⊆ S)
  (hρ : ρ.TreatsSmallOld P.toOperationParams) (hS : t.IsIntegratedOutSetting P S 𝔫 r s c)
include hc hρS hρ hS

/-- The integrand of `eq:r-term` over the fields of the new term and the coordinates of the old
ones, with the density of the law of the old fields, for a bounded function of the old field and of
`V_n`: it is integrable, and its integral is that over the old fields and the laws of the boxes. -/
private theorem integral_lawDensity_smul_boxIntegrand_field
    (hh : StronglyMeasurable (Function.uncurry h)) (hhc : ∃ k, ∀ x W, ‖h x W‖ ≤ k) :
    Integrable (fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.lawDensity p.1 p.2 •
        t.boxIntegrand P hL 𝔫 r s ρ (h (D.oldPoint p.1 p.2))
          (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2))
      ((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)) ∧
    ∫ p, D.lawDensity p.1 p.2 • t.boxIntegrand P hL 𝔫 r s ρ (h (D.oldPoint p.1 p.2))
        (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2)
          ∂(f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ) =
      ∫ x, (t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) • h x W
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x)
        ∂t.measure := by
  obtain ⟨A, hA, hA₀⟩ := hc.exists_map_restrict_oldPoint (r := r) hρS hρ
  have hi := (integrable_boxIntegrand_field (hL := hL) hS hρS hρ hh hhc).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A)))
  have hm := (D.measurable_restrict_oldPoint hL ρ).aemeasurable (μ :=
    ((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)).withDensity fun p ↦
      (D.lawDensity p.1 p.2 : ℝ≥0∞))
  have hi' := hA ▸ hi
  refine ⟨(integrable_withDensity_iff_integrable_smul (D.measurable_lawDensity hL ρ)).1
    ((integrable_map_measure hi'.1 hm).1 hi'), ?_⟩
  refine (integral_withDensity_eq_integral_smul (D.measurable_lawDensity hL ρ) _).symm.trans
    ((integral_map hm hi'.1).symm.trans ?_)
  rw [hA, integral_prod_symm _ hi]
  refine (integral_congr_ae (.of_forall fun x ↦
    hS.integral_boxIntegrand hρS hρ (hh.comp_measurable measurable_prodMk_left) x)).trans ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hA₀ x hx, zero_smul]

/-- **The integrals against the new term of a function of the old field and of `V_n` which is the
same at all the old fields over a field of the new term** (Core `lem:r-term`, `eq:r-term`,
`lem:box-slice`, `thm:r-operation`(i), (v)), for the integrals of the construction: they are those
of the part which keeps the old fields.  For a function of `V_n` only this is
`IsConstruction.integral_rIntegrand_smul_comp_rBlock`. -/
theorem IsConstruction.integral_rIntegrand_smul_of_oldPoint
    (hh : StronglyMeasurable (Function.uncurry h)) (hhc : ∃ k, ∀ x W, ‖h x W‖ ≤ k)
    {h' : f.RSpace P hL ρ → E} (hh' : ∀ y β, h (D.oldPoint y β) (D.rBlock y) = h' y) :
    ∫ y, D.rIntegrand hL 𝔫 r s t.integrand y • h' y ∂D.rMeasure hL 𝔫 r s ρ =
      ∫ x, (t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) • h x W
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x)
        ∂t.measure := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  obtain ⟨hi, hI⟩ := integral_lawDensity_smul_boxIntegrand_field hc hρS hρ hS hh hhc
  rw [← hI, integral_prod _ hi, integral_rIntegrand_smul hS.toHistoryTests_eq hρ hS.hasStageField
    (hc.isOverSlab_first hρS hρ)
    (fun Y hY ↦ hS.isBoxWeightMeasurable_of_mem hρS hρ Y (mem_sdiff.1 hY).1)
    hS.freshTest_ne_zero fun _ h ↦ h]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← integral_smul_const]
  refine integral_congr_ae (.of_forall fun β ↦ ?_)
  dsimp only
  rw [hc.lawDensity_smul_boxIntegrand hρS hρ y β, hh' y β]

end OldField

variable (hc : D.IsConstruction S hL 𝔫 s) (hρS : ρ.treated ⊆ S)
  (hρ : ρ.TreatsSmallOld P.toOperationParams) (hS : t.IsIntegratedOutSetting P S 𝔫 r s c)
  (hf : f.ComponentLocal) (hs : f.StateLocal) (hsep : t.label.Separated)
  (hA : t.HasLatticeRecord) (𝔱 : TransportRule G C.toScales)
include hc hρS hρ hS hf hs hsep hA

/-- **The law of the retained state of the part of `𝐑` with the first class integrated out** (Core
`lem:r-term`, `eq:r-term`, `lem:box-slice`, `thm:r-operation`(i), (v)), for the integrals of the
construction and an old term of a fresh density with a local state, a separated label and lattice
records: every old field over a field of the new term gives the same retained state
(`operationState_oldPoint`). -/
theorem IsConstruction.integral_retainedState_rCoreTerm
    {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → E}
    (hg : StronglyMeasurable g) (hgb : ∃ k, ∀ σ, ‖g σ‖ ≤ k) :
    ∫ y, (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).integrand y •
        g ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).retainedState y)
        ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).measure =
      ∫ x, (t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) •
            g (ρ.operationState (C.lt_L_mul_R_of_le_L hL n) (t.retainedState x) W)
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x)
        ∂t.measure := by
  obtain ⟨k, hk⟩ := hgb
  refine hc.integral_rIntegrand_smul_of_oldPoint hρS hρ hS
    (h := fun x W ↦ g (ρ.operationState (C.lt_L_mul_R_of_le_L hL n) (t.retainedState x) W))
    (t.stronglyMeasurable_comp_operationState ρ _ hg) ⟨k, fun _ _ ↦ hk _⟩ fun y β ↦ ?_
  rw [D.retainedState_rCoreTerm hL 𝔫 r s c 𝔱 hsep y,
    operationState_oldPoint hf hs hρ hsep hA _ y β (D.rBlock y)]

/-- **The two parts of `𝐑` with the same choice have the same law of the retained state** (Core
`lem:r-term`, `thm:r-operation`(i), (v)), under the hypotheses of
`integral_retainedState_rCoreTerm`. -/
theorem IsConstruction.integral_retainedState_rCoreTerm_eq
    {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → E}
    (hg : StronglyMeasurable g) (hgb : ∃ k, ∀ σ, ‖g σ‖ ≤ k) :
    ∫ y, (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).integrand y •
        g ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).retainedState y)
        ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).measure =
      ∫ x, (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).integrand x •
        g ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).retainedState x)
        ∂(t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).measure :=
  (hc.integral_retainedState_rCoreTerm hρS hρ hS hf hs hsep hA 𝔱 hg hgb).trans
    (CoreTerm.integral_retainedState_rOperationCoreTerm hρ hsep hS.integrable 𝔱 hg hgb).symm

/-- **The two parts of `𝐑` with the same choice have the same law of the retained state, for their
positive measures** (Core `lem:r-term`, `thm:r-operation`(i), (v)), for a positive old term. -/
theorem IsConstruction.integral_weighted_retainedState_rCoreTerm_eq (hpos : t.IsPositive)
    {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (hg : Measurable g) (hgb : ∃ k, ∀ σ, ‖g σ‖ ≤ k) :
    ∫ y, g ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).retainedState y)
        ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).weighted =
      ∫ x, g ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).retainedState x)
        ∂(t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).weighted := by
  have h₁ : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).IsPositive :=
    D.isPositive_rIntegratedTerm hL 𝔫 r s ρ hpos
  have h₂ : (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).IsPositive :=
    Label.isPositive_rComponentsTerm
      (t.isPositive_rDecompositionTerm P hL 𝔫 r s ρ.treatable ρ.treated hpos)
  rw [h₁.integral_weighted_eq_integral_mul, h₂.integral_weighted_eq_integral_mul]
  simpa only [smul_eq_mul, mul_comm] using
    hc.integral_retainedState_rCoreTerm_eq hρS hρ hS hf hs hsep hA 𝔱 hg.stronglyMeasurable hgb

end DensityTerm.ComponentForm.ROperationData

/-! ### The kernel of a part on the retained state -/

namespace Label

section Kernel

variable (ℓ : Label C n) (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ρ : ℓ.RChoice)
  (hρ : ρ.TreatsSmallOld P.toOperationParams)

/-- **The kernel of a part of `𝐑` on the retained state** (Core `lem:r-term`, `eq:r-term`,
`thm:r-operation`(i), (v)): the average of a function `g` of the new retained state
(`RChoice.operationState`) over the new field `V_n`, drawn from the laws of the boxes at the old
block field, with the weight of the two classes and the factor of `τ_{t,𝒳}`.  It is a function of
the old retained state `σ`, and reads nothing of a term but its label.  It depends on the numbers of
the operation as well: the parameters `P`, the numbers `𝔫` of the stages, among them the couplings,
the orientations `r` and the smallness `s` of the boxes.  Two densities have the same kernels only
if these agree. -/
def operationKernel (g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ)
    (σ : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size) : ℂ :=
  (ℓ.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated σ.2.1 σ.2.2 : ℂ) *
    ∫ W, (ℓ.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) *
        g (ρ.operationState (C.lt_L_mul_R_of_le_L hL n) σ W)
      ∂ℓ.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ σ.1

variable {ℓ P 𝔫 r s ρ}
  {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}

/-- **The kernel of a part takes measurable functions to measurable functions** (Core `lem:r-term`),
where the factors of the boxes are Borel (`IsBoxMeasurable`). -/
theorem measurable_operationKernel
    (H : ∀ X ∈ ρ.treatable, ℓ.IsSmallOld P.toOperationParams X → ℓ.IsBoxMeasurable P X 𝔫 (r X) s)
    (hg : Measurable g) : Measurable (ℓ.operationKernel P hL 𝔫 r s ρ hρ g) := by
  refine (Complex.measurable_ofReal.comp ((measurable_rDecompositionWeight hL fun X hX ↦
    H X ((mem_union.1 hX).elim (ρ.subset_treatable ·) id)).comp measurable_snd)).mul ?_
  have : IsFiniteKernel (ℓ.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ) :=
    isFiniteKernel_boxResampleKernelProd ..
  exact (StronglyMeasurable.integral_kernel_prod_right'
    (κ := (ℓ.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ).comap Prod.fst measurable_fst)
    (f := fun p : (GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size) ×
        GField G (C.cellNum n) ↦
      (ℓ.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests p.2 : ℂ) *
        g (ρ.operationState (C.lt_L_mul_R_of_le_L hL n) p.1 p.2))
    ((Complex.measurable_ofReal.comp ((ℓ.measurable_componentsWeight _ _ _).comp
      measurable_snd)).mul (hg.comp (ρ.measurable_operationState _))).stronglyMeasurable).measurable

/-- **The kernel of a part takes bounded functions to bounded functions** (Core `lem:r-term`): the
factor of `τ_{t,𝒳}` is bounded and the laws of the boxes are finite. -/
theorem exists_norm_operationKernel_le (hgb : ∃ k, ∀ σ, ‖g σ‖ ≤ k) :
    ∃ B, ∀ σ, ‖ℓ.operationKernel P hL 𝔫 r s ρ hρ g σ‖ ≤ B := by
  obtain ⟨k, hk⟩ := hgb
  obtain ⟨b, hb⟩ := ℓ.exists_abs_rDecompositionWeight_le P hL 𝔫 r s ρ.treatable ρ.treated
  set K := ℓ.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ
  have : IsFiniteKernel K := isFiniteKernel_boxResampleKernelProd ..
  refine ⟨b * (max k 0 * K.bound.toReal), fun σ ↦ ?_⟩
  rw [operationKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul (hb _ _) ?_ (norm_nonneg _) ((abs_nonneg _).trans (hb σ.2.1 σ.2.2))
  refine (norm_integral_le_of_norm_le_const (C := max k 0) (.of_forall fun W ↦ ?_)).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono K.bound_ne_top
      (Kernel.measure_le_bound K _ _)) (le_max_right _ _))
  exact (norm_ofReal_smul_le (ℓ.abs_componentsWeight_le_one _ _ _ W) (hk _)).trans (le_max_left _ _)

end Kernel

end Label

/-- **The factors of `eq:r-term` at the fields of a term, through the kernel of the part** (Core
`lem:r-term`, `eq:r-term`), where the factors of the boxes are Borel (`IsBoxMeasurable`). -/
theorem CoreTerm.integral_mul_operationKernel [NeZero N] {t : CoreTerm C G n}
    {P : ROperationParams} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ρ : t.label.RChoice}
    (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (H : ∀ X ∈ ρ.treatable, t.label.IsSmallOld P.toOperationParams X →
      t.label.IsBoxMeasurable P X 𝔫 (r X) s)
    (g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ) :
    ∫ x, t.integrand x * t.label.operationKernel P hL 𝔫 r s ρ hρ g (t.retainedState x) ∂t.measure =
      ∫ x, (t.integrand x * (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) •
            g (ρ.operationState (C.lt_L_mul_R_of_le_L hL n) (t.retainedState x) W)
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x)
        ∂t.measure := by
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [CoreTerm.rDecompositionWeight_eq_label hL (fun X hX ↦
    H X ((mem_union.1 hX).elim (ρ.subset_treatable ·) id)) x, smul_eq_mul, mul_assoc]
  rfl

/-- **The law of the retained state of the part which keeps the old fields is the image of that of
the old term under the kernel of the part** (Core `lem:r-term`, `eq:r-term`, `thm:r-operation`(i),
(v)), where the factors of the boxes are Borel. -/
theorem CoreTerm.integral_retainedState_rOperationCoreTerm_eq_operationKernel [NeZero N]
    {t : CoreTerm C G n} {P : ROperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {c : DensityConstants C G} {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hsep : t.label.Separated) (hF : Integrable t.integrand t.measure)
    (H : ∀ X ∈ ρ.treatable, t.label.IsSmallOld P.toOperationParams X →
      t.label.IsBoxMeasurable P X 𝔫 (r X) s)
    (𝔱 : TransportRule G C.toScales)
    {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (hg : Measurable g) (hgb : ∃ k, ∀ σ, ‖g σ‖ ≤ k) :
    ∫ x, (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).integrand x *
        g ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).retainedState x)
        ∂(t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).measure =
      ∫ x, t.integrand x * t.label.operationKernel P hL 𝔫 r s ρ hρ g (t.retainedState x)
        ∂t.measure :=
  (CoreTerm.integral_retainedState_rOperationCoreTerm hρ hsep hF 𝔱 hg.stronglyMeasurable hgb).trans
    (CoreTerm.integral_mul_operationKernel hL hρ H g).symm

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

/-- **The law of the retained state of the part with the first class integrated out is the image of
that of the old term under the same kernel** (Core `lem:r-term`, `eq:r-term`, `lem:box-slice`,
`thm:r-operation`(i), (v)), under the hypotheses of `integral_retainedState_rCoreTerm` and where the
factors of the boxes are Borel. -/
theorem IsConstruction.integral_retainedState_rCoreTerm_eq_operationKernel
    [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
    {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {c : DensityConstants C G} {ρ : t.label.RChoice}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (hc : D.IsConstruction S hL 𝔫 s)
    (hρS : ρ.treated ⊆ S) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hS : t.IsIntegratedOutSetting P S 𝔫 r s c) (hf : f.ComponentLocal) (hs : f.StateLocal)
    (hsep : t.label.Separated) (hA : t.HasLatticeRecord)
    (H : ∀ X ∈ ρ.treatable, t.label.IsSmallOld P.toOperationParams X →
      t.label.IsBoxMeasurable P X 𝔫 (r X) s)
    (𝔱 : TransportRule G C.toScales)
    {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (hg : Measurable g) (hgb : ∃ k, ∀ σ, ‖g σ‖ ≤ k) :
    ∫ y, (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).integrand y *
        g ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).retainedState y)
        ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).measure =
      ∫ x, t.integrand x * t.label.operationKernel P hL 𝔫 r s ρ hρ g (t.retainedState x)
        ∂t.measure :=
  (hc.integral_retainedState_rCoreTerm hρS hρ hS hf hs hsep hA 𝔱 hg.stronglyMeasurable hgb).trans
    (CoreTerm.integral_mul_operationKernel hL hρ H g).symm

end DensityTerm.ComponentForm.ROperationData

/-- **At the pinned smallness, the factors of the boxes are Borel functions of the field** (Core
`def:box-background`(iii), `def:box-weight`, implicit), for run data with the Core's numbers of the
operation in the setting of `thm:minimiser`: the hypothesis `IsBoxMeasurable` of
`CoreTerm.rDecompositionWeight_eq_label` and of the kernel of a part (`Label.operationKernel`), at
every small and old component and every isometry. -/
theorem RunData.HasCoreNumbers.isBoxMeasurable [NeZero N] {𝔇 : RunData C G}
    (h : 𝔇.HasCoreNumbers)
    (hS : 𝔇.c.historyTests.MinimiserSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc)
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (g : ℕ → ℝ) (R : SignedPerm (Fin 4)) :
    ℓ.IsBoxMeasurable P X (𝔇.c.stageNumbers g) R 𝔇.s :=
  (h.isBoxWeightMeasurable hS hX g R).isBoxMeasurable hS

end CoreLean.WilsonLoop
