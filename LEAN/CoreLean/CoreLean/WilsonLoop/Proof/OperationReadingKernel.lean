module

public import CoreLean.WilsonLoop.Proof.RawOperationLaw
import CoreLean.WilsonLoop.Proof.FreshKernel

/-!
# The operation carries a loop by the kernel of the part — Core `lem:r-term`, `eq:r-term`

A part of the operation `𝐑` takes the retained state of a term through one kernel,
`Label.operationKernel` (`Proof/RawOperationLaw.lean`). This file proves the same for the term with
a bounded factor `v`, the loop, under the integral over its fields: the new term with the carried
loop `𝐑(v)` (`ROperationData.rCarried`) is the image of the old term with `v` under that kernel.
This is the remark in the proof of Supplement `prop:ensemble-operation`(ii) that Core `lem:r-term`
holds with `F_t 𝖣_t` in the place of `F_t`.

The tests may also read the old field through a function `E` which is the same at all the old fields
over one field of the new term. The kernel then has the value `E x` as a parameter, and the last
part of the file says that it is jointly measurable in the state and the parameter, and bounded by
one number for all values of the parameter.

## Main statements

* `Label.measurable_operationKernel_prod`: the kernel of a part is jointly Borel in the state and a
  further variable of the test.
* `Label.exists_norm_operationKernel_le_mul`: one number bounds the kernels of all tests by the
  bounds of the tests.
* `CoreTerm.operationKernel_retainedState`: the kernel at the retained state of a field of the term.
* `ROperationData.IsConstruction.integral_rIntegrand_mul_rCarried_smul_of_oldPoint`: `eq:r-term` for
  the term with a loop and the functions of the old field and of `V_n`.
* `ROperationData.IsConstruction.integral_rCarried_operationKernel`: the operation carries a loop by
  the kernel of the part.

## References

* Core, `def:r-operation`, `lem:box-slice`, `lem:r-term`, `eq:r-term`, `thm:r-operation`(i), (v).
* Supplement, `prop:ensemble-operation`(ii).
* [WL], `eq:carried-step`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The kernel of a part, uniformly in the test -/

namespace Label

variable {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ρ : ℓ.RChoice}

/-- **The kernel of a part is jointly measurable in the state and a further variable `e` of the
test** (Core `lem:r-term`), where the factors of the boxes are Borel (`IsBoxMeasurable`). For a test
of the state only this is `measurable_operationKernel`. -/
theorem measurable_operationKernel_prod {Ξ : Type*} [MeasurableSpace Ξ] (hL : 28 ≤ C.L)
    (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (H : ∀ X ∈ ρ.treatable, ℓ.IsSmallOld P.toOperationParams X → ℓ.IsBoxMeasurable P X 𝔫 (r X) s)
    {g : RetainedSpace N C G n × Ξ → ℂ} (hg : Measurable g) :
    Measurable fun p : RetainedSpace N C G n × Ξ ↦
      ℓ.operationKernel P hL 𝔫 r s ρ hρ (fun σ ↦ g (σ, p.2)) p.1 := by
  refine (Complex.measurable_ofReal.comp ((measurable_rDecompositionWeight hL fun X hX ↦
    H X ((mem_union.1 hX).elim (ρ.subset_treatable ·) id)).comp
      (measurable_snd.comp measurable_fst))).mul ?_
  have : IsFiniteKernel (ℓ.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ) :=
    isFiniteKernel_boxResampleKernelProd ..
  have hstate : Measurable fun p : (RetainedSpace N C G n × Ξ) × GField G (C.cellNum n) ↦
      ρ.operationState (C.lt_L_mul_R_of_le_L hL n) p.1.1 p.2 :=
    (ρ.measurable_operationState _).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (StronglyMeasurable.integral_kernel_prod_right'
    (κ := (ℓ.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ).comap
      (fun p : RetainedSpace N C G n × Ξ ↦ p.1.1) (measurable_fst.comp measurable_fst))
    (f := fun p : (RetainedSpace N C G n × Ξ) × GField G (C.cellNum n) ↦
      (ℓ.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests p.2 : ℂ) *
        g (ρ.operationState (C.lt_L_mul_R_of_le_L hL n) p.1.1 p.2, p.1.2))
    ((Complex.measurable_ofReal.comp ((ℓ.measurable_componentsWeight _ _ _).comp
      measurable_snd)).mul (hg.comp (hstate.prodMk
        (measurable_snd.comp measurable_fst)))).stronglyMeasurable).measurable

/-- **One number bounds the kernels of all tests by the bounds of the tests** (Core `lem:r-term`):
the factor of `τ_{t,𝒳}` is bounded and the laws of the boxes are finite. In
`exists_norm_operationKernel_le` the bound depends on the test. -/
theorem exists_norm_operationKernel_le_mul (hL : 28 ≤ C.L)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    ∃ b : ℝ, ∀ (g : RetainedSpace N C G n → ℂ) (k : ℝ), 0 ≤ k → (∀ σ, ‖g σ‖ ≤ k) →
      ∀ σ, ‖ℓ.operationKernel P hL 𝔫 r s ρ hρ g σ‖ ≤ b * k := by
  obtain ⟨b, hb⟩ := ℓ.exists_abs_rDecompositionWeight_le P hL 𝔫 r s ρ.treatable ρ.treated
  set K := ℓ.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ
  have : IsFiniteKernel K := isFiniteKernel_boxResampleKernelProd ..
  refine ⟨b * K.bound.toReal, fun g k hk hg σ ↦ ?_⟩
  rw [operationKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul (hb _ _) ?_ (norm_nonneg _) ((abs_nonneg _).trans (hb σ.2.1 σ.2.2))
  refine (norm_integral_le_of_norm_le_const (C := k) (.of_forall fun W ↦ ?_)).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ℓ.abs_componentsWeight_le_one _ _ _ W)).trans
      (hg _)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono K.bound_ne_top
      (Kernel.measure_le_bound K _ _)) hk

end Label

/-- **The kernel of a part at the retained state of a field of the term** (Core `lem:r-term`,
`eq:r-term`): the factor of `τ_{t,𝒳}` at the field times the integral over `V_n`, where the factors
of the boxes are Borel (`IsBoxMeasurable`). -/
theorem CoreTerm.operationKernel_retainedState {t : CoreTerm C G n} {P : ROperationParams}
    (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ρ : t.label.RChoice}
    (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (H : ∀ X ∈ ρ.treatable, t.label.IsSmallOld P.toOperationParams X →
      t.label.IsBoxMeasurable P X 𝔫 (r X) s)
    (g : RetainedSpace N C G n → ℂ) (x : t.Field) :
    t.label.operationKernel P hL 𝔫 r s ρ hρ g (t.retainedState x) =
      (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ) *
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) *
            g (ρ.operationState (C.lt_L_mul_R_of_le_L hL n) (t.retainedState x) W)
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x) := by
  rw [CoreTerm.rDecompositionWeight_eq_label hL (fun X hX ↦
    H X ((mem_union.1 hX).elim (ρ.subset_treatable ·) id)) x]
  rfl

/-! ### The operation on a term with a loop -/

variable [NeZero N]

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {ρ : t.label.RChoice}
  {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}

/-- **`eq:r-term` for a term with a loop `v`** (Core `lem:r-term`, `lem:box-slice`,
`thm:r-operation`(i), (v); Supplement `prop:ensemble-operation`(ii); [WL] `eq:carried-step`), for
the integrals of the construction, a positive term and a function of the old field and of `V_n`
which is the same at all the old fields over a field of the new term. The loop stays under the
integral over the old fields. For `v = 1` this is `integral_rIntegrand_smul_of_oldPoint`. -/
theorem IsConstruction.integral_rIntegrand_mul_rCarried_smul_of_oldPoint
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hc : D.IsConstruction S hL 𝔫 s) (hρS : ρ.treated ⊆ S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hS : t.IsIntegratedOutSetting P S 𝔫 r s c)
    (hpos : t.IsPositive) {v : t.Field → ℂ} (hv : Measurable v) (hvb : ∃ b, ∀ x, ‖v x‖ ≤ b)
    {h : t.Field → GField G (C.cellNum n) → F} (hh : StronglyMeasurable (Function.uncurry h))
    (hhc : ∃ k, ∀ x W, ‖h x W‖ ≤ k) {h' : f.RSpace P hL ρ → F}
    (hh' : ∀ y β, h (D.oldPoint y β) (D.rBlock y) = h' y) :
    ∫ y, (D.rIntegrand hL 𝔫 r s t.integrand y * D.rCarried hL 𝔫 r s v y) • h' y
        ∂D.rMeasure hL 𝔫 r s ρ =
      ∫ x, (t.integrand x * v x *
          (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated x : ℂ)) •
        ∫ W, (t.label.componentsWeight ρ.treated ρ.first 𝔫.toHistoryTests W : ℂ) • h x W
          ∂t.label.boxResampleKernelProd P 𝔫 r s ρ.treated ρ.first hρ (t.toBlock x)
        ∂t.measure := by
  obtain ⟨b, hb⟩ := hvb
  have hint : Integrable (fun x ↦ t.integrand x * v x) t.measure :=
    hS.integrable.mul_bdd hv.aestronglyMeasurable (.of_forall hb)
  refine (integral_congr_ae ?_).trans
    (IsConstruction.integral_rIntegrand_smul_of_oldPoint (t := t.mulIntegrand v hv)
      (D := D.mulIntegrand v hv) (hc.mulIntegrand hv) hρS hρ (hS.mulIntegrand hv hint) hh hhc hh')
  filter_upwards [hc.ae_integrand_mul_rCarried hρS hρ hS hpos v] with y hy
  exact congrArg (· • h' y) hy

/-- **The operation carries a loop `v` by the kernel of the part** (Core `lem:r-term`, `eq:r-term`,
`lem:box-slice`, `thm:r-operation`(i), (v); Supplement `prop:ensemble-operation`(ii); [WL]
`eq:carried-step`), under the hypotheses of `integral_retainedState_rCoreTerm_eq_operationKernel`
and for a positive term: the integral of a test `g` against the carried loop `𝐑(v)` and the new term
is the integral of the image of `g` under `Label.operationKernel` against `v` and the old term.

The test reads the new retained state and a function `E` of the old field which is the same at all
the old fields over a field of the new term (`hEo`), so that its value at the base point, which the
new term reads, is its value at the old fields. -/
theorem IsConstruction.integral_rCarried_operationKernel {Ξ : Type*} [MeasurableSpace Ξ]
    (hc : D.IsConstruction S hL 𝔫 s)
    (hρS : ρ.treated ⊆ S) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hS : t.IsIntegratedOutSetting P S 𝔫 r s c) (hpos : t.IsPositive) (hf : f.ComponentLocal)
    (hs : f.StateLocal) (hsep : t.label.Separated) (hA : t.HasLatticeRecord)
    (H : ∀ X ∈ ρ.treatable, t.label.IsSmallOld P.toOperationParams X →
      t.label.IsBoxMeasurable P X 𝔫 (r X) s)
    (𝔱 : TransportRule G C.toScales) {v : t.Field → ℂ} (hv : Measurable v)
    (hvb : ∃ b, ∀ x, ‖v x‖ ≤ b) {E : t.Field → Ξ} (hE : Measurable E)
    (hEo : ∀ (y : f.RSpace P hL ρ) (β : D.RCoord ρ), E (D.oldPoint y β) = E (D.basePoint y))
    {g : RetainedSpace N C G n × Ξ → ℂ} (hg : Measurable g) (hgb : ∃ k, ∀ p, ‖g p‖ ≤ k) :
    ∫ y, g ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).retainedState y, E (D.basePoint y)) *
        D.rCarried hL 𝔫 r s v y ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).weighted =
      ∫ x, t.label.operationKernel P hL 𝔫 r s ρ hρ (fun σ ↦ g (σ, E x)) (t.retainedState x) * v x
        ∂t.weighted := by
  obtain ⟨k, hk⟩ := hgb
  have hLR := C.lt_L_mul_R_of_le_L hL n
  have hmeas : Measurable (Function.uncurry fun (x : t.Field) (W : GField G (C.cellNum n)) ↦
      g (ρ.operationState hLR (t.retainedState x) W, E x)) :=
    hg.comp (((ρ.measurable_operationState hLR).comp
      ((t.measurable_retainedState.comp measurable_fst).prodMk measurable_snd)).prodMk
        (hE.comp measurable_fst))
  have hold (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :
      g (ρ.operationState hLR (t.retainedState (D.oldPoint y β)) (D.rBlock y),
          E (D.oldPoint y β)) =
        g ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).retainedState y, E (D.basePoint y)) := by
    rw [operationState_oldPoint hf hs hρ hsep hA hLR y β (D.rBlock y), hEo y β,
      D.retainedState_rCoreTerm hL 𝔫 r s c 𝔱 hsep y]
  have hnew : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).IsPositive :=
    D.isPositive_rIntegratedTerm hL 𝔫 r s ρ hpos
  rw [hnew.integral_weighted_eq_integral_mul, hpos.integral_weighted_eq_integral_mul]
  refine Eq.trans (integral_congr_ae (.of_forall fun y ↦ ?_))
    ((hc.integral_rIntegrand_mul_rCarried_smul_of_oldPoint hρS hρ hS hpos hv hvb
      hmeas.stronglyMeasurable ⟨k, fun _ _ ↦ hk _⟩ hold).trans
        (integral_congr_ae (.of_forall fun x ↦ ?_)))
  · exact (by intros; ring : ∀ a b c : ℂ, a * b * c = c * b * a) _ _ _
  · dsimp only
    rw [CoreTerm.operationKernel_retainedState hL hρ H]
    simp only [smul_eq_mul]
    ring

end DensityTerm.ComponentForm.ROperationData

end CoreLean.WilsonLoop
