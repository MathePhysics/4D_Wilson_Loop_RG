module

public import CoreLean.WilsonLoop.Core.LieFormExtendByZero
public import CoreLean.WilsonLoop.Core.UnitDataTranslation
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Reindex

/-!
# The form `Γ = C^* Δ C` as a composite of operators of `ℓ²` spaces

Core `def:unit-walks`(iii): the form `Γ_β` of a complex bilinear form `β` of the unit lattice is
the operator of the real quadratic form `B̃ ↦ Re β(C B̃, C B̃)` on the `𝔤`-valued `ℓ²` functions on
the star bonds (`UnitFormData.starGammaOf`, `lieQuadForm`).  This file writes it as the composite
`Γ_β = Cᵀ M_β C` of maps of `ℓ²` spaces:

* `C` (`lieFormProj`): a function `B̃` on a set `T` of bonds, extended by zero to a form
  (`LieSpace.extendL2`, which is `lieForm`), then the compression `proj ∘ P ∘ val` of a complex
  linear map `P` of the forms (`LieSpace.compressForm1L2`), a real linear map into the `𝔤`-valued
  `ℓ²` `1`-forms; its transpose is the restriction to `T` after the transpose of the compression
  (`adjoint_lieFormProj`);
* `M_β` (`reFormL2Operator`): the operator of the real part `Re β` (`LinearMap.BilinForm.re`) on
  the `𝔤`-valued `ℓ²` `1`-forms, for the `ℓ²` scalar product
  (`InnerProductSpace.continuousLinearMapOfBilin`).  For the form `Δ` of the unit lattice it is the
  operator of `Re Δ`.

Where `P` maps the `𝔤`-valued forms `lieForm T B̃` to `𝔤`-valued forms, as the projection `C` of
the Core does in a real setting (`IsRealUnitAverage.unitProj_apply_mem_lie`), the projection onto
`𝔤` changes nothing and `Γ_β = Cᵀ ½(M_β + M_βᵀ) C`, `Cᵀ M_β C` for a symmetric `β`
(`conj_formOperator_lieQuadForm_eq`, `UnitFormData.starGammaOf_eq_adjoint_comp`).  Each factor
is a family of maps of `ℓ²` spaces of fields, so that the rules of the symbols of the vertices of
composites and transposes (`HasBlochVertexSymbolsAlong.comp`, `HasBlochVertexSymbolsAlong.adjoint`)
apply to `Γ` (Supplement `S-sec:symbols`, "Symbols").

## Main definitions

* `CoreLean.WilsonLoop.reFormL2 hG β`, `CoreLean.WilsonLoop.reFormL2Operator hG β`: `Re β` on the
  `𝔤`-valued `ℓ²` `1`-forms and its operator `M_β`.
* `CoreLean.WilsonLoop.lieFormProj hG P T`: the map `C`, `B̃ ↦ proj (P (lieForm T B̃))`.

## Main statements

* `CoreLean.WilsonLoop.inner_reFormL2Operator_apply`: `⟪M_β f, f'⟫ = Re β(f, f')`.
* `CoreLean.WilsonLoop.conj_formOperator_reQuadForm_eq`: **the operator of `B ↦ Re β(ι B, ι B)`
  is `ιᵀ ½(M_β + M_βᵀ) ι`** for every real linear map `ι` of `ℓ²` spaces into the `ℓ²` `1`-forms;
  `ιᵀ M_β ι` for a symmetric `β` (`conj_formOperator_reQuadForm_eq_of_isSymm`).
* `CoreLean.WilsonLoop.adjoint_lieFormProj`: `Cᵀ` is the restriction to `T` after the transpose
  of the compression.
* `CoreLean.WilsonLoop.conj_formOperator_lieQuadForm_eq`: **the operator of
  `B̃ ↦ Re β(P B̃, P B̃)` is `Cᵀ ½(M_β + M_βᵀ) C`** where `P` preserves `𝔤`; `Cᵀ M_β C` for a
  symmetric `β` (`conj_formOperator_lieQuadForm_eq_of_isSymm`).
* `CoreLean.WilsonLoop.UnitFormData.starGammaOf_eq_adjoint_comp`: **`Γ_β = Cᵀ ½(M_β + M_βᵀ) C`**
  at data with a real invertible average; `UnitFormData.starGammaOf_eq_adjoint_comp_of_isSymm`,
  `UnitFormData.starGamma_eq_adjoint_comp`: `Γ_β = Cᵀ M_β C` for a symmetric `β`, and `Γ`.

## References

* Core `def:unit-average`(iii), `def:unit-form`(iii), `def:unit-walks`(iii); Supplement
  `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup LieSpace
open scoped LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-! ### The operator of the real part of a form of the `1`-forms -/

/-- **The real part of a complex bilinear form of the `1`-forms on the `𝔤`-valued `ℓ²` `1`-forms**:
`(f, f') ↦ Re β(f, f')` (`LinearMap.BilinForm.re`), the forms read as upstream's `1`-forms
(`LieSpace.valForm1L2`). -/
def reFormL2 (β : LinearMap.BilinForm ℂ (Form1 N n)) :
    LinearMap.BilinForm ℝ (LieSpace.L2 hG (Fin 4 × Site n)) :=
  β.re.compl₁₂ (valForm1L2 hG n) (valForm1L2 hG n)

@[simp]
theorem reFormL2_apply (β : LinearMap.BilinForm ℂ (Form1 N n))
    (f f' : LieSpace.L2 hG (Fin 4 × Site n)) :
    reFormL2 hG β f f' = (β (valForm1L2 hG n f) (valForm1L2 hG n f')).re :=
  rfl

variable [NeZero n]

/-- **The operator `M_β` of the real part of a form** `β` of the `1`-forms on the `𝔤`-valued `ℓ²`
`1`-forms: the operator of `Re β` for the `ℓ²` scalar product, `⟪M_β f, f'⟫ = Re β(f, f')`
(`inner_reFormL2Operator_apply`).  For the form `Δ` of the unit lattice it is the operator of
`Re Δ` on the real fields, through which `Γ = Cᵀ M_Δ C`
(`UnitFormData.starGamma_eq_adjoint_comp`). -/
def reFormL2Operator (β : LinearMap.BilinForm ℂ (Form1 N n)) :
    Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n)) :=
  (InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ)
    (LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ reFormL2 hG β))).toLinearMap

/-- `⟪M_β f, f'⟫ = Re β(f, f')`. -/
theorem inner_reFormL2Operator_apply (β : LinearMap.BilinForm ℂ (Form1 N n))
    (f f' : LieSpace.L2 hG (Fin 4 × Site n)) :
    ⟪reFormL2Operator hG β f, f'⟫ = (β (valForm1L2 hG n f) (valForm1L2 hG n f')).re := by
  simp only [reFormL2Operator, ContinuousLinearMap.coe_coe,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- **The operator of the real part of a symmetric form is symmetric.** -/
theorem isSymmetric_reFormL2Operator {β : LinearMap.BilinForm ℂ (Form1 N n)} (hβ : β.IsSymm) :
    (reFormL2Operator hG β).IsSymmetric := fun f f' ↦ by
  rw [inner_reFormL2Operator_apply, real_inner_comm, inner_reFormL2Operator_apply, hβ.eq]

variable {hG} in
/-- **The operator of `Re β` along a map into the `ℓ²` `1`-forms is `ιᵀ ½(M_β + M_βᵀ) ι`** (Core
`def:unit-walks`(iii), `Γ = C^* Δ C`): for a complex bilinear form `β` of the `1`-forms and a real
linear map `ι` of the `𝔤`-valued `ℓ²` functions on a finite type `T` into the `ℓ²` `1`-forms, the
operator (`formOperator`) of the quadratic form `B ↦ Re β(ι B, ι B)` of the functions
(`LinearMap.BilinForm.reQuadForm`), read on `ℓ²`, is `ιᵀ ½(M_β + M_βᵀ) ι`, with the operator `M_β`
of `Re β` (`reFormL2Operator`): both have the polar form `½ Re (β(ι B, ι B') + β(ι B', ι B))`
(`associated_reQuadForm`, `inner_reFormL2Operator_apply`).  For a symmetric `β`, `M_β` is
symmetric and the operator is `ιᵀ M_β ι` (`conj_formOperator_reQuadForm_eq_of_isSymm`). -/
theorem conj_formOperator_reQuadForm_eq {T : Type*} [Fintype T]
    (β : LinearMap.BilinForm ℂ (Form1 N n))
    (ι : LieSpace.L2 hG T →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)) :
    (WithLp.linearEquiv 2 ℝ (T → LieSpace hG)).symm.conj
        (formOperator (β.reQuadForm (valForm1L2 hG n ∘ₗ ι ∘ₗ
          (WithLp.linearEquiv 2 ℝ (T → LieSpace hG)).symm.toLinearMap))) =
      ι.adjoint ∘ₗ ((2 : ℝ)⁻¹ • (reFormL2Operator hG β + (reFormL2Operator hG β).adjoint)) ∘ₗ
        ι := by
  refine LinearMap.ext fun f ↦ ext_inner_right ℝ fun f' ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left, inner_add_left,
    LinearMap.adjoint_inner_left, inner_reFormL2Operator_apply,
    real_inner_comm (reFormL2Operator hG β (ι f')), inner_reFormL2Operator_apply]
  exact (fluctPairing_apply_eq_inner _ _).symm.trans <| (fluctPairing_formOperator _ _ _).trans <|
    LinearMap.BilinForm.associated_reQuadForm β _ f.ofLp f'.ofLp

variable {hG} in
/-- **The operator of `Re β` along a map into the `ℓ²` `1`-forms is `ιᵀ M_β ι` for a symmetric
`β`** (`conj_formOperator_reQuadForm_eq`, `isSymmetric_reFormL2Operator`). -/
theorem conj_formOperator_reQuadForm_eq_of_isSymm {T : Type*} [Fintype T]
    {β : LinearMap.BilinForm ℂ (Form1 N n)} (hβ : β.IsSymm)
    (ι : LieSpace.L2 hG T →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)) :
    (WithLp.linearEquiv 2 ℝ (T → LieSpace hG)).symm.conj
        (formOperator (β.reQuadForm (valForm1L2 hG n ∘ₗ ι ∘ₗ
          (WithLp.linearEquiv 2 ℝ (T → LieSpace hG)).symm.toLinearMap))) =
      ι.adjoint ∘ₗ reFormL2Operator hG β ∘ₗ ι := by
  rw [conj_formOperator_reQuadForm_eq, (isSymmetric_reFormL2Operator hG hβ).adjoint_eq,
    ← two_smul ℝ (reFormL2Operator hG β), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-! ### The map `C` -/

omit [NeZero n] in
/-- **The extension by zero of the functions on a set `T` of bonds is the form `lieForm T`.** -/
theorem valForm1L2_extendL2 (T : Finset (Fin 4 × Site n)) (f : LieSpace.L2 hG T) :
    valForm1L2 hG n (extendL2 hG ((↑) : T → Fin 4 × Site n) f) = lieForm hG T f.ofLp := by
  funext μ x
  rw [valForm1L2_apply, ofLp_extendL2_apply]
  by_cases h : (μ, x) ∈ T
  · rw [lieForm_apply_of_mem _ h]
    exact congrArg LieSpace.val (Subtype.val_injective.extend_apply f.ofLp 0 ⟨(μ, x), h⟩)
  · rw [lieForm_apply_of_notMem _ h, Function.extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ h (hb ▸ b.2)]
    simp

/-- **The map `C` of a complex linear map `P` of the `1`-forms on the `𝔤`-valued `ℓ²` functions
on a set `T` of bonds**: the compression `proj ∘ P ∘ val` (`LieSpace.compressForm1L2`) of `P`
after the extension by zero from `T` (`LieSpace.extendL2`), `B̃ ↦ proj (P (lieForm T B̃))`
(`valForm1L2_extendL2`).  Where `P` maps the forms `lieForm T B̃` to `𝔤`-valued forms the
projection changes nothing (`valForm1L2_lieFormProj`).  For the projection `P = C` of the data of
a step it is the map `C` of Core `def:unit-average`(iii) read on the real fields
(`UnitFormData.starGammaOf_eq_adjoint_comp`); its transpose is the restriction to `T` after the
transpose of the compression (`adjoint_lieFormProj`). -/
def lieFormProj (P : Form1 N n →ₗ[ℂ] Form1 N n) (T : Finset (Fin 4 × Site n)) :
    LieSpace.L2 hG T →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n) :=
  compressForm1L2 hG (P.restrictScalars ℝ) ∘ₗ extendL2 hG ((↑) : T → Fin 4 × Site n)

omit [NeZero n] in
@[simp]
theorem lieFormProj_apply (P : Form1 N n →ₗ[ℂ] Form1 N n) (T : Finset (Fin 4 × Site n))
    (f : LieSpace.L2 hG T) :
    lieFormProj hG P T f =
      compressForm1L2 hG (P.restrictScalars ℝ) (extendL2 hG ((↑) : T → Fin 4 × Site n) f) :=
  rfl

/-- **The transpose of `C`** is the restriction to `T` (`LieSpace.funLeftL2`) after the transpose
of the compression of `P` (`LieSpace.adjoint_extendL2`). -/
theorem adjoint_lieFormProj (P : Form1 N n →ₗ[ℂ] Form1 N n) (T : Finset (Fin 4 × Site n)) :
    (lieFormProj hG P T).adjoint = funLeftL2 hG ((↑) : T → Fin 4 × Site n) ∘ₗ
      (compressForm1L2 hG (P.restrictScalars ℝ)).adjoint := by
  rw [lieFormProj, LinearMap.adjoint_comp, adjoint_extendL2 Subtype.val_injective]

variable {hG}

omit [NeZero n] in
/-- **Where `P` maps the forms supported on `T` to `𝔤`-valued forms, `C` is `P ∘ lieForm`** read
as a `𝔤`-valued form. -/
theorem valForm1L2_lieFormProj {P : Form1 N n →ₗ[ℂ] Form1 N n} {T : Finset (Fin 4 × Site n)}
    (hP : ∀ B : T → LieSpace hG, ∀ μ x, P (lieForm hG T B) μ x ∈ G.lie) (f : LieSpace.L2 hG T) :
    valForm1L2 hG n (lieFormProj hG P T f) = P (lieForm hG T f.ofLp) := by
  rw [lieFormProj_apply, compressForm1L2, LinearMap.comp_apply, LinearMap.comp_apply,
    valForm1L2_extendL2]
  exact valForm1L2_projForm1L2_of_mem (hP f.ofLp)

/-! ### `Γ_β = Cᵀ ½(M_β + M_βᵀ) C` -/

/-- **The operator of `B̃ ↦ Re β(P B̃, P B̃)` is `Cᵀ ½(M_β + M_βᵀ) C`** (Core `def:unit-walks`(iii),
`Γ = C^* Δ C`): for a complex bilinear form `β` of the `1`-forms and a complex linear map `P` of
the forms which maps the forms `lieForm T B̃` to `𝔤`-valued forms, the operator of the quadratic
form `lieQuadForm β P T` for the `ℓ²` scalar product (`formOperator`), read on the `ℓ²` functions,
is `Cᵀ ½(M_β + M_βᵀ) C` with `C = lieFormProj P T` and `M_β = reFormL2Operator β` the operator of
`Re β`: on the functions `lieQuadForm β P T` is the form of `Re β` along `C`
(`valForm1L2_lieFormProj`), and `conj_formOperator_reQuadForm_eq` applies. -/
theorem conj_formOperator_lieQuadForm_eq (β : LinearMap.BilinForm ℂ (Form1 N n))
    {P : Form1 N n →ₗ[ℂ] Form1 N n} {T : Finset (Fin 4 × Site n)}
    (hP : ∀ B : T → LieSpace hG, ∀ μ x, P (lieForm hG T B) μ x ∈ G.lie) :
    (WithLp.linearEquiv 2 ℝ (T → LieSpace hG)).symm.conj (formOperator (lieQuadForm hG β P T)) =
      (lieFormProj hG P T).adjoint ∘ₗ
        ((2 : ℝ)⁻¹ • (reFormL2Operator hG β + (reFormL2Operator hG β).adjoint)) ∘ₗ
          lieFormProj hG P T := by
  rw [← conj_formOperator_reQuadForm_eq]
  congr 2
  exact QuadraticMap.ext fun B ↦ congrArg (fun X ↦ (β X X).re)
    (valForm1L2_lieFormProj hP (WithLp.toLp 2 B)).symm

/-- **The operator of `B̃ ↦ Re β(P B̃, P B̃)` is `Cᵀ M_β C` for a symmetric `β`**
(`conj_formOperator_lieQuadForm_eq`, `conj_formOperator_reQuadForm_eq_of_isSymm`). -/
theorem conj_formOperator_lieQuadForm_eq_of_isSymm {β : LinearMap.BilinForm ℂ (Form1 N n)}
    (hβ : β.IsSymm) {P : Form1 N n →ₗ[ℂ] Form1 N n} {T : Finset (Fin 4 × Site n)}
    (hP : ∀ B : T → LieSpace hG, ∀ μ x, P (lieForm hG T B) μ x ∈ G.lie) :
    (WithLp.linearEquiv 2 ℝ (T → LieSpace hG)).symm.conj (formOperator (lieQuadForm hG β P T)) =
      (lieFormProj hG P T).adjoint ∘ₗ reFormL2Operator hG β ∘ₗ lieFormProj hG P T := by
  rw [← conj_formOperator_reQuadForm_eq_of_isSymm hβ]
  congr 2
  exact QuadraticMap.ext fun B ↦ congrArg (fun X ↦ (β X X).re)
    (valForm1L2_lieFormProj hP (WithLp.toLp 2 B)).symm

namespace UnitFormData

variable {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)

variable (hG)

/-- **`Γ_β = Cᵀ ½(M_β + M_βᵀ) C` at data with a real invertible average** (Core
`def:unit-walks`(iii)): the projection `C` of the data maps the `𝔤`-valued forms to `𝔤`-valued
forms (`IsRealUnitAverage.unitProj_apply_mem_lie`), so the form `Γ_β` of a complex bilinear form
`β` is the composite of the map `C` of the star bonds (`lieFormProj`), of the symmetrisation of the
operator of `Re β` (`reFormL2Operator`) and of the transpose of `C`
(`conj_formOperator_lieQuadForm_eq`). -/
theorem starGammaOf_eq_adjoint_comp (β : LinearMap.BilinForm ℂ (Form1 N (L * m)))
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) :
    d.starGammaOf hG β = (lieFormProj hG d.proj d.sets.starBonds).adjoint ∘ₗ
      ((2 : ℝ)⁻¹ • (reFormL2Operator hG β + (reFormL2Operator hG β).adjoint)) ∘ₗ
        lieFormProj hG d.proj d.sets.starBonds :=
  conj_formOperator_lieQuadForm_eq β fun B ↦
    hV.unitProj_apply_mem_lie hG (lieForm_apply_mem B)

/-- **`Γ_β = Cᵀ M_β C` for a symmetric `β`** (`starGammaOf_eq_adjoint_comp`,
`conj_formOperator_lieQuadForm_eq_of_isSymm`). -/
theorem starGammaOf_eq_adjoint_comp_of_isSymm {β : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβ : β.IsSymm) (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) :
    d.starGammaOf hG β = (lieFormProj hG d.proj d.sets.starBonds).adjoint ∘ₗ
      reFormL2Operator hG β ∘ₗ lieFormProj hG d.proj d.sets.starBonds :=
  conj_formOperator_lieQuadForm_eq_of_isSymm hβ fun B ↦
    hV.unitProj_apply_mem_lie hG (lieForm_apply_mem B)

/-- **`Γ = Cᵀ M_Δ C` at data with a real invertible average** (Core `def:unit-walks`(iii),
`Γ = C^* Δ^{(n)} C`): `starGammaOf_eq_adjoint_comp_of_isSymm` at the form of the unit lattice,
which is symmetric (`isSymm_unitForm`). -/
theorem starGamma_eq_adjoint_comp [NeZero N]
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) :
    d.starGamma hG = (lieFormProj hG d.proj d.sets.starBonds).adjoint ∘ₗ
      reFormL2Operator hG (unitForm hG d) ∘ₗ lieFormProj hG d.proj d.sets.starBonds :=
  d.starGammaOf_eq_adjoint_comp_of_isSymm hG isSymm_unitForm hV

end UnitFormData

end CoreLean.WilsonLoop
