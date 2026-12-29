module

public import CoreLean.WilsonLoop.Core.FormOperatorExtendByZero
public import CoreLean.WilsonLoop.Core.StarGammaFactor
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.WithLp
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiFunLeft

/-!
# The operator `Γ = C^* β C` on all the bonds

The operator `Γ_β = C^* β C` of Core `def:unit-walks`(iii) acts on the `𝔤`-valued functions on the
star bonds `𝖻'^*` (`UnitFormData.starGammaOf`): it is the operator of the real quadratic form
`B̃ ↦ Re β(C B̃, C B̃)` of the functions on `𝖻'^*`, extended by zero to forms (`lieQuadForm`).
The same form on the functions on all the bonds (`bondQuadForm`, a
`LinearMap.BilinForm.reQuadForm`) has an operator `UnitFormData.bondGammaOf β` on the `ℓ²`
functions on all the bonds, and `Γ_β` is its compression `B̃ ↦ (Γ_β^{bonds} (ext B̃))|_{𝖻'^*}`
(`LinearMap.piCompress`, `UnitFormData.starGammaOf_eq_piCompress_bondGammaOf`,
`formOperator_comp_extendByZero`), with the extension by zero `ext`.  So are the complex
extensions (`UnitFormData.piLp_extend_starGammaOf`).

On all the bonds the operator is formed from operators which commute with the translations of the
lattice, with no boundary: the symbols of Supplement `S-sec:symbols` are read on it, and the
symbols on the star bonds are their compressions (`HasFibreSymbol.piCompress`).  For a `P` which
preserves the `𝔤`-valued forms, the operator of `Re β(P B, P B)` is `P_ℝᵀ ½(M_β + M_βᵀ) P_ℝ`, with
the compression `P_ℝ` of `P` and the operator `M_β` of `Re β`, and `P_ℝᵀ M_β P_ℝ` for a symmetric
`β` (`conj_formOperator_bondQuadForm_eq`, a case of `conj_formOperator_reQuadForm_eq`).  So in a
real average `Γ_β = C_ℝᵀ ½(M_β + M_βᵀ) C_ℝ` (`UnitFormData.bondGammaOf_eq_adjoint_comp`), as on
the star bonds
(`UnitFormData.starGammaOf_eq_adjoint_comp`), and the symbol of `Γ` is read from those of `C` and
of `M_Δ`, itself a combination of the operators of the terms of `eq:unit-form`
(`UnitFormData.reFormL2Operator_unitForm`).

## Main definitions

* `CoreLean.WilsonLoop.bondQuadForm hG β P`: the form `B ↦ Re β(P B, P B)` of the `𝔤`-valued
  functions on all the bonds.
* `CoreLean.WilsonLoop.UnitFormData.bondGammaOf hG β`, `UnitFormData.bondGamma hG`: its operator
  on `ℓ²` at `P = C`, and its instance at the form of the unit lattice.
* `CoreLean.WilsonLoop.UnitFormData.bondProj hG`: the projection `C_ℝ` on `ℓ²`.

## Main statements

* `CoreLean.WilsonLoop.bondQuadForm_comp_extendByZero`: `lieQuadForm` is the restriction of
  `bondQuadForm`.
* `CoreLean.WilsonLoop.conj_formOperator_bondQuadForm_eq`: the operator of `Re β(P B, P B)` is
  `P_ℝᵀ ½(M_β + M_βᵀ) P_ℝ`; `P_ℝᵀ M_β P_ℝ` for a symmetric `β`.
* `CoreLean.WilsonLoop.UnitFormData.starGammaOf_eq_piCompress_bondGammaOf`,
  `UnitFormData.piLp_extend_starGammaOf`: `Γ_β` and its complex extension are the compressions of
  the operator on all the bonds; `UnitFormData.starGamma_eq_piCompress_bondGamma`,
  `UnitFormData.piLp_extend_starGamma`: so are `Γ` and its complex extension.
* `CoreLean.WilsonLoop.UnitFormData.bondGammaOf_eq_adjoint_comp`: `Γ_β = C_ℝᵀ ½(M_β + M_βᵀ) C_ℝ`
  in a real average; `UnitFormData.bondGammaOf_eq_adjoint_comp_of_isSymm`,
  `UnitFormData.bondGamma_eq_adjoint_comp`: `Γ_β = C_ℝᵀ M_β C_ℝ` for a symmetric `β`, and `Γ`;
  `UnitFormData.lieFormProj_proj`: the map `C` of a set of bonds is `C_ℝ` after the extension by
  zero.

## Implementation notes

`bondGammaOf` is the conjugate of the operator of the form by `WithLp.linearEquiv`, as
`starGammaOf` is.

## References

* Core (`BALABAN_CORE.tex`) `def:unit-walks`(iii), `def:unit-form`(ii)–(iii), `eq:unit-form`.
* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Function

noncomputable section

namespace CoreLean

open GaugeGroup GaugeGroup.LieSpace

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The real quadratic form of a complex bilinear form on the `𝔤`-valued functions on all the
bonds**: `B ↦ Re β(P B, P B)`, the functions read as forms (`valForm1L2`), for a complex bilinear
form `β` and a complex linear map `P` of the forms.  On the functions on a set `T` of bonds,
extended by zero, it is `lieQuadForm hG β P T` (`bondQuadForm_comp_extendByZero`). -/
def bondQuadForm (β : LinearMap.BilinForm ℂ (Form1 N n)) (P : Form1 N n →ₗ[ℂ] Form1 N n) :
    QuadraticForm ℝ (Fin 4 × Site n → LieSpace hG) :=
  β.reQuadForm (P.restrictScalars ℝ ∘ₗ valForm1L2 hG n ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).symm.toLinearMap)

variable {hG}

theorem bondQuadForm_apply (β : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) (B : Fin 4 × Site n → LieSpace hG) :
    bondQuadForm hG β P B =
      (β (P (valForm1L2 hG n (WithLp.toLp 2 B))) (P (valForm1L2 hG n (WithLp.toLp 2 B)))).re :=
  rfl

/-- **`lieQuadForm` is the restriction of `bondQuadForm`** to the functions on a set of bonds,
extended by zero. -/
theorem bondQuadForm_comp_extendByZero (β : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) (T : Finset (Fin 4 × Site n)) :
    (bondQuadForm hG β P).comp
        (ExtendByZero.linearMap ℝ (LieSpace hG) (Subtype.val : T → Fin 4 × Site n)) =
      lieQuadForm hG β P T := by
  rw [bondQuadForm, LinearMap.BilinForm.reQuadForm_comp, lieQuadForm_eq_reQuadForm,
    lieForm_eq_valForm1L2_comp_extendByZero]
  rfl

/-- **The form of a map which preserves the `𝔤`-valued forms is the form along its
compression**: `Re β(P B, P B) = Re β(P_ℝ B, P_ℝ B)`, `P_ℝ = proj ∘ P ∘ val` the compression of
`P` to the `𝔤`-valued `ℓ²` forms (`compressForm1L2`), when `P` maps the `𝔤`-valued forms to
`𝔤`-valued forms (`valForm1L2_compressForm1L2_of_mapsTo`). -/
theorem bondQuadForm_eq_reQuadForm_compressForm1L2 (β : LinearMap.BilinForm ℂ (Form1 N n))
    {P : Form1 N n →ₗ[ℂ] Form1 N n} (hP : ∀ f μ x, P (valForm1L2 hG n f) μ x ∈ G.lie) :
    bondQuadForm hG β P = β.reQuadForm (valForm1L2 hG n ∘ₗ
      compressForm1L2 hG (P.restrictScalars ℝ) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).symm.toLinearMap) :=
  QuadraticMap.ext fun B ↦ congrArg (fun X ↦ (β X X).re)
    (valForm1L2_compressForm1L2_of_mapsTo (T := P.restrictScalars ℝ) hP (WithLp.toLp 2 B)).symm

/-- **The operator of `Re β(P B, P B)` on all the bonds is `P_ℝᵀ ½(M_β + M_βᵀ) P_ℝ`** (Core
`def:unit-walks`(iii): `Γ_β = C^* β C`): for a `P` which maps the `𝔤`-valued forms to `𝔤`-valued
forms, the operator of `bondQuadForm hG β P` on `ℓ²` is the symmetrisation of the operator `M_β`
of `Re β` (`reFormL2Operator`) between the compression `P_ℝ` of `P` (`compressForm1L2`) and its
transpose (`bondQuadForm_eq_reQuadForm_compressForm1L2`, `conj_formOperator_reQuadForm_eq`). -/
theorem conj_formOperator_bondQuadForm_eq [NeZero n] (β : LinearMap.BilinForm ℂ (Form1 N n))
    {P : Form1 N n →ₗ[ℂ] Form1 N n} (hP : ∀ f μ x, P (valForm1L2 hG n f) μ x ∈ G.lie) :
    (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).symm.conj
        (formOperator (bondQuadForm hG β P)) =
      (compressForm1L2 hG (P.restrictScalars ℝ)).adjoint ∘ₗ
        ((2 : ℝ)⁻¹ • (reFormL2Operator hG β + (reFormL2Operator hG β).adjoint)) ∘ₗ
          compressForm1L2 hG (P.restrictScalars ℝ) := by
  rw [bondQuadForm_eq_reQuadForm_compressForm1L2 β hP, conj_formOperator_reQuadForm_eq]

/-- **The operator of `Re β(P B, P B)` on all the bonds is `P_ℝᵀ M_β P_ℝ` for a symmetric `β`**
(`conj_formOperator_bondQuadForm_eq`, `conj_formOperator_reQuadForm_eq_of_isSymm`). -/
theorem conj_formOperator_bondQuadForm_eq_of_isSymm [NeZero n]
    {β : LinearMap.BilinForm ℂ (Form1 N n)} (hβ : β.IsSymm) {P : Form1 N n →ₗ[ℂ] Form1 N n}
    (hP : ∀ f μ x, P (valForm1L2 hG n f) μ x ∈ G.lie) :
    (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).symm.conj
        (formOperator (bondQuadForm hG β P)) =
      (compressForm1L2 hG (P.restrictScalars ℝ)).adjoint ∘ₗ reFormL2Operator hG β ∘ₗ
        compressForm1L2 hG (P.restrictScalars ℝ) := by
  rw [bondQuadForm_eq_reQuadForm_compressForm1L2 β hP, conj_formOperator_reQuadForm_eq_of_isSymm hβ]

namespace UnitFormData

variable (hG) {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)

/-- **The operator `Γ_β = C^* β C` on all the bonds**: the operator of the real quadratic form
`B ↦ Re β(C B, C B)` (`bondQuadForm`, `C = d.proj`) on the `ℓ²` functions on all the bonds of the
unit lattice.  The operator `Γ_β` on the star bonds is its compression
(`starGammaOf_eq_piCompress_bondGammaOf`). -/
def bondGammaOf (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
    Module.End ℝ (PiLp 2 fun _ : Fin 4 × Site (L * m) ↦ LieSpace hG) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (L * m) → LieSpace hG)).symm.conj
    (formOperator (bondQuadForm hG β d.proj))

/-- **The operator `Γ = C^* Δ C` on all the bonds**: `bondGammaOf` at the form of the unit lattice,
whose compression to the star bonds is `starGamma` (`starGamma_eq_piCompress_bondGamma`). -/
def bondGamma [NeZero N] : Module.End ℝ (PiLp 2 fun _ : Fin 4 × Site (L * m) ↦ LieSpace hG) :=
  d.bondGammaOf hG (unitForm hG d)

variable {hG}

/-- **`Γ_β` on the star bonds is the compression of `Γ_β` on all the bonds**:
`Γ_β B̃ = (Γ_β^{bonds} (ext B̃))|_{𝖻'^*}` (`formOperator_comp_extendByZero`), on the functions. -/
theorem starGammaOf_eq_piCompress_bondGammaOf (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
    d.starGammaOf hG β = (WithLp.linearEquiv 2 ℝ (d.sets.starBonds → LieSpace hG)).symm.conj
      (LinearMap.piCompress ℝ (LieSpace hG) (LieSpace hG)
        (Subtype.val : d.sets.starBonds → Fin 4 × Site (L * m)) Subtype.val
        ((WithLp.linearEquiv 2 ℝ (Fin 4 × Site (L * m) → LieSpace hG)).conj
          (d.bondGammaOf hG β))) := by
  rw [bondGammaOf, LinearEquiv.conj_conj_symm, ← formOperator_comp_extendByZero
    Subtype.val_injective, bondQuadForm_comp_extendByZero]
  rfl

/-- **`Γ` on the star bonds is the compression of `Γ` on all the bonds.** -/
theorem starGamma_eq_piCompress_bondGamma [NeZero N] :
    d.starGamma hG = (WithLp.linearEquiv 2 ℝ (d.sets.starBonds → LieSpace hG)).symm.conj
      (LinearMap.piCompress ℝ (LieSpace hG) (LieSpace hG)
        (Subtype.val : d.sets.starBonds → Fin 4 × Site (L * m)) Subtype.val
        ((WithLp.linearEquiv 2 ℝ (Fin 4 × Site (L * m) → LieSpace hG)).conj (d.bondGamma hG))) :=
  d.starGammaOf_eq_piCompress_bondGammaOf _

/-- **The complex extension of `Γ_β` on the star bonds is the compression of the complex
extension of `Γ_β` on all the bonds**, for every real form `e` of a complex space `V` by `𝔤`
(`RealForm.pi_extendHom_piCompress`). -/
theorem piLp_extend_starGammaOf {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : RealForm (LieSpace hG) V) (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
    (RealForm.piLp (fun _ : d.sets.starBonds ↦ e) 2).extend (d.starGammaOf hG β) =
      LinearMap.piCompress ℂ V V (Subtype.val : d.sets.starBonds → Fin 4 × Site (L * m))
        Subtype.val
        ((RealForm.piLp (fun _ : Fin 4 × Site (L * m) ↦ e) 2).extend (d.bondGammaOf hG β)) := by
  rw [starGammaOf_eq_piCompress_bondGammaOf, bondGammaOf, LinearEquiv.conj_conj_symm,
    WithLp.linearEquiv_symm_conj, WithLp.linearEquiv_symm_conj, ← RealForm.extendHom_self,
    ← RealForm.extendHom_self, RealForm.piLp_extendHom_withLpMap,
    RealForm.piLp_extendHom_withLpMap, RealForm.pi_extendHom_piCompress]

/-- **The complex extension of `Γ` on the star bonds is the compression of the complex extension
of `Γ` on all the bonds.** -/
theorem piLp_extend_starGamma [NeZero N] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : RealForm (LieSpace hG) V) :
    (RealForm.piLp (fun _ : d.sets.starBonds ↦ e) 2).extend (d.starGamma hG) =
      LinearMap.piCompress ℂ V V (Subtype.val : d.sets.starBonds → Fin 4 × Site (L * m))
        Subtype.val
        ((RealForm.piLp (fun _ : Fin 4 × Site (L * m) ↦ e) 2).extend (d.bondGamma hG)) :=
  d.piLp_extend_starGammaOf e _

/-! ### `Γ_β = C_ℝᵀ M_β C_ℝ` -/

variable (hG) in
/-- **The projection `C` on the `ℓ²` functions on all the bonds**: the compression
`C_ℝ = proj ∘ C ∘ val` of the projection `C` of the data (`proj`, `compressForm1L2`), which is `C`
itself on the `𝔤`-valued forms in a real average (`valForm1L2_bondProj`).  The map `C` of the star
bonds is `C_ℝ` after the extension by zero (`lieFormProj_proj`). -/
def bondProj : Module.End ℝ (PiLp 2 fun _ : Fin 4 × Site (L * m) ↦ LieSpace hG) :=
  compressForm1L2 hG (d.proj.restrictScalars ℝ)

/-- In a real average, `C_ℝ` is `C` on the `𝔤`-valued forms
(`IsRealUnitAverage.unitProj_apply_mem_lie`). -/
theorem valForm1L2_bondProj (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
    (f : PiLp 2 fun _ : Fin 4 × Site (L * m) ↦ LieSpace hG) :
    valForm1L2 hG (L * m) (d.bondProj hG f) = d.proj (valForm1L2 hG (L * m) f) :=
  valForm1L2_compressForm1L2_of_mapsTo (T := d.proj.restrictScalars ℝ)
    (fun f ↦ hV.unitProj_apply_mem_lie hG (valForm1L2_apply_mem f)) f

/-- **The map `C` of a set of bonds is `C_ℝ` after the extension by zero.** -/
theorem lieFormProj_proj (T : Finset (Fin 4 × Site (L * m))) :
    lieFormProj hG d.proj T =
      d.bondProj hG ∘ₗ LieSpace.extendL2 hG ((↑) : T → Fin 4 × Site (L * m)) :=
  rfl

/-- **`Γ_β = C_ℝᵀ ½(M_β + M_βᵀ) C_ℝ` on all the bonds** (Core `def:unit-walks`(iii):
`Γ_β = C^* β C`): in a real average, `C` maps the `𝔤`-valued forms to `𝔤`-valued forms, and for
every complex bilinear form `β` the operator `Γ_β` is the symmetrisation of the operator `M_β` of
`Re β` (`reFormL2Operator`) between the projection `C_ℝ` (`bondProj`) and its transpose
(`conj_formOperator_bondQuadForm_eq`), as on the star bonds (`starGammaOf_eq_adjoint_comp`); the
transpose `M_βᵀ` is the operator of the transposed form (`reFormL2Operator_flip`). -/
theorem bondGammaOf_eq_adjoint_comp (β : LinearMap.BilinForm ℂ (Form1 N (L * m)))
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) :
    d.bondGammaOf hG β = (d.bondProj hG).adjoint ∘ₗ
      ((2 : ℝ)⁻¹ • (reFormL2Operator hG β + (reFormL2Operator hG β).adjoint)) ∘ₗ d.bondProj hG :=
  conj_formOperator_bondQuadForm_eq β fun f ↦
    hV.unitProj_apply_mem_lie hG (valForm1L2_apply_mem f)

/-- **`Γ_β = C_ℝᵀ M_β C_ℝ` on all the bonds for a symmetric `β`**
(`bondGammaOf_eq_adjoint_comp`, `conj_formOperator_bondQuadForm_eq_of_isSymm`). -/
theorem bondGammaOf_eq_adjoint_comp_of_isSymm {β : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβ : β.IsSymm) (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) :
    d.bondGammaOf hG β = (d.bondProj hG).adjoint ∘ₗ reFormL2Operator hG β ∘ₗ d.bondProj hG :=
  conj_formOperator_bondQuadForm_eq_of_isSymm hβ fun f ↦
    hV.unitProj_apply_mem_lie hG (valForm1L2_apply_mem f)

/-- **`Γ = C_ℝᵀ M_Δ C_ℝ` on all the bonds** (Core `def:unit-walks`(iii), `Γ = C^* Δ^{(n)} C`):
`bondGammaOf_eq_adjoint_comp_of_isSymm` at the form of the unit lattice, which is symmetric
(`isSymm_unitForm`). -/
theorem bondGamma_eq_adjoint_comp [NeZero N]
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) :
    d.bondGamma hG =
      (d.bondProj hG).adjoint ∘ₗ reFormL2Operator hG (unitForm hG d) ∘ₗ d.bondProj hG :=
  d.bondGammaOf_eq_adjoint_comp_of_isSymm isSymm_unitForm hV

end UnitFormData

end CoreLean.WilsonLoop
