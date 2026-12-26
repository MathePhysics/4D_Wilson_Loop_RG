module

public import CoreLean.WilsonLoop.Core.StarGammaFactor

/-!
# The operator of the real part of a form is real linear in the form

Core `def:unit-form`(ii), `eq:unit-form`; Supplement `S-sec:symbols` ("Symbols"): the operator
`M_β` of the real part of a complex bilinear form `β` of the `1`-forms on the `𝔤`-valued `ℓ²`
`1`-forms (`reFormL2Operator`) is real linear in `β`, and the operator of the transposed form
`βᵀ(f, f') = β(f', f)` is the transpose of `M_β`.  The form `Δ` of the unit lattice is the
symmetrisation `½(β + βᵀ)` of the sum `β` of its three terms (`unitForm`, `unitFormSum`), so

`M_Δ = ½ (M_β + M_βᵀ)`, `M_β = M_block - 2 M_current + M_gauge`

(`reFormL2Operator_unitForm`, `reFormL2Operator_unitFormSum`): the operator `M_Δ` is a real
linear combination of the operators of the terms and their transposes, and the symbols of its
vertices follow from those of the terms by the rules of the Bloch vertex families for linear
combinations and transposes (`IsBlochVertexFamilyOn.add`, `IsBlochVertexFamilyOn.const_smul`,
`IsBlochVertexFamilyAlong.adjoint`).

## Main statements

* `reFormL2Operator_add`, `reFormL2Operator_neg`, `reFormL2Operator_sub`,
  `reFormL2Operator_ofReal_smul`, `reFormL2Operator_zero`: `β ↦ M_β` is real linear.
* `reFormL2Operator_flip`: `M_{βᵀ} = M_βᵀ`.
* `reFormL2Operator_unitFormSumWith`, `reFormL2Operator_unitFormWith`: the operator of the form
  `unitFormWith` from those of its terms; `reFormL2Operator_unitFormSumWith_zero`: at the current
  `0`; `reFormL2Operator_unitFormWith_of_isSymmetric`: where the sum of the terms is symmetric.
* `UnitFormData.reFormL2Operator_unitFormSum`, `UnitFormData.reFormL2Operator_unitForm`: the
  operator of the form of the unit lattice from those of its terms.

## References

* Core `def:unit-form`(ii), `eq:unit-form`; Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup LieSpace
open scoped LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-- Two operators of the `𝔤`-valued `ℓ²` `1`-forms with the same matrix elements are equal. -/
private theorem ext_inner_L2 {T T' : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n))}
    (h : ∀ f f', ⟪T f, f'⟫ = ⟪T' f, f'⟫) : T = T' :=
  LinearMap.ext fun f ↦ ext_inner_right ℝ (h f)

/-- **`M_{β + β'} = M_β + M_{β'}`.** -/
theorem reFormL2Operator_add (β β' : LinearMap.BilinForm ℂ (Form1 N n)) :
    reFormL2Operator hG (β + β') = reFormL2Operator hG β + reFormL2Operator hG β' :=
  ext_inner_L2 hG fun f f' ↦ by
    simp only [inner_reFormL2Operator_apply, LinearMap.add_apply, inner_add_left,
      Complex.add_re]

/-- **`M_0 = 0`.** -/
@[simp]
theorem reFormL2Operator_zero : reFormL2Operator hG (0 : LinearMap.BilinForm ℂ (Form1 N n)) = 0 :=
  ext_inner_L2 hG fun f f' ↦ by
    simp only [inner_reFormL2Operator_apply, LinearMap.zero_apply, Complex.zero_re, inner_zero_left]

/-- **`M_{-β} = -M_β`.** -/
@[simp]
theorem reFormL2Operator_neg (β : LinearMap.BilinForm ℂ (Form1 N n)) :
    reFormL2Operator hG (-β) = -reFormL2Operator hG β :=
  ext_inner_L2 hG fun f f' ↦ by
    simp only [inner_reFormL2Operator_apply, LinearMap.neg_apply, inner_neg_left, Complex.neg_re]

/-- **`M_{β - β'} = M_β - M_{β'}`.** -/
theorem reFormL2Operator_sub (β β' : LinearMap.BilinForm ℂ (Form1 N n)) :
    reFormL2Operator hG (β - β') = reFormL2Operator hG β - reFormL2Operator hG β' := by
  rw [sub_eq_add_neg, reFormL2Operator_add, reFormL2Operator_neg, sub_eq_add_neg]

/-- **`M_{r β} = r M_β` for a real `r`.** -/
theorem reFormL2Operator_ofReal_smul (r : ℝ) (β : LinearMap.BilinForm ℂ (Form1 N n)) :
    reFormL2Operator hG ((r : ℂ) • β) = r • reFormL2Operator hG β :=
  ext_inner_L2 hG fun f f' ↦ by
    simp only [inner_reFormL2Operator_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.re_ofReal_mul, inner_smul_left, RCLike.conj_to_real]

/-- **The operator of the transposed form is the transpose**: `M_{βᵀ} = M_βᵀ`, where
`βᵀ(f, f') = β(f', f)` (`LinearMap.flip`). -/
theorem reFormL2Operator_flip (β : LinearMap.BilinForm ℂ (Form1 N n)) :
    reFormL2Operator hG β.flip = (reFormL2Operator hG β).adjoint :=
  ext_inner_L2 hG fun f f' ↦ by
    rw [inner_reFormL2Operator_apply, LinearMap.BilinForm.flip_apply, LinearMap.adjoint_inner_left,
      real_inner_comm, inner_reFormL2Operator_apply]

/-! ### The operator of the form of the unit lattice -/

section With

variable {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)
  (Bop : Module.End ℂ (SequenceIndex.LBond d.S → Matrix (Fin N) (Fin N) ℂ))
  (H₁ : (SequenceIndex.LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
    Form1 N (SequenceAverages.N0 d.S))
  (j : Form1 N (SequenceAverages.N0 d.S))

/-- **The operator of the sum `β` of the terms of `Δ`, for operators `Bop`, `H₁` and a current
`j`** (Core `eq:unit-form`; `unitFormSumWith`): `M_β = M_block - 2 M_current + M_gauge`. -/
theorem reFormL2Operator_unitFormSumWith :
    reFormL2Operator hG (unitFormSumWith d Bop H₁ j) =
      reFormL2Operator hG (unitFormBlockWith d Bop) -
          (2 : ℝ) • reFormL2Operator hG (unitFormCurrentWith d H₁ j) +
        reFormL2Operator hG (unitGaugeForm L d.config d.gaugeSites) := by
  rw [unitFormSumWith, reFormL2Operator_add, reFormL2Operator_sub, ← reFormL2Operator_ofReal_smul]
  norm_num

/-- **At the current `0` the operator of the sum of the terms has no current term**:
`M_β = M_block + M_gauge`, the second term of `eq:unit-form` vanishing at `j = 0`. -/
theorem reFormL2Operator_unitFormSumWith_zero :
    reFormL2Operator hG (unitFormSumWith d Bop H₁ 0) =
      reFormL2Operator hG (unitFormBlockWith d Bop) +
        reFormL2Operator hG (unitGaugeForm L d.config d.gaugeSites) := by
  have h : unitFormCurrentWith d H₁ 0 = 0 := by
    ext B B'
    simp [unitFormCurrentWith_apply]
  rw [reFormL2Operator_unitFormSumWith, h, reFormL2Operator_zero, smul_zero, sub_zero]

/-- **The operator of the form for operators `Bop`, `H₁` and a current `j`** (Core
`def:unit-form`(ii); `unitFormWith`): the form is the symmetrisation `½(β + βᵀ)` of the sum `β`
of its terms, so `M_Δ = ½(M_β + M_βᵀ)` (`reFormL2Operator_flip`). -/
theorem reFormL2Operator_unitFormWith :
    reFormL2Operator hG (unitFormWith d Bop H₁ j) =
      (2 : ℝ)⁻¹ • (reFormL2Operator hG (unitFormSumWith d Bop H₁ j) +
        (reFormL2Operator hG (unitFormSumWith d Bop H₁ j)).adjoint) := by
  rw [unitFormWith, ← reFormL2Operator_flip, ← reFormL2Operator_add,
    ← reFormL2Operator_ofReal_smul]
  norm_num

/-- **Where the operator of the sum of the terms is symmetric, it is that of the form**:
`½(M_β + M_βᵀ) = M_β` (`reFormL2Operator_unitFormWith`). -/
theorem reFormL2Operator_unitFormWith_of_isSymmetric
    (h : (reFormL2Operator hG (unitFormSumWith d Bop H₁ j)).IsSymmetric) :
    reFormL2Operator hG (unitFormWith d Bop H₁ j) =
      reFormL2Operator hG (unitFormSumWith d Bop H₁ j) := by
  rw [reFormL2Operator_unitFormWith, h.adjoint_eq, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

end With

namespace UnitFormData

variable [NeZero N] {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)

/-- **The operator of the sum `β` of the terms of `Δ`** (Core `eq:unit-form`):
`M_β = M_block - 2 M_current + M_gauge`, the operators of the real parts of the three terms
`⟨B, ((Q G₁ Q^*)⁻¹ - 𝖺) B'⟩` (`unitFormBlock`), `⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩` (`unitFormCurrent`)
and `𝐆^{(2)}` (`unitGaugeForm`); `reFormL2Operator_unitFormSumWith` at the operators of the
pair. -/
theorem reFormL2Operator_unitFormSum :
    reFormL2Operator hG (unitFormSum hG d) =
      reFormL2Operator hG (unitFormBlock hG d) -
          (2 : ℝ) • reFormL2Operator hG (unitFormCurrent hG d) +
        reFormL2Operator hG (unitGaugeForm L d.config d.gaugeSites) :=
  reFormL2Operator_unitFormSumWith hG d _ _ _

/-- **The operator `M_Δ` of the form of the unit lattice** (Core `def:unit-form`(ii)): `Δ` is the
symmetrisation `½(β + βᵀ)` of the sum `β` of its terms (`unitForm`), so `M_Δ = ½(M_β + M_βᵀ)`
(`reFormL2Operator_unitFormWith` at the operators of the pair). -/
theorem reFormL2Operator_unitForm :
    reFormL2Operator hG (unitForm hG d) =
      (2 : ℝ)⁻¹ • (reFormL2Operator hG (unitFormSum hG d) +
        (reFormL2Operator hG (unitFormSum hG d)).adjoint) :=
  reFormL2Operator_unitFormWith hG d _ _ _

end UnitFormData

end CoreLean.WilsonLoop
