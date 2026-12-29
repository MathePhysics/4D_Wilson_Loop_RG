module

public import CoreLean.WilsonLoop.Core.BlochHessianDefect
public import CoreLean.WilsonLoop.Core.LieCCompression
public import CoreLean.WilsonLoop.Core.StepHessianBridge
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormConj

/-!
# The Hessian difference on Bloch fields

The form `β(A', A) = T(j, φ_{A'}, A) + T(j, φ_A, A') - T(j, φ_A, D φ_{A'})` of Supplement
`S-eq:hessian-difference` on complex Bloch fields, bounded term by term by `S-eq:defect-bloch`
(`Core/BlochHessianDefect.lean`), and its relation to the real operators.

## Main definitions

* `complexHessianDefectForm hG U`: the form `T(j, λ, A)` of `S-eq:hessian-defect` at the spacing
  `1` with an independent complex current, on the `𝔤^c`-valued fields.
* `lieCCellDefectBound hG s j l A`: the right side of `S-eq:defect-bloch` for these fields.

## Main statements

* `sesqExtend_hessianDifferenceForm`: the sesquilinear extension of the real form `β` is the
  complex form of the extended maps, the second field conjugated.
* `norm_inv_card_mul_complexHessianDefectForm_le`: `S-eq:defect-bloch` for the `𝔤^c`-valued
  fields.
* `norm_inv_card_mul_hessianDifferenceForm_le`: the bound of `β` on Bloch fields.
* `norm_inv_card_mul_symm_hessianDifferenceForm_le`: the bound of the symmetric part of `β`, the
  form of the operator `K(U, j)` for an independent current (`inner_hessianDifference`).
* `symm_hessianDifferenceForm_of_apply_eq_zero`: the symmetric part is `T(j, φ_A, A')` where
  `φ_{A'} = 0`.

## Implementation notes

The derivative `D` and the gauge parameter `φ` are arbitrary linear maps. With
`φ = (DᵀD)⁻¹ Dᵀ` the form is that of `K(U, j)`. The parameter `λ = G'RDᵀ` of the Landau gauge will
give that of `Δ'_π(U, j)`. The bounds ask of the fields, and of `φ_A` and `D φ_A`, only
that the norms of their values are periodic (`IsHsPeriodic`). For Bloch fields of any characters
this is `IsHsPeriodic.of_smul`; `φ_A` and `D φ_A` are Bloch fields for the maps of a translation
invariant background by `Representation.IsIntertwiningMap.mapsTo_isotypic`.

## References

Supplement `S-eq:hessian-defect`, `S-eq:hessian-difference`, `S-eq:defect-bloch`,
`S-prop:top-level` (b), (c); Core `def:landau-operators`(i), `eq:gauge-defect`.
-/

@[expose] public section

open LinearMap AddAction
open _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean.WilsonLoop

section Zero

variable {R E F : Type*} [Field R] [NeZero (2 : R)] [AddCommGroup E] [Module R E] [AddCommGroup F]
  [Module R F]

/-- **The symmetric part of the Hessian difference where one gauge parameter vanishes**
(Supplement `S-prop:top-level` (c), quadratic term): if `φ_{A'} = 0`, then
`½ (β(A', A) + β(A, A')) = T(φ_A, A')`. -/
theorem symm_hessianDifferenceForm_of_apply_eq_zero (D : F →ₗ[R] E) (φ : E →ₗ[R] F)
    (T : F →ₗ[R] E →ₗ[R] R) {A' : E} (h : φ A' = 0) (A : E) :
    2⁻¹ * (hessianDifferenceForm D φ T A' A + hessianDifferenceForm D φ T A A') = T (φ A) A' := by
  simp only [hessianDifferenceForm_apply, h, map_zero, LinearMap.zero_apply, zero_add, sub_zero,
    add_zero]
  rw [← two_mul, inv_mul_cancel_left₀ two_ne_zero]

end Zero

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

local notation "𝔤ᶜ" => G.lieCSubmodule hG
local notation "L2₀" => LieSpace.L2 hG (Site n)
local notation "L2₁" => LieSpace.L2 hG (Fin 4 × Site n)
local notation "e₀" => RealForm.piLp (fun _ : Site n ↦ LieSpace.realForm hG) 2
local notation "e₁" => RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2

variable (n) in
/-- The inclusion of the `𝔤^c`-valued functions on the bonds into upstream's `1`-forms, the complex
linear extension of `LieSpace.valForm1L2` (`valForm1LieC_incl`). -/
def valForm1LieC : (Fin 4 × Site n → 𝔤ᶜ) →ₗ[ℂ] Form1 N n :=
  (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)).toLinearMap ∘ₗ
    LieSpace.valLieC hG _

omit [NeZero n] in
@[simp]
theorem valForm1LieC_apply (F : Fin 4 × Site n → 𝔤ᶜ) (μ : Fin 4) (x : Site n) :
    valForm1LieC hG n F μ x = F (μ, x) :=
  rfl

omit [NeZero n] in
@[simp]
theorem valForm1LieC_incl (f : L2₁) :
    valForm1LieC hG n ((e₁).incl f) = LieSpace.valForm1L2 hG n f :=
  congrArg (LinearEquiv.curry ℂ _ (Fin 4) (Site n)) (LieSpace.valLieC_piLp_incl f)

/-- **The complex form `T(j, λ, A) = ½ ⟨X_λ(A), j⟩`** (Supplement `S-eq:hessian-defect`) of the
`𝔤^c`-valued fields at the spacing `1`, linear in the independent current `j`: the complex
trilinear extension of `hessianDefectForm` (`complexHessianDefectForm_incl`). -/
def complexHessianDefectForm (U : Config N n) :
    (Fin 4 × Site n → 𝔤ᶜ) →ₗ[ℂ] (Site n → 𝔤ᶜ) →ₗ[ℂ] (Fin 4 × Site n → 𝔤ᶜ) →ₗ[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • PairConcrete.currentPairing 1 ((PairConcrete.defect1 U).compl₁₂
    (LieSpace.valLieC hG _) (valForm1LieC hG n)) ∘ₗ valForm1LieC hG n

theorem complexHessianDefectForm_apply (U : Config N n) (j : Fin 4 × Site n → 𝔤ᶜ)
    (l : Site n → 𝔤ᶜ) (A : Fin 4 × Site n → 𝔤ᶜ) :
    complexHessianDefectForm hG U j l A = 2⁻¹ * ConcretePairing.pairForm1 1
      (PairConcrete.defect1 U (LieSpace.valLieC hG _ l) (valForm1LieC hG n A))
      (valForm1LieC hG n j) :=
  rfl

/-- **On the `𝔤`-valued fields the complex form is the real one**, at a configuration with values
in `G`. -/
@[simp]
theorem complexHessianDefectForm_incl {U : Config N n} (hU : LatticeKappa.IsGField G U) (j : L2₁)
    (l : L2₀) (A : L2₁) :
    complexHessianDefectForm hG U ((e₁).incl j) ((e₀).incl l) ((e₁).incl A) =
      (hessianDefectForm hG U j l A : ℂ) := by
  rw [complexHessianDefectForm_apply, LieSpace.valLieC_piLp_incl, valForm1LieC_incl,
    valForm1LieC_incl, half_pairForm1_defect1_valForm1L2 hG hU, one_pow, one_mul]

/-- **The complex form of the Hessian difference** (Supplement `S-eq:hessian-difference`): the
sesquilinear extension of the real form `β` of a derivative `D` and a gauge parameter `φ` is the
bilinear form of their complex extensions at the first field and the conjugate of the second. -/
theorem sesqExtend_hessianDifferenceForm {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (D : L2₀ →ₗ[ℝ] L2₁) (φ : L2₁ →ₗ[ℝ] L2₀) (j : L2₁) (x y : Fin 4 × Site n → 𝔤ᶜ) :
    (e₁).sesqExtend (hessianDifferenceForm D φ (hessianDefectForm hG U j)) x y =
      hessianDifferenceForm ((e₀).extendHom e₁ D) ((e₁).extendHom e₀ φ)
        (complexHessianDefectForm hG U ((e₁).incl j)) x ((e₁).conjₛₗ y) := by
  have h : (e₁).sesqExtend (hessianDifferenceForm D φ (hessianDefectForm hG U j)) =
      (hessianDifferenceForm ((e₀).extendHom e₁ D) ((e₁).extendHom e₀ φ)
        (complexHessianDefectForm hG U ((e₁).incl j))).compl₂ (e₁).conjₛₗ :=
    (e₁).sesq_ext _ fun a b ↦ by
      rw [RealForm.sesqExtend_incl_incl, LinearMap.compl₂_apply, RealForm.conjₛₗ_incl]
      simp only [hessianDifferenceForm_apply, RealForm.extendHom_incl,
        complexHessianDefectForm_incl hG hU, Complex.ofReal_add, Complex.ofReal_sub]
  rw [h, LinearMap.compl₂_apply]

/-- The right side of `S-eq:defect-bloch` for `𝔤^c`-valued fields, on the cell `s`, times the volume
of the cell in the units of the fine lattice. -/
def lieCCellDefectBound {D : Type*} [Fintype D] (s : D → Site n) (j : Fin 4 × Site n → 𝔤ᶜ)
    (l : Site n → 𝔤ᶜ) (A : Fin 4 × Site n → 𝔤ᶜ) : ℝ :=
  Fintype.card D * cellDefectBound s (valForm1LieC hG n j) (LieSpace.valLieC hG (Site n) l)
    (valForm1LieC hG n A)

section Bloch

variable {D : Type*} [Fintype D] {H : Type*} [AddCommGroup H] [Fintype H] {ρ : H →+ Site n}
  (c : @FundamentalChart H D (Site n) _ (AddAction.compHom _ ρ))
  {U : Config N n} (hU : LatticeKappa.IsGField G U) {j A' A : Fin 4 × Site n → G.lieCSubmodule hG}
  (hj : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n j μ))

local notation "ι" =>
  (fun t ↦ @FundamentalChart.equiv H D (Site n) _ (AddAction.compHom _ ρ) c (0, t))

include hU hj in
/-- **`S-eq:defect-bloch` for the `𝔤^c`-valued fields**: the pairing `T(j, λ, A)` per cell, for
fields with periodic norms, among them the Bloch fields of any three characters. -/
theorem norm_inv_card_mul_complexHessianDefectForm_le {l : Site n → 𝔤ᶜ}
    (hl : IsHsPeriodic ρ (LieSpace.valLieC hG _ l))
    (hA : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n A μ)) :
    ‖(Fintype.card H : ℂ)⁻¹ * complexHessianDefectForm hG U j l A‖ ≤
      lieCCellDefectBound hG ι j l A := by
  have h := norm_inv_card_mul_half_pairForm1_defect1_le c _ _ hU hj hl hA 1
  rwa [norm_one, one_pow, one_mul] at h

variable {Dd : (Site n → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Site n → G.lieCSubmodule hG)}
  {φ : (Fin 4 × Site n → G.lieCSubmodule hG) →ₗ[ℂ] (Site n → G.lieCSubmodule hG)}
  (hA' : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n A' μ))
  (hφ' : IsHsPeriodic ρ (LieSpace.valLieC hG _ (φ A')))
  (hA : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n A μ))
  (hφ : IsHsPeriodic ρ (LieSpace.valLieC hG _ (φ A)))
  (hDφ' : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n (Dd (φ A')) μ))

include hU hj hA' hφ' hA hφ hDφ' in
/-- **The Hessian difference `S-eq:hessian-difference` on Bloch fields, per cell**, bounded term
by term by `S-eq:defect-bloch`. -/
theorem norm_inv_card_mul_hessianDifferenceForm_le :
    ‖(Fintype.card H : ℂ)⁻¹ *
        hessianDifferenceForm Dd φ (complexHessianDefectForm hG U j) A' A‖ ≤
      lieCCellDefectBound hG ι j (φ A') A +
        lieCCellDefectBound hG ι j (φ A) A' +
        lieCCellDefectBound hG ι j (φ A) (Dd (φ A')) := by
  rw [hessianDifferenceForm_apply, mul_sub, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (norm_inv_card_mul_complexHessianDefectForm_le hG c hU hj hφ' hA)
    (norm_inv_card_mul_complexHessianDefectForm_le hG c hU hj hφ hA')))
    (norm_inv_card_mul_complexHessianDefectForm_le hG c hU hj hφ hDφ'))

include hU hj hA' hφ' hA hφ hDφ' in
/-- **The symmetric part of the Hessian difference on Bloch fields, per cell**: the form of the
operator `K(U, j)` for an independent current (`inner_hessianDifference`). The two gradient terms
have the weight one half each. -/
theorem norm_inv_card_mul_symm_hessianDifferenceForm_le
    (hDφ : ∀ μ, IsHsPeriodic ρ (valForm1LieC hG n (Dd (φ A)) μ)) :
    ‖(Fintype.card H : ℂ)⁻¹ *
        (2⁻¹ * (hessianDifferenceForm Dd φ (complexHessianDefectForm hG U j) A' A +
          hessianDifferenceForm Dd φ (complexHessianDefectForm hG U j) A A'))‖ ≤
      lieCCellDefectBound hG ι j (φ A') A +
        lieCCellDefectBound hG ι j (φ A) A' +
        2⁻¹ * (lieCCellDefectBound hG ι j (φ A) (Dd (φ A')) +
          lieCCellDefectBound hG ι j (φ A') (Dd (φ A))) := by
  have h := norm_inv_card_mul_hessianDifferenceForm_le hG c hU hj hA' hφ' hA hφ hDφ'
  have h' := norm_inv_card_mul_hessianDifferenceForm_le hG c hU hj hA hφ hA' hφ' hDφ
  rw [mul_left_comm, mul_add, norm_mul, norm_inv, Complex.norm_ofNat]
  linarith [norm_add_le ((Fintype.card H : ℂ)⁻¹ *
      hessianDifferenceForm Dd φ (complexHessianDefectForm hG U j) A' A)
    ((Fintype.card H : ℂ)⁻¹ *
      hessianDifferenceForm Dd φ (complexHessianDefectForm hG U j) A A')]

end Bloch

end CoreLean.WilsonLoop
