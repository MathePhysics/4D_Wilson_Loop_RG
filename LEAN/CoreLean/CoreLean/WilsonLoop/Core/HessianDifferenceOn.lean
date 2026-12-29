module

public import CoreLean.WilsonLoop.Core.BlochHessianDifference
public import CoreLean.WilsonLoop.Core.HessianDifferenceTranslation
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormConjMap

/-!
# The Hessian difference on the values of a map

For a linear map `T` into the `𝔤`-valued `1`-forms the operator `Tᵀ K(U, j) T`, with `K(U, j)` the
Hessian difference of `S-eq:hessian-difference`, is linear in the current `j`.  Its complex
extension in `j` and in the arguments of `T` is given by the complex form of the Hessian difference.

## Main definitions and statements

* `hessianDifferenceOn`: `j ↦ Tᵀ K(U, j) T`.
* `isIntertwiningMap_hessianDifferenceOn_one`: at `U = 1` it commutes with the translations.
* `sesqExtend_inner_extendLinear_hessianDifferenceOn`: its form at complex fields and currents.

## References

* Supplement `S-eq:hessian-defect`, `S-eq:hessian-difference`, `S-prop:top-level` (c).
-/

@[expose] public section

open LinearMap Representation
open _root_.CoreLean.GaugeGroup
open scoped LieSpace RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

section Values

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Hessian difference on the values of `T`** as a linear map of the current:
`j ↦ Tᵀ K(U, j) T`, `K(U, j)` the operator of `S-eq:hessian-difference` for the gauge derivative
`D` and the gauge parameter `φ` (`hessianDifferenceOperator`). -/
def hessianDifferenceOn (U : Config N n)
    (D : LieSpace.L2 hG (Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n))
    (φ : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n))
    (T : V →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)) :
    LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] Module.End ℝ V where
  toFun j := T.adjoint ∘ₗ hessianDifferenceOperator D φ (hessianDefect hG U j) ∘ₗ T
  map_add' j j' := by simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c j := by simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
    RingHom.id_apply]

theorem hessianDifferenceOn_apply (U : Config N n)
    (D : LieSpace.L2 hG (Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n))
    (φ : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n))
    (T : V →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)) (j : LieSpace.L2 hG (Fin 4 × Site n)) :
    hessianDifferenceOn hG U D φ T j =
      T.adjoint ∘ₗ hessianDifferenceOperator D φ (hessianDefect hG U j) ∘ₗ T :=
  rfl

variable {H : Type*} [AddCommGroup H] {ψ : H →+ Site n}

/-- **At `U = 1` the Hessian difference on the values of `T` commutes with the translations**, if
`D`, `φ` and `T` do. -/
theorem isIntertwiningMap_hessianDifferenceOn_one {ρ : Representation ℝ (Multiplicative H) V}
    (hρ : ρ.IsUnitary) {D : LieSpace.L2 hG (Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)}
    {φ : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n)}
    {T : V →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)}
    (hD : (siteTranslationRep ψ hG).IsIntertwiningMap (bondTranslationRep ψ hG) D)
    (hφ : (bondTranslationRep ψ hG).IsIntertwiningMap (siteTranslationRep ψ hG) φ)
    (hT : ρ.IsIntertwiningMap (bondTranslationRep ψ hG) T) :
    (bondTranslationRep ψ hG).IsIntertwiningMap (ρ.linHom ρ)
      (hessianDifferenceOn hG (1 : Config N n) D φ T) := by
  have hb := isUnitary_bondTranslationRep (φ := ψ) (hG := hG)
  have hK := (isIntertwiningMap_hessianDifferenceOperator hb isUnitary_siteTranslationRep hD
    hφ).comp (isIntertwiningMap_hessianDefect_one hG (φ := ψ))
  refine ⟨fun g j ↦ ?_⟩
  have h := hK.isIntertwining g j
  simp only [LinearMap.comp_apply] at h
  rw [hessianDifferenceOn_apply, h, hessianDifferenceOn_apply,
    linHom_comp (σ := bondTranslationRep ψ hG), linHom_comp (σ := bondTranslationRep ψ hG),
    hT.linHom_apply_eq, (hT.adjoint hρ hb).linHom_apply_eq]

end Values

section Complex

local notation "𝔤ᶜ" => G.lieCSubmodule hG
local notation "L2₀" => LieSpace.L2 hG (Site n)
local notation "L2₁" => LieSpace.L2 hG (Fin 4 × Site n)
local notation "e₀" => RealForm.piLp (fun _ : Site n ↦ LieSpace.realForm hG) 2
local notation "e₁" => RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2

variable {V V₁ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup V₁] [Module ℂ V₁] (e : RealForm V V₁)
  {U : Config N n} (hU : LatticeKappa.IsGField G U) (D : LieSpace.L2 hG (Site n) →ₗ[ℝ]
    LieSpace.L2 hG (Fin 4 × Site n)) (φ : LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ]
    LieSpace.L2 hG (Site n)) (T : V →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n))

include hU in
private theorem sesqExtend_inner_extendHom_hessianDifferenceOperator (j : L2₁) (x y : V₁) :
    e.sesqExtend (innerₗ V) (e.extendHom e (T.adjoint ∘ₗ
        hessianDifferenceOperator D φ (hessianDefect hG U j) ∘ₗ T) x) y =
      2⁻¹ * (hessianDifferenceForm ((e₀).extendHom e₁ D) ((e₁).extendHom e₀ φ)
          (complexHessianDefectForm hG U ((e₁).incl j)) (e.extendHom e₁ T x)
            ((e₁).conjₛₗ (e.extendHom e₁ T y)) +
        hessianDifferenceForm ((e₀).extendHom e₁ D) ((e₁).extendHom e₀ φ)
          (complexHessianDefectForm hG U ((e₁).incl j)) ((e₁).conjₛₗ (e.extendHom e₁ T y))
            (e.extendHom e₁ T x)) := by
  set β := hessianDifferenceForm ((e₀).extendHom e₁ D) ((e₁).extendHom e₀ φ)
    (complexHessianDefectForm hG U ((e₁).incl j))
  have hβ (u v : L2₁) : β ((e₁).incl u) ((e₁).incl v) =
      (hessianDifferenceForm D φ (hessianDefectForm hG U j) u v : ℂ) := by
    have := sesqExtend_hessianDifferenceForm hG hU D φ j ((e₁).incl u) ((e₁).incl v)
    rw [RealForm.sesqExtend_incl_incl, RealForm.conjₛₗ_incl] at this
    exact this.symm
  have hK (a b : L2₁) : ((2⁻¹ : ℂ) • (β + LinearMap.flip β)) ((e₁).incl a) ((e₁).incl b) =
      (⟪b, hessianDifferenceOperator D φ (hessianDefect hG U j) a⟫ : ℂ) := by
    have h := inner_hessianDifferenceOperator D φ (hessianDefect hG U j) b a
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.flip_apply, hβ, hβ, h, smul_eq_mul]
    push_cast
    rw [add_comm]
    rfl
  rw [e.sesqExtend_inner_extendHom_adjoint_comp_comp (e₁) T hK, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.flip_apply,
    smul_eq_mul]

include hU in
/-- **The form of the Hessian difference on the values of a map, for a complex current**:
it is the symmetric part of the form `S-eq:hessian-difference` of the complex extensions, at the
values of `T̃`, the second conjugated. -/
theorem sesqExtend_inner_extendLinear_hessianDifferenceOn
    (j : Fin 4 × Site n → 𝔤ᶜ) (x y : V₁) :
    e.sesqExtend (innerₗ V) ((e₁).extendLinear (e.extendHom e ∘ₗ
      hessianDifferenceOn hG U D φ T) j x) y =
      2⁻¹ * (hessianDifferenceForm ((e₀).extendHom e₁ D) ((e₁).extendHom e₀ φ)
          (complexHessianDefectForm hG U j) (e.extendHom e₁ T x)
            ((e₁).conjₛₗ (e.extendHom e₁ T y)) +
        hessianDifferenceForm ((e₀).extendHom e₁ D) ((e₁).extendHom e₀ φ)
          (complexHessianDefectForm hG U j) ((e₁).conjₛₗ (e.extendHom e₁ T y))
            (e.extendHom e₁ T x)) := by
  rw [← (e₁).incl_reHom_add_I_smul_incl_imHom j]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    RealForm.extendLinear_incl, LinearMap.comp_apply, hessianDifferenceOn_apply, smul_eq_mul,
    sesqExtend_inner_extendHom_hessianDifferenceOperator hG e hU]
  ring

end Complex

end CoreLean.WilsonLoop
