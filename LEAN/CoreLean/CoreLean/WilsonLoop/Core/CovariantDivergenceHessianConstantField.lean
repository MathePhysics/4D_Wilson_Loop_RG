module

public import CoreLean.WilsonLoop.Core.HessianCovariantDerivativeConstantField

/-!
# `Dᵀ 𝐇 = 0` at the flat constant fields, and its symbols at zero external momentum

Supplement `S-prop:bare-polarisation`, Step 3: in the part of second order in the external
momentum of the factor `(Dᵀ D)⁻² Dᵀ 𝐇_S D`, the term through `Dᵀ 𝐇` drops, since `D_Uᵀ 𝐇(U) = 0`
at the flat configurations: it is the adjoint of `𝐇(U) D_U = 𝒩_U(J(U)) = 0`
(`levelHessian_comp_covariantDerivative_of_plaq_eq_one`), `𝐇(U)` being symmetric
(`isSymmetric_levelHessian`).  The constant fields along one direction `X` of `𝔤` are flat, and
both `b ↦ D_{e^{ib}}ᵀ` and `b ↦ 𝐇(e^{ib})` are bond-local stencils, so the symbols of `Dᵀ 𝐇`
vanish at zero external momentum, as those of `𝐇 D`
(`vanishesAtZeroMomentum_bareLevelHessianSymbols_comp`).

The adjoint is taken on every torus, where the operators act on spaces with inner products; no
adjoint of the symbols of the vertices is needed.

## Main statements

* `adjoint_covariantDerivative_levelHessian_of_plaq_eq_one`: `D_Uᵀ 𝐇(U) = 0` at a flat
  configuration.
* `bondStencilSymbolAt_adjointCovariantDerivativeCoeff_comp_levelHessianCoeff`: the symbols of
  `Dᵀ` and `𝐇` compose to `0` at the constant fields along one direction.
* `bondStencilSymbolAt_adjointCovariantDerivativeCoeff_zero`: the symbol of `Dᵀ` at the field `0`
  is `backwardDifferenceSymbol`.
* `vanishesAtZeroMomentum_bareAdjointCovariantDerivativeSymbols_comp`: the symbols of `Dᵀ 𝐇`
  vanish at zero external momentum.

## References

* Supplement `S-prop:bare-polarisation` (Steps 2 and 3), `S-eq:hessian-defect`,
  `S-eq:vertex-symbols`.
-/

@[expose] public section

open AddAction Representation
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **`Dᵀ 𝐇 = 0` at a flat configuration** (Supplement `S-eq:hessian-defect` at `J(U) = 0`): the
adjoint of `𝐇(U) D_U = 0` (`levelHessian_comp_covariantDerivative_of_plaq_eq_one`), `𝐇(U)` being
symmetric (`isSymmetric_levelHessian`). -/
theorem adjoint_covariantDerivative_levelHessian_of_plaq_eq_one [NeZero N] {n : ℕ}
    [NeZero n] {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (hUc : ∀ μ x, U μ x ∈ G.complexified) (hflat : ∀ μ ν x, plaq U μ ν x = 1)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    LinearMap.adjoint (𝕜 := ℝ) (covariantDerivative hG 1 U) (levelHessian hG U f) =
      (0 : LieSpace.L2 hG (Site n)) := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [LinearMap.adjoint_inner_left, isSymmetric_levelHessian hG U f, ← LinearMap.comp_apply,
    levelHessian_comp_covariantDerivative_of_plaq_eq_one hG hU hUc hflat, LinearMap.zero_apply,
    inner_zero_right, inner_zero_left]

section Symbols

attribute [local instance] AddAction.prodSnd

variable [NeZero N]

/-- **`Dᵀ 𝐇 = 0` at the constant fields along one direction** on every torus: the families
`b ↦ D_{e^{ib}}ᵀ` and `b ↦ 𝐇(e^{ib})` compose to `0` there (`plaq_expField_const_eq_one`,
`adjoint_covariantDerivative_levelHessian_of_plaq_eq_one`). -/
theorem bareAdjointCovariantDerivativeFamily_comp_bareLevelHessianFamily_const {K : ℕ} [NeZero K]
    {X : LieSpace hG} {β : Fin 4 → LieSpace hG} (hβ : ∀ μ, β μ ∈ ℝ ∙ X) :
    (bareAdjointCovariantDerivativeFamily hG (K := K) fun b ↦ β b.1).comp
      (bareLevelHessianFamily hG (K := K) fun b ↦ β b.1) = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h := adjoint_covariantDerivative_levelHessian_of_plaq_eq_one hG
    (GField.isGField_toConfig _) (toConfig_expField_mem_complexified hG _)
    (plaq_expField_const_eq_one hG hβ) f
  simpa [bareFamily, bareMapFamily] using h

/-- **The symbols of `Dᵀ` and `𝐇` compose to `0` at the constant fields along one direction**:
`σ_{Dᵀ}(β)(p') σ_𝐇(β)(p') = 0` for `β_μ = c_μ X`, from `Dᵀ 𝐇 = 0` there on every torus
(`bareAdjointCovariantDerivativeFamily_comp_bareLevelHessianFamily_const`,
`bondStencilSymbolAt_comp_eq_zero_of_forall_torus`). -/
theorem bondStencilSymbolAt_adjointCovariantDerivativeCoeff_comp_levelHessianCoeff
    {X : LieSpace hG} {β : Fin 4 → LieSpace hG} (hβ : ∀ μ, β μ ∈ ℝ ∙ X)
    (p' : EuclideanSpace ℝ (Fin 4)) :
    bondStencilSymbolAt (LieSpace.realForm hG) (LieSpace.realForm hG) (unitShift (-1)) id
        (adjointCovariantDerivativeCoeff hG) β p' ∘ₗ
      bondStencilSymbolAt (LieSpace.realForm hG) (LieSpace.realForm hG) levelHessianShift
        levelHessianSlotDir (levelHessianCoeff hG) β p' = 0 :=
  bondStencilSymbolAt_comp_eq_zero_of_forall_torus (LieSpace.realForm hG) (LieSpace.realForm hG)
    levelHessianShift levelHessianSlotDir (levelHessianCoeff hG) levelHessianSlotOffset
    (LieSpace.realForm hG)
    (fun K ↦ isBondLocalStencil_bareAdjointCovariantDerivativeFamily hG K)
    (fun K ↦ isBondLocalStencil_bareLevelHessianFamily hG K)
    (fun _ ↦ bareAdjointCovariantDerivativeFamily_comp_bareLevelHessianFamily_const hG hβ) p'

omit [NeZero N] in
/-- **The symbol of the adjoint of the covariant derivative at the field `0` is
`backwardDifferenceSymbol`**: both are the fibre symbol of `D_1ᵀ`
(`hasFibreSymbol_extendHom_adjoint_covariantDerivative_one`,
`bondStencilSymbolAt_eq_of_hasFibreSymbol`). -/
theorem bondStencilSymbolAt_adjointCovariantDerivativeCoeff_zero :
    bondStencilSymbolAt (LieSpace.realForm hG) (LieSpace.realForm hG) (unitShift (-1)) id
      (adjointCovariantDerivativeCoeff hG) 0 = backwardDifferenceSymbol hG := by
  refine bondStencilSymbolAt_eq_of_hasFibreSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
    _ _ _ _ (fun K ↦ isBondLocalStencil_bareAdjointCovariantDerivativeFamily hG K)
    (f := backwardDifferenceSymbol hG) ?_ ?_ ?_
  · unfold backwardDifferenceSymbol
    exact (weaklyContDiff_stencilSymbol _ _).linearMap_comp_left _
  · intro p ℓ hℓ
    unfold backwardDifferenceSymbol
    rw [stencilSymbol_add_of_mem_cubicLattice _ _ p hℓ]
  · convert hasFibreSymbol_extendHom_adjoint_covariantDerivative_one hG 1 ⊤ using 1
    · funext K
      rw [show (fun b : Fin 4 × Site K ↦ (0 : Fin 4 → LieSpace hG) b.1) = 0 from rfl,
        bareAdjointCovariantDerivativeFamily, bareMapFamily_zero,
        LinearMap.coe_toContinuousLinearMap, Complex.ofReal_one]
    · simp

private theorem vanishesAtZeroMomentum_bareAdjointCovariantDerivativeSymbols_comp_of_neZero
    (p' : EuclideanSpace ℝ (Fin 4)) :
    ((bareAdjointCovariantDerivativeSymbols hG).comp
      (bareLevelHessianSymbols hG)).VanishesAtZeroMomentum p' := by
  refine VertexSymbols.vanishesAtZeroMomentum_comp_of_bondStencil (e₀ := LieSpace.realForm hG)
    (e₀' := LieSpace.realForm hG) (e₀'' := LieSpace.realForm hG) (v := levelHessianShift)
    (κ := levelHessianSlotDir) (C := levelHessianCoeff hG) (w := levelHessianSlotOffset)
    (vA := unitShift (-1)) (κA := id) (wA := fun j ↦ unitShift (-1) (some j))
    (CA := adjointCovariantDerivativeCoeff hG)
    (L := fun X ↦ Submodule.pi Set.univ fun _ ↦ ℝ ∙ X) (fun r d'' d' ↦ ?_) (fun r d' d ↦ ?_)
    (fun ν X ↦ ?_) (fun X β hβ ↦ ?_) ?_ (fun ν X ↦ ?_) (fun μ X ↦ ?_) (fun μ ν X ↦ ?_) ?_
    (fun ν X ↦ ?_) (fun μ X ↦ ?_) (fun μ ν X ↦ ?_)
  · exact contDiffAt_adjointCovariantDerivativeCoeff hG r d'' d'
  · exact contDiffAt_levelHessianCoeff hG r d' d 0
  · intro μ _
    rcases eq_or_ne μ ν with rfl | h
    · simp [Submodule.mem_span_singleton_self X]
    · simp [h]
  · exact bondStencilSymbolAt_adjointCovariantDerivativeCoeff_comp_levelHessianCoeff hG
      (fun μ ↦ hβ μ (Set.mem_univ μ)) p'
  · rw [bondStencilSymbolAt_adjointCovariantDerivativeCoeff_zero,
      bareAdjointCovariantDerivativeSymbols_f₀]
  · rw [bondStencilVertexSymbol_adjointCovariantDerivativeCoeff,
      bareAdjointCovariantDerivativeSymbols_s₁]
  · rw [bondStencilVertexSymbol_adjointCovariantDerivativeCoeff,
      bareAdjointCovariantDerivativeSymbols_s₁']
    simp
  · rw [bondStencilVertexSymbol₂_adjointCovariantDerivativeCoeff,
      bareAdjointCovariantDerivativeSymbols_s₂]
  · rw [bondStencilSymbolAt_levelHessianCoeff_zero, bareLevelHessianSymbols_f₀]
  · rw [bareLevelHessianSymbols_s₁]
  · rw [bareLevelHessianSymbols_s₁']
    beta_reduce
    rw [neg_zero]
  · rw [bareLevelHessianSymbols_s₂]

end Symbols

/-- **The symbols of `Dᵀ 𝐇` vanish at zero external momentum** (Supplement
`S-prop:bare-polarisation`, Step 3; `S-eq:hessian-defect`): at every internal momentum `p'`,
* `D₀ᵀ(p') 𝐇₀(p') = 0`;
* `Dᵀ₁(p', 0)_ν[X] 𝐇₀(p') + D₀ᵀ(p') 𝐇₁(p', 0)_ν[X] = 0`, and the same for the conjugate vertices;
* `Dᵀ₂(p', 0) 𝐇₀ + Dᵀ₁'(p', 0) 𝐇₁(p', 0) + Dᵀ₁(p', 0) 𝐇₁'(p', 0) + D₀ᵀ 𝐇₂(p', 0) = 0`.

These are the derivatives of first and second order along `X` of `σ_{Dᵀ}(β) σ_𝐇(β) = 0` at the
constant fields `β_μ = c_μ X`
(`bondStencilSymbolAt_adjointCovariantDerivativeCoeff_comp_levelHessianCoeff`,
`VertexSymbols.vanishesAtZeroMomentum_comp_of_bondStencil`): `D_Uᵀ 𝐇(U)` is the adjoint of
`𝐇(U) D_U = 𝒩_U(J)`, with `J = 0` exactly at the constant fields along one direction, which are
flat.  For `N = 0` the symbols vanish, as `𝔤^c = 0`. -/
theorem vanishesAtZeroMomentum_bareAdjointCovariantDerivativeSymbols_comp
    (p' : EuclideanSpace ℝ (Fin 4)) :
    ((bareAdjointCovariantDerivativeSymbols hG).comp
      (bareLevelHessianSymbols hG)).VanishesAtZeroMomentum p' := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact ⟨Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩
  · have : NeZero N := ⟨hN⟩
    exact vanishesAtZeroMomentum_bareAdjointCovariantDerivativeSymbols_comp_of_neZero hG p'

end CoreLean.WilsonLoop
