module

public import CoreLean.WilsonLoop.Core.BondStencilConstantField
public import CoreLean.WilsonLoop.Core.HessianDifference
public import CoreLean.WilsonLoop.Core.VertexSymbolsZeroMomentum

/-!
# `𝐇 D = 0` at the flat constant fields, and its symbols at zero external momentum

Supplement `S-prop:bare-polarisation`, Step 2 ("the identity `𝐇 D = 𝒩_U(J)`") and
`S-eq:hessian-defect`.  At a configuration whose plaquettes are all trivial the current
`J(U) = D^*_U F(U)` vanishes, so the gauge covariance `𝐇(U) D_U = 𝒩_U(J(U))`
(`hessianDefect_current`) reads `𝐇(U) D_U = 0`
(`levelHessian_comp_covariantDerivative_of_plaq_eq_one`).  The constant fields along one
direction `X` of `𝔤`, `b(μ, x) = c_μ X`, are such configurations: `U_μ = e^{ic_μ X}` commute
(`plaq_expField_const_eq_one`).

Both `b ↦ 𝐇(e^{ib})` and `b ↦ D_{e^{ib}}` are bond-local stencils, so this identity on every torus
gives the vanishing of the composite of their symbols at these constant fields
(`bondStencilSymbolAt_comp_eq_zero_of_forall_torus`), and its derivatives along them give the
Leibniz rules of the vertices at zero external momentum: the symbols of `𝐇 D` vanish at `p = 0`
to second order (`vanishesAtZeroMomentum_bareLevelHessianSymbols_comp`),
`𝐇₁(ℓ, 0) D₀(ℓ) + 𝐇₀(ℓ) D₁(ℓ, 0) = 0` and its analogue of second order.

## Main statements

* `levelHessian_comp_covariantDerivative_of_plaq_eq_one`: `𝐇(U) D_U = 0` at a flat configuration.
* `plaq_expField_const_eq_one`: the constant fields along one direction are flat.
* `bondStencilSymbolAt_levelHessianCoeff_comp_covariantDerivativeCoeff`: the symbols of `𝐇` and
  `D` compose to `0` at these fields.
* `bondStencilSymbolAt_levelHessianCoeff_zero`, `bondStencilSymbolAt_covariantDerivativeCoeff_zero`:
  the symbols at the field `0` are `hessianSymbol` and `forwardDifferenceSymbol`.
* `vanishesAtZeroMomentum_bareLevelHessianSymbols_comp`: the symbols of `𝐇 D` vanish at zero
  external momentum.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:hessian-defect`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open AddAction Representation
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### Flat configurations -/

section Flat

variable {n : ℕ} [NeZero n]

/-- **`𝐇 D = 0` at a flat configuration** (Supplement `S-eq:hessian-defect` at `J(U) = 0`): at a
configuration with values in `G` and in `G^c` whose plaquettes are all trivial, the current
vanishes (`current_apply_eq_zero_of_six`), so `𝐇(U) D_U = 𝒩_U(J(U)) = 0`
(`hessianDefect_current`). -/
theorem levelHessian_comp_covariantDerivative_of_plaq_eq_one [NeZero N] {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (hUc : ∀ μ x, U μ x ∈ G.complexified)
    (hflat : ∀ μ ν x, plaq U μ ν x = 1) :
    levelHessian hG U ∘ₗ covariantDerivative hG 1 U = 0 := by
  have hJ : current 1 hG U = 0 := funext fun μ ↦ funext fun x ↦
    current_apply_eq_zero_of_six 1 hG fun ν _ ↦ ⟨hflat _ _ _, hflat _ _ _⟩
  rw [← hessianDefect_current hG U hU hUc, hJ, map_zero, map_zero]

omit [NeZero n] in
/-- The configuration of the constant field `b(μ, x) = β_μ` in the exponential chart at `1`. -/
theorem toConfig_expField_const_apply (β : Fin 4 → LieSpace hG) (μ : Fin 4) (x : Site n) :
    (expField hG 1 fun b ↦ β b.1).toConfig μ x = expU (Complex.I • LieSpace.val (β μ)) := by
  simp [expField_apply, GField.toConfig_apply]

/-- **The constant fields along one direction are flat**: if `β_μ = c_μ X` for a fixed `X ∈ 𝔤`,
the links `U_μ = e^{ic_μ X}` of the configuration commute, so its plaquettes
`U_μ U_ν U_μ⁻¹ U_ν⁻¹` are trivial. -/
theorem plaq_expField_const_eq_one {X : LieSpace hG} {β : Fin 4 → LieSpace hG}
    (hβ : ∀ μ, β μ ∈ ℝ ∙ X) (μ ν : Fin 4) (x : Site n) :
    plaq (expField hG 1 fun b ↦ β b.1).toConfig μ ν x = 1 := by
  choose c hc using fun μ ↦ Submodule.mem_span_singleton.1 (hβ μ)
  have hcomm : Commute (expU (Complex.I • LieSpace.val (β μ)))
      (expU (Complex.I • LieSpace.val (β ν))) := by
    rw [← hc μ, ← hc ν, LieSpace.val_real_smul, LieSpace.val_real_smul, smul_smul, smul_smul]
    have h := ((Commute.refl (LieSpace.val X)).smul_left (Complex.I * c μ)).smul_right
      (Complex.I * c ν)
    rw [Commute, SemiconjBy, ← expU_add_of_commute h, ← expU_add_of_commute h.symm, add_comm]
  rw [plaq_eq]
  simp only [toConfig_expField_const_apply]
  rw [hcomm.eq, mul_inv_cancel_right, mul_inv_cancel]

omit [NeZero n] in
/-- The configurations of the gauge fields `e^{ib}` lie in `G^c`. -/
theorem toConfig_expField_mem_complexified (b : Fin 4 × Site n → LieSpace hG) (μ : Fin 4)
    (x : Site n) : (expField hG 1 b).toConfig μ x ∈ G.complexified := by
  have h : (expField hG 1 b).toConfig μ x = expU (Complex.I • LieSpace.val (b (μ, x))) := by
    simp [expField_apply, GField.toConfig_apply]
  rw [h]
  exact Subgroup.subset_closure ⟨_, G.lie_subset_lieC (LieSpace.val_mem _), rfl⟩

end Flat

/-! ### The symbols at the constant fields -/

section Symbols

attribute [local instance] AddAction.prodSnd

variable [NeZero N]

/-- **`𝐇 D = 0` at the constant fields along one direction** on every torus: the families
`b ↦ 𝐇(e^{ib})` and `b ↦ D_{e^{ib}}` compose to `0` there (`plaq_expField_const_eq_one`,
`levelHessian_comp_covariantDerivative_of_plaq_eq_one`). -/
theorem bareLevelHessianFamily_comp_bareCovariantDerivativeFamily_const {K : ℕ} [NeZero K]
    {X : LieSpace hG} {β : Fin 4 → LieSpace hG} (hβ : ∀ μ, β μ ∈ ℝ ∙ X) :
    (bareLevelHessianFamily hG (K := K) fun b ↦ β b.1).comp
      (bareCovariantDerivativeFamily hG (K := K) fun b ↦ β b.1) = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h := LinearMap.congr_fun (levelHessian_comp_covariantDerivative_of_plaq_eq_one hG
    (GField.isGField_toConfig _) (toConfig_expField_mem_complexified hG _)
    (plaq_expField_const_eq_one hG hβ)) f
  simpa [bareFamily, bareMapFamily] using h

/-- **The symbols of `𝐇` and `D` compose to `0` at the constant fields along one direction**:
`σ_𝐇(β)(p') σ_D(β)(p') = 0` for `β_μ = c_μ X`, from `𝐇 D = 0` there on every torus
(`bareLevelHessianFamily_comp_bareCovariantDerivativeFamily_const`,
`bondStencilSymbolAt_comp_eq_zero_of_forall_torus`). -/
theorem bondStencilSymbolAt_levelHessianCoeff_comp_covariantDerivativeCoeff {X : LieSpace hG}
    {β : Fin 4 → LieSpace hG} (hβ : ∀ μ, β μ ∈ ℝ ∙ X) (p' : EuclideanSpace ℝ (Fin 4)) :
    bondStencilSymbolAt (LieSpace.realForm hG) (LieSpace.realForm hG) levelHessianShift
        levelHessianSlotDir (levelHessianCoeff hG) β p' ∘ₗ
      bondStencilSymbolAt (LieSpace.realForm hG) (LieSpace.realForm hG) (unitShift 1) id
        (covariantDerivativeCoeff hG) β p' = 0 :=
  bondStencilSymbolAt_comp_eq_zero_of_forall_torus (LieSpace.realForm hG) (LieSpace.realForm hG)
    (unitShift 1) id (covariantDerivativeCoeff hG) 0 (LieSpace.realForm hG)
    (fun K ↦ isBondLocalStencil_bareLevelHessianFamily hG K)
    (fun K ↦ isBondLocalStencil_bareCovariantDerivativeFamily hG K)
    (fun _ ↦ bareLevelHessianFamily_comp_bareCovariantDerivativeFamily_const hG hβ) p'

/-- **The symbol of the level Hessian at the field `0` is `hessianSymbol`**: both are the fibre
symbol of `𝐇(1)` (`hasFibreSymbol_extend_levelHessian_one`,
`bondStencilSymbolAt_eq_of_hasFibreSymbol`). -/
theorem bondStencilSymbolAt_levelHessianCoeff_zero :
    bondStencilSymbolAt (LieSpace.realForm hG) (LieSpace.realForm hG) levelHessianShift
      levelHessianSlotDir (levelHessianCoeff hG) 0 = hessianSymbol hG := by
  refine bondStencilSymbolAt_eq_of_hasFibreSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
    _ _ _ _ (fun K ↦ isBondLocalStencil_bareLevelHessianFamily hG K) (f := hessianSymbol hG)
    ?_ ?_ ?_
  · unfold hessianSymbol
    exact weaklyContDiff_stencilSymbol _ _
  · intro p ℓ hℓ
    unfold hessianSymbol
    exact stencilSymbol_add_of_mem_cubicLattice _ _ p hℓ
  · convert hasFibreSymbol_extend_levelHessian_one hG ⊤ using 1
    funext K
    rw [show (fun b : Fin 4 × Site K ↦ (0 : Fin 4 → LieSpace hG) b.1) = 0 from rfl,
      bareLevelHessianFamily, bareFamily_zero, LinearMap.coe_toContinuousLinearMap,
      RealForm.extendHom_self]

omit [NeZero N] in
/-- **The symbol of the covariant derivative at the field `0` is `forwardDifferenceSymbol`**: both
are the fibre symbol of `D_1` (`hasFibreSymbol_extendHom_covariantDerivative_one`,
`bondStencilSymbolAt_eq_of_hasFibreSymbol`). -/
theorem bondStencilSymbolAt_covariantDerivativeCoeff_zero :
    bondStencilSymbolAt (LieSpace.realForm hG) (LieSpace.realForm hG) (unitShift 1) id
      (covariantDerivativeCoeff hG) 0 = forwardDifferenceSymbol hG := by
  refine bondStencilSymbolAt_eq_of_hasFibreSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
    _ _ _ _ (fun K ↦ isBondLocalStencil_bareCovariantDerivativeFamily hG K)
    (f := forwardDifferenceSymbol hG) ?_ ?_ ?_
  · unfold forwardDifferenceSymbol
    exact (weaklyContDiff_stencilSymbol _ _).linearMap_comp_right _
  · intro p ℓ hℓ
    unfold forwardDifferenceSymbol
    rw [stencilSymbol_add_of_mem_cubicLattice _ _ p hℓ]
  · convert hasFibreSymbol_extendHom_covariantDerivative_one hG 1 ⊤ using 1
    · funext K
      rw [show (fun b : Fin 4 × Site K ↦ (0 : Fin 4 → LieSpace hG) b.1) = 0 from rfl,
        bareCovariantDerivativeFamily, bareMapFamily_zero, LinearMap.coe_toContinuousLinearMap,
        Complex.ofReal_one]
    · simp

private theorem vanishesAtZeroMomentum_bareLevelHessianSymbols_comp_of_neZero
    (p' : EuclideanSpace ℝ (Fin 4)) :
    ((bareLevelHessianSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).VanishesAtZeroMomentum p' := by
  refine VertexSymbols.vanishesAtZeroMomentum_comp_of_bondStencil (e₀ := LieSpace.realForm hG)
    (e₀' := LieSpace.realForm hG) (e₀'' := LieSpace.realForm hG) (v := unitShift 1) (κ := id)
    (C := covariantDerivativeCoeff hG) (w := 0) (vA := levelHessianShift)
    (κA := levelHessianSlotDir) (wA := levelHessianSlotOffset) (CA := levelHessianCoeff hG)
    (L := fun X ↦ Submodule.pi Set.univ fun _ ↦ ℝ ∙ X) (fun r d'' d' ↦ ?_) (fun r d' d ↦ ?_)
    (fun ν X ↦ ?_) (fun X β hβ ↦ ?_) ?_ (fun ν X ↦ ?_) (fun μ X ↦ ?_) (fun μ ν X ↦ ?_) ?_
    (fun ν X ↦ ?_) (fun μ X ↦ ?_) (fun μ ν X ↦ ?_)
  · exact contDiffAt_levelHessianCoeff hG r d'' d' 0
  · exact contDiffAt_covariantDerivativeCoeff hG r d' d
  · intro μ _
    rcases eq_or_ne μ ν with rfl | h
    · simp [Submodule.mem_span_singleton_self X]
    · simp [h]
  · exact bondStencilSymbolAt_levelHessianCoeff_comp_covariantDerivativeCoeff hG
      (fun μ ↦ hβ μ (Set.mem_univ μ)) p'
  · rw [bondStencilSymbolAt_levelHessianCoeff_zero, bareLevelHessianSymbols_f₀]
  · rw [bareLevelHessianSymbols_s₁]
  · rw [bareLevelHessianSymbols_s₁']
    beta_reduce
    rw [neg_zero]
  · rw [bareLevelHessianSymbols_s₂]
  · rw [bondStencilSymbolAt_covariantDerivativeCoeff_zero, bareCovariantDerivativeSymbols_f₀]
  · rw [bondStencilVertexSymbol_covariantDerivativeCoeff, bareCovariantDerivativeSymbols_s₁]
  · rw [bondStencilVertexSymbol_covariantDerivativeCoeff, bareCovariantDerivativeSymbols_s₁']
  · rw [bondStencilVertexSymbol₂_covariantDerivativeCoeff, bareCovariantDerivativeSymbols_s₂]

end Symbols

/-- **The symbols of `𝐇 D` vanish at zero external momentum** (Supplement
`S-prop:bare-polarisation`, Step 2; `S-eq:hessian-defect`): at every internal momentum `p'`,
* `𝐇₀(p') D₀(p') = 0`;
* `𝐇₁(p', 0)_ν[X] D₀(p') + 𝐇₀(p') D₁(p', 0)_ν[X] = 0`, and the same for the conjugate vertices;
* `𝐇₂(p', 0) D₀ + 𝐇₁'(p', 0) D₁(p', 0) + 𝐇₁(p', 0) D₁'(p', 0) + 𝐇₀ D₂(p', 0) = 0`.

These are the derivatives of first and second order along `X` of `σ_𝐇(β) σ_D(β) = 0` at the
constant fields `β_μ = c_μ X`
(`bondStencilSymbolAt_levelHessianCoeff_comp_covariantDerivativeCoeff`,
`VertexSymbols.vanishesAtZeroMomentum_comp_of_bondStencil`): in the source's terms,
`𝐇 D = 𝒩_U(J)` with `J = 0` exactly at the constant fields along one direction, which are
flat.  For `N = 0` the symbols vanish, as `𝔤^c = 0`. -/
theorem vanishesAtZeroMomentum_bareLevelHessianSymbols_comp (p' : EuclideanSpace ℝ (Fin 4)) :
    ((bareLevelHessianSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).VanishesAtZeroMomentum p' := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact ⟨Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩
  · have : NeZero N := ⟨hN⟩
    exact vanishesAtZeroMomentum_bareLevelHessianSymbols_comp_of_neZero hG p'

end CoreLean.WilsonLoop
