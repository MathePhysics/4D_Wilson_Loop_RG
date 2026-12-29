module

public import CoreLean.WilsonLoop.Core.CovariantDerivativeVertices

/-!
# The fibre symbols of `𝐇`, `D Dᵀ`, `Dᵀ D` and of the Laplacians at `U = 1`

Supplement `S-sec:symbols`, "Symbols", and `S-eq:feynman-functional`: at the trivial
configuration the covariant derivative `D`, its adjoint `Dᵀ` and the Hessian `𝐇(1) = ∂ᵀ ∂` are
translation invariant finite difference operators (stencils, `HessianStencil`,
`LaplacianFibreSymbol`), so that their Bloch fibres at the plane wave of every label `q` of every
torus `(ℤ/K)⁴` are the symbols of the stencils at the momentum `p_q` (`HasFibreSymbol`):
trigonometric polynomials in `p_q` which do not depend on `K`.

At the spacing `a` the symbols of `D(1)` and `D(1)ᵀ` are `a⁻¹ f(p)` and `a⁻¹ f(p)^*`,
`f(p) = (e^{ip_μ} - 1)_μ` (`forwardDifferenceSymbol`, `backwardDifferenceSymbol`,
`hasFibreSymbol_extendHom_covariantDerivative_one`); that of `𝐇(1)` is `hessianSymbol`.  The
complex extensions of `D(1)` and `D(1)ᵀ` commute with the translations
(`isIntertwiningMap_extendHom_covariantDerivative_one`,
`isIntertwiningMap_extendHom_adjoint_covariantDerivative_one`), so the symbols of `D Dᵀ` and
`Dᵀ D` are the products of the symbols (`HasFibreSymbol.comp`).  The matrix identities of
`LaplacianFibreSymbol` give the identities of the symbols: `𝐇₀ D₀ = 0`,
`𝐇₀ + f f^* = s · 1` and `f^* f = s · 1`, `s(p) = Σ_μ |e^{ip_μ} - 1|²` (`Del0`); so `Dᵀ D` and
`𝐇 + D Dᵀ` are the lattice Laplacian (Supplement `S-eq:feynman-functional`: "At `U = 1` both
`𝐇 + D_U D_Uᵀ` and `D_Uᵀ D_U` are the lattice Laplacian, with the symbol `s(ℓ)` on each
component").

## Main definitions

* `hessianSymbol hG p`: the symbol of `𝐇(1)`, acting on the functions on the cell of the bonds.
* `gradientProjSymbol hG p`: the symbol of the projection `Π_D = D (Dᵀ D)⁻¹ Dᵀ` at `U = 1`.

## Main statements

* `hasFibreSymbol_extend_levelHessian_one`: the fibre symbol of `𝐇(1)`.
* `hasFibreSymbol_extend_covariantDerivative_comp_adjoint_one_eq_comp`,
  `hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one_eq_comp`: those of `D Dᵀ` and
  `Dᵀ D` are the products of the symbols.
* `hessianSymbol_comp_forwardDifferenceSymbol`, `backwardDifferenceSymbol_comp_hessianSymbol`,
  `hessianSymbol_add_forwardDifferenceSymbol_comp`,
  `backwardDifferenceSymbol_comp_forwardDifferenceSymbol`: `𝐇₀ D₀ = 0`, `D₀ᵀ 𝐇₀ = 0`,
  `𝐇₀ + D₀ D₀ᵀ = s · 1` and `D₀ᵀ D₀ = s · 1` on the symbols; `forwardDifferenceSymbol_apply`,
  `backwardDifferenceSymbol_apply`: the symbols of `D₀`, `D₀ᵀ` explicitly, which vanish on the
  lattice `2π ℤ⁴` (`forwardDifferenceSymbol_eq_zero_of_Del0_eq_zero`), in particular at `0`
  (`forwardDifferenceSymbol_zero`, `backwardDifferenceSymbol_zero`).
* `gradientProjSymbol`: the symbol `Π_D = f s⁻¹ f^*` of the projection onto the gradients, with
  `Π_D f = f`, `f^* Π_D = f^*`, `Π_D² = Π_D`, `𝐇₀ Π_D = Π_D 𝐇₀ = 0` and `s⁻¹ 𝐇₀ = 1 - Π_D`
  (`inv_smul_hessianSymbol`).
* `hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one`: `D(1)ᵀ D(1)` at the spacing `a`
  has the fibre symbol `a⁻² s(p) · 1`.
* `hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one`:
  `𝐇(1) + D(1) D(1)ᵀ` has the fibre symbol `s(p) · 1`.

## References

* Core `def:differences`(i), (v), `def:hessian`, `lem:covariance`(iii); Supplement
  `S-sec:symbols` ("Symbols"), `S-eq:feynman-functional`.
-/

@[expose] public section

open Filter Representation AddAction CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup
open scoped LieSpace Matrix

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The symbols -/

/-- **The symbol of the Hessian at `U = 1`** (Core `def:hessian`): the symbol of the stencil
`𝐇(1) = ∂ᵀ ∂` (`extend_levelHessian_one`) on the functions on the cell `Fin 4 × Unit` of the bonds,
whose matrix is the product `F' F` of the symbols of `∂ᵀ` and `∂`
(`scalarStencilSymbol_hessShift_hessCoeff`). -/
def hessianSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG) :=
  stencilSymbol hessShift
    (fun r i' i ↦ hessCoeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)) p

section Identities

variable (p : EuclideanSpace ℝ (Fin 4))

/-- **The Hessian annihilates the gradients on the symbols**: `𝐇₀ D₀ = 0`, the symbol form of
`levelHessian_one_comp_covariantDerivative_one` (Core `lem:covariance`(iii) at `U = 1`), from
`F' F f = 0` (`scalarStencilSymbol_hessShift_hessCoeff_mul_d0Coeff`). -/
theorem hessianSymbol_comp_forwardDifferenceSymbol :
    hessianSymbol hG p ∘ₗ forwardDifferenceSymbol hG p = 0 := by
  rw [hessianSymbol, forwardDifferenceSymbol, stencilSymbol_smul_id, stencilSymbol_smul_id,
    ← LinearMap.comp_assoc, cellOperator_smul_id_comp,
    scalarStencilSymbol_hessShift_hessCoeff_mul_d0Coeff]
  exact LinearMap.ext fun w ↦ funext fun b ↦ by simp

/-- **The symbol of `𝐇(1) + D(1) D(1)ᵀ` is the lattice Laplacian on each component**:
`𝐇₀ + f f^* = s(p) · 1`, `s(p) = Σ_μ |e^{ip_μ} - 1|²` (`Del0`;
`scalarStencilSymbol_hessShift_hessCoeff_add_mul_conjTranspose`). -/
theorem hessianSymbol_add_forwardDifferenceSymbol_comp :
    hessianSymbol hG p + forwardDifferenceSymbol hG p ∘ₗ backwardDifferenceSymbol hG p =
      (Del0 p.ofLp : ℂ) • 1 := by
  have hj : LinearMap.funLeft ℂ (G.lieCSubmodule hG) (Prod.snd : Unit × Unit → Unit) ∘ₗ
      LinearMap.funLeft ℂ _ (fun d : Unit ↦ ((), d)) = LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  rw [hessianSymbol, forwardDifferenceSymbol, backwardDifferenceSymbol, stencilSymbol_smul_id,
    stencilSymbol_smul_id, stencilSymbol_smul_id]
  simp only [LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ (LinearMap.funLeft ℂ _ fun d : Unit ↦ ((), d)), hj,
    LinearMap.id_comp, cellOperator_smul_id_comp, scalarStencilSymbol_unitShift_ds1Coeff,
    ← cellOperator_add, Module.End.one_eq_id, ← cellOperator_smul_one_smul_id,
    ← scalarStencilSymbol_hessShift_hessCoeff_add_mul_conjTranspose]
  congr 1
  funext b a
  simp [add_smul]

/-- **The symbol of `D(1)ᵀ D(1)` is the lattice Laplacian**: `f^* f = s(p) · 1`
(`conjTranspose_mul_scalarStencilSymbol_unitShift_d0Coeff`). -/
theorem backwardDifferenceSymbol_comp_forwardDifferenceSymbol :
    backwardDifferenceSymbol hG p ∘ₗ forwardDifferenceSymbol hG p = (Del0 p.ofLp : ℂ) • 1 := by
  rw [backwardDifferenceSymbol, forwardDifferenceSymbol, stencilSymbol_smul_id,
    stencilSymbol_smul_id]
  simp only [LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc (LinearMap.funLeft ℂ _ Prod.snd), cellOperator_smul_id_comp,
    scalarStencilSymbol_unitShift_ds1Coeff, conjTranspose_mul_scalarStencilSymbol_unitShift_d0Coeff,
    cellOperator_smul_one_smul_id, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp,
    Module.End.one_eq_id]
  rfl

/-- **The divergence annihilates the image of the Hessian on the symbols**: `D₀ᵀ 𝐇₀ = 0`, the
twin of `hessianSymbol_comp_forwardDifferenceSymbol`, from `𝐇₀ = s - f f^*` and `f^* f = s`:
`f^* 𝐇₀ = s f^* - (f^* f) f^* = 0`. -/
theorem backwardDifferenceSymbol_comp_hessianSymbol :
    backwardDifferenceSymbol hG p ∘ₗ hessianSymbol hG p = 0 := by
  rw [eq_sub_of_add_eq (hessianSymbol_add_forwardDifferenceSymbol_comp hG p), LinearMap.comp_sub,
    ← LinearMap.comp_assoc, backwardDifferenceSymbol_comp_forwardDifferenceSymbol]
  simp [LinearMap.comp_smul, LinearMap.smul_comp, Module.End.one_eq_id]

/-- **The symbol of `D(1)`, explicitly**: `f(p)` maps `v` to `(e^{ip_μ} - 1) v` on the component
`μ` (`scalarStencilSymbol_unitShift_d0Coeff`). -/
@[simp]
theorem forwardDifferenceSymbol_apply (v : Unit → G.lieCSubmodule hG) (b : Fin 4 × Unit) :
    forwardDifferenceSymbol hG p v b = (Complex.exp (Complex.I * p b.1) - 1) • v () := by
  rw [forwardDifferenceSymbol, stencilSymbol_smul_id, LinearMap.comp_apply, cellOperator_apply,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, scalarStencilSymbol_unitShift_d0Coeff, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.funLeft_apply]

/-- **The symbol of `D(1)ᵀ`, explicitly**: `f(p)^*` maps `A` to `Σ_μ (e^{-ip_μ} - 1) A_μ`
(`scalarStencilSymbol_unitShift_ds1Coeff`). -/
@[simp]
theorem backwardDifferenceSymbol_apply (A : Fin 4 × Unit → G.lieCSubmodule hG) (u : Unit) :
    backwardDifferenceSymbol hG p A u =
      ∑ μ, star (Complex.exp (Complex.I * p μ) - 1) • A (μ, ()) := by
  rw [backwardDifferenceSymbol, stencilSymbol_smul_id, scalarStencilSymbol_unitShift_ds1Coeff,
    LinearMap.comp_apply, LinearMap.funLeft_apply, cellOperator_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Matrix.conjTranspose_apply,
    scalarStencilSymbol_unitShift_d0Coeff, LinearMap.smul_apply, LinearMap.id_apply]

/-- **The symbol of `D(1)` vanishes on the lattice `2π ℤ⁴`**: if `s(p) = Σ_μ |e^{ip_μ} - 1|² = 0`,
every `e^{ip_μ} - 1` vanishes, hence `f(p) = 0`. -/
theorem forwardDifferenceSymbol_eq_zero_of_Del0_eq_zero (hp : Del0 p.ofLp = 0) :
    forwardDifferenceSymbol hG p = 0 := by
  have h (μ : Fin 4) : Complex.exp (Complex.I * p μ) - 1 = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦
      sq_nonneg ‖Complex.exp (Complex.I * p.ofLp μ) - 1‖).1 hp μ (Finset.mem_univ _)
    simpa using this
  exact LinearMap.ext fun v ↦ funext fun b ↦ by simp [h]

/-- **The symbol of `D(1)ᵀ` vanishes on the lattice `2π ℤ⁴`**: the twin of
`forwardDifferenceSymbol_eq_zero_of_Del0_eq_zero`. -/
theorem backwardDifferenceSymbol_eq_zero_of_Del0_eq_zero (hp : Del0 p.ofLp = 0) :
    backwardDifferenceSymbol hG p = 0 := by
  have h (μ : Fin 4) : Complex.exp (Complex.I * p μ) - 1 = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦
      sq_nonneg ‖Complex.exp (Complex.I * p.ofLp μ) - 1‖).1 hp μ (Finset.mem_univ _)
    simpa using this
  exact LinearMap.ext fun A ↦ funext fun u ↦ by simp [h]

/-- **The symbol of `D(1)` vanishes at zero momentum** (`Del0_zero`). -/
@[simp]
theorem forwardDifferenceSymbol_zero : forwardDifferenceSymbol hG 0 = 0 :=
  forwardDifferenceSymbol_eq_zero_of_Del0_eq_zero hG 0 (by simp)

/-- **The symbol of `D(1)ᵀ` vanishes at zero momentum** (`Del0_zero`). -/
@[simp]
theorem backwardDifferenceSymbol_zero : backwardDifferenceSymbol hG 0 = 0 :=
  backwardDifferenceSymbol_eq_zero_of_Del0_eq_zero hG 0 (by simp)

end Identities

/-! ### The projection onto the gradients -/

/-- **The symbol of the projection onto the gradients at `U = 1`** (Supplement
`S-prop:bare-polarisation`, Step 2: `Π_D = D (Dᵀ D)⁻¹ Dᵀ`, and `Π = 1 - Π_D`):
`Π_D(p) = f(p) s(p)⁻¹ f(p)^*`, the symbol at `0` of `1 - Π̃`, the projection of the cosets, being
`1 - Π_D` (`bareOneSubCosetRangeProjSymbols_f₀_eq_one_sub_gradientProjSymbol`). -/
def gradientProjSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG) :=
  forwardDifferenceSymbol hG p ∘ₗ ((Del0 p.ofLp : ℂ)⁻¹ • 1) ∘ₗ backwardDifferenceSymbol hG p

section GradientProj

variable {p : EuclideanSpace ℝ (Fin 4)}

theorem gradientProjSymbol_eq (p : EuclideanSpace ℝ (Fin 4)) : gradientProjSymbol hG p =
    (Del0 p.ofLp : ℂ)⁻¹ • (forwardDifferenceSymbol hG p ∘ₗ backwardDifferenceSymbol hG p) := by
  rw [gradientProjSymbol, LinearMap.smul_comp, LinearMap.comp_smul, Module.End.one_eq_id,
    LinearMap.id_comp]

/-- **`𝐇₀ Π_D = 0`** (`hessianSymbol_comp_forwardDifferenceSymbol`). -/
@[simp]
theorem hessianSymbol_comp_gradientProjSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    hessianSymbol hG p ∘ₗ gradientProjSymbol hG p = 0 := by
  rw [gradientProjSymbol, ← LinearMap.comp_assoc, hessianSymbol_comp_forwardDifferenceSymbol,
    LinearMap.zero_comp]

/-- **`Π_D 𝐇₀ = 0`** (`backwardDifferenceSymbol_comp_hessianSymbol`). -/
@[simp]
theorem gradientProjSymbol_comp_hessianSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    gradientProjSymbol hG p ∘ₗ hessianSymbol hG p = 0 := by
  rw [gradientProjSymbol, LinearMap.comp_assoc, LinearMap.comp_assoc,
    backwardDifferenceSymbol_comp_hessianSymbol, LinearMap.comp_zero, LinearMap.comp_zero]

/-- **`Π_D` vanishes on the lattice `2π ℤ⁴`**, where `f = 0`. -/
theorem gradientProjSymbol_eq_zero_of_Del0_eq_zero (hp : Del0 p.ofLp = 0) :
    gradientProjSymbol hG p = 0 := by
  rw [gradientProjSymbol, forwardDifferenceSymbol_eq_zero_of_Del0_eq_zero hG p hp,
    LinearMap.zero_comp]

/-- **`Π_D f = f`**: `f s⁻¹ (f^* f) = f s⁻¹ s = f` off the lattice `2π ℤ⁴`, and `f = 0` on it. -/
theorem gradientProjSymbol_comp_forwardDifferenceSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    gradientProjSymbol hG p ∘ₗ forwardDifferenceSymbol hG p = forwardDifferenceSymbol hG p := by
  by_cases hp : (Del0 p.ofLp : ℂ) = 0
  · rw [forwardDifferenceSymbol_eq_zero_of_Del0_eq_zero hG p (Complex.ofReal_eq_zero.1 hp),
      LinearMap.comp_zero]
  rw [gradientProjSymbol_eq, LinearMap.smul_comp, LinearMap.comp_assoc,
    backwardDifferenceSymbol_comp_forwardDifferenceSymbol, LinearMap.comp_smul, smul_smul,
    inv_mul_cancel₀ hp, one_smul, Module.End.one_eq_id, LinearMap.comp_id]

/-- **`f^* Π_D = f^*`**: off the lattice `2π ℤ⁴` as for `Π_D f = f`, and `f^* = 0` on it. -/
theorem backwardDifferenceSymbol_comp_gradientProjSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    backwardDifferenceSymbol hG p ∘ₗ gradientProjSymbol hG p = backwardDifferenceSymbol hG p := by
  by_cases hp : (Del0 p.ofLp : ℂ) = 0
  · rw [backwardDifferenceSymbol_eq_zero_of_Del0_eq_zero hG p (Complex.ofReal_eq_zero.1 hp),
      LinearMap.zero_comp]
  rw [gradientProjSymbol_eq, LinearMap.comp_smul, ← LinearMap.comp_assoc,
    backwardDifferenceSymbol_comp_forwardDifferenceSymbol, LinearMap.smul_comp, smul_smul,
    inv_mul_cancel₀ hp, one_smul, Module.End.one_eq_id, LinearMap.id_comp]

/-- **`Π_D` is idempotent** (`backwardDifferenceSymbol_comp_gradientProjSymbol`). -/
theorem gradientProjSymbol_comp_self (p : EuclideanSpace ℝ (Fin 4)) :
    gradientProjSymbol hG p ∘ₗ gradientProjSymbol hG p = gradientProjSymbol hG p := by
  have h := congrArg (fun A ↦ forwardDifferenceSymbol hG p ∘ₗ ((Del0 p.ofLp : ℂ)⁻¹ • 1) ∘ₗ A)
    (backwardDifferenceSymbol_comp_gradientProjSymbol hG p)
  simp only [gradientProjSymbol, LinearMap.comp_assoc] at h ⊢
  exact h

/-- **`s⁻¹ 𝐇₀ = 1 - Π_D`** off the lattice `2π ℤ⁴`: the Hessian at `U = 1` is `s` times the
projection `Π = 1 - Π_D` onto the coclosed `1`-forms
(`hessianSymbol_add_forwardDifferenceSymbol_comp`; Supplement `S-prop:bare-polarisation`,
Step 2: "`h_0 = s` on coclosed `1`-forms"). -/
theorem inv_smul_hessianSymbol (hp : (Del0 p.ofLp : ℂ) ≠ 0) :
    (Del0 p.ofLp : ℂ)⁻¹ • hessianSymbol hG p = 1 - gradientProjSymbol hG p := by
  rw [eq_sub_of_add_eq (hessianSymbol_add_forwardDifferenceSymbol_comp hG p), smul_sub, smul_smul,
    inv_mul_cancel₀ hp, one_smul, gradientProjSymbol_eq]

end GradientProj

/-! ### The translations -/

variable {K : ℕ}

/-- **The complex extension of the covariant derivative at `U = 1` commutes with the
translations** of the `𝔤^c`-valued functions on the sites and the bonds, at every spacing
(`isTranslationCovariant_covariantDerivative`, `IsComplexification.isIntertwiningMap_extendHom`). -/
theorem isIntertwiningMap_extendHom_covariantDerivative_one (a : ℂ) :
    (translation ℂ (G.lieCSubmodule hG) (Site K) (Site K)).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule hG) (Site K) (Fin 4 × Site K))
      ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
        (covariantDerivative hG a (1 : Config N K))) :=
  (isComplexification_siteTranslationRep_id hG (K := K)).isIntertwiningMap_extendHom
    (isComplexification_bondTranslationRep_id hG (K := K))
    (isTranslationCovariant_covariantDerivative hG (AddMonoidHom.id (Site K)) a
      ).isIntertwiningMap_apply_one

/-- **The complex extension of the adjoint of the covariant derivative at `U = 1` commutes with
the translations**, at every spacing: the translations are unitary
(`IsTranslationCovariant.adjoint`). -/
theorem isIntertwiningMap_extendHom_adjoint_covariantDerivative_one [NeZero K] (a : ℂ) :
    (translation ℂ (G.lieCSubmodule hG) (Site K) (Fin 4 × Site K)).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule hG) (Site K) (Site K))
      ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
        (covariantDerivative hG a (1 : Config N K)).adjoint) :=
  (isComplexification_bondTranslationRep_id hG (K := K)).isIntertwiningMap_extendHom
    (isComplexification_siteTranslationRep_id hG (K := K))
    ((isTranslationCovariant_covariantDerivative hG (AddMonoidHom.id (Site K)) a).adjoint
      isUnitary_siteTranslationRep isUnitary_bondTranslationRep).isIntertwiningMap_apply_one

/-! ### The fibre symbols -/

/-- **The fibre symbol of the Hessian at `U = 1`** (Core `def:hessian`; Supplement
`S-sec:symbols`): the fibres of the complex extension of `𝐇(1) = ∂ᵀ ∂`, a stencil
(`extend_levelHessian_one`), at the plane waves are its symbol `hessianSymbol`, of matrix `F' F`
(`scalarStencilSymbol_hessShift_hessCoeff`), on every torus, hence along every filter `l`. -/
theorem hasFibreSymbol_extend_levelHessian_one [NeZero N] (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
        (levelHessian hG (1 : Config N K)))
      (hessianSymbol hG) := by
  convert hasFibreSymbol_stencilOp l (K := fun K : ℕ+ ↦ (K : ℕ)) hessShift
    fun r i' i ↦ hessCoeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _) using 1
  · funext K
    rw [extend_levelHessian_one]
    rfl
  · rfl

/-- **The fibre symbol of `D Dᵀ` at `U = 1` is the product of the symbols** (Supplement
`S-sec:symbols`): at the spacing `a`, the fibres of the complex extension of `D(1) D(1)ᵀ` on the
`𝔤^c`-valued `1`-forms at the plane waves are `a⁻² f(p) f(p)^*`, on every torus, hence along every
filter `l`: the complex extension of `Dᵀ(1)` commutes with the translations
(`isIntertwiningMap_extendHom_adjoint_covariantDerivative_one`), and symbols compose
(`HasFibreSymbol.comp`). -/
theorem hasFibreSymbol_extend_covariantDerivative_comp_adjoint_one_eq_comp (a : ℝ)
    (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
        (covariantDerivative hG (a : ℂ) (1 : Config N K) ∘ₗ
          (covariantDerivative hG (a : ℂ) (1 : Config N K)).adjoint))
      fun p ↦ ((a : ℂ) ^ 2)⁻¹ •
        (forwardDifferenceSymbol hG p ∘ₗ backwardDifferenceSymbol hG p) := by
  have key := (hasFibreSymbol_extendHom_adjoint_covariantDerivative_one hG a l).comp
    (hasFibreSymbol_extendHom_covariantDerivative_one hG a l)
    (.of_forall fun K ↦ isIntertwiningMap_extendHom_adjoint_covariantDerivative_one hG _)
  convert key using 1
  · funext K
    rw [← RealForm.extendHom_self, RealForm.extendHom_comp _
      (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)]
  · funext p
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, sq, mul_inv]

/-- **The fibre symbol of `Dᵀ D` at `U = 1` is the product of the symbols** (Supplement
`S-sec:symbols`): at the spacing `a`, the fibres of the complex extension of `D(1)ᵀ D(1)` on the
`𝔤^c`-valued `0`-forms at the plane waves are `a⁻² f(p)^* f(p)`, on every torus, hence along every
filter `l` (`isIntertwiningMap_extendHom_covariantDerivative_one`, `HasFibreSymbol.comp`).  At the
spacing `1` it is `s(p) · 1`, the lattice Laplacian
(`hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one`). -/
theorem hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one_eq_comp (a : ℝ)
    (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extend
        ((covariantDerivative hG (a : ℂ) (1 : Config N K)).adjoint ∘ₗ
          covariantDerivative hG (a : ℂ) (1 : Config N K)))
      fun p ↦ ((a : ℂ) ^ 2)⁻¹ •
        (backwardDifferenceSymbol hG p ∘ₗ forwardDifferenceSymbol hG p) := by
  have key := (hasFibreSymbol_extendHom_covariantDerivative_one hG a l).comp
    (hasFibreSymbol_extendHom_adjoint_covariantDerivative_one hG a l)
    (.of_forall fun K ↦ isIntertwiningMap_extendHom_covariantDerivative_one hG _)
  convert key using 1
  · funext K
    rw [← RealForm.extendHom_self, RealForm.extendHom_comp _
      (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)]
  · funext p
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, sq, mul_inv]

/-- **The symbol of `Dᵀ D` at `U = 1` is the lattice Laplacian** (Supplement
`S-eq:feynman-functional`: "At `U = 1` both `𝐇 + D_U D_Uᵀ` and `D_Uᵀ D_U` are the lattice
Laplacian, with the symbol `s(ℓ)` on each component"): at the spacing `a`, the fibres of the
complex extension of `D(1)ᵀ D(1)` on the `𝔤^c`-valued `0`-forms are `a⁻² s(p) · 1`,
`s(p) = Σ_μ |e^{ip_μ} - 1|²` (`Del0`), on every torus, hence along every filter `l` on the sizes of
the tori (`hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one_eq_comp`,
`backwardDifferenceSymbol_comp_forwardDifferenceSymbol`). -/
theorem hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one (a : ℝ) (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extend
        ((covariantDerivative hG (a : ℂ) (1 : Config N K)).adjoint ∘ₗ
          covariantDerivative hG (a : ℂ) (1 : Config N K)))
      fun p ↦ (((a : ℂ) ^ 2)⁻¹ * Del0 p.ofLp) • 1 := by
  convert hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one_eq_comp hG a l using 2 with p
  rw [backwardDifferenceSymbol_comp_forwardDifferenceSymbol, smul_smul]

/-- **The symbol of `𝐇 + D Dᵀ` at `U = 1` is the lattice Laplacian** (Supplement
`S-eq:feynman-functional`): the fibres of the complex extension of `𝐇(1) + D(1) D(1)ᵀ` on the
`𝔤^c`-valued `1`-forms are `s(p) · 1`, `s(p) = Σ_μ |e^{ip_μ} - 1|²` (`Del0`), on every torus, hence
along every filter `l` on the sizes of the tori (`hasFibreSymbol_extend_levelHessian_one`,
`hasFibreSymbol_extend_covariantDerivative_comp_adjoint_one_eq_comp`,
`hessianSymbol_add_forwardDifferenceSymbol_comp`). -/
theorem hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one [NeZero N]
    (l : Filter ℕ+) :
    HasFibreSymbol l
      (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
        (levelHessian hG (1 : Config N K) + covariantDerivative hG 1 (1 : Config N K) ∘ₗ
          (covariantDerivative hG 1 (1 : Config N K)).adjoint))
      fun p ↦ (Del0 p.ofLp : ℂ) • 1 := by
  have h := (hasFibreSymbol_extend_levelHessian_one hG l).add
    (hasFibreSymbol_extend_covariantDerivative_comp_adjoint_one_eq_comp hG 1 l)
  simp only [Complex.ofReal_one, one_pow, inv_one, one_smul] at h
  convert h using 2 with K p
  · rw [RealForm.extend_add]
  · rw [hessianSymbol_add_forwardDifferenceSymbol_comp]

end CoreLean.WilsonLoop
