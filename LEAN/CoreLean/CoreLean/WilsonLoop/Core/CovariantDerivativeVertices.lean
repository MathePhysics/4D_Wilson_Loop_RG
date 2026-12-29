module

public import CoreLean.WilsonLoop.Core.BareVertexFamily
public import CoreLean.WilsonLoop.Core.BondStencilVertices
public import CoreLean.WilsonLoop.Core.LaplacianFibreSymbol
public import CoreLean.WilsonLoop.GaugeGroup.AdExp

/-!
# The covariant derivative along `b ↦ e^{ib}` on the bare torus

Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum` and `S-sec:symbols`, "Symbols"; Core
`def:differences`.  The operators of the cosets of the bare torus are built from the covariant
derivative `D_U` from the `0`-forms to the `1`-forms and its adjoint `D_Uᵀ`, the ghost operator
`D_Uᵀ D_U + P₀` among them.  This file sets up the families `b ↦ D_{e^{ib}}` and
`b ↦ D_{e^{ib}}ᵀ` (`bareMapFamily`) as factors for the calculus of the vertices
(`IsVertexFamily`):

* at `b = 0` they are the forward and backward differences, whose fibres are their stencil
  symbols `f(p) = (e^{ip_μ} - 1)_μ` and `f(p)^*` on every torus (`forwardDifferenceSymbol`,
  `backwardDifferenceSymbol`, `isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one`,
  `isTorusSymbolOf_blochFibre_extendHom_adjoint_covariantDerivative_one`);
* the ghost family is `b ↦ D_{e^{ib}}ᵀ D_{e^{ib}} + P₀` (`bareGhostFamily_eq`).

The vertices of first and second order of `b ↦ D_{e^{ib}}` and of `b ↦ D_{e^{ib}}ᵀ` have
explicit symbols, trigonometric polynomials in the momenta with no singular points
(`hasVertexSymbols_bareCovariantDerivativeFamily`,
`hasVertexSymbols_bareAdjointCovariantDerivativeFamily`).  With
`(D_U λ)_μ(x) = Ad(U_μ(x)) λ(x + e_μ) - λ(x)` and `U_μ(x) = e^{i b_μ(x)}`, the parts of order
`1` and `2` in `b` at the bond `(μ, x)` are `⁅X, ·⁆ = i ad X` (`extendAd`) and its square, times
the shift by `e_μ`; read on the Bloch waves of `p'` at the plane waves of `p`, this gives
`e^{ip'_ν} ⁅X, ·⁆` on the component `ν` for `D`, and `-e^{-i(p'_ν + p_ν)} ⁅X, ·⁆` from the
component `ν` for `Dᵀ`.  Both families are bond-local stencils whose coefficients `Ad(e^{±iβ})`
(`LieSpace.adExp`) are read at the bonds next to the site
(`isBondLocalStencil_bareCovariantDerivativeFamily`,
`isBondLocalStencil_bareAdjointCovariantDerivativeFamily`), and the two statements are instances
of `hasVertexSymbols_of_isBondLocalStencil`, with the derivatives `d/dt Ad(e^{itX}) = ⁅X, ·⁆` and
`d²/dt² Ad(e^{itX}) = ⁅X, ⁅X, ·⁆⁆` at `t = 0` (`LieSpace.fderiv_adExp_zero_apply`,
`LieSpace.fderiv_fderiv_adExp_zero_apply_self`).

## Main definitions

* `extendAd hG X`: `⁅X, ·⁆ = i ad X` on `𝔤^c`, the complex extension of the bracket of `𝔤`.
* `forwardDifferenceSymbol hG p`, `backwardDifferenceSymbol hG p`: the symbols of `D(1)` and
  `D(1)ᵀ`.
* `covariantDerivativeCoeff hG`, `adjointCovariantDerivativeCoeff hG`: the coefficients of
  `b ↦ D_{e^{ib}}` and `b ↦ D_{e^{ib}}ᵀ` as bond-local stencils.

## Main statements

* `hasFibreSymbol_extendHom_covariantDerivative_one`,
  `hasFibreSymbol_extendHom_adjoint_covariantDerivative_one`: at the spacing `a` the fibre symbols
  of `D(1)` and `D(1)ᵀ` are `a⁻¹ f(p)` and `a⁻¹ f(p)^*`; on the labels of the tori these are
  `isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one` and its adjoint at `a = 1`.
* `bareGhostFamily_eq`: the ghost family is the composite of the two families plus `P₀`.
* `hasVertexSymbols_bareCovariantDerivativeFamily`,
  `hasVertexSymbols_bareAdjointCovariantDerivativeFamily`: the symbols of the vertices of
  `b ↦ D_{e^{ib}}` and of `b ↦ D_{e^{ib}}ᵀ`.
* `bareCovariantDerivativeSymbols`, `bareAdjointCovariantDerivativeSymbols`: the symbols
  (`VertexSymbols`) of the two families, with `f(p')` and `f(p')^*` at `0`.
* `isVertexFamily_bareCovariantDerivativeFamily`,
  `isVertexFamily_bareAdjointCovariantDerivativeFamily`: the two families are vertex families
  (`IsVertexFamily`) with these symbols.
* `isVertexFamily_bareCovariantDerivativeFamily_of`,
  `isVertexFamily_bareAdjointCovariantDerivativeFamily_of`: the same with any symbols of the
  vertices (`IsVertexFamilyAlong.withVertexSymbols`).
* `isVertexFamily_bareGhostFamily_comp`: so is the ghost family, with the composite symbols
  of the Leibniz rules (`IsVertexFamilyAlong.comp`, `IsVertexFamilyAlong.add_const`).

## Implementation notes

The phases of the Bloch waves and of the plane waves are taken at the sites, not at the midpoints
of the bonds as in the source (see `HasVertexSymbols`): the symbols differ from the source's by
the phases `e^{±ip_μ/2}`, `e^{±ip'_μ/2}`.

## References

* Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum` and its proof ("Trigonometric
  polynomials"), `S-sec:symbols`; Core `def:differences`, `def:group`(i).
-/

@[expose] public section

open Filter Function Representation CoreLean.MomentumSymbols
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup
open scoped LieSpace

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The families and their covariance -/

section Family

variable {K : ℕ} [NeZero K]

/-- **The family of the covariant derivative on the bare torus**: `b ↦ D_{e^{ib}}`, from the
`0`-forms to the `1`-forms (`bareMapFamily`, Core `def:differences`). -/
abbrev bareCovariantDerivativeFamily :=
  bareMapFamily hG (V := LieSpace.L2 hG (Site K)) (W := LieSpace.L2 hG (Fin 4 × Site K))
    (covariantDerivative hG 1)

/-- **The family of the adjoint of the covariant derivative on the bare torus**:
`b ↦ D_{e^{ib}}ᵀ`, from the `1`-forms to the `0`-forms, upstream's covariant divergence
(`adjoint_covariantDerivative`). -/
abbrev bareAdjointCovariantDerivativeFamily :=
  bareMapFamily hG (V := LieSpace.L2 hG (Fin 4 × Site K)) (W := LieSpace.L2 hG (Site K))
    fun U ↦ (covariantDerivative hG 1 U).adjoint

omit [NeZero N] in
/-- **The ghost family is `b ↦ D_{e^{ib}}ᵀ D_{e^{ib}} + P₀`**, the composite of the families of
the covariant derivative and of its adjoint plus the projection onto the coset of `ℤψ_q`, which
does not depend on `b` (`cosetGhostOperator`). -/
theorem bareGhostFamily_eq (q : Site K) :
    bareGhostFamily hG q = fun b ↦
      (bareAdjointCovariantDerivativeFamily hG b).comp
          (bareCovariantDerivativeFamily hG b) +
        LinearMap.toContinuousLinearMap ((siteTranslationRep (AddMonoidHom.id (Site K)) hG
          ).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) := by
  funext b
  ext f
  rfl

end Family

/-! ### The families at `b = 0` -/

section Zero

omit [NeZero N] in
/-- **The symbol of the covariant derivative at `U = 1`** (Core `def:differences`): the symbol
`f(p) = (e^{ip_μ} - 1)_μ` of the forward difference `(Dλ)_μ(x) = λ(x + e_μ) - λ(x)`
(`scalarStencilSymbol_unitShift_d0Coeff`), from the functions on the one-point cell of the sites
to those on the cell `Fin 4 × Unit` of the bonds. -/
def forwardDifferenceSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    (Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG) :=
  stencilSymbol (unitShift 1)
    (fun r i' i ↦ d0Coeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)) p ∘ₗ
      LinearMap.funLeft ℂ (G.lieCSubmodule hG) Prod.snd

omit [NeZero N] in
/-- **The symbol of the adjoint of the covariant derivative at `U = 1`** (Core `def:differences`):
the symbol `f(p)^*` of the backward difference `(Dᵀ A)(x) = Σ_μ (A_μ(x - e_μ) - A_μ(x))`
(`scalarStencilSymbol_unitShift_ds1Coeff`), from the functions on the cell of the bonds to those
on the one-point cell of the sites. -/
def backwardDifferenceSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG) :=
  LinearMap.funLeft ℂ (G.lieCSubmodule hG) (fun d : Unit ↦ ((), d)) ∘ₗ
    stencilSymbol (unitShift (-1))
      (fun r i' i ↦ ds1Coeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)) p

omit [NeZero N] in
/-- **The fibre symbol of the covariant derivative at `U = 1`** (Core `def:differences`(i), (v);
Supplement `S-sec:symbols`): at the spacing `a`, the fibres of the complex extension of `D(1)`, the
forward difference `(Dλ)_μ(x) = a⁻¹ (λ(x + e_μ) - λ(x))` (`extend_covariantDerivative_one`), at the
plane waves are `a⁻¹ f(p)`, `f(p) = (e^{ip_μ} - 1)_μ` (`forwardDifferenceSymbol`), on every
torus, hence along every filter `l` on the sizes of the tori. -/
theorem hasFibreSymbol_extendHom_covariantDerivative_one (a : ℝ) (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ AddAction.FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
        (covariantDerivative hG (a : ℂ) (1 : Config N K)))
      fun p ↦ (a : ℂ)⁻¹ • forwardDifferenceSymbol hG p := by
  have key := (hasFibreSymbol_stencilOp l (K := fun K : ℕ+ ↦ (K : ℕ)) (unitShift 1)
    fun r i' i ↦ (a⁻¹ • d0Coeff) r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)
    ).comp_funLeft_snd
  convert key using 1
  · funext K
    rw [extend_covariantDerivative_one]
    rfl
  · funext p
    rw [stencilSymbol_smul_smul_id, Complex.ofReal_inv, forwardDifferenceSymbol,
      LinearMap.smul_comp]

omit [NeZero N] in
/-- **The fibre symbol of the adjoint of the covariant derivative at `U = 1`** (Core
`def:differences`(i), (v); Supplement `S-sec:symbols`): at the spacing `a`, the fibres of the
complex extension of `D(1)ᵀ`, the backward difference `(Dᵀ A)(x) = a⁻¹ Σ_μ (A_μ(x - e_μ) - A_μ(x))`
(`extendHom_adjoint_covariantDerivative_one`), at the plane waves are `a⁻¹ f(p)^*`
(`backwardDifferenceSymbol`), on every torus, hence along every filter `l`. -/
theorem hasFibreSymbol_extendHom_adjoint_covariantDerivative_one (a : ℝ) (l : Filter ℕ+) :
    HasFibreSymbol l (fun K : ℕ+ ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K : ℕ+ ↦ AddAction.FundamentalChart.self (Site K))
      (fun K : ℕ+ ↦ (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extendHom
        (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
        (covariantDerivative hG (a : ℂ) (1 : Config N K)).adjoint)
      fun p ↦ (a : ℂ)⁻¹ • backwardDifferenceSymbol hG p := by
  have key := (hasFibreSymbol_stencilOp l (K := fun K : ℕ+ ↦ (K : ℕ)) (unitShift (-1))
    fun r i' i ↦ (a⁻¹ • ds1Coeff) r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)
    ).funLeft_comp ()
  convert key using 1
  · funext K
    rw [extendHom_adjoint_covariantDerivative_one]
    rfl
  · funext p
    rw [stencilSymbol_smul_smul_id, Complex.ofReal_inv, backwardDifferenceSymbol,
      LinearMap.comp_smul]

open scoped LinearMap.ModuleTopology in
omit [NeZero N] in
/-- **The fibres of the covariant derivative at `U = 1` are its stencil symbol** (Core
`def:differences`): the complex extension of `D(1)`, the forward difference
`(Dλ)_μ(x) = λ(x + e_μ) - λ(x)` (`extend_covariantDerivative_one`), has on the labels of the tori
the symbol `f(p') = (e^{ip'_μ} - 1)_μ` (`forwardDifferenceSymbol`) of the stencil, read at the one
component of the `0`-forms (`hasFibreSymbol_extendHom_covariantDerivative_one` at the spacing
`1`). -/
theorem isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre (AddAction.FundamentalChart.self (Site K))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        (planeWave q') ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
          (covariantDerivative hG 1 (1 : Config N K))))
      fun p' _ ↦ forwardDifferenceSymbol hG p' := by
  have key := hasFibreSymbol_extendHom_covariantDerivative_one hG 1 atTop
  simp only [Complex.ofReal_one, inv_one, one_smul] at key
  refine HasFibreSymbol.isTorusSymbolAlong key (fun ℓ hℓ p ↦ ?_) ?_
  · rw [forwardDifferenceSymbol, forwardDifferenceSymbol,
      stencilSymbol_add_of_mem_cubicLattice _ _ _ hℓ]
  · set L : ((Unit × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) →ₗ[ℂ]
        ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)) :=
      LinearMap.lcomp ℂ _ (LinearMap.funLeft ℂ (G.lieCSubmodule hG) Prod.snd)
    have := IsModuleTopology.toContinuousAdd ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))
    exact ((IsModuleTopology.continuous_of_linearMap L).comp (continuous_stencilSymbol
      (unitShift 1) fun r i' i ↦ d0Coeff r i' i • LinearMap.id)).continuousOn

open scoped LinearMap.ModuleTopology in
omit [NeZero N] in
/-- **The fibres of the adjoint of the covariant derivative at `U = 1` are its stencil symbol**
(Core `def:differences`): the complex extension of `D(1)ᵀ`, the backward difference
`(Dᵀ A)(x) = Σ_μ (A_μ(x - e_μ) - A_μ(x))` (`extendHom_adjoint_covariantDerivative_one`), has on
the labels of the tori the symbol `f(p')^*` (`backwardDifferenceSymbol`) of the stencil, read at
the one component of the `0`-forms (`hasFibreSymbol_extendHom_adjoint_covariantDerivative_one` at
the spacing `1`). -/
theorem isTorusSymbolOf_blochFibre_extendHom_adjoint_covariantDerivative_one
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        (AddAction.FundamentalChart.self (Site K))
        (planeWave q') ((RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
          (covariantDerivative hG (1 : ℂ) (1 : Config N K)).adjoint))
      fun p' _ ↦ backwardDifferenceSymbol hG p' := by
  have key := hasFibreSymbol_extendHom_adjoint_covariantDerivative_one hG 1 atTop
  simp only [Complex.ofReal_one, inv_one, one_smul] at key
  refine HasFibreSymbol.isTorusSymbolAlong key (fun ℓ hℓ p ↦ ?_) ?_
  · rw [backwardDifferenceSymbol, backwardDifferenceSymbol,
      stencilSymbol_add_of_mem_cubicLattice _ _ _ hℓ]
  · set L : ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit × Unit → G.lieCSubmodule hG)) →ₗ[ℂ]
        ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)) :=
      LinearMap.llcomp ℂ _ _ _ (LinearMap.funLeft ℂ (G.lieCSubmodule hG) fun d : Unit ↦ ((), d))
    have := IsModuleTopology.toContinuousAdd ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))
    exact ((IsModuleTopology.continuous_of_linearMap L).comp (continuous_stencilSymbol
      (unitShift (-1)) fun r i' i ↦ ds1Coeff r i' i • LinearMap.id)).continuousOn

end Zero

/-! ### The bracket on `𝔤^c` -/

section Bracket

omit [NeZero N] in
/-- **The bracket with `X ∈ 𝔤` on `𝔤^c`**: the complex extension of `⁅X, ·⁆`, which is
`i ad X = i [X, ·]` in the Hermitian convention (`val_lie`; Core `def:group`(i)).  It is the
derivative `d/dt Ad(e^{itX})` at `t = 0`, the vertex of first order of `Ad(U)` at `U = e^{ib}`. -/
def extendAd (X : LieSpace hG) : Module.End ℂ (G.lieCSubmodule hG) :=
  (LieSpace.realForm hG).extend (LieAlgebra.ad ℝ (LieSpace hG) X)

omit [NeZero N] in
@[simp]
theorem extendAd_realForm_incl (X Y : LieSpace hG) :
    extendAd hG X ((LieSpace.realForm hG).incl Y) = (LieSpace.realForm hG).incl ⁅X, Y⁆ :=
  RealForm.extend_incl _ _ _

omit [NeZero N] in
/-- `⁅X, ·⁆` on `𝔤^c` is the complex extension of the derivative of `β ↦ Ad(e^{iβ})` at `0`
in the direction `X` (`LieSpace.fderiv_adExp_zero_apply`). -/
theorem extendHom_fderiv_adExp_zero (X : LieSpace hG) :
    (LieSpace.realForm hG).extendHom (LieSpace.realForm hG)
      (fderiv ℝ (LieSpace.adExp hG) 0 X : LieSpace hG →ₗ[ℝ] LieSpace hG) = extendAd hG X := by
  rw [RealForm.extendHom_self, extendAd]
  exact congrArg _ (LinearMap.ext (LieSpace.fderiv_adExp_zero_apply X))

omit [NeZero N] in
/-- `⁅X, ⁅X, ·⁆⁆` on `𝔤^c` is the complex extension of the second derivative of
`β ↦ Ad(e^{iβ})` at `0` in the direction `X` (`LieSpace.fderiv_fderiv_adExp_zero_apply_self`). -/
theorem extendHom_fderiv_fderiv_adExp_zero (X : LieSpace hG) :
    (LieSpace.realForm hG).extendHom (LieSpace.realForm hG)
      (fderiv ℝ (fderiv ℝ (LieSpace.adExp hG)) 0 X X : LieSpace hG →ₗ[ℝ] LieSpace hG) =
        extendAd hG X ∘ₗ extendAd hG X := by
  rw [RealForm.extendHom_self, extendAd, ← RealForm.extend_comp]
  exact congrArg _ (LinearMap.ext (LieSpace.fderiv_fderiv_adExp_zero_apply_self X))

omit [NeZero N] in
/-- `-⁅X, ·⁆` on `𝔤^c` is the complex extension of the derivative of `β ↦ Ad(e^{-iβ})` at `0`
in the direction `X` (`LieSpace.fderiv_adExp_neg_zero_apply`). -/
theorem extendHom_fderiv_adExp_neg_zero (X : LieSpace hG) :
    (LieSpace.realForm hG).extendHom (LieSpace.realForm hG)
      (fderiv ℝ (fun β ↦ LieSpace.adExp hG (-β)) 0 X : LieSpace hG →ₗ[ℝ] LieSpace hG) =
        -extendAd hG X := by
  have h : (fderiv ℝ (fun β ↦ LieSpace.adExp hG (-β)) 0 X : LieSpace hG →ₗ[ℝ] LieSpace hG) =
      -LieAlgebra.ad ℝ (LieSpace hG) X :=
    LinearMap.ext (LieSpace.fderiv_adExp_neg_zero_apply X)
  rw [h, map_neg, RealForm.extendHom_self]
  rfl

omit [NeZero N] in
/-- `⁅X, ⁅X, ·⁆⁆` on `𝔤^c` is the complex extension of the second derivative of
`β ↦ Ad(e^{-iβ})` at `0` in the direction `X`
(`LieSpace.fderiv_fderiv_adExp_neg_zero_apply_self`). -/
theorem extendHom_fderiv_fderiv_adExp_neg_zero (X : LieSpace hG) :
    (LieSpace.realForm hG).extendHom (LieSpace.realForm hG)
      (fderiv ℝ (fderiv ℝ fun β ↦ LieSpace.adExp hG (-β)) 0 X X :
        LieSpace hG →ₗ[ℝ] LieSpace hG) = extendAd hG X ∘ₗ extendAd hG X := by
  rw [RealForm.extendHom_self, extendAd, ← RealForm.extend_comp]
  exact congrArg _ (LinearMap.ext (LieSpace.fderiv_fderiv_adExp_neg_zero_apply_self X))

end Bracket

/-! ### The stencils -/

section Stencils

/-- **The coefficients of `b ↦ D_{e^{ib}}`** as a bond-local stencil (Core `def:differences`(i)):
`(D_{e^{ib}} λ)_μ(x) = Ad(e^{i b_μ(x)}) λ(x + e_μ) - λ(x)`, with the shifts `0` and `e_ρ`
(`unitShift 1`), and the coefficient `Ad(e^{iβ_μ})` (`LieSpace.adExp`) of the shift `e_μ` read at
the slots `β_ρ = b_ρ(x)`. -/
def covariantDerivativeCoeff :
    Option (Fin 4) → Fin 4 × Unit → Unit → (Fin 4 → LieSpace hG) →
      LieSpace hG →L[ℝ] LieSpace hG
  | none, _, _ => fun _ ↦ -1
  | some ρ, d', _ => if ρ = d'.1 then fun β ↦ LieSpace.adExp hG (β ρ) else fun _ ↦ 0

omit [NeZero N] in
/-- At `b = 0` the coefficients of `b ↦ D_{e^{ib}}` are those of the forward difference
(`d0Coeff`), times the identity. -/
theorem covariantDerivativeCoeff_zero (r : Option (Fin 4)) (d' : Fin 4 × Unit) (d : Unit) :
    covariantDerivativeCoeff hG r d' d 0 = d0Coeff r d'.1 d • 1 := by
  rcases r with _ | ρ
  · simp [covariantDerivativeCoeff, d0Coeff]
  · by_cases h : ρ = d'.1 <;> simp [covariantDerivativeCoeff, d0Coeff, h]

omit [NeZero N] in
theorem contDiffAt_covariantDerivativeCoeff {k : WithTop ℕ∞} (r : Option (Fin 4))
    (d' : Fin 4 × Unit) (d : Unit) : ContDiffAt ℝ k (covariantDerivativeCoeff hG r d' d) 0 := by
  rcases r with _ | ρ
  · exact contDiffAt_const
  · dsimp only [covariantDerivativeCoeff]
    split_ifs
    · exact (LieSpace.contDiffAt_adExp _).comp _
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ LieSpace hG) ρ).contDiff.contDiffAt
    · exact contDiffAt_const

omit [NeZero N] in
/-- **The family `b ↦ D_{e^{ib}}` is a bond-local stencil** (Core `def:differences`(i)), with the
coefficients `covariantDerivativeCoeff` read at the bonds `(ρ, x)` of the base site. -/
theorem isBondLocalStencil_bareCovariantDerivativeFamily (K : ℕ) [NeZero K] :
    IsBondLocalStencil (AddAction.FundamentalChart.self (Site K))
      ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (unitShift 1) id 0
      (covariantDerivativeCoeff hG) (bareCovariantDerivativeFamily hG (K := K)) := by
  rintro b f x ⟨μ, ⟨⟩⟩
  simp only [AddAction.FundamentalChart.prodSnd_equiv_apply,
    AddAction.FundamentalChart.self_equiv_apply, Fintype.sum_option, Fintype.sum_unique,
    covariantDerivativeCoeff, bareCovariantDerivativeFamily, bareMapFamily,
    LinearMap.coe_toContinuousLinearMap']
  rw [← Complex.ofReal_one, ofLp_covariantDerivative_apply hG (GField.isGField_toConfig _)]
  simp only [ite_apply, intCast_unitShift_none, intCast_unitShift_some, Int.cast_one, one_smul,
    add_zero, inv_one, Pi.zero_apply, Int.cast_zero, id, neg_apply, one_apply_eq_self,
    neg_add_eq_sub]
  rw [Finset.sum_eq_single μ (fun ρ _ h ↦ by simp [h]) (by simp), ite_eq_left rfl]
  congr 1
  apply LieSpace.ext
  simp [expField_apply, GField.toConfig_apply, ← Pi.zero_def]

omit [NeZero N] in
/-- **The symbol of the vertices of first order of `b ↦ D_{e^{ib}}`**: `e^{ip'_ν} ⁅X, ·⁆` into the
component `ν`, for every `p`. -/
theorem bondStencilVertexSymbol_covariantDerivativeCoeff (p' p : EuclideanSpace ℝ (Fin 4))
    (ν : Fin 4) (X : LieSpace hG) :
    bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG) (unitShift 1) id 0
      (covariantDerivativeCoeff hG) p' p ν X = Complex.exp (Complex.I * (p' ν : ℂ)) •
        (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (ν, ()) ∘ₗ
          extendAd hG X ∘ₗ LinearMap.proj ()) := by
  refine LinearMap.ext fun u ↦ funext fun ⟨μ, _⟩ ↦ ?_
  simp only [bondStencilVertexSymbol, Fintype.sum_option, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    cellOperator_apply, Fintype.sum_unique]
  simp only [covariantDerivativeCoeff, complexVertex_const, LinearMap.zero_apply, smul_zero,
    zero_add]
  rw [Finset.sum_eq_single μ (fun ρ _ h ↦ by simp [h]) (by simp), ite_eq_left rfl,
    complexVertex_apply_eval _ _
      ((LieSpace.contDiffAt_adExp (n := 1) (0 : LieSpace hG)).differentiableAt one_ne_zero),
    extendHom_fderiv_adExp_zero]
  by_cases h : μ = ν
  · subst h
    simp [unitShift]
  · simp [h, Pi.single_apply]

omit [NeZero N] in
/-- **The symbol of the vertices of second order of `b ↦ D_{e^{ib}}`**:
`δ_{μν} e^{ip'_μ} ⁅X, ⁅X, ·⁆⁆` into the component `μ`, for every `p`. -/
theorem bondStencilVertexSymbol₂_covariantDerivativeCoeff (p' p : EuclideanSpace ℝ (Fin 4))
    (μ ν : Fin 4) (X : LieSpace hG) :
    bondStencilVertexSymbol₂ (LieSpace.realForm hG) (LieSpace.realForm hG) (unitShift 1) id 0
      (covariantDerivativeCoeff hG) p' p μ ν X = if μ = ν then
        Complex.exp (Complex.I * (p' μ : ℂ)) •
          (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (μ, ()) ∘ₗ
            extendAd hG X ∘ₗ extendAd hG X ∘ₗ LinearMap.proj ()) else 0 := by
  refine LinearMap.ext fun u ↦ funext fun ⟨μ', _⟩ ↦ ?_
  simp only [bondStencilVertexSymbol₂, Fintype.sum_option, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    cellOperator_apply, Fintype.sum_unique]
  simp only [covariantDerivativeCoeff, complexVertex₂_const, LinearMap.zero_apply, smul_zero,
    zero_add]
  rw [Finset.sum_eq_single μ' (fun ρ _ h ↦ by simp [h]) (by simp), ite_eq_left rfl,
    complexVertex₂_apply_eval _ _ (LieSpace.contDiffAt_adExp 0),
    extendHom_fderiv_fderiv_adExp_zero]
  by_cases h : μ = ν
  · subst h
    by_cases h' : μ' = μ
    · subst h'
      simp [unitShift]
    · simp [h', Pi.single_apply]
  · by_cases h' : μ' = μ
    · subst h'
      simp [h]
    · simp [h, h', Pi.single_apply]

/-- **The coefficients of `b ↦ D_{e^{ib}}ᵀ`** as a bond-local stencil (Core `def:differences`(i);
`ofLp_covariantDivergence_apply`): `(D_{e^{ib}}ᵀ A)(x) = Σ_μ (Ad(e^{-i b_μ(x - e_μ)}) A_μ(x - e_μ) -
A_μ(x))`, with the shifts `0` and `-e_ρ` (`unitShift (-1)`), and the coefficient `Ad(e^{-iβ_μ})`
(`LieSpace.adExp`) of the shift `-e_μ` read at the slots `β_ρ = b_ρ(x - e_ρ)`. -/
def adjointCovariantDerivativeCoeff :
    Option (Fin 4) → Unit → Fin 4 × Unit → (Fin 4 → LieSpace hG) →
      LieSpace hG →L[ℝ] LieSpace hG
  | none, _, _ => fun _ ↦ -1
  | some ρ, _, d => if ρ = d.1 then fun β ↦ LieSpace.adExp hG (-β ρ) else fun _ ↦ 0

omit [NeZero N] in
/-- At `b = 0` the coefficients of `b ↦ D_{e^{ib}}ᵀ` are those of the backward difference
(`ds1Coeff`), times the identity. -/
theorem adjointCovariantDerivativeCoeff_zero (r : Option (Fin 4)) (d' : Unit)
    (d : Fin 4 × Unit) :
    adjointCovariantDerivativeCoeff hG r d' d 0 = ds1Coeff r d' d.1 • 1 := by
  rcases r with _ | ρ
  · simp [adjointCovariantDerivativeCoeff, ds1Coeff, d0Coeff]
  · by_cases h : ρ = d.1 <;> simp [adjointCovariantDerivativeCoeff, ds1Coeff, d0Coeff, h]

omit [NeZero N] in
theorem contDiffAt_adjointCovariantDerivativeCoeff {k : WithTop ℕ∞} (r : Option (Fin 4))
    (d' : Unit) (d : Fin 4 × Unit) :
    ContDiffAt ℝ k (adjointCovariantDerivativeCoeff hG r d' d) 0 := by
  rcases r with _ | ρ
  · exact contDiffAt_const
  · dsimp only [adjointCovariantDerivativeCoeff]
    split_ifs
    · have hL := (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ LieSpace hG) ρ).contDiff
        (n := k)
      exact (LieSpace.contDiffAt_adExp _).comp _ hL.contDiffAt
    · exact contDiffAt_const

omit [NeZero N] in
/-- **The family `b ↦ D_{e^{ib}}ᵀ` is a bond-local stencil** (Core `def:differences`(i)), with the
coefficients `adjointCovariantDerivativeCoeff` read at the bonds `(ρ, x - e_ρ)`. -/
theorem isBondLocalStencil_bareAdjointCovariantDerivativeFamily (K : ℕ) [NeZero K] :
    IsBondLocalStencil ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (AddAction.FundamentalChart.self (Site K)) (unitShift (-1)) id
      (fun j ↦ unitShift (-1) (some j)) (adjointCovariantDerivativeCoeff hG)
      (bareAdjointCovariantDerivativeFamily hG (K := K)) := by
  rintro b f x ⟨⟩
  simp only [AddAction.FundamentalChart.prodSnd_equiv_apply,
    AddAction.FundamentalChart.self_equiv_apply, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_unique, adjointCovariantDerivativeCoeff, bareAdjointCovariantDerivativeFamily,
    bareMapFamily, LinearMap.coe_toContinuousLinearMap']
  rw [adjoint_covariantDerivative, ← Complex.ofReal_one,
    ofLp_covariantDivergence_apply hG (GField.isGField_toConfig _)]
  simp only [ite_apply, intCast_unitShift_none, intCast_unitShift_some, Int.cast_neg,
    Int.cast_one, neg_smul, one_smul, add_zero, inv_one, id, neg_apply, one_apply_eq_self,
    ← sub_eq_add_neg]
  have h (ρ : Fin 4) : ∑ μ, (if ρ = μ then LieSpace.adExp hG (-b (ρ, x - unit K ρ)) else 0)
      (f.ofLp (μ, x - unit K ρ)) =
        LieSpace.adExp hG (-b (ρ, x - unit K ρ)) (f.ofLp (ρ, x - unit K ρ)) :=
    (Finset.sum_eq_single ρ (fun μ _ h ↦ by simp [Ne.symm h]) (by simp)).trans (by simp)
  rw [Finset.sum_congr rfl fun ρ _ ↦ h ρ, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    neg_add_eq_sub]
  refine congrArg (· - _) ?_
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [LieSpace.adExp_neg_apply]
  apply LieSpace.ext
  simp [expField_apply, GField.toConfig_apply]

omit [NeZero N] in
/-- **The symbol of the vertices of first order of `b ↦ D_{e^{ib}}ᵀ`**:
`-e^{-i(p'_ν + p_ν)} ⁅X, ·⁆` from the component `ν`. -/
theorem bondStencilVertexSymbol_adjointCovariantDerivativeCoeff (p' p : EuclideanSpace ℝ (Fin 4))
    (ν : Fin 4) (X : LieSpace hG) :
    bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG) (unitShift (-1)) id
      (fun j ↦ unitShift (-1) (some j)) (adjointCovariantDerivativeCoeff hG) p' p ν X =
        -(Complex.exp (-(Complex.I * ((p' ν + p ν : ℝ) : ℂ))) •
          (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
            LinearMap.proj (ν, ()))) := by
  refine LinearMap.ext fun u ↦ funext fun _ ↦ ?_
  simp only [bondStencilVertexSymbol, Fintype.sum_option, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    cellOperator_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [adjointCovariantDerivativeCoeff, complexVertex_const, LinearMap.zero_apply,
    Finset.sum_const_zero, smul_zero, zero_add]
  have h (ρ : Fin 4) (wt : Fin 4 → ℂ) : ∑ μ, complexVertex (LieSpace.realForm hG)
      (LieSpace.realForm hG) (if ρ = μ then fun β ↦ LieSpace.adExp hG (-β ρ) else fun _ ↦ 0) X
        wt (u (μ, ())) = wt ρ • -extendAd hG X (u (ρ, ())) := by
    rw [Finset.sum_eq_single ρ (fun μ _ h ↦ by simp [Ne.symm h]) (by simp), ite_eq_left rfl,
      complexVertex_apply_eval (F := fun β ↦ LieSpace.adExp hG (-β)) _ _
        (((LieSpace.contDiffAt_adExp (hG := hG) (n := 1) _).comp _
          contDiff_neg.contDiffAt).differentiableAt one_ne_zero),
      extendHom_fderiv_adExp_neg_zero]
    rfl
  simp only [h]
  rw [Finset.sum_eq_single ν (fun ρ _ hρ ↦ by simp [hρ]) (by simp)]
  simp only [unitShift, Pi.single_apply, Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero,
    mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, id,
    one_mul, smul_smul, smul_neg, ← Complex.exp_add, LinearMap.neg_apply, Pi.neg_apply,
    LinearMap.smul_apply, Pi.smul_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_proj, Function.eval, LinearMap.coe_single]
  congr 3
  push_cast
  ring

omit [NeZero N] in
/-- **The symbol of the vertices of second order of `b ↦ D_{e^{ib}}ᵀ`**:
`δ_{μν} e^{-ip'_μ} ⁅X, ⁅X, ·⁆⁆` from the component `μ`, for every `p`. -/
theorem bondStencilVertexSymbol₂_adjointCovariantDerivativeCoeff
    (p' p : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) (X : LieSpace hG) :
    bondStencilVertexSymbol₂ (LieSpace.realForm hG) (LieSpace.realForm hG) (unitShift (-1)) id
      (fun j ↦ unitShift (-1) (some j)) (adjointCovariantDerivativeCoeff hG) p' p μ ν X =
        if μ = ν then Complex.exp (-(Complex.I * (p' μ : ℂ))) •
          (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
            extendAd hG X ∘ₗ LinearMap.proj (μ, ())) else 0 := by
  refine LinearMap.ext fun u ↦ funext fun _ ↦ ?_
  simp only [bondStencilVertexSymbol₂, Fintype.sum_option, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    cellOperator_apply, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [adjointCovariantDerivativeCoeff, complexVertex₂_const, LinearMap.zero_apply,
    Finset.sum_const_zero, smul_zero, zero_add]
  have h (ρ : Fin 4) (wt wt' : Fin 4 → ℂ) : ∑ μ', complexVertex₂ (LieSpace.realForm hG)
      (LieSpace.realForm hG) (if ρ = μ' then fun β ↦ LieSpace.adExp hG (-β ρ) else fun _ ↦ 0) X
        wt wt' (u (μ', ())) = (wt ρ * wt' ρ) • extendAd hG X (extendAd hG X (u (ρ, ()))) := by
    rw [Finset.sum_eq_single ρ (fun μ _ h ↦ by simp [Ne.symm h]) (by simp), ite_eq_left rfl,
      complexVertex₂_apply_eval (F := fun β ↦ LieSpace.adExp hG (-β)) _ _
        ((LieSpace.contDiffAt_adExp _).comp _ contDiff_neg.contDiffAt),
      extendHom_fderiv_fderiv_adExp_neg_zero]
    rfl
  simp only [h]
  rw [Finset.sum_eq_single μ (fun ρ _ hρ ↦ by simp [Ne.symm hρ]) (by simp)]
  by_cases hμν : μ = ν
  · subst hμν
    simp only [unitShift, Pi.single_apply, Int.cast_ite, Int.cast_neg, Int.cast_one,
      Int.cast_zero, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, id, one_mul, smul_smul, ← Complex.exp_add, LinearMap.smul_apply, Pi.smul_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval,
      LinearMap.coe_single, PiLp.neg_apply]
    congr 2
    push_cast
    ring
  · simp [hμν, Pi.single_apply]

end Stencils

/-! ### The vertices -/

section Vertices

omit [NeZero N] in
/-- **The symbols of the covariant derivative along `b ↦ e^{ib}`** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum`; Core `def:differences`): the forward difference
`f(p')` at `b = 0` (`forwardDifferenceSymbol`), and the symbols of the vertices
* `s₁(p', p)_ν[X] = s₁'(p', p)_ν[X] = e^{ip'_ν} ⁅X, ·⁆` into the component `ν`;
* `s₂(p', p)_{μν}[X] = δ_{μν} e^{ip'_μ} ⁅X, ⁅X, ·⁆⁆` into the component `μ`,

with `⁅X, ·⁆ = i ad X` on `𝔤^c` (`extendAd`)
(`hasVertexSymbols_bareCovariantDerivativeFamily`). -/
@[simps -fullyApplied]
def bareCovariantDerivativeSymbols :
    VertexSymbols (LieSpace hG) Unit (G.lieCSubmodule hG) (Fin 4 × Unit)
      (G.lieCSubmodule hG) where
  f₀ := forwardDifferenceSymbol hG
  s₁ p' _ ν X := Complex.exp (Complex.I * (p' ν : ℂ)) •
    (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (ν, ()) ∘ₗ
      extendAd hG X ∘ₗ LinearMap.proj ())
  s₁' p' _ μ X := Complex.exp (Complex.I * (p' μ : ℂ)) •
    (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (μ, ()) ∘ₗ
      extendAd hG X ∘ₗ LinearMap.proj ())
  s₂ p' _ μ ν X := if μ = ν then Complex.exp (Complex.I * (p' μ : ℂ)) •
    (LinearMap.single ℂ (fun _ : Fin 4 × Unit ↦ G.lieCSubmodule hG) (μ, ()) ∘ₗ
      extendAd hG X ∘ₗ extendAd hG X ∘ₗ LinearMap.proj ()) else 0

omit [NeZero N] in
/-- **The symbols of the adjoint of the covariant derivative along `b ↦ e^{ib}`** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum`; Core `def:differences`): the backward difference
`f(p')^*` at `b = 0` (`backwardDifferenceSymbol`), and the symbols of the vertices
* `t₁(p', p)_ν[X] = -e^{-i(p'_ν + p_ν)} ⁅X, ·⁆` from the component `ν`;
* `t₁'(p', p)_μ[X] = -e^{i(p_μ - p'_μ)} ⁅X, ·⁆` from the component `μ`;
* `t₂(p', p)_{μν}[X] = δ_{μν} e^{-ip'_μ} ⁅X, ⁅X, ·⁆⁆` from the component `μ`

(`hasVertexSymbols_bareAdjointCovariantDerivativeFamily`). -/
@[simps -fullyApplied]
def bareAdjointCovariantDerivativeSymbols :
    VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) Unit
      (G.lieCSubmodule hG) where
  f₀ := backwardDifferenceSymbol hG
  s₁ p' p ν X := -(Complex.exp (-(Complex.I * ((p' ν + p ν : ℝ) : ℂ))) •
    (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
      LinearMap.proj (ν, ())))
  s₁' p' p μ X := -(Complex.exp (Complex.I * ((p μ - p' μ : ℝ) : ℂ)) •
    (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
      LinearMap.proj (μ, ())))
  s₂ p' _ μ ν X := if μ = ν then Complex.exp (-(Complex.I * (p' μ : ℂ))) •
    (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
      extendAd hG X ∘ₗ LinearMap.proj (μ, ())) else 0

omit [NeZero N] in
/-- **The vertices of the covariant derivative have explicit symbols** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum` and its proof, "Trigonometric polynomials"; Core
`def:differences`): the vertices of first and second order of `b ↦ D_{e^{ib}}`, from the
`0`-forms to the `1`-forms, at the plane waves of `q`, have on the labels of the tori the symbols
* `s₁(p', p)_ν[X] = s₁'(p', p)_ν[X] = e^{ip'_ν} ⁅X, ·⁆` into the component `ν`;
* `s₂(p', p)_{μν}[X] = δ_{μν} e^{ip'_μ} ⁅X, ⁅X, ·⁆⁆` into the component `μ`,

with `⁅X, ·⁆ = i ad X` on `𝔤^c` (`extendAd`): trigonometric polynomials with no singular points,
independent of `K` and of `p`.

`(D_U λ)_μ(x) = Ad(U_μ(x)) λ(x + e_μ) - λ(x)` and `U_μ(x) = e^{i b_μ(x)}`, so the parts of order
`1` and `2` in the field `X 𝟙_{(ν, y)}` are `⁅X, λ(y + e_ν)⁆` and `⁅X, ⁅X, λ(y + e_ν)⁆⁆` at the
bond `(ν, y)`.  At the plane wave `w(ν', y) = δ_{νν'} e^{ip·y}` the first is
`(V λ)_ν(x) = e^{ip·x} ⁅X, λ(x + e_ν)⁆`, and on the Bloch wave `λ(x) = e^{ip'·x} v` its value at
`x = 0` is `e^{ip'_ν} ⁅X, v⁆`; at the conjugate plane wave the phase `e^{-ip·x}` is `1` at `x = 0`.
The vertex of second order at `w̄_μ`, `w_ν` sees `|e^{ip·y}|² = 1` at the bonds of direction
`μ = ν`.

The proof: `b ↦ D_{e^{ib}}` is a bond-local stencil
(`isBondLocalStencil_bareCovariantDerivativeFamily`), whose vertices have the symbols of
`hasVertexSymbols_of_isBondLocalStencil`, evaluated in
`bondStencilVertexSymbol_covariantDerivativeCoeff` and
`bondStencilVertexSymbol₂_covariantDerivativeCoeff`. -/
theorem hasVertexSymbols_bareCovariantDerivativeFamily
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))] :
    HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareCovariantDerivativeFamily hG (K := K)) (bareCovariantDerivativeSymbols hG).s₁
      (bareCovariantDerivativeSymbols hG).s₁' (bareCovariantDerivativeSymbols hG).s₂ := by
  have h := hasVertexSymbols_of_isBondLocalStencil (LieSpace.realForm hG) (LieSpace.realForm hG)
    (fun K _ ↦ isBondLocalStencil_bareCovariantDerivativeFamily hG K)
    (contDiffAt_covariantDerivativeCoeff hG)
  simp only [bondStencilVertexSymbol_covariantDerivativeCoeff,
    bondStencilVertexSymbol₂_covariantDerivativeCoeff] at h
  exact h

omit [NeZero N] in
/-- **The vertices of the adjoint of the covariant derivative have explicit symbols** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum` and its proof, "Trigonometric polynomials"; Core
`def:differences`): the vertices of first and second order of `b ↦ D_{e^{ib}}ᵀ`, from the
`1`-forms to the `0`-forms, at the plane waves of `q`, have on the labels of the tori the symbols
* `t₁(p', p)_ν[X] = -e^{-i(p'_ν + p_ν)} ⁅X, ·⁆` from the component `ν`;
* `t₁'(p', p)_μ[X] = -e^{i(p_μ - p'_μ)} ⁅X, ·⁆` from the component `μ`;
* `t₂(p', p)_{μν}[X] = δ_{μν} e^{-ip'_μ} ⁅X, ⁅X, ·⁆⁆` from the component `μ`,

with `⁅X, ·⁆ = i ad X` on `𝔤^c` (`extendAd`): trigonometric polynomials with no singular points,
independent of `K`.

`(D_Uᵀ A)(x) = Σ_μ (Ad(U_μ(x - e_μ))⁻¹ A_μ(x - e_μ) - A_μ(x))` (`adjoint_covariantDerivative`), and
`Ad(e^{ib})⁻¹ = Ad(e^{-ib})`, so the parts of order `1` and `2` in the field `X 𝟙_{(ν, y)}` are
`-⁅X, A_ν(y)⁆` and `⁅X, ⁅X, A_ν(y)⁆⁆` at the site `y + e_ν`.  At the plane wave of `q` and on the
Bloch wave `A(ν, x) = e^{ip'·x} v_ν`, the value at `x = 0` carries the phase
`e^{ip·(-e_ν)} e^{ip'·(-e_ν)}`; at the conjugate plane wave `e^{-ip·(-e_μ)} e^{ip'·(-e_μ)}`.

The proof: as for `hasVertexSymbols_bareCovariantDerivativeFamily`, with the bond-local stencil
`isBondLocalStencil_bareAdjointCovariantDerivativeFamily`. -/
theorem hasVertexSymbols_bareAdjointCovariantDerivativeFamily
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))] :
    HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareAdjointCovariantDerivativeFamily hG (K := K))
      (bareAdjointCovariantDerivativeSymbols hG).s₁ (bareAdjointCovariantDerivativeSymbols hG).s₁'
      (bareAdjointCovariantDerivativeSymbols hG).s₂ := by
  have h := hasVertexSymbols_of_isBondLocalStencil (LieSpace.realForm hG) (LieSpace.realForm hG)
    (fun K _ ↦ isBondLocalStencil_bareAdjointCovariantDerivativeFamily hG K)
    (contDiffAt_adjointCovariantDerivativeCoeff hG)
  have ht (p' p : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
      Complex.exp (-(Complex.I * ((p' μ + (-p) μ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((p μ - p' μ : ℝ) : ℂ)) := by
    congr 1
    push_cast
    simp only [PiLp.neg_apply, Complex.ofReal_neg]
    ring
  simp only [bondStencilVertexSymbol_adjointCovariantDerivativeCoeff,
    bondStencilVertexSymbol₂_adjointCovariantDerivativeCoeff, ht] at h
  exact h

omit [NeZero N] in
/-- The family `b ↦ D_{e^{ib}}` is analytic at `b = 0` (`analyticAt_covariantDerivative_apply`). -/
theorem analyticAt_bareCovariantDerivativeFamily (K : ℕ) [NeZero K] :
    AnalyticAt ℝ (bareCovariantDerivativeFamily hG (K := K)) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 fun f ↦ analyticAt_covariantDerivative_apply hG 1
    (fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0) f

omit [NeZero N] in
/-- The family `b ↦ D_{e^{ib}}ᵀ` is analytic at `b = 0`. -/
theorem analyticAt_bareAdjointCovariantDerivativeFamily (K : ℕ) [NeZero K] :
    AnalyticAt ℝ (bareAdjointCovariantDerivativeFamily hG (K := K)) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 (AnalyticAt.linearMap_adjoint
    (analyticAt_toContinuousLinearMap_iff.1 (analyticAt_bareCovariantDerivativeFamily hG K)))

/-- **The family `b ↦ D_{e^{ib}}` is a vertex family** (`IsVertexFamily`) with the symbols
`bareCovariantDerivativeSymbols`: it is covariant under the translations
(`isTranslationCovariant_covariantDerivative`), analytic at `0`
(`analyticAt_bareCovariantDerivativeFamily`), its symbol at `0` is the forward difference `f(p')`
(`isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one`), and its vertices have the
symbols of `hasVertexSymbols_bareCovariantDerivativeFamily`. -/
theorem isVertexFamily_bareCovariantDerivativeFamily
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K _ ↦ bareCovariantDerivativeFamily hG (K := K)) (bareCovariantDerivativeSymbols hG) :=
  isVertexFamily_bareMapFamily hG (fun K ↦ isComplexification_siteTranslationRep_id hG (K := K))
    (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (fun _ _ ↦ isTranslationCovariant_covariantDerivative hG _ 1)
    (fun K _ ↦ (analyticAt_bareCovariantDerivativeFamily hG K).contDiffAt)
    (isTorusSymbolOf_blochFibre_extendHom_covariantDerivative_one hG)
    (hasVertexSymbols_bareCovariantDerivativeFamily hG)

/-- **`b ↦ D_{e^{ib}}` is a vertex family with any symbols of its vertices**, and the symbol
`f(p')` at `0` (`IsVertexFamilyAlong.withVertexSymbols`). -/
theorem isVertexFamily_bareCovariantDerivativeFamily_of
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace hG →
      (Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace hG →
      (Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)}
    (hv : HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareCovariantDerivativeFamily hG (K := K)) t₁ t₁' t₂) :
    IsVertexFamily (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K _ ↦ bareCovariantDerivativeFamily hG (K := K))
      ((bareCovariantDerivativeSymbols hG).withVertexSymbols t₁ t₁' t₂) :=
  (isVertexFamily_bareCovariantDerivativeFamily hG).withVertexSymbols hv

/-- **The family `b ↦ D_{e^{ib}}ᵀ` is a vertex family** (`IsVertexFamily`) with the symbols
`bareAdjointCovariantDerivativeSymbols`: it is covariant under the translations
(`IsTranslationCovariant.adjoint`), analytic at `0`
(`analyticAt_bareAdjointCovariantDerivativeFamily`), its symbol at `0` is the backward difference
`f(p')^*` (`isTorusSymbolOf_blochFibre_extendHom_adjoint_covariantDerivative_one`), and its
vertices have the symbols of `hasVertexSymbols_bareAdjointCovariantDerivativeFamily`. -/
theorem isVertexFamily_bareAdjointCovariantDerivativeFamily
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K _ ↦ bareAdjointCovariantDerivativeFamily hG (K := K))
      (bareAdjointCovariantDerivativeSymbols hG) :=
  isVertexFamily_bareMapFamily hG (fun K ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (fun K ↦ isComplexification_siteTranslationRep_id hG (K := K))
    (fun _ _ ↦ (isTranslationCovariant_covariantDerivative hG _ 1).adjoint
      isUnitary_siteTranslationRep isUnitary_bondTranslationRep)
    (fun K _ ↦ (analyticAt_bareAdjointCovariantDerivativeFamily hG K).contDiffAt)
    (isTorusSymbolOf_blochFibre_extendHom_adjoint_covariantDerivative_one hG)
    (hasVertexSymbols_bareAdjointCovariantDerivativeFamily hG)

/-- **`b ↦ D_{e^{ib}}ᵀ` is a vertex family with any symbols of its vertices**, and the symbol
`f(p')^*` at `0` (`IsVertexFamilyAlong.withVertexSymbols`). -/
theorem isVertexFamily_bareAdjointCovariantDerivativeFamily_of
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace hG →
      (Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace hG →
      (Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)}
    (hv : HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareAdjointCovariantDerivativeFamily hG (K := K)) t₁ t₁' t₂) :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K _ ↦ bareAdjointCovariantDerivativeFamily hG (K := K))
      ((bareAdjointCovariantDerivativeSymbols hG).withVertexSymbols t₁ t₁' t₂) :=
  (isVertexFamily_bareAdjointCovariantDerivativeFamily hG).withVertexSymbols hv

/-- **The ghost family is a vertex family, with the symbols of the Leibniz rules** (Supplement
`S-eq:vertex-symbols`; `S-sec:symbols`, "Symbols"): the ghost family is
`b ↦ D_{e^{ib}}ᵀ D_{e^{ib}} + P₀` (`bareGhostFamily_eq`), whose vertices are `D₁ᵀ D₀ + D₀ᵀ D₁` and
`D₂ᵀ D₀ + D₁ᵀ D₁ + D₁ᵀ D₁ + D₀ᵀ D₂` in the polarised form (`IsVertexFamilyAlong.comp`,
`IsVertexFamilyAlong.add_const`): its symbols are the composite `t.comp s` of the symbols `t` of
`b ↦ D_{e^{ib}}ᵀ` and `s` of `b ↦ D_{e^{ib}}`, with the symbol `f(p')^* f(p')` at `0` (the
projection `P₀` onto the coset `ℤψ_q` has the symbol `0`,
`isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj`). -/
theorem isVertexFamily_bareGhostFamily_comp
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareGhostFamily hG (K := K) q)
      ((bareAdjointCovariantDerivativeSymbols hG).comp (bareCovariantDerivativeSymbols hG)) := by
  have h := ((isVertexFamily_bareAdjointCovariantDerivativeFamily hG).comp
    (isVertexFamily_bareCovariantDerivativeFamily hG)).add_const (c₀ := 0)
    (C := fun (K : ℕ+) q ↦ LinearMap.toContinuousLinearMap
      ((siteTranslationRep (AddMonoidHom.id (Site K)) hG).realBlochProj (planeWave q)
        ((planeWave q).blochPair 0)))
    (fun _ _ ↦ isIntertwiningMap_realBlochProj _ _ _)
    (isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj _ _ _ _
      (fun (K : ℕ+) ↦ isComplexification_siteTranslationRep_id hG (K := K))
      fun _ _ ↦ ((completeOrthogonalIdempotents_realBlochProj _ _).idem _).eq)
  rw [VertexSymbols.const_zero, add_zero] at h
  rw [funext fun (K : ℕ+) ↦ funext (bareGhostFamily_eq hG (K := K))]
  exact h

end Vertices

end CoreLean.WilsonLoop
