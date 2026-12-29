module

public import CoreLean.WilsonLoop.Core.FeynmanGaugeFamilyVertices
public import CoreLean.WilsonLoop.Core.VertexFamilyConst

/-!
# The vertices of the Schur Hessian family of the bare functional

Supplement `S-prop:bare-polarisation`, Steps 1–2, and `S-sec:symbols` ("Cosets", "Symbols"): the
Schur Hessian of the cosets is `𝐇̃_S = 𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃)ᵀ 𝐇`, with the projection of the
cosets `Π̃ = D Γ̃⁻¹ Dᵀ` and the Feynman operator of the cosets
`Δ̃ = (1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` (`cosetSchurHessian`), the regularisation on the coset
`ℤψ_q` of the source's `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`.  This file writes the families
`b ↦ A(e^{ib})` of the bare torus of `1 - Π̃`, `Δ̃` and `𝐇̃_S` as composites of the families of
`𝐇`, `D`, `Dᵀ` and `Γ̃⁻¹` (`Π̃` is symmetric, `isSymmetric_one_sub_cosetRangeProj`), and carries
the symbols of the vertices along by the rules of the vertex families (`IsVertexFamily`):

* `1 - Π̃` from `D`, `Γ̃⁻¹`, `Dᵀ` (`IsVertexFamilyAlong.comp`, `IsVertexFamilyAlong.one_sub`);
* `Δ̃` from these and `𝐇` (`IsVertexFamilyAlong.add`, `IsVertexFamilyAlong.add_const`);
* `Δ̃⁻¹` by the rule for inverses (`IsVertexFamilyAlong.ringInverse`), with the symbol `s(p')⁻¹` of
  the propagator of the Feynman gauge at `b = 0`: `Δ̃(1)` is the Feynman gauge operator
  `𝐇(1) + D Dᵀ + Q₀` (`cosetFeynmanOperator_one`), not the inverse of the symbol of `Δ̃` read off
  the composite;
* `𝐇̃_S` from these (`IsVertexFamilyAlong.sub`).

The internal lines `Δ̃⁻¹` sit at `p' ± p` in the vertices, the singular points that
`HasVertexSymbols` allows.

## Main statements

* `bareFamily_one_sub_cosetRangeProj_eq`, `bareFamily_cosetFeynmanOperator_eq`,
  `bareSchurHessianFamily_eq`: the families as composites.
* `isTorusSymbolOf_bareFamily_cosetFeynmanOperator`,
  `isTorusSymbolOf_ringInverse_bareFamily_cosetFeynmanOperator`: `Δ̃(1)` and its inverse have the
  symbols `s(p')` and `s(p')⁻¹`.
* `isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one`: the Schur Hessian of the cosets has
  the symbol `0` at `U = 1`.
* `bareGhostInverseSymbols`, `bareOneSubCosetRangeProjSymbols`, `bareCosetFeynmanOperatorSymbols`,
  `bareCosetFeynmanInverseSymbols`, `bareSchurHessianSymbols`: the symbols (`VertexSymbols`) of
  the factors, composed by the rules of `VertexSymbols`.
* `isVertexFamily_ringInverse_bareGhostFamily`, `isVertexFamily_bareFamily_one_sub_cosetRangeProj`,
  `isVertexFamily_bareFamily_cosetFeynmanOperator`,
  `isVertexFamily_ringInverse_bareFamily_cosetFeynmanOperator`: the factors are vertex families
  with these symbols.
* `isVertexFamily_bareSchurHessianFamily`: the Schur Hessian family is a vertex family with the
  symbol `0` at `0`.
* `bareOneSubCosetRangeProjSymbols_f₀_eq_one_sub_gradientProjSymbol`: the symbol at `0` of
  `1 - Π̃` is `1 - Π_D`.
* The projection lemmas of the named symbols (`bareOneSubCosetRangeProjSymbols_f₀`,
  `bareSchurInternalLineSymbols_f₀`, `bareSchurHessianSymbols_s₁`, `_s₁'`, `_s₂`, …): the symbols
  at `0` explicitly, and the symbols of the vertices one level down, by the operations on the
  factors.

## Implementation notes

The symbols are named definitions, one per factor: the symbols read off a composite are large
terms, and a kernel check of a rule applied to their unfolded forms times out. The projections
of the named symbols are rewritten by their `simps` lemmas, never unfolded by `dsimp`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 1–2), `S-eq:one-determinant`,
  `S-eq:vertex-symbols`, `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Function Representation CoreLean.MomentumSymbols
open scoped LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The families as composites -/

section Families

variable {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)

omit [NeZero N] in
/-- **The family of `1 - Π̃` is `b ↦ 1 - D Γ̃⁻¹ Dᵀ`** at `e^{ib}` (`cosetRangeProj`;
`Module.End.toContinuousLinearMap` is an algebra equivalence, so it maps `Ring.inverse` to
`Ring.inverse`). -/
theorem bareFamily_one_sub_cosetRangeProj_eq (q : Site K) :
    bareFamily hG (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U) =
      fun b ↦ 1 - (bareCovariantDerivativeFamily hG b).comp
        ((Ring.inverse (bareGhostFamily hG q b)).comp
          (bareAdjointCovariantDerivativeFamily hG b)) := by
  funext b
  have hR : ((Ring.inverse (bareGhostFamily hG q b) : L2S →L[ℝ] L2S) : L2S →ₗ[ℝ] L2S) =
      Ring.inverse (cosetGhostOperator hG (AddMonoidHom.id _) (planeWave q)
        (expField hG 1 b).toConfig) :=
    ContinuousLinearMap.coe_ringInverse _
  refine ContinuousLinearMap.coe_injective ?_
  rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, hR]
  rfl

/-- **The family of the Feynman operator of the cosets is `b ↦ (1 - Π̃) 𝐇 (1 - Π̃) + D Dᵀ + Q₀`**
at `e^{ib}` (`cosetFeynmanOperator`, with `(1 - Π̃)ᵀ = 1 - Π̃`,
`isSymmetric_one_sub_cosetRangeProj`). -/
theorem bareFamily_cosetFeynmanOperator_eq (q : Site K) :
    bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)) = fun b ↦
      (bareFamily hG (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U)
          b).comp ((bareLevelHessianFamily hG b).comp (bareFamily hG
            (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U) b)) +
        (bareCovariantDerivativeFamily hG b).comp (bareAdjointCovariantDerivativeFamily hG b) +
        LinearMap.toContinuousLinearMap ((bondTranslationRep (AddMonoidHom.id (Site K)) hG
          ).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) := by
  funext b
  refine ContinuousLinearMap.coe_injective ?_
  simp only [bareFamily, bareMapFamily, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_toContinuousLinearMap]
  rw [cosetFeynmanOperator, (isSymmetric_one_sub_cosetRangeProj hG _ _ _).adjoint_eq]

/-- **The Schur Hessian family is `b ↦ 𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃) 𝐇`** at `e^{ib}`
(`cosetSchurHessian`, with `(1 - Π̃)ᵀ = 1 - Π̃`, `isSymmetric_one_sub_cosetRangeProj`), the family
of the Feynman operator of the cosets inverted. -/
theorem bareSchurHessianFamily_eq (q : Site K) :
    bareSchurHessianFamily hG q = fun b ↦ bareLevelHessianFamily hG b -
      (bareLevelHessianFamily hG b).comp ((bareFamily hG
        (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U) b).comp
        ((Ring.inverse (bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K))
          (planeWave q)) b)).comp ((bareFamily hG
            (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U) b).comp
            (bareLevelHessianFamily hG b)))) := by
  funext b
  have hR : ((Ring.inverse (bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K))
      (planeWave q)) b) : L2B →L[ℝ] L2B) : L2B →ₗ[ℝ] L2B) =
      Ring.inverse (cosetFeynmanOperator hG (AddMonoidHom.id _) (planeWave q)
        (expField hG 1 b).toConfig) :=
    ContinuousLinearMap.coe_ringInverse _
  refine ContinuousLinearMap.coe_injective ?_
  rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, hR]
  simp only [bareSchurHessianFamily, bareLevelHessianFamily, bareFamily, bareMapFamily,
    LinearMap.coe_toContinuousLinearMap]
  rw [cosetSchurHessian, (isSymmetric_one_sub_cosetRangeProj hG _ _ _).adjoint_eq]

end Families

attribute [local instance] AddAction.prodSnd

/-! ### The propagator of the Feynman operator -/

/-- **The inverse of the Feynman operator of the cosets at `b = 0` has the symbol `s(p')⁻¹`**
(Supplement `S-prop:bare-polarisation`, Step 2: `h_⊥ = s` on the coclosed `1`-forms;
`S-eq:feynman-functional`): at `U = 1` the Feynman operator of the cosets is the Feynman gauge
operator `𝐇(1) + D Dᵀ + Q₀` (`cosetFeynmanOperator_one`), whose inverse has the symbol
`s(p')⁻¹ · 1` (`isTorusSymbolOf_bareFeynmanGaugePropagator`). -/
theorem isTorusSymbolOf_ringInverse_bareFamily_cosetFeynmanOperator
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
          ((Ring.inverse (bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K))
              (planeWave q)) 0) : LieSpace.L2 hG (Fin 4 × Site K) →L[ℝ] _) :
            LieSpace.L2 hG (Fin 4 × Site K) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site K))))
      fun p' _ ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1 :=
  (isTorusSymbolOf_bareFeynmanGaugePropagator hG).congr
    (fun _ _ _ ↦ by rw [bareFamily_zero, cosetFeynmanOperator_one, ← bareFamily_zero])
    fun _ _ ↦ rfl

/-- **The Feynman operator of the cosets at `b = 0` has the symbol `s(p')`** (Supplement
`S-eq:feynman-functional`): at `U = 1` it is the Feynman gauge operator
(`cosetFeynmanOperator_one`), whose family has the symbol `s(p') · 1` at `0`
(`isVertexFamily_bareFeynmanGaugeFamily`). -/
theorem isTorusSymbolOf_bareFamily_cosetFeynmanOperator
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extendHom
          (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
          ((bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)) 0 :
              LieSpace.L2 hG (Fin 4 × Site K) →L[ℝ] _) :
            LieSpace.L2 hG (Fin 4 × Site K) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site K))))
      fun p' _ ↦ (Del0 p'.ofLp : ℂ) • 1 := by
  have h := (isVertexFamily_bareFeynmanGaugeFamily hG).symbol_zero
  refine h.congr (fun K q' q ↦ ?_) fun p' _ ↦ congrFun (bareFeynmanGaugeSymbols_f₀ hG) p'
  rw [bareFeynmanGaugeFamily, bareFamily_zero, bareFamily_zero, cosetFeynmanOperator_one]

/-! ### The vertex families of the factors

Each factor of the Schur Hessian family gets its symbols as a named term built by the operations
of `VertexSymbols` from those of `𝐇`, `D`, `Dᵀ` (`bareLevelHessianSymbols`,
`bareCovariantDerivativeSymbols`, `bareAdjointCovariantDerivativeSymbols`) and the propagators
`s(p')⁻¹` at `b = 0`. -/

/-- **The symbols of the inverses of the ghost family** (Supplement `S-prop:bare-polarisation`,
Step 2: the vertices of `(Dᵀ D)⁻¹`): the symbols of the inverse (`VertexSymbols.inverse`) of
`bareGhostSymbols`, with the ghost propagator `s(p')⁻¹ · 1` at `0`. -/
def bareGhostInverseSymbols :
    VertexSymbols (LieSpace hG) Unit (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG) :=
  (bareGhostSymbols hG).inverse fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1

omit [NeZero N] in
/-- The symbol at `0` of the inverses of the ghost family is the ghost propagator `s(p')⁻¹ · 1`. -/
@[simp]
theorem bareGhostInverseSymbols_f₀ :
    (bareGhostInverseSymbols hG).f₀ = fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1 := by
  funext p'
  rw [bareGhostInverseSymbols, VertexSymbols.inverse_f₀]

omit [NeZero N] in
/-- The symbols of the vertices of `bareGhostInverseSymbols`, by the expansion of the inverse. -/
@[simp]
theorem bareGhostInverseSymbols_s₁ :
    (bareGhostInverseSymbols hG).s₁ = ((bareGhostSymbols hG).inverse fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹
      • 1).s₁ := by
  rw [bareGhostInverseSymbols]

omit [NeZero N] in
@[simp]
theorem bareGhostInverseSymbols_s₁' :
    (bareGhostInverseSymbols hG).s₁' = ((bareGhostSymbols hG).inverse fun p' ↦ ((Del0 p'.ofLp :
      ℂ))⁻¹ • 1).s₁' := by
  rw [bareGhostInverseSymbols]

omit [NeZero N] in
@[simp]
theorem bareGhostInverseSymbols_s₂ :
    (bareGhostInverseSymbols hG).s₂ = ((bareGhostSymbols hG).inverse fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹
      • 1).s₂ := by
  rw [bareGhostInverseSymbols]

/-- **The inverses of the ghost family are a vertex family** (Supplement
`S-prop:bare-polarisation`, Step 2: the vertices of `(Dᵀ D)⁻¹`): `b ↦ Γ̃(e^{ib})⁻¹` is a vertex
family with the symbols `bareGhostInverseSymbols`, the propagator `s(p')⁻¹` at `0`
(`isTorusSymbolOf_bareGhostPropagator`), by the rule for the inverses
(`IsVertexFamilyAlong.ringInverse`) from the ghost family (`isVertexFamily_bareGhostFamily`). -/
theorem isVertexFamily_ringInverse_bareGhostFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q b ↦ Ring.inverse (bareGhostFamily hG (K := K) q b))
      (bareGhostInverseSymbols hG) := by
  exact (isVertexFamily_bareGhostFamily hG).ringInverse
    (.of_forall fun _ q ↦
      isUnit_bareFamily_zero hG (isUnit_cosetGhostOperator_one hG _ (planeWave q)))
    (isTorusSymbolOf_bareGhostPropagator hG)

/-- **The symbols of `1 - Π̃`** (Supplement `S-prop:bare-polarisation`, Step 2: `Π = 1 - Π_D`,
`Π_D = D (Dᵀ D)⁻¹ Dᵀ`): `1` minus the composite of the symbols of `D`, of the inverses of the
ghost family and of `Dᵀ` (`VertexSymbols.comp`, `VertexSymbols.const`). -/
def bareOneSubCosetRangeProjSymbols :
    VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
      (G.lieCSubmodule hG) :=
  .const 1 - (bareCovariantDerivativeSymbols hG).comp
    ((bareGhostInverseSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG))

omit [NeZero N] in
/-- **The symbol at `0` of `1 - Π̃`** (Supplement `S-prop:bare-polarisation`, Step 2: at `U = 1`,
`Π = 1 - D₀ (D₀ᵀ D₀)⁻¹ D₀ᵀ`): `1 - f(p') s(p')⁻¹ f(p')^*`, with `f`, `f^*` the symbols of `D(1)`,
`D(1)ᵀ` (`forwardDifferenceSymbol`, `backwardDifferenceSymbol`). -/
@[simp]
theorem bareOneSubCosetRangeProjSymbols_f₀ (p' : EuclideanSpace ℝ (Fin 4)) :
    (bareOneSubCosetRangeProjSymbols hG).f₀ p' = 1 - forwardDifferenceSymbol hG p' ∘ₗ
      (((Del0 p'.ofLp : ℂ))⁻¹ • 1) ∘ₗ backwardDifferenceSymbol hG p' := by
  rw [bareOneSubCosetRangeProjSymbols, VertexSymbols.sub_f₀, Pi.sub_apply, VertexSymbols.const_f₀,
    Pi.one_apply, VertexSymbols.comp_f₀, VertexSymbols.comp_f₀, bareCovariantDerivativeSymbols_f₀,
    bareGhostInverseSymbols_f₀, bareAdjointCovariantDerivativeSymbols_f₀]

omit [NeZero N] in
/-- The symbol at `0` of `1 - Π̃` is `1 - Π_D`, `Π_D` the symbol of the projection onto the
gradients (`gradientProjSymbol`). -/
theorem bareOneSubCosetRangeProjSymbols_f₀_eq_one_sub_gradientProjSymbol
    (p' : EuclideanSpace ℝ (Fin 4)) :
    (bareOneSubCosetRangeProjSymbols hG).f₀ p' = 1 - gradientProjSymbol hG p' := by
  rw [bareOneSubCosetRangeProjSymbols_f₀, gradientProjSymbol]

omit [NeZero N] in
/-- The symbols of the vertices of `1 - Π̃` are those of `-D Γ̃⁻¹ Dᵀ`. -/
@[simp]
theorem bareOneSubCosetRangeProjSymbols_s₁ :
    (bareOneSubCosetRangeProjSymbols hG).s₁ = (-(bareCovariantDerivativeSymbols hG).comp
      ((bareGhostInverseSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG))).s₁ := by
  rw [bareOneSubCosetRangeProjSymbols, VertexSymbols.sub_s₁, VertexSymbols.const_s₁, zero_sub,
    VertexSymbols.neg_s₁]

omit [NeZero N] in
@[simp]
theorem bareOneSubCosetRangeProjSymbols_s₁' :
    (bareOneSubCosetRangeProjSymbols hG).s₁' = (-(bareCovariantDerivativeSymbols hG).comp
      ((bareGhostInverseSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG))).s₁' := by
  rw [bareOneSubCosetRangeProjSymbols, VertexSymbols.sub_s₁', VertexSymbols.const_s₁', zero_sub,
    VertexSymbols.neg_s₁']

omit [NeZero N] in
@[simp]
theorem bareOneSubCosetRangeProjSymbols_s₂ :
    (bareOneSubCosetRangeProjSymbols hG).s₂ = (-(bareCovariantDerivativeSymbols hG).comp
      ((bareGhostInverseSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG))).s₂ := by
  rw [bareOneSubCosetRangeProjSymbols, VertexSymbols.sub_s₂, VertexSymbols.const_s₂, zero_sub,
    VertexSymbols.neg_s₂]

/-- **The family of `1 - Π̃` is a vertex family** (Supplement `S-prop:bare-polarisation`, Step 2:
`Π = 1 - Π_D`, `Π_D = D (Dᵀ D)⁻¹ Dᵀ`) with the symbols `bareOneSubCosetRangeProjSymbols`:
`b ↦ 1 - D Γ̃⁻¹ Dᵀ` at `e^{ib}` (`bareFamily_one_sub_cosetRangeProj_eq`), by the rules for
composites and for `1` minus a family (`IsVertexFamilyAlong.comp`, `IsVertexFamilyAlong.one_sub`)
from the vertex families of `D`, `Dᵀ` (`isVertexFamily_bareCovariantDerivativeFamily`,
`isVertexFamily_bareAdjointCovariantDerivativeFamily`) and `Γ̃⁻¹`
(`isVertexFamily_ringInverse_bareGhostFamily`). -/
theorem isVertexFamily_bareFamily_one_sub_cosetRangeProj
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareFamily hG
        (fun U ↦ 1 - cosetRangeProj hG (AddMonoidHom.id (Site K)) (planeWave q) U))
      (bareOneSubCosetRangeProjSymbols hG) := by
  have vR := ((isVertexFamily_bareCovariantDerivativeFamily hG).comp
    ((isVertexFamily_ringInverse_bareGhostFamily hG).comp
      (isVertexFamily_bareAdjointCovariantDerivativeFamily hG))).one_sub
  rw [← funext fun (K : ℕ+) ↦ funext (bareFamily_one_sub_cosetRangeProj_eq hG (K := K))] at vR
  exact vR

/-- **The symbols of the Feynman operator of the cosets** (Supplement `S-prop:bare-polarisation`,
Step 2): those of `(1 - Π̃) 𝐇 (1 - Π̃) + D Dᵀ` by the operations of `VertexSymbols`, with the
symbol `s(p') · 1` at `0` (`isTorusSymbolOf_bareFamily_cosetFeynmanOperator`); `Q₀` has no
vertices. -/
def bareCosetFeynmanOperatorSymbols :
    VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
      (G.lieCSubmodule hG) :=
  ((bareOneSubCosetRangeProjSymbols hG).comp
      ((bareLevelHessianSymbols hG).comp (bareOneSubCosetRangeProjSymbols hG)) +
    (bareCovariantDerivativeSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG)
    ).withSymbolZero fun p' ↦ (Del0 p'.ofLp : ℂ) • 1

omit [NeZero N] in
/-- The symbol at `0` of the Feynman operator of the cosets is `s(p') · 1`. -/
@[simp]
theorem bareCosetFeynmanOperatorSymbols_f₀ :
    (bareCosetFeynmanOperatorSymbols hG).f₀ = fun p' ↦ (Del0 p'.ofLp : ℂ) • 1 := by
  rw [bareCosetFeynmanOperatorSymbols, VertexSymbols.withSymbolZero_f₀]

omit [NeZero N] in
/-- The symbols of the vertices of `Δ̃` are those of `(1 - Π̃) 𝐇 (1 - Π̃) + D Dᵀ`. -/
@[simp]
theorem bareCosetFeynmanOperatorSymbols_s₁ :
    (bareCosetFeynmanOperatorSymbols hG).s₁ = ((bareOneSubCosetRangeProjSymbols hG).comp
      ((bareLevelHessianSymbols hG).comp (bareOneSubCosetRangeProjSymbols hG)) +
      (bareCovariantDerivativeSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG)).s₁ := by
  rw [bareCosetFeynmanOperatorSymbols, VertexSymbols.withSymbolZero_s₁]

omit [NeZero N] in
@[simp]
theorem bareCosetFeynmanOperatorSymbols_s₁' :
    (bareCosetFeynmanOperatorSymbols hG).s₁' = ((bareOneSubCosetRangeProjSymbols hG).comp
      ((bareLevelHessianSymbols hG).comp (bareOneSubCosetRangeProjSymbols hG)) +
      (bareCovariantDerivativeSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG)).s₁' := by
  rw [bareCosetFeynmanOperatorSymbols, VertexSymbols.withSymbolZero_s₁']

omit [NeZero N] in
@[simp]
theorem bareCosetFeynmanOperatorSymbols_s₂ :
    (bareCosetFeynmanOperatorSymbols hG).s₂ = ((bareOneSubCosetRangeProjSymbols hG).comp
      ((bareLevelHessianSymbols hG).comp (bareOneSubCosetRangeProjSymbols hG)) +
      (bareCovariantDerivativeSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG)).s₂ := by
  rw [bareCosetFeynmanOperatorSymbols, VertexSymbols.withSymbolZero_s₂]

/-- **The family of the Feynman operator of the cosets is a vertex family** (Supplement
`S-prop:bare-polarisation`, Step 2) with the symbols `bareCosetFeynmanOperatorSymbols`:
`b ↦ (1 - Π̃) 𝐇 (1 - Π̃) + D Dᵀ + Q₀` at `e^{ib}` (`bareFamily_cosetFeynmanOperator_eq`), by the
rules for composites, sums and constants from the vertex families of `1 - Π̃`
(`isVertexFamily_bareFamily_one_sub_cosetRangeProj`), `𝐇`
(`isVertexFamily_bareLevelHessianFamily`), `D` and `Dᵀ`; `Q₀` has the symbol `0` off the
coset `ℤψ_q` (`isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj`).  The symbol at `0`
is that of `isTorusSymbolOf_bareFamily_cosetFeynmanOperator`. -/
theorem isVertexFamily_bareFamily_cosetFeynmanOperator
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)))
      (bareCosetFeynmanOperatorSymbols hG) := by
  have vR := isVertexFamily_bareFamily_one_sub_cosetRangeProj hG
  have vΔ := ((vR.comp ((isVertexFamily_bareLevelHessianFamily hG).comp vR)).add
    ((isVertexFamily_bareCovariantDerivativeFamily hG).comp
      (isVertexFamily_bareAdjointCovariantDerivativeFamily hG))).add_const (c₀ := 0)
    (C := fun (K : ℕ+) q ↦ LinearMap.toContinuousLinearMap
      ((bondTranslationRep (AddMonoidHom.id (Site K)) hG).realBlochProj (planeWave q)
        ((planeWave q).blochPair 0)))
    (fun _ _ ↦ isIntertwiningMap_realBlochProj _ _ _)
    (isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj _ _ _ _
      (fun (K : ℕ+) ↦ isComplexification_bondTranslationRep_id hG (K := K))
      fun _ _ ↦ ((completeOrthogonalIdempotents_realBlochProj _ _).idem _).eq)
  rw [VertexSymbols.const_zero, add_zero,
    ← funext fun (K : ℕ+) ↦ funext (bareFamily_cosetFeynmanOperator_eq hG (K := K))] at vΔ
  exact vΔ.withSymbolZero (isTorusSymbolOf_bareFamily_cosetFeynmanOperator hG)

/-- **The symbols of the inverses of the Feynman operator of the cosets** (Supplement
`S-prop:bare-polarisation`, Step 2: the internal lines `h_⊥⁻¹` of the vertices of `𝐇_S`): the
symbols of the inverse (`VertexSymbols.inverse`) of `bareCosetFeynmanOperatorSymbols`, with the
propagator `s(p')⁻¹ · 1` at `0`. -/
def bareCosetFeynmanInverseSymbols :
    VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
      (G.lieCSubmodule hG) :=
  (bareCosetFeynmanOperatorSymbols hG).inverse fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1

omit [NeZero N] in
/-- The symbol at `0` of the inverses of the Feynman operator of the cosets is `s(p')⁻¹ · 1`. -/
@[simp]
theorem bareCosetFeynmanInverseSymbols_f₀ :
    (bareCosetFeynmanInverseSymbols hG).f₀ = fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1 := by
  funext p'
  rw [bareCosetFeynmanInverseSymbols, VertexSymbols.inverse_f₀]

omit [NeZero N] in
/-- The symbols of the vertices of `Δ̃⁻¹`, by the expansion of the inverse. -/
@[simp]
theorem bareCosetFeynmanInverseSymbols_s₁ :
    (bareCosetFeynmanInverseSymbols hG).s₁ = ((bareCosetFeynmanOperatorSymbols hG).inverse fun p' ↦
      ((Del0 p'.ofLp : ℂ))⁻¹ • 1).s₁ := by
  rw [bareCosetFeynmanInverseSymbols]

omit [NeZero N] in
@[simp]
theorem bareCosetFeynmanInverseSymbols_s₁' :
    (bareCosetFeynmanInverseSymbols hG).s₁' = ((bareCosetFeynmanOperatorSymbols hG).inverse fun p' ↦
      ((Del0 p'.ofLp : ℂ))⁻¹ • 1).s₁' := by
  rw [bareCosetFeynmanInverseSymbols]

omit [NeZero N] in
@[simp]
theorem bareCosetFeynmanInverseSymbols_s₂ :
    (bareCosetFeynmanInverseSymbols hG).s₂ = ((bareCosetFeynmanOperatorSymbols hG).inverse fun p' ↦
      ((Del0 p'.ofLp : ℂ))⁻¹ • 1).s₂ := by
  rw [bareCosetFeynmanInverseSymbols]

/-- **The inverses of the Feynman operator of the cosets are a vertex family** (Supplement
`S-prop:bare-polarisation`, Step 2: the internal lines `h_⊥⁻¹` of the vertices of `𝐇_S`) with the
symbols `bareCosetFeynmanInverseSymbols`: by the rule for inverses
(`IsVertexFamilyAlong.ringInverse`) from `isVertexFamily_bareFamily_cosetFeynmanOperator`, with the
symbol of the inverse at `0` of `isTorusSymbolOf_ringInverse_bareFamily_cosetFeynmanOperator`. -/
theorem isVertexFamily_ringInverse_bareFamily_cosetFeynmanOperator
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q b ↦ Ring.inverse
        (bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)) b))
      (bareCosetFeynmanInverseSymbols hG) :=
  (isVertexFamily_bareFamily_cosetFeynmanOperator hG).ringInverse
    (.of_forall fun _ q ↦
      isUnit_bareFamily_zero hG (isUnit_cosetFeynmanOperator_one hG _ (planeWave q)))
    (isTorusSymbolOf_ringInverse_bareFamily_cosetFeynmanOperator hG)

/-! ### The vertices of the Schur Hessian family -/

/-- **The Schur Hessian of the cosets has the symbol `0` at `U = 1`** (Supplement
`S-prop:bare-polarisation`, Step 2: `𝐇_S` vanishes at `U = 1`): `𝐇̃_S(1) = 𝐇̃_S(1) Q₀`
(`cosetSchurHessian_one_comp_realBlochProj`), so the fibres off `ℤψ_q` of its complex extension
vanish (`isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj`). -/
theorem isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one (S : Finset ℤ)
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf S (fun (K : ℕ+) q' (q : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
          (cosetSchurHessian hG (AddMonoidHom.id _) (planeWave q) (1 : Config N K))))
      fun _ _ ↦ 0 :=
  (isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj S _ _ _
    (fun (K : ℕ+) ↦ isComplexification_bondTranslationRep_id hG (K := K))
    fun _ _ ↦ cosetSchurHessian_one_comp_realBlochProj hG).congr
    (fun _ _ _ ↦ by rw [RealForm.extendHom_self]) fun _ _ ↦ rfl

/-- **The Schur Hessian family is a vertex family** (`IsVertexFamily`) if its vertices have the
symbols of `s`, with the symbol `0` at `0`: it is covariant under the translations
(`isTranslationCovariant_cosetSchurHessian`), analytic at `0`
(`analyticAt_bareSchurHessianFamily`), and its symbol at `0` is `0`
(`isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one`). -/
theorem isVertexFamily_bareSchurHessianFamily_of
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    {s : VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
      (G.lieCSubmodule hG)}
    (hS : HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) s.s₁ s.s₁' s.s₂) :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) (s.withSymbolZero 0) :=
  isVertexFamily_bareFamily hG (fun (K : ℕ+) ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (fun _ q ↦ isTranslationCovariant_cosetSchurHessian hG _ (planeWave q))
    (fun _ q ↦ (analyticAt_bareSchurHessianFamily hG q).contDiffAt)
    (isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one hG {0}) hS

/-- **The symbols of the internal lines of the Schur Hessian** (Supplement
`S-prop:bare-polarisation`, Step 2: `Π h_⊥⁻¹ Π 𝐇` in `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`): the composite of
the symbols of `1 - Π̃`, of `Δ̃⁻¹`, of `1 - Π̃` and of `𝐇` (`VertexSymbols.comp`). -/
def bareSchurInternalLineSymbols :
    VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
      (G.lieCSubmodule hG) :=
  (bareOneSubCosetRangeProjSymbols hG).comp ((bareCosetFeynmanInverseSymbols hG).comp
    ((bareOneSubCosetRangeProjSymbols hG).comp (bareLevelHessianSymbols hG)))

omit [NeZero N] in
/-- **The symbol at `0` of the internal lines of the Schur Hessian** (Supplement
`S-prop:bare-polarisation`, Step 2, at `U = 1`): `Π(p') s(p')⁻¹ Π(p') 𝐇₀(p')`, with
`Π(p') = 1 - f(p') s(p')⁻¹ f(p')^*` (`bareOneSubCosetRangeProjSymbols_f₀`) and
`𝐇₀ = hessianSymbol`. -/
@[simp]
theorem bareSchurInternalLineSymbols_f₀ (p' : EuclideanSpace ℝ (Fin 4)) :
    (bareSchurInternalLineSymbols hG).f₀ p' = (bareOneSubCosetRangeProjSymbols hG).f₀ p' ∘ₗ
      (((Del0 p'.ofLp : ℂ))⁻¹ • 1) ∘ₗ (bareOneSubCosetRangeProjSymbols hG).f₀ p' ∘ₗ
        hessianSymbol hG p' := by
  rw [bareSchurInternalLineSymbols, VertexSymbols.comp_f₀, VertexSymbols.comp_f₀,
    VertexSymbols.comp_f₀, bareCosetFeynmanInverseSymbols_f₀, bareLevelHessianSymbols_f₀]

omit [NeZero N] in
/-- The symbols of the vertices of the internal lines `Π h_⊥⁻¹ Π 𝐇`, by the Leibniz rules. -/
@[simp]
theorem bareSchurInternalLineSymbols_s₁ :
    (bareSchurInternalLineSymbols hG).s₁ = ((bareOneSubCosetRangeProjSymbols hG).comp
      ((bareCosetFeynmanInverseSymbols hG).comp ((bareOneSubCosetRangeProjSymbols hG).comp
      (bareLevelHessianSymbols hG)))).s₁ := by
  rw [bareSchurInternalLineSymbols]

omit [NeZero N] in
@[simp]
theorem bareSchurInternalLineSymbols_s₁' :
    (bareSchurInternalLineSymbols hG).s₁' = ((bareOneSubCosetRangeProjSymbols hG).comp
      ((bareCosetFeynmanInverseSymbols hG).comp ((bareOneSubCosetRangeProjSymbols hG).comp
      (bareLevelHessianSymbols hG)))).s₁' := by
  rw [bareSchurInternalLineSymbols]

omit [NeZero N] in
@[simp]
theorem bareSchurInternalLineSymbols_s₂ :
    (bareSchurInternalLineSymbols hG).s₂ = ((bareOneSubCosetRangeProjSymbols hG).comp
      ((bareCosetFeynmanInverseSymbols hG).comp ((bareOneSubCosetRangeProjSymbols hG).comp
      (bareLevelHessianSymbols hG)))).s₂ := by
  rw [bareSchurInternalLineSymbols]

/-- **The symbols of the Schur Hessian family** (Supplement `S-prop:bare-polarisation`, Step 2:
`𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`, with the internal lines `h_⊥⁻¹` at `p' ± p` in its vertices): those
of `𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃) 𝐇` by the operations of `VertexSymbols`, with the symbol `0` at
`0` (`𝐇_S` vanishes at `U = 1`, `isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one`). -/
def bareSchurHessianSymbols :
    VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
      (G.lieCSubmodule hG) :=
  (bareLevelHessianSymbols hG -
    (bareLevelHessianSymbols hG).comp (bareSchurInternalLineSymbols hG)).withSymbolZero 0

omit [NeZero N] in
/-- **The Schur Hessian family has the symbol `0` at `0`** (Supplement `S-prop:bare-polarisation`,
Step 2: `𝐇_S(1) = 0`). -/
@[simp]
theorem bareSchurHessianSymbols_f₀ : (bareSchurHessianSymbols hG).f₀ = 0 := by
  rw [bareSchurHessianSymbols, VertexSymbols.withSymbolZero_f₀]

omit [NeZero N] in
/-- **The symbols of the vertices of first order of the Schur Hessian family** (Supplement
`S-prop:bare-polarisation`, Step 2: `𝐇_{S,1} = 𝐇₁ - 𝐇₁ Π h_⊥⁻¹ Π 𝐇₀ - 𝐇₀ (Π h_⊥⁻¹ Π 𝐇)₁`): the
Leibniz rule for `𝐇 - 𝐇 · Π h_⊥⁻¹ Π 𝐇`, with the symbols of the vertices of `𝐇`
(`bareLevelHessianSymbols`), its symbol `hessianSymbol` at `0`, and the internal lines
(`bareSchurInternalLineSymbols`). -/
@[simp]
theorem bareSchurHessianSymbols_s₁ (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4)
    (X : LieSpace hG) :
    (bareSchurHessianSymbols hG).s₁ p' p ν X = (bareLevelHessianSymbols hG).s₁ p' p ν X -
      ((bareLevelHessianSymbols hG).s₁ p' p ν X ∘ₗ (bareSchurInternalLineSymbols hG).f₀ p' +
        hessianSymbol hG (p' + p) ∘ₗ (bareSchurInternalLineSymbols hG).s₁ p' p ν X) := by
  rw [bareSchurHessianSymbols, VertexSymbols.withSymbolZero_s₁, VertexSymbols.sub_s₁,
    Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, VertexSymbols.comp_s₁,
    bareLevelHessianSymbols_f₀]

omit [NeZero N] in
/-- The symbols of the vertices of first order of the Schur Hessian family at the conjugate plane
waves: the Leibniz rule as in `bareSchurHessianSymbols_s₁`, with the internal momentum `p' - p`. -/
@[simp]
theorem bareSchurHessianSymbols_s₁' (p' p : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4)
    (X : LieSpace hG) :
    (bareSchurHessianSymbols hG).s₁' p' p μ X = (bareLevelHessianSymbols hG).s₁' p' p μ X -
      ((bareLevelHessianSymbols hG).s₁' p' p μ X ∘ₗ (bareSchurInternalLineSymbols hG).f₀ p' +
        hessianSymbol hG (p' - p) ∘ₗ (bareSchurInternalLineSymbols hG).s₁' p' p μ X) := by
  rw [bareSchurHessianSymbols, VertexSymbols.withSymbolZero_s₁', VertexSymbols.sub_s₁',
    Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, VertexSymbols.comp_s₁',
    bareLevelHessianSymbols_f₀]

omit [NeZero N] in
/-- **The symbols of the vertices of second order of the Schur Hessian family** (Supplement
`S-prop:bare-polarisation`, Step 2: `𝐇_{S,2}`): the Leibniz rule of second order for
`𝐇 - 𝐇 · Π h_⊥⁻¹ Π 𝐇`, with the internal lines at `p'`, `p' ± p`. -/
@[simp]
theorem bareSchurHessianSymbols_s₂ (p' p : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4)
    (X : LieSpace hG) :
    (bareSchurHessianSymbols hG).s₂ p' p μ ν X = (bareLevelHessianSymbols hG).s₂ p' p μ ν X -
      ((bareLevelHessianSymbols hG).s₂ p' p μ ν X ∘ₗ (bareSchurInternalLineSymbols hG).f₀ p' +
        (bareLevelHessianSymbols hG).s₁' (p' + p) p μ X ∘ₗ
          (bareSchurInternalLineSymbols hG).s₁ p' p ν X +
        (bareLevelHessianSymbols hG).s₁ (p' - p) p ν X ∘ₗ
          (bareSchurInternalLineSymbols hG).s₁' p' p μ X +
        hessianSymbol hG p' ∘ₗ (bareSchurInternalLineSymbols hG).s₂ p' p μ ν X) := by
  rw [bareSchurHessianSymbols, VertexSymbols.withSymbolZero_s₂, VertexSymbols.sub_s₂,
    Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    VertexSymbols.comp_s₂, bareLevelHessianSymbols_f₀]

/-- **The Schur Hessian family is a vertex family** (Supplement `S-prop:bare-polarisation`, Step 2:
`𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`, with the internal lines `h_⊥⁻¹` at `p' ± p` in its vertices;
`S-sec:symbols`, "Symbols") with the symbols `bareSchurHessianSymbols`: the vertices of
`b ↦ 𝐇̃_S(e^{ib})` at the plane waves of `q` have, on the labels of the tori, symbols in the
momenta (`HasVertexSymbols`), and its symbol at `b = 0` is `0` (`𝐇_S` vanishes at `U = 1`,
`isVertexFamily_bareSchurHessianFamily_of`).

The Schur Hessian family is `b ↦ 𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃) 𝐇` (`bareSchurHessianFamily_eq`), and
the rules for composites and differences (`IsVertexFamilyAlong.comp`, `IsVertexFamilyAlong.sub`)
apply to the vertex families of `𝐇` (`isVertexFamily_bareLevelHessianFamily`), `1 - Π̃`
(`isVertexFamily_bareFamily_one_sub_cosetRangeProj`) and `Δ̃⁻¹`
(`isVertexFamily_ringInverse_bareFamily_cosetFeynmanOperator`). -/
theorem isVertexFamily_bareSchurHessianFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) (bareSchurHessianSymbols hG) := by
  have vR := isVertexFamily_bareFamily_one_sub_cosetRangeProj hG
  have vH := isVertexFamily_bareLevelHessianFamily hG
  have vS := vH.sub (vH.comp (vR.comp
    ((isVertexFamily_ringInverse_bareFamily_cosetFeynmanOperator hG).comp (vR.comp vH))))
  rw [← funext fun (K : ℕ+) ↦ funext (bareSchurHessianFamily_eq hG (K := K))] at vS
  rw [← bareSchurInternalLineSymbols.eq_1] at vS
  exact isVertexFamily_bareSchurHessianFamily_of hG vS.hasVertexSymbols

end CoreLean.WilsonLoop
