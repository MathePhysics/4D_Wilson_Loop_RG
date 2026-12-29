module

public import CoreLean.WilsonLoop.Core.BareSchurHessianVertices

/-!
# The vertices of the families of the bare functional through the Feynman gauge determinant

Supplement `S-prop:bare-polarisation`, Step 2, `S-eq:vertex-symbols`, `S-lem:naive-continuum` and
`S-sec:symbols` ("Symbols"): the vertices of first and second order of the Feynman gauge, ghost
and factor families of the bare functional (`Core/BareFeynmanGaugeFamilies.lean`) at the plane
waves of `q` have, on the labels of the tori, symbols in the momenta, independent of `K`
(`HasVertexSymbols`).  The families are built from `b ↦ D_{e^{ib}}`, `b ↦ D_{e^{ib}}ᵀ`, the level
Hessian `𝐇(e^{ib})` and the regularisations `Q₀`, `P₀` by composition, inversion and the addition
of constants, and the rules of the vertex families (`IsVertexFamilyAlong.comp`,
`IsVertexFamilyAlong.ringInverse`, `IsVertexFamilyAlong.add_const`) carry the symbols along:

* the ghost family `b ↦ D_{e^{ib}}ᵀ D_{e^{ib}} + P₀` and its inverses, from the vertices of
  `b ↦ D_{e^{ib}}` and `b ↦ D_{e^{ib}}ᵀ` (`hasVertexSymbols_bareCovariantDerivativeFamily`,
  `hasVertexSymbols_bareAdjointCovariantDerivativeFamily`) and the propagator `s(p')⁻¹`
  (`isTorusSymbolOf_bareGhostPropagator`);
* the factor family `b ↦ Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D + 1` (`bareFeynmanGaugeFactorFamily_eq`), from these
  and the vertices of the Schur Hessian family, whose symbol at `b = 0` is `0`
  (`𝐇̃_S(1) = 𝐇̃_S(1) Q₀`, `cosetSchurHessian_one_comp_realBlochProj`).

The vertices of the Feynman gauge family follow from the bond-local stencil form of `𝐇(e^{ib})`
(`hasVertexSymbols_bareLevelHessianFamily`, `Core.FeynmanGaugeFamilyVertices`), those of the Schur
Hessian family from its form as a composite (`isVertexFamily_bareSchurHessianFamily`,
`Core.BareSchurHessianVertices`).

## Main statements

* `exists_hasVertexSymbols_bareFeynmanGaugeFamily`: the vertices of the Feynman gauge family have
  symbols.
* `exists_hasVertexSymbols_bareGhostFamily`: the vertices of the ghost family have symbols; the
  vertex family of its inverses is `isVertexFamily_ringInverse_bareGhostFamily`
  (`Core.BareSchurHessianVertices`).
* `exists_hasVertexSymbols_bareSchurHessianFamily`: the vertices of the Schur Hessian family have
  symbols (`isVertexFamily_bareSchurHessianFamily`, `Core.BareSchurHessianVertices`).
* `bareFeynmanGaugeFactorSymbols`, `isVertexFamily_bareFeynmanGaugeFactorFamily`: the factor
  family is a vertex family, with the symbols composed from those of the Schur Hessian family,
  the symbol `1` at `0` (`bareFeynmanGaugeFactorSymbols_f₀`);
  `exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily`: its vertices have symbols.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:vertex-symbols`,
  `S-lem:naive-continuum`, `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Function Representation CoreLean.MomentumSymbols
open scoped LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

attribute [local instance] AddAction.prodSnd

/-! ### The vertices

The planned proofs: the derivatives at `b = 0` along the plane wave `ψ_q` are `ψ_q`-twisted
(`Representation.IsTwistedIntertwiningMap.apply_of_mem_isotypic`).  The families
`b ↦ D_{e^{ib}}` and `b ↦ D_{e^{ib}}ᵀ` are bond-local stencils, whose vertices have explicit
symbols (`hasVertexSymbols_of_isBondLocalStencil`, `hasVertexSymbols_bareCovariantDerivativeFamily`,
`hasVertexSymbols_bareAdjointCovariantDerivativeFamily`); so is the level Hessian `𝐇(e^{ib})`,
with its slots on the bonds of the plaquettes through the site
(`isBondLocalStencil_bareLevelHessianFamily`, `hasVertexSymbols_bareLevelHessianFamily`).  The
derivatives of the products and of the inverses of the families are sums of products of them with
the operators at `b = 0`, which commute with the translations, so their symbols are built by the
composition of symbols along the shift `p' ↦ p' + p` (`IsTorusSymbolAlong.map₂_shift`), the
inverses having the inverse symbols
(`isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj`): this is the calculus of the
vertex families (`IsVertexFamily`, `Core.VertexFamily`), which proves the statements for the ghost
family and for the factor family from the vertices of `b ↦ D_{e^{ib}}`, `b ↦ D_{e^{ib}}ᵀ` and of
the Schur Hessian family.  What remains is the Schur Hessian family, from the vertices of `𝐇`. -/

/-- **The vertices of the Feynman gauge family have symbols** (Supplement `S-eq:vertex-symbols`
and `S-lem:naive-continuum`: "The symbols `v¹` and `v²` are trigonometric polynomials in
`(ℓ/2, ξ/2)`"; `S-sec:symbols`, "Symbols"): the vertices of first and second order of
`b ↦ 𝐇 + D Dᵀ + Q₀` at `e^{ib}` at the plane waves of `q` have, on the labels of the tori, symbols
in the momenta, independent of `K` (`HasVertexSymbols`).  `Q₀` does not depend on `b`, and the
parts of order `1` and `2` in `b` of `𝐇(e^{ib})` and `D_{e^{ib}}` are local and translation
covariant, sums of stencils modulated by the plane wave.  The explicit symbols, trigonometric
polynomials in the momenta, are those of `bareFeynmanGaugeSymbols`: the vertices
of `𝐇` (`hasVertexSymbols_bareLevelHessianFamily`) plus those of `D Dᵀ` by the Leibniz rules. -/
theorem exists_hasVertexSymbols_bareFeynmanGaugeFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareFeynmanGaugeFamily hG (K := K) q) s₁ s₁' s₂ := by
  exact ⟨_, _, _, (isVertexFamily_bareFeynmanGaugeFamily hG).hasVertexSymbols⟩

/-- **The vertices of the ghost family have symbols** (Supplement `S-eq:vertex-symbols` and
`S-lem:naive-continuum`; `S-sec:symbols`, "Symbols"): the vertices of first and second order of
`b ↦ D_Uᵀ D_U + P₀` at `U = e^{ib}` at the plane waves of `q`, `D₁ᵀ D₀ + D₀ᵀ D₁` and
`D₂ᵀ D₀ + D₁ᵀ D₁ + D₁ᵀ D₁ + D₀ᵀ D₂` in the polarised form, have, on the labels of the tori,
symbols in the momenta, independent of `K` (`HasVertexSymbols`): the Leibniz rules for the
vertices (`HasVertexSymbolsAlong.comp`) reduce it to the vertices of `b ↦ D_{e^{ib}}` and
`b ↦ D_{e^{ib}}ᵀ` (`isVertexFamily_bareGhostFamily`). -/
theorem exists_hasVertexSymbols_bareGhostFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareGhostFamily hG (K := K) q) s₁ s₁' s₂ := by
  exact ⟨_, _, _, (isVertexFamily_bareGhostFamily hG).hasVertexSymbols⟩

/-- **The vertices of the Schur Hessian family have symbols** (Supplement
`S-prop:bare-polarisation`, Step 2: `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`, with the internal lines `h_⊥⁻¹` at
`p' ± p` in its vertices; `S-sec:symbols`, "Symbols"): the vertices of `b ↦ 𝐇̃_S(e^{ib})` at the
plane waves of `q` have, on the labels of the tori, symbols in the momenta (`HasVertexSymbols`).
At `b = 0` the symbol is `0` (`isTorusSymbolOf_blochFibre_extend_cosetSchurHessian_one`).

`𝐇̃_S` is built from `𝐇`, the projection `Π̃ = D Γ̃⁻¹ Dᵀ` and the inverse of the Feynman operator
`Δ̃ = (1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` (`cosetSchurHessian`), and it is a vertex family by the
rules of the vertex families (`isVertexFamily_bareSchurHessianFamily`). -/
theorem exists_hasVertexSymbols_bareSchurHessianFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, HasVertexSymbols
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareSchurHessianFamily hG (K := K) q) s₁ s₁' s₂ :=
  ⟨_, _, _, (isVertexFamily_bareSchurHessianFamily hG).hasVertexSymbols⟩

/-- **The symbols of the factor family** (Supplement `S-prop:bare-polarisation`, Step 2: the
factor `1 + S_D 𝒲` with `S_D 𝒲 = (Dᵀ D)⁻² Dᵀ 𝐇_S D`): those of `Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D + 1` by the
operations of `VertexSymbols`, from `bareGhostInverseSymbols`,
`bareAdjointCovariantDerivativeSymbols`, `bareSchurHessianSymbols` and
`bareCovariantDerivativeSymbols`. -/
def bareFeynmanGaugeFactorSymbols :
    VertexSymbols (LieSpace hG) Unit (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG) :=
  (bareGhostInverseSymbols hG).comp ((bareGhostInverseSymbols hG).comp
    ((bareAdjointCovariantDerivativeSymbols hG).comp
      ((bareSchurHessianSymbols hG).comp (bareCovariantDerivativeSymbols hG)))) + .const 1

omit [NeZero N] in
/-- The symbol at `0` of the factor family is `1`: the Schur Hessian has the symbol `0` at `0`
(`bareSchurHessianSymbols_f₀`). -/
@[simp]
theorem bareFeynmanGaugeFactorSymbols_f₀ : (bareFeynmanGaugeFactorSymbols hG).f₀ = 1 := by
  funext p'
  rw [bareFeynmanGaugeFactorSymbols, VertexSymbols.add_f₀, Pi.add_apply, VertexSymbols.comp_f₀,
    VertexSymbols.comp_f₀, VertexSymbols.comp_f₀, VertexSymbols.comp_f₀, bareSchurHessianSymbols_f₀,
    Pi.zero_apply, LinearMap.zero_comp, LinearMap.comp_zero, LinearMap.comp_zero,
    LinearMap.comp_zero, zero_add, VertexSymbols.const_f₀]

omit [NeZero N] in
/-- The symbols of the vertices of the factor family are those of `Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D`. -/
@[simp]
theorem bareFeynmanGaugeFactorSymbols_s₁ :
    (bareFeynmanGaugeFactorSymbols hG).s₁ = ((bareGhostInverseSymbols hG).comp
      ((bareGhostInverseSymbols hG).comp ((bareAdjointCovariantDerivativeSymbols hG).comp
      ((bareSchurHessianSymbols hG).comp (bareCovariantDerivativeSymbols hG))))).s₁ := by
  rw [bareFeynmanGaugeFactorSymbols, VertexSymbols.add_s₁, VertexSymbols.const_s₁, add_zero]

omit [NeZero N] in
@[simp]
theorem bareFeynmanGaugeFactorSymbols_s₁' :
    (bareFeynmanGaugeFactorSymbols hG).s₁' = ((bareGhostInverseSymbols hG).comp
      ((bareGhostInverseSymbols hG).comp ((bareAdjointCovariantDerivativeSymbols hG).comp
      ((bareSchurHessianSymbols hG).comp (bareCovariantDerivativeSymbols hG))))).s₁' := by
  rw [bareFeynmanGaugeFactorSymbols, VertexSymbols.add_s₁', VertexSymbols.const_s₁', add_zero]

omit [NeZero N] in
@[simp]
theorem bareFeynmanGaugeFactorSymbols_s₂ :
    (bareFeynmanGaugeFactorSymbols hG).s₂ = ((bareGhostInverseSymbols hG).comp
      ((bareGhostInverseSymbols hG).comp ((bareAdjointCovariantDerivativeSymbols hG).comp
      ((bareSchurHessianSymbols hG).comp (bareCovariantDerivativeSymbols hG))))).s₂ := by
  rw [bareFeynmanGaugeFactorSymbols, VertexSymbols.add_s₂, VertexSymbols.const_s₂, add_zero]

/-- **The factor family is a vertex family** (Supplement `S-prop:bare-polarisation`, Step 2) with
the symbols `bareFeynmanGaugeFactorSymbols`: the factor family is `b ↦ Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D + 1`
(`bareFeynmanGaugeFactorFamily_eq`), so the rules of the vertex families
(`IsVertexFamilyAlong.comp`, `IsVertexFamilyAlong.add_const`) apply to the vertex families of `b ↦
D_{e^{ib}}`, `b ↦ D_{e^{ib}}ᵀ` (`isVertexFamily_bareCovariantDerivativeFamily`,
`isVertexFamily_bareAdjointCovariantDerivativeFamily`), `b ↦ Γ̃(e^{ib})⁻¹`
(`isVertexFamily_ringInverse_bareGhostFamily`) and of the Schur Hessian family
(`isVertexFamily_bareSchurHessianFamily`). -/
theorem isVertexFamily_bareFeynmanGaugeFactorFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareFeynmanGaugeFactorFamily hG (K := K) q)
      (bareFeynmanGaugeFactorSymbols hG) := by
  have vΓ := isVertexFamily_ringInverse_bareGhostFamily hG
  have h := (vΓ.comp (vΓ.comp ((isVertexFamily_bareAdjointCovariantDerivativeFamily hG).comp
    ((isVertexFamily_bareSchurHessianFamily hG).comp
      (isVertexFamily_bareCovariantDerivativeFamily hG))))).add
    (.one fun K ↦ isComplexification_siteTranslationRep_id hG K)
  rw [← funext fun (K : ℕ+) ↦ funext (bareFeynmanGaugeFactorFamily_eq hG (K := K))] at h
  exact h

/-- **The vertices of the factor family have symbols** (Supplement `S-prop:bare-polarisation`,
Step 2: the vertices of `1 + S_D 𝒲` are `S_D 𝒲₁ = S_D D₀ᵀ 𝐇₁ D₀` and the terms of `S_D 𝒲₂` and
`S_{D,1} 𝒲₁`, with `S_D = (Dᵀ D)⁻²` at `p' + p` and the internal lines `h_⊥⁻¹` at `p' ± p`):
on the labels of the tori they have symbols in the momenta, independent of `K`
(`HasVertexSymbols`), regular off `p' ≡ 0, ±p`; inverses, projections and Schur complements are
taken fibrewise (`S-sec:symbols`, "Symbols").

The rules of the vertex families reduce it to the vertices of the Schur Hessian family
(`isVertexFamily_bareSchurHessianFamily`; `isVertexFamily_bareFeynmanGaugeFactorFamily`). -/
theorem exists_hasVertexSymbols_bareFeynmanGaugeFactorFamily
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    ∃ s₁ s₁' s₂, HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareFeynmanGaugeFactorFamily hG (K := K) q) s₁ s₁' s₂ := by
  exact ⟨_, _, _, (isVertexFamily_bareFeynmanGaugeFactorFamily hG).hasVertexSymbols⟩

end CoreLean.WilsonLoop
