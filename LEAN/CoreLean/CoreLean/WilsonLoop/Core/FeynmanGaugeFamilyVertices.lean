module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFamilies
public import CoreLean.WilsonLoop.Core.HessianBondStencil
public import CoreLean.WilsonLoop.Core.VertexCalculusAdd

/-!
# The vertices of the Feynman gauge family

Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:vertex-symbols` and `S-lem:naive-continuum`
("Trigonometric polynomials"); `S-sec:symbols`, "Symbols".  The Feynman gauge family of the bare
functional is `b ↦ 𝐇(e^{ib}) + D_{e^{ib}} D_{e^{ib}}ᵀ + Q₀` (`cosetFeynmanGaugeOperator`), with
`Q₀` independent of `b` (`bareFeynmanGaugeFamily_eq`).  Its vertices are those of the level
Hessian, whose symbols are those of its bond-local stencil
(`hasVertexSymbols_bareLevelHessianFamily`), plus those of `D Dᵀ`, given by the Leibniz rules from
the vertices of `D` and `Dᵀ` (`IsVertexFamilyAlong.comp`); `Q₀` has no vertices
(`HasVertexSymbolsAlong.add_const`).

## Main statements

* `bareFeynmanGaugeFamily_eq`: the Feynman gauge family is `𝐇 + D Dᵀ + Q₀`.
* `bareLevelHessianSymbols`, `isVertexFamily_bareLevelHessianFamily`: the symbols of the Hessian
  family (`VertexSymbols`), trigonometric polynomials in the momenta.
* `bareFeynmanGaugeSymbols`, `isVertexFamily_bareFeynmanGaugeFamily`: the Feynman gauge family is
  a vertex family with the symbol `s(p') · 1` at `0` and the symbols of the Leibniz rules for
  `𝐇 + D Dᵀ`.
* `bareGhostSymbols`, `isVertexFamily_bareGhostFamily`: the same for the ghost family `Dᵀ D + P₀`.
* `isVertexFamily_bareFeynmanGaugeFamily_of`, `isVertexFamily_bareGhostFamily_of`: the same with
  any symbols of the vertices (`IsVertexFamilyAlong.withVertexSymbols`).
* The projection lemmas `bareFeynmanGaugeSymbols_s₁`, `bareGhostSymbols_f₀`, …: the symbols of the
  vertices are those of `𝐇 + D Dᵀ` and of `Dᵀ D`.

## References

* Supplement `S-prop:bare-polarisation`, `S-eq:vertex-symbols`, `S-lem:naive-continuum`,
  `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Function Representation CoreLean.MomentumSymbols
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The vertices -/

section Vertices

/-- **The Feynman gauge family is `b ↦ 𝐇(e^{ib}) + D_{e^{ib}} D_{e^{ib}}ᵀ + Q₀`**, the level
Hessian plus the composite of the families of the adjoint of the covariant derivative and of the
covariant derivative, plus the projection onto the coset of `ℤψ_q`, which does not depend on `b`
(`cosetFeynmanGaugeOperator`). -/
theorem bareFeynmanGaugeFamily_eq {K : ℕ} [NeZero K] (q : Site K) :
    bareFeynmanGaugeFamily hG q = fun b ↦
      bareLevelHessianFamily hG b +
          (bareCovariantDerivativeFamily hG b).comp (bareAdjointCovariantDerivativeFamily hG b) +
        LinearMap.toContinuousLinearMap ((bondTranslationRep (AddMonoidHom.id (Site K)) hG
          ).realBlochProj (planeWave q) ((planeWave q).blochPair 0)) := by
  funext b
  ext f
  rfl

/-- **The fibres of the Hessian at `U = 1` are its symbol** (Core `def:hessian`): on the labels
of the tori the fibres of the complex extension of `𝐇(1)` are `hessianSymbol` at the momenta
(`hasFibreSymbol_extend_levelHessian_one`), a stencil symbol, periodic and continuous. -/
theorem isTorusSymbolOf_blochFibre_extend_levelHessian_one
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun (K : ℕ+) q' (_ : Site K) ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
          (levelHessian hG (1 : Config N K))))
      fun p' _ ↦ hessianSymbol hG p' := by
  have := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))
  refine HasFibreSymbol.isTorusSymbolAlong (hasFibreSymbol_extend_levelHessian_one hG atTop)
    (fun ℓ hℓ p ↦ ?_) ?_
  · rw [hessianSymbol, hessianSymbol, stencilSymbol_add_of_mem_cubicLattice _ _ _ hℓ]
  · exact (continuous_stencilSymbol hessShift
      fun r i' i ↦ hessCoeff r i' i • (LinearMap.id : G.lieCSubmodule hG →ₗ[ℂ] _)).continuousOn

/-- **The symbols of the level Hessian along `b ↦ e^{ib}`** (Core `def:hessian`; Supplement
`S-eq:vertex-symbols`): the symbol `𝐇₀(p') = hessianSymbol` at `b = 0`, and the symbols of the
vertices of its bond-local stencil (`bondStencilVertexSymbol`, `bondStencilVertexSymbol₂`, with
the shifts, slots and coefficients of `levelHessianCoeff`;
`hasVertexSymbols_bareLevelHessianFamily`): trigonometric polynomials in the momenta. -/
@[simps -fullyApplied]
def bareLevelHessianSymbols :
    VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
      (G.lieCSubmodule hG) where
  f₀ := hessianSymbol hG
  s₁ p' p ν X := bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
    levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG) p' p ν X
  s₁' p' p μ X := bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
    levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG) p' (-p) μ X
  s₂ p' p μ ν X := bondStencilVertexSymbol₂ (LieSpace.realForm hG) (LieSpace.realForm hG)
    levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG) p' p μ ν X

/-- **The family `b ↦ 𝐇(e^{ib})` is a vertex family** (`IsVertexFamily`) with the symbols
`bareLevelHessianSymbols`: it is covariant under the translations
(`isTranslationCovariant_levelHessian`), of every class at `0`
(`contDiffAt_bareLevelHessianFamily`), its symbol at `0` is `hessianSymbol`
(`isTorusSymbolOf_blochFibre_extend_levelHessian_one`), and its vertices have the symbols of its
bond-local stencil (`hasVertexSymbols_bareLevelHessianFamily`). -/
theorem isVertexFamily_bareLevelHessianFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K _ ↦ bareLevelHessianFamily hG (K := K)) (bareLevelHessianSymbols hG) :=
  isVertexFamily_bareFamily hG (fun (K : ℕ+) ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (fun _ _ ↦ isTranslationCovariant_levelHessian hG _)
    (fun K _ ↦ contDiffAt_bareLevelHessianFamily hG K)
    (by
      rw [bareLevelHessianSymbols_f₀]
      exact isTorusSymbolOf_blochFibre_extend_levelHessian_one hG)
    (by
      rw [bareLevelHessianSymbols_s₁, bareLevelHessianSymbols_s₁', bareLevelHessianSymbols_s₂]
      exact hasVertexSymbols_bareLevelHessianFamily hG)

/-- **The symbols of the Feynman gauge family** (Supplement `S-eq:vertex-symbols`,
`S-eq:feynman-functional`): those of `𝐇 + D Dᵀ`, the sum of `bareLevelHessianSymbols` and of the
composite of `bareCovariantDerivativeSymbols` and `bareAdjointCovariantDerivativeSymbols` by the
Leibniz rules, with the symbol at `0` written as the lattice Laplacian `s(p') · 1`
(`hessianSymbol_add_forwardDifferenceSymbol_comp`); `Q₀` has no vertices. -/
def bareFeynmanGaugeSymbols :
    VertexSymbols (LieSpace hG) (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
      (G.lieCSubmodule hG) :=
  (bareLevelHessianSymbols hG +
    (bareCovariantDerivativeSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG)
    ).withSymbolZero fun p' ↦ (Del0 p'.ofLp : ℂ) • 1

omit [NeZero N] in
/-- The symbol at `0` of `bareFeynmanGaugeSymbols` is the lattice Laplacian `s(p') · 1`. -/
@[simp]
theorem bareFeynmanGaugeSymbols_f₀ :
    (bareFeynmanGaugeSymbols hG).f₀ = fun p' ↦ (Del0 p'.ofLp : ℂ) • 1 := by
  rw [bareFeynmanGaugeSymbols, VertexSymbols.withSymbolZero_f₀]

omit [NeZero N] in
/-- The symbols of the vertices of `bareFeynmanGaugeSymbols` are those of `𝐇 + D Dᵀ`. -/
@[simp]
theorem bareFeynmanGaugeSymbols_s₁ :
    (bareFeynmanGaugeSymbols hG).s₁ = (bareLevelHessianSymbols hG +
      (bareCovariantDerivativeSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG)).s₁ := by
  rw [bareFeynmanGaugeSymbols, VertexSymbols.withSymbolZero_s₁]

omit [NeZero N] in
@[simp]
theorem bareFeynmanGaugeSymbols_s₁' :
    (bareFeynmanGaugeSymbols hG).s₁' = (bareLevelHessianSymbols hG +
      (bareCovariantDerivativeSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG)).s₁' := by
  rw [bareFeynmanGaugeSymbols, VertexSymbols.withSymbolZero_s₁']

omit [NeZero N] in
@[simp]
theorem bareFeynmanGaugeSymbols_s₂ :
    (bareFeynmanGaugeSymbols hG).s₂ = (bareLevelHessianSymbols hG +
      (bareCovariantDerivativeSymbols hG).comp (bareAdjointCovariantDerivativeSymbols hG)).s₂ := by
  rw [bareFeynmanGaugeSymbols, VertexSymbols.withSymbolZero_s₂]

/-- **The Feynman gauge family is a vertex family, with the symbols of the Leibniz rules**
(Supplement `S-eq:vertex-symbols`, `S-eq:feynman-functional`; `S-sec:symbols`, "Symbols"): the
Feynman gauge family is `b ↦ 𝐇(e^{ib}) + D_{e^{ib}} D_{e^{ib}}ᵀ + Q₀` (`bareFeynmanGaugeFamily_eq`),
the sum of the vertex families of the level Hessian (`isVertexFamily_bareLevelHessianFamily`) and
of `D Dᵀ` (`IsVertexFamilyAlong.comp`), plus the constant `Q₀`, which has the symbol `0` off the
coset `ℤψ_q` (`IsVertexFamilyAlong.add`, `IsVertexFamilyAlong.add_const`).  Its symbols are
`bareFeynmanGaugeSymbols`, with the lattice Laplacian `𝐇₀ + f f^* = s(p') · 1` at `0`
(`hessianSymbol_add_forwardDifferenceSymbol_comp`). -/
theorem isVertexFamily_bareFeynmanGaugeFamily
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareFeynmanGaugeFamily hG (K := K) q) (bareFeynmanGaugeSymbols hG) := by
  -- `𝐇 + D Dᵀ`, with the Leibniz rules for `D Dᵀ`, plus the constant `Q₀`
  have h := ((isVertexFamily_bareLevelHessianFamily hG).add
    ((isVertexFamily_bareCovariantDerivativeFamily hG).comp
      (isVertexFamily_bareAdjointCovariantDerivativeFamily hG))).add_const (c₀ := 0)
    (C := fun (K : ℕ+) q ↦ LinearMap.toContinuousLinearMap
      ((bondTranslationRep (AddMonoidHom.id (Site K)) hG).realBlochProj (planeWave q)
        ((planeWave q).blochPair 0)))
    (fun _ _ ↦ isIntertwiningMap_realBlochProj _ _ _)
    (isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj _ _ _ _
      (fun (K : ℕ+) ↦ isComplexification_bondTranslationRep_id hG (K := K))
      fun _ _ ↦ ((completeOrthogonalIdempotents_realBlochProj _ _).idem _).eq)
  rw [VertexSymbols.const_zero, add_zero] at h
  rw [funext fun (K : ℕ+) ↦ funext (bareFeynmanGaugeFamily_eq hG (K := K))]
  exact h.congr_symbol_zero fun p' ↦ by
    rw [VertexSymbols.add_f₀, Pi.add_apply, bareLevelHessianSymbols_f₀, VertexSymbols.comp_f₀,
      bareCovariantDerivativeSymbols_f₀, bareAdjointCovariantDerivativeSymbols_f₀,
      hessianSymbol_add_forwardDifferenceSymbol_comp]

/-- **The Feynman gauge family is a vertex family with any symbols of its vertices**, and the
symbol `s(p') · 1` at `0` (`IsVertexFamilyAlong.withVertexSymbols`). -/
theorem isVertexFamily_bareFeynmanGaugeFamily_of
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace hG →
      (Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace hG →
      (Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG)}
    (hv : HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareFeynmanGaugeFamily hG (K := K) q) t₁ t₁' t₂) :
    IsVertexFamily (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareFeynmanGaugeFamily hG (K := K) q)
      ((bareFeynmanGaugeSymbols hG).withVertexSymbols t₁ t₁' t₂) :=
  (isVertexFamily_bareFeynmanGaugeFamily hG).withVertexSymbols hv

/-- **The symbols of the ghost family** (Supplement `S-eq:vertex-symbols`,
`S-eq:feynman-functional`): the composite of `bareAdjointCovariantDerivativeSymbols` and
`bareCovariantDerivativeSymbols` by the Leibniz rules, with the symbol `f(p')^* f(p')` at `0`
written in the source's form `s(p') · 1`, `s = Del0`
(`backwardDifferenceSymbol_comp_forwardDifferenceSymbol`); `P₀` has no vertices. -/
def bareGhostSymbols :
    VertexSymbols (LieSpace hG) Unit (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG) :=
  ((bareAdjointCovariantDerivativeSymbols hG).comp (bareCovariantDerivativeSymbols hG)
    ).withSymbolZero fun p' ↦ (Del0 p'.ofLp : ℂ) • 1

omit [NeZero N] in
/-- The symbol at `0` of `bareGhostSymbols` is the lattice Laplacian `s(p') · 1`. -/
@[simp]
theorem bareGhostSymbols_f₀ :
    (bareGhostSymbols hG).f₀ = fun p' ↦ (Del0 p'.ofLp : ℂ) • 1 := by
  rw [bareGhostSymbols, VertexSymbols.withSymbolZero_f₀]

omit [NeZero N] in
/-- The symbols of the vertices of `bareGhostSymbols` are those of `Dᵀ D`. -/
@[simp]
theorem bareGhostSymbols_s₁ :
    (bareGhostSymbols hG).s₁ = ((bareAdjointCovariantDerivativeSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).s₁ := by
  rw [bareGhostSymbols, VertexSymbols.withSymbolZero_s₁]

omit [NeZero N] in
@[simp]
theorem bareGhostSymbols_s₁' :
    (bareGhostSymbols hG).s₁' = ((bareAdjointCovariantDerivativeSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).s₁' := by
  rw [bareGhostSymbols, VertexSymbols.withSymbolZero_s₁']

omit [NeZero N] in
@[simp]
theorem bareGhostSymbols_s₂ :
    (bareGhostSymbols hG).s₂ = ((bareAdjointCovariantDerivativeSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).s₂ := by
  rw [bareGhostSymbols, VertexSymbols.withSymbolZero_s₂]

/-- **The ghost family is a vertex family with the symbols `bareGhostSymbols`** (Supplement
`S-prop:bare-polarisation`, Step 2, and `S-eq:feynman-functional`: the ghost propagator is
`s(ℓ)⁻¹`, `s(ℓ) = Σ_μ 4 sin²(ℓ_μ/2)`): `isVertexFamily_bareGhostFamily_comp`, with its symbol at
`0`, `f(p')^* f(p')`, written in the source's form `s(p') · 1`
(`backwardDifferenceSymbol_comp_forwardDifferenceSymbol`). -/
theorem isVertexFamily_bareGhostFamily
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
      (fun K q ↦ bareGhostFamily hG (K := K) q) (bareGhostSymbols hG) :=
  (isVertexFamily_bareGhostFamily_comp hG).congr_symbol_zero fun p' ↦ by
    rw [VertexSymbols.comp_f₀, bareCovariantDerivativeSymbols_f₀,
      bareAdjointCovariantDerivativeSymbols_f₀,
      backwardDifferenceSymbol_comp_forwardDifferenceSymbol]

/-- **The ghost family is a vertex family with any symbols of its vertices**, and the symbol
`s(p') · 1` at `0` (`IsVertexFamilyAlong.withVertexSymbols`). -/
theorem isVertexFamily_bareGhostFamily_of
    [TopologicalSpace ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Unit → G.lieCSubmodule hG))]
    [TopologicalSpace ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ
      ((Fin 4 × Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG))]
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → LieSpace hG →
      (Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → LieSpace hG →
      (Unit → G.lieCSubmodule hG) →ₗ[ℂ] (Unit → G.lieCSubmodule hG)}
    (hv : HasVertexSymbols (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K q ↦ bareGhostFamily hG (K := K) q) t₁ t₁' t₂) :
    IsVertexFamily (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ AddAction.FundamentalChart.self (Site K))
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun K q ↦ bareGhostFamily hG (K := K) q)
      ((bareGhostSymbols hG).withVertexSymbols t₁ t₁' t₂) :=
  (isVertexFamily_bareGhostFamily hG).withVertexSymbols hv

end Vertices

end CoreLean.WilsonLoop
