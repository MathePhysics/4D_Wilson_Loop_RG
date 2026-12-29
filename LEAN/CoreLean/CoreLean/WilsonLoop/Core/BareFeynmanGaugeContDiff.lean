module

public import CoreLean.WilsonLoop.Core.FeynmanGaugeFamilyVertices
public import CoreLean.WilsonLoop.Core.VertexSymbolsContDiff
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ContDiffOfReal

/-!
# The symbols of the Feynman gauge and ghost families are smooth

Supplement `S-lem:naive-continuum` ("The symbols `v¹` and `v²` are trigonometric polynomials in
`(ℓ/2, ξ/2)`") and `S-sec:symbols`, "Symbols": the symbols of the stencils, and those of the
vertices of the bond-local stencils, are finite sums of exponentials `e^{i⟨p, a⟩}` times constant
maps, hence smooth in the momenta.  So are the symbols of the families of `D`, `Dᵀ`, `𝐇`,
`𝐇 + D Dᵀ` and `Dᵀ D` along `b ↦ e^{ib}`; their continuity (`Core/BareFeynmanGaugeBounds.lean`)
is the case `n = 0`, and the smoothness of the numerators of their tadpoles, the integrands of the
integrals with one propagator of `S-lem:infrared` (last assertion), follows
(`Core/OneLoopTadpoleBubble.lean`).

## Main statements

* `weaklyContDiff_stencilSymbol`, `weaklyContDiff_scalarStencilSymbol`,
  `weaklyContDiff_bondStencilVertexSymbol`, `weaklyContDiff_bondStencilVertexSymbol₂`: the
  symbols of a stencil and of the vertices of a bond-local stencil are smooth.
* `isContDiff_bareCovariantDerivativeSymbols`, `isContDiff_bareAdjointCovariantDerivativeSymbols`,
  `isContDiff_bareLevelHessianSymbols`, `isContDiff_bareFeynmanGaugeSymbols`,
  `isContDiff_bareGhostSymbols`: the symbols of the families are smooth
  (`VertexSymbols.IsContDiff`).

## Implementation notes

The smoothness is that of every linear form (`WeaklyContDiff`), which asks for no norm on the
cells `𝔤^c`; on these finite-dimensional cells it gives the continuity for the module topology
(`VertexSymbols.IsContDiff.isContinuous`) and the smoothness for any norm
(`weaklyContDiff_iff_contDiff`).
-/

@[expose] public section

open CoreLean.MomentumSymbols
open scoped ContDiff

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {n : WithTop ℕ∞}

/-! ### The symbols of the stencils -/

section Stencil

variable {d : ℕ} {P ι ι' V W : Type*} [Fintype P] [Fintype ι] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- **The symbol of a stencil is smooth**: `p ↦ Σ_r e^{ip·v_r} A(r)` is a trigonometric
polynomial. -/
theorem weaklyContDiff_stencilSymbol (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W) :
    WeaklyContDiff ℂ n (stencilSymbol v A) := by
  unfold stencilSymbol
  exact WeaklyContDiff.sum fun r _ ↦ ContDiff.weaklyContDiff_smul_const (by fun_prop) _

omit [Fintype ι] in
/-- **The scalar symbol of a stencil is smooth**: its entries are trigonometric polynomials. -/
theorem weaklyContDiff_scalarStencilSymbol [Finite ι'] [Finite ι] (v : P → Fin d → ℤ)
    (c : P → ι' → ι → ℝ) : WeaklyContDiff ℂ n (scalarStencilSymbol v c) :=
  weaklyContDiff_pi.2 fun i' ↦ weaklyContDiff_pi.2 fun i ↦
    ContDiff.weaklyContDiff (by simp only [scalarStencilSymbol_apply]; fun_prop)

end Stencil

section BondStencil

variable {E V₀ W₀ V' W' P D D' J : Type*} [Fintype P] [Fintype D] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [DecidableEq J] (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W')
  (v : P → Fin 4 → ℤ) (κ : J → Fin 4) (w : J → Fin 4 → ℤ)
  (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)

/-- **The symbol of the vertices of first order of a bond-local stencil is smooth** in `(p', p)`,
a trigonometric polynomial (`bondStencilVertexSymbol_eq`). -/
theorem weaklyContDiff_bondStencilVertexSymbol (ν : Fin 4) (X : E) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      bondStencilVertexSymbol e₀ e₀' v κ w C x.1 x.2 ν X := by
  simp only [bondStencilVertexSymbol_eq]
  exact WeaklyContDiff.sum fun r _ ↦ WeaklyContDiff.sum fun j _ ↦
    ContDiff.weaklyContDiff_smul_const (by fun_prop) _

/-- **The symbol of the vertices of second order of a bond-local stencil is smooth** in
`(p', p)`, a trigonometric polynomial (`bondStencilVertexSymbol₂_eq`). -/
theorem weaklyContDiff_bondStencilVertexSymbol₂ (μ ν : Fin 4) (X : E) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      bondStencilVertexSymbol₂ e₀ e₀' v κ w C x.1 x.2 μ ν X := by
  simp only [bondStencilVertexSymbol₂_eq]
  exact WeaklyContDiff.sum fun r _ ↦ WeaklyContDiff.sum fun j _ ↦ WeaklyContDiff.sum fun j' _ ↦
    ContDiff.weaklyContDiff_smul_const (by fun_prop) _

end BondStencil

/-! ### The symbols of the families -/

section Families

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- The lattice Laplacian `s(p) · 1` is smooth in the momentum. -/
theorem weaklyContDiff_Del0_smul_one {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {c : V →ₗ[ℂ] W} :
    WeaklyContDiff ℂ n fun p : EuclideanSpace ℝ (Fin 4) ↦ (Del0 p.ofLp : ℂ) • c :=
  ContDiff.weaklyContDiff_smul_const
    (Complex.contDiff_ofReal.comp (contDiff_Del0.comp (PiLp.contDiff_ofLp (p := 2)))) c

/-- **The symbols of the covariant derivative along `b ↦ e^{ib}` are smooth**: the forward
difference `f(p')` is a stencil symbol, and the vertices are `e^{ip'_ν}` times constant maps. -/
theorem isContDiff_bareCovariantDerivativeSymbols :
    (bareCovariantDerivativeSymbols hG).IsContDiff n where
  weaklyContDiff_f₀ := by
    rw [bareCovariantDerivativeSymbols_f₀]
    unfold forwardDifferenceSymbol
    exact (weaklyContDiff_stencilSymbol _ _).linearMap_comp_right _
  weaklyContDiff_s₁ ν X := by
    simp only [bareCovariantDerivativeSymbols_s₁]
    exact ContDiff.weaklyContDiff_smul_const (by fun_prop) _
  weaklyContDiff_s₁' μ X := by
    simp only [bareCovariantDerivativeSymbols_s₁']
    exact ContDiff.weaklyContDiff_smul_const (by fun_prop) _
  weaklyContDiff_s₂ μ ν X := by
    simp only [bareCovariantDerivativeSymbols_s₂]
    split_ifs
    · exact ContDiff.weaklyContDiff_smul_const (by fun_prop) _
    · exact weaklyContDiff_const 0

/-- **The symbols of the adjoint of the covariant derivative along `b ↦ e^{ib}` are smooth**: the
backward difference `f(p')^*` is a stencil symbol, and the vertices are exponentials times
constant maps. -/
theorem isContDiff_bareAdjointCovariantDerivativeSymbols :
    (bareAdjointCovariantDerivativeSymbols hG).IsContDiff n where
  weaklyContDiff_f₀ := by
    rw [bareAdjointCovariantDerivativeSymbols_f₀]
    unfold backwardDifferenceSymbol
    exact (weaklyContDiff_stencilSymbol _ _).linearMap_comp_left _
  weaklyContDiff_s₁ ν X := by
    simp only [bareAdjointCovariantDerivativeSymbols_s₁]
    exact (ContDiff.weaklyContDiff_smul_const (by fun_prop) _).neg
  weaklyContDiff_s₁' μ X := by
    simp only [bareAdjointCovariantDerivativeSymbols_s₁']
    exact (ContDiff.weaklyContDiff_smul_const (by fun_prop) _).neg
  weaklyContDiff_s₂ μ ν X := by
    simp only [bareAdjointCovariantDerivativeSymbols_s₂]
    split_ifs
    · exact ContDiff.weaklyContDiff_smul_const (by fun_prop) _
    · exact weaklyContDiff_const 0

/-- The symbol at `0` of the Hessian, a stencil symbol, is smooth. -/
theorem weaklyContDiff_bareLevelHessianSymbols_f₀ :
    WeaklyContDiff ℂ n (bareLevelHessianSymbols hG).f₀ := by
  rw [bareLevelHessianSymbols_f₀]
  unfold hessianSymbol
  exact weaklyContDiff_stencilSymbol _ _

/-- The symbols of the vertices of first order of the Hessian, those of its bond-local stencil,
are smooth. -/
theorem weaklyContDiff_bareLevelHessianSymbols_s₁ (ν : Fin 4) (X : LieSpace hG) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (bareLevelHessianSymbols hG).s₁ x.1 x.2 ν X := by
  rw [bareLevelHessianSymbols_s₁]
  exact weaklyContDiff_bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
    levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG) ν X

/-- The symbols of the vertices of first order of the Hessian at the conjugate plane waves,
`s₁(p', -p)`, are smooth. -/
theorem weaklyContDiff_bareLevelHessianSymbols_s₁' (μ : Fin 4) (X : LieSpace hG) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (bareLevelHessianSymbols hG).s₁' x.1 x.2 μ X := by
  have hg : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (x.1, -x.2) := contDiff_fst.prodMk contDiff_snd.neg
  have h := (weaklyContDiff_bondStencilVertexSymbol (n := n) (LieSpace.realForm hG)
    (LieSpace.realForm hG) levelHessianShift levelHessianSlotDir levelHessianSlotOffset
    (levelHessianCoeff hG) μ X).comp_contDiff hg
  dsimp only at h
  simp only [bareLevelHessianSymbols_s₁']
  exact h

/-- The symbols of the vertices of second order of the Hessian, those of its bond-local stencil,
are smooth. -/
theorem weaklyContDiff_bareLevelHessianSymbols_s₂ (μ ν : Fin 4) (X : LieSpace hG) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      (bareLevelHessianSymbols hG).s₂ x.1 x.2 μ ν X := by
  rw [bareLevelHessianSymbols_s₂]
  exact weaklyContDiff_bondStencilVertexSymbol₂ (LieSpace.realForm hG) (LieSpace.realForm hG)
    levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG) μ ν X

/-- **The symbols of the Hessian along `b ↦ e^{ib}` are smooth**: they are stencil symbols and
the symbols of the vertices of a bond-local stencil (`weaklyContDiff_stencilSymbol`,
`weaklyContDiff_bondStencilVertexSymbol`, `weaklyContDiff_bondStencilVertexSymbol₂`). -/
theorem isContDiff_bareLevelHessianSymbols : (bareLevelHessianSymbols hG).IsContDiff n :=
  ⟨weaklyContDiff_bareLevelHessianSymbols_f₀ hG, weaklyContDiff_bareLevelHessianSymbols_s₁ hG,
    weaklyContDiff_bareLevelHessianSymbols_s₁' hG, weaklyContDiff_bareLevelHessianSymbols_s₂ hG⟩

/-- **The symbols of the Feynman gauge family `𝐇 + D Dᵀ` are smooth.** -/
theorem isContDiff_bareFeynmanGaugeSymbols : (bareFeynmanGaugeSymbols hG).IsContDiff n := by
  rw [bareFeynmanGaugeSymbols]
  exact ((isContDiff_bareLevelHessianSymbols hG).add
    ((isContDiff_bareCovariantDerivativeSymbols hG).comp
      (isContDiff_bareAdjointCovariantDerivativeSymbols hG))).withSymbolZero
    weaklyContDiff_Del0_smul_one

/-- **The symbols of the ghost family `Dᵀ D` are smooth.** -/
theorem isContDiff_bareGhostSymbols : (bareGhostSymbols hG).IsContDiff n := by
  rw [bareGhostSymbols]
  exact ((isContDiff_bareAdjointCovariantDerivativeSymbols hG).comp
    (isContDiff_bareCovariantDerivativeSymbols hG)).withSymbolZero weaklyContDiff_Del0_smul_one

end Families

end CoreLean.WilsonLoop
