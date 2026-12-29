module

public import CoreLean.WilsonLoop.Core.VertexSymbolsContDiff
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Continuous symbols of families and of their vertices

Supplement `S-prop:bare-polarisation`, Step 2: the symbols of the vertices of the Feynman gauge
and ghost families are trigonometric polynomials in the momenta, hence bounded, and the
singularities of the one-loop integrands come from their propagators alone.  This file gives the
predicate that the four symbols of a family (`VertexSymbols`) are continuous functions of the
momenta, its closure under the operations on the symbols, and the bounds it gives on bounded sets
of momenta, in operator norm.

## Main definitions

* `VertexSymbols.IsContinuous σ`: the symbol at `0` and the symbols of the vertices are continuous
  in the momenta, for the module topology of the linear maps between the cells
  (`LinearMap.ModuleTopology`).

## Main statements

* `VertexSymbols.IsContinuous.add`, `.neg`, `.sub`, `.comp`, `isContinuous_const`,
  `.withSymbolZero`: the continuous symbols are closed under the operations on the symbols, except
  the inverses, whose symbols at `0` are singular.
* `VertexSymbols.IsContDiff.isContinuous`: weakly `C^n` symbols (`VertexSymbols.IsContDiff`) are
  continuous, between finite-dimensional cells.
* `VertexSymbols.IsContinuous.isBigO_f₀`, `.isBigO_s₁`, `.isBigO_s₁'`, `.isBigO_s₂`: along a
  filter on which the momenta are bounded, the symbols are `O(1)` in operator norm.

## Implementation notes

The continuity is stated in the module topology of the linear maps between the cells, the
topology of every norm on these finite-dimensional spaces, which asks for no norm on the values
`V'`, `W'`.  So the predicate and its closure properties live on the additive structures with
which the symbols are formed, also for symbols on a space whose norm is a scoped instance, such as
`𝔤^c` with the `L²` operator norm of the matrices; the norm enters only in the bounds
`isBigO_f₀`, …, through `Continuous.isBigO_toContinuousLinearMap_one`.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

namespace VertexSymbols

variable {E D V' D' W' D'' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']

/-- **The symbols are continuous in the momenta** (Supplement `S-prop:bare-polarisation`, Step 2):
the symbol `f₀(p')` at `b = 0` and the symbols `s₁(p', p)`, `s₁'(p', p)`, `s₂(p', p)` of the
vertices are continuous functions of the momenta, jointly in `(p', p)`, for the module topology of
the linear maps between the cells.  This is continuity in operator norm, for any norms on the
values, when the cells are finite-dimensional (`continuous_iff_continuous_toContinuousLinearMap`).
The symbols of the local operators (`D`, `Dᵀ`, `𝐇` at `U = 1`) are trigonometric polynomials and
have this property; their inverses do not. -/
structure IsContinuous (σ : VertexSymbols E D V' D' W') : Prop where
  /-- The symbol `f₀(p')` at `b = 0` is continuous in `p'`. -/
  continuous_f₀ : Continuous σ.f₀
  /-- The symbols `s₁(p', p)` of the vertices of first order at the plane waves are jointly
  continuous in `(p', p)`, for each direction `ν` and each `X : E`. -/
  continuous_s₁ (ν : Fin 4) (X : E) :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ σ.s₁ x.1 x.2 ν X
  /-- The symbols `s₁'(p', p)` of the vertices of first order at the conjugate plane waves are
  jointly continuous in `(p', p)`, for each direction `μ` and each `X : E`. -/
  continuous_s₁' (μ : Fin 4) (X : E) :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ σ.s₁' x.1 x.2 μ X
  /-- The symbols `s₂(p', p)` of the vertices of second order are jointly continuous in
  `(p', p)`, for each pair of directions `μ`, `ν` and each `X : E`. -/
  continuous_s₂ (μ ν : Fin 4) (X : E) :
    Continuous fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ σ.s₂ x.1 x.2 μ ν X

namespace IsContinuous

variable {σ σ' : VertexSymbols E D V' D' W'} {τ : VertexSymbols E D' W' D'' U'}

theorem zero : (0 : VertexSymbols E D V' D' W').IsContinuous where
  continuous_f₀ := continuous_const
  continuous_s₁ _ _ := continuous_const
  continuous_s₁' _ _ := continuous_const
  continuous_s₂ _ _ _ := continuous_const

theorem add (hσ : σ.IsContinuous) (hσ' : σ'.IsContinuous) : (σ + σ').IsContinuous where
  continuous_f₀ := hσ.continuous_f₀.add hσ'.continuous_f₀
  continuous_s₁ ν X := (hσ.continuous_s₁ ν X).add (hσ'.continuous_s₁ ν X)
  continuous_s₁' μ X := (hσ.continuous_s₁' μ X).add (hσ'.continuous_s₁' μ X)
  continuous_s₂ μ ν X := (hσ.continuous_s₂ μ ν X).add (hσ'.continuous_s₂ μ ν X)

theorem neg (hσ : σ.IsContinuous) : (-σ).IsContinuous where
  continuous_f₀ := hσ.continuous_f₀.neg
  continuous_s₁ ν X := (hσ.continuous_s₁ ν X).neg
  continuous_s₁' μ X := (hσ.continuous_s₁' μ X).neg
  continuous_s₂ μ ν X := (hσ.continuous_s₂ μ ν X).neg

theorem sub (hσ : σ.IsContinuous) (hσ' : σ'.IsContinuous) : (σ - σ').IsContinuous where
  continuous_f₀ := hσ.continuous_f₀.sub hσ'.continuous_f₀
  continuous_s₁ ν X := (hσ.continuous_s₁ ν X).sub (hσ'.continuous_s₁ ν X)
  continuous_s₁' μ X := (hσ.continuous_s₁' μ X).sub (hσ'.continuous_s₁' μ X)
  continuous_s₂ μ ν X := (hσ.continuous_s₂ μ ν X).sub (hσ'.continuous_s₂ μ ν X)

/-- The symbols of a constant family are continuous if its symbol at `0` is. -/
theorem _root_.CoreLean.WilsonLoop.VertexSymbols.isContinuous_const
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (hc : Continuous c₀) :
    (const c₀ : VertexSymbols E D V' D' W').IsContinuous where
  continuous_f₀ := hc
  continuous_s₁ _ _ := continuous_const
  continuous_s₁' _ _ := continuous_const
  continuous_s₂ _ _ _ := continuous_const

theorem withSymbolZero (hσ : σ.IsContinuous)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (hg : Continuous g₀) :
    (σ.withSymbolZero g₀).IsContinuous where
  continuous_f₀ := hg
  continuous_s₁ := hσ.continuous_s₁
  continuous_s₁' := hσ.continuous_s₁'
  continuous_s₂ := hσ.continuous_s₂

/-- **The symbols of a composite of families with continuous symbols are continuous**: the Leibniz
rules of `VertexSymbols.comp` are sums of composites of continuous symbols at the momenta `p'`,
`p' + p` and `p' - p` (`Continuous.linearMap_comp`). -/
theorem comp [Finite D'] [Finite D''] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
    (hτ : τ.IsContinuous) (hσ : σ.IsContinuous) : (τ.comp σ).IsContinuous := by
  have hf₀ := hσ.continuous_f₀.comp
    (continuous_fst (X := EuclideanSpace ℝ (Fin 4)) (Y := EuclideanSpace ℝ (Fin 4)))
  refine ⟨hτ.continuous_f₀.linearMap_comp hσ.continuous_f₀, fun ν X ↦ ?_, fun μ X ↦ ?_,
    fun μ ν X ↦ ?_⟩
  · exact ((hτ.continuous_s₁ ν X).linearMap_comp hf₀).add
      ((hτ.continuous_f₀.comp (continuous_fst.add continuous_snd)).linearMap_comp
        (hσ.continuous_s₁ ν X))
  · exact ((hτ.continuous_s₁' μ X).linearMap_comp hf₀).add
      ((hτ.continuous_f₀.comp (continuous_fst.sub continuous_snd)).linearMap_comp
        (hσ.continuous_s₁' μ X))
  · have h₁ := (hτ.continuous_s₁' μ X).comp ((continuous_fst.add continuous_snd).prodMk
      continuous_snd)
    have h₂ := (hτ.continuous_s₁ ν X).comp ((continuous_fst.sub continuous_snd).prodMk
      continuous_snd)
    exact ((((hτ.continuous_s₂ μ ν X).linearMap_comp hf₀).add
      (h₁.linearMap_comp (hσ.continuous_s₁ ν X))).add
      (h₂.linearMap_comp (hσ.continuous_s₁' μ X))).add
      ((hτ.continuous_f₀.comp continuous_fst).linearMap_comp (hσ.continuous_s₂ μ ν X))

end IsContinuous

/-- **Weakly `C^n` symbols are continuous**, between finite-dimensional cells: the module topology
of the linear maps between them is that of a finite-dimensional space
(`WeaklyContDiff.continuous`). -/
theorem IsContDiff.isContinuous [Finite D] [FiniteDimensional ℂ V'] [Finite D']
    [FiniteDimensional ℂ W'] {n : WithTop ℕ∞} {σ : VertexSymbols E D V' D' W'}
    (hσ : σ.IsContDiff n) : σ.IsContinuous where
  continuous_f₀ := hσ.weaklyContDiff_f₀.continuous
  continuous_s₁ ν X := (hσ.weaklyContDiff_s₁ ν X).continuous
  continuous_s₁' μ X := (hσ.weaklyContDiff_s₁' μ X).continuous
  continuous_s₂ μ ν X := (hσ.weaklyContDiff_s₂ μ ν X).continuous

/-! ### Bounds on bounded sets of momenta -/

namespace IsContinuous

variable {E D V' D' W' : Type*} [Fintype D] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [FiniteDimensional ℂ V'] [Fintype D'] [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {σ : VertexSymbols E D V' D' W'} {α : Type*} {l : Filter α}
  {x' x : α → EuclideanSpace ℝ (Fin 4)}

/-- Along a filter on which the momentum is bounded, the symbol at `0` is `O(1)`. -/
theorem isBigO_f₀ (hσ : σ.IsContinuous) (hx' : x' =O[l] fun _ ↦ (1 : ℝ)) :
    (fun y ↦ LinearMap.toContinuousLinearMap (σ.f₀ (x' y))) =O[l] fun _ ↦ (1 : ℝ) :=
  hσ.continuous_f₀.isBigO_toContinuousLinearMap_one hx'

/-- Along a filter on which the momenta are bounded, the symbols of the vertices of first order at
the plane waves are `O(1)`. -/
theorem isBigO_s₁ (hσ : σ.IsContinuous) (ν : Fin 4) (X : E) (hx' : x' =O[l] fun _ ↦ (1 : ℝ))
    (hx : x =O[l] fun _ ↦ (1 : ℝ)) :
    (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₁ (x' y) (x y) ν X)) =O[l] fun _ ↦ (1 : ℝ) :=
  (hσ.continuous_s₁ ν X).isBigO_toContinuousLinearMap_one (g := fun y ↦ (x' y, x y))
    (hx'.prod_left hx)

/-- Along a filter on which the momenta are bounded, the symbols of the vertices of first order at
the conjugate plane waves are `O(1)`. -/
theorem isBigO_s₁' (hσ : σ.IsContinuous) (μ : Fin 4) (X : E) (hx' : x' =O[l] fun _ ↦ (1 : ℝ))
    (hx : x =O[l] fun _ ↦ (1 : ℝ)) :
    (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₁' (x' y) (x y) μ X)) =O[l] fun _ ↦ (1 : ℝ) :=
  (hσ.continuous_s₁' μ X).isBigO_toContinuousLinearMap_one (g := fun y ↦ (x' y, x y))
    (hx'.prod_left hx)

/-- Along a filter on which the momenta are bounded, the symbols of the vertices of second order
are `O(1)`. -/
theorem isBigO_s₂ (hσ : σ.IsContinuous) (μ ν : Fin 4) (X : E) (hx' : x' =O[l] fun _ ↦ (1 : ℝ))
    (hx : x =O[l] fun _ ↦ (1 : ℝ)) :
    (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₂ (x' y) (x y) μ ν X)) =O[l] fun _ ↦ (1 : ℝ) :=
  (hσ.continuous_s₂ μ ν X).isBigO_toContinuousLinearMap_one (g := fun y ↦ (x' y, x y))
    (hx'.prod_left hx)

end IsContinuous

end VertexSymbols

end CoreLean.WilsonLoop
