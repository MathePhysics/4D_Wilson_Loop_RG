module

public import CoreLean.WilsonLoop.Core.OneLoopSymbolBounds
public import CoreLean.WilsonLoop.Core.VertexSymbols

/-!
# Bounds on the vertices and trace of the top level

## Main definitions

* `topVertexWeight` is the weight of the mixed second vertex in Supplement
  `S-eq:top-vertices`. Multiplication by the unshifted propagator gives `topIntegralWeight`.
* `VertexSymbols.HasTopVertexBoundsAt` states the operator bounds at a pair of momenta,
  for a cell of any size. The first vertices act in opposite directions on the same edge.

## Main statements

* `VertexSymbols.HasTopVertexBoundsAt.norm_oneLoopSymbol_le` gives `S-eq:top-integral`.

## Implementation notes

We use the distance to the reciprocal lattice. In four dimensions it differs from the
length of the lattice gradient by a factor between one and `π/2`. The bubble has weight
`d(q)⁻² d(q + p)⁻²`, already a summand of the tadpole weight. The estimate uses the whole
cell, including the constant block on the longitudinal fields in the split.

## References

Supplement `S-prop:top-level` (c)–(e), `S-eq:top-vertices`, `S-eq:top-integral`.
-/

@[expose] public section

open Module
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

section Weights

variable {ι : Type*} [Fintype ι]

/-- The two shifted internal lines of the quadratic vertex (`S-eq:top-vertices`). -/
def topVertexWeight (q p : EuclideanSpace ℝ ι) : ℝ :=
  1 + momentumDist (q + p) ^ (-2 : ℝ) + momentumDist (q - p) ^ (-2 : ℝ)

/-- The weight of the tadpole in `S-eq:top-integral`, which also dominates the bubble. -/
def topIntegralWeight (q p : EuclideanSpace ℝ ι) : ℝ :=
  momentumDist q ^ (-2 : ℝ) * topVertexWeight q p

theorem one_le_topVertexWeight (q p : EuclideanSpace ℝ ι) : 1 ≤ topVertexWeight q p :=
  (le_add_of_nonneg_right (Real.rpow_nonneg (momentumDist_nonneg _) _)).trans
    (le_add_of_nonneg_right (Real.rpow_nonneg (momentumDist_nonneg _) _))

theorem rpow_neg_two_le_topVertexWeight (q p : EuclideanSpace ℝ ι) :
    momentumDist (q + p) ^ (-2 : ℝ) ≤ topVertexWeight q p :=
  (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (Real.rpow_nonneg (momentumDist_nonneg _) _))

theorem topIntegralWeight_nonneg (q p : EuclideanSpace ℝ ι) :
    0 ≤ topIntegralWeight q p :=
  mul_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _)
    (zero_le_one.trans (one_le_topVertexWeight q p))

end Weights

namespace VertexSymbols

variable {E D V : Type*} [NormedAddCommGroup E] [Fintype D]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {σ τ : VertexSymbols E D V D V} {q p : EuclideanSpace ℝ (Fin 4)} {C B : ℝ}

/-- The two bounds of `S-eq:top-vertices` in the plane-wave coordinates of
`HasVertexSymbolsAlong`. The returning first vertex is at the source momentum `q + p`.
We separate the bounds from the choice of propagator and from any regularity assumptions. -/
structure HasTopVertexBoundsAt (σ : VertexSymbols E D V D V) (C : ℝ)
    (q p : EuclideanSpace ℝ (Fin 4)) : Prop where
  /-- The first vertex from `q` to `q + p`. -/
  vertex (ν : Fin 4) (X : E) :
    ‖LinearMap.toContinuousLinearMap (σ.s₁ q p ν X)‖ ≤ C * ‖X‖
  /-- The first vertex from `q + p` back to `q`. -/
  vertex' (μ : Fin 4) (X : E) :
    ‖LinearMap.toContinuousLinearMap (σ.s₁' (q + p) p μ X)‖ ≤ C * ‖X‖
  /-- The mixed second vertex, with intermediate momenta `q ± p`. -/
  vertex₂ (μ ν : Fin 4) (X : E) :
    ‖LinearMap.toContinuousLinearMap (σ.s₂ q p μ ν X)‖ ≤ C * topVertexWeight q p * ‖X‖ ^ 2

namespace HasTopVertexBoundsAt

/-- The bounds of `S-eq:top-vertices` add term by term in `S-eq:top-expansion`. -/
theorem add (hσ : σ.HasTopVertexBoundsAt C q p) (hτ : τ.HasTopVertexBoundsAt B q p) :
    (σ + τ).HasTopVertexBoundsAt (C + B) q p where
  vertex ν X := by
    simp only [add_s₁, Pi.add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hσ.vertex ν X) (hτ.vertex ν X))
  vertex' μ X := by
    simp only [add_s₁', Pi.add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hσ.vertex' μ X) (hτ.vertex' μ X))
  vertex₂ μ ν X := by
    simp only [add_s₂, Pi.add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hσ.vertex₂ μ ν X) (hτ.vertex₂ μ ν X))

/-- The bound in `S-eq:top-integral` for one determinant, from `S-eq:top-vertices` and the
two propagator estimates. The factor `4` passes from entries to the matrix norm. -/
theorem norm_oneLoopSymbol_le [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hσ : σ.HasTopVertexBoundsAt C q p) (hC : 0 ≤ C)
    {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V)}
    (h₀ : ‖LinearMap.toContinuousLinearMap (s₀ q)‖ ≤ B * momentumDist q ^ (-2 : ℝ))
    (h₀' : ‖LinearMap.toContinuousLinearMap (s₀ (q + p))‖ ≤
      B * momentumDist (q + p) ^ (-2 : ℝ)) :
    ‖oneLoopSymbol s₀ σ.s₁ σ.s₁' σ.s₂ q p‖ ≤
      4 * finrank ℂ (D → V) * (B * C + (B * C) ^ 2) * topIntegralWeight q p := by
  have hq := Real.rpow_nonneg (momentumDist_nonneg q) (-2 : ℝ)
  have hp := Real.rpow_nonneg (momentumDist_nonneg (q + p)) (-2 : ℝ)
  have hw := hp.trans (rpow_neg_two_le_topVertexWeight q p)
  have ha := (norm_nonneg _).trans h₀
  have hb := (norm_nonneg _).trans h₀'
  refine (CoreLean.WilsonLoop.norm_oneLoopSymbol_le (c := C) (d := C)
    (e := C * topVertexWeight q p) h₀ h₀' (fun ν X hX ↦ by simpa [hX] using hσ.vertex ν X)
    (fun μ X hX ↦ by simpa [hX] using hσ.vertex' μ X)
    (fun μ ν X hX ↦ by simpa [hX] using hσ.vertex₂ μ ν X) (by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_left (rpow_neg_two_le_topVertexWeight q p)
    (show 0 ≤ 4 * (finrank ℂ (D → V) : ℝ) * (B * C) ^ 2 *
      momentumDist q ^ (-2 : ℝ) by positivity)
  unfold topIntegralWeight
  linarith only [h]

end HasTopVertexBoundsAt

end VertexSymbols

end CoreLean.WilsonLoop
