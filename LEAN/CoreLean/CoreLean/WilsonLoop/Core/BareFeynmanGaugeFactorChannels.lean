module

public import CoreLean.WilsonLoop.Core.BareSchurHessianSandwich

/-!
# The two channels of the vertex of second order of `S_D 𝒲`

Supplement `S-prop:bare-polarisation`, Step 2: the vertex of second order of the factor
`1 + S_D 𝒲` of the Feynman gauge determinant, `S_D 𝒲₂ + S_{D,1} 𝒲₁`, is read off the symmetric
vertex `D²F(0)[B̄, B]` of the factor family (`bareFeynmanGaugeFactorSymbols_s₂_eq`): each of its
products has its internal lines either at `p' + p` (the plane wave `B` acts first) or at `p' - p`
(the conjugate plane wave `B̄` acts first).  This file splits the vertex accordingly into its two
channels,

* `bareFeynmanGaugeFactorVertexAdd`: the products with the internal lines at `p' + p`, and the
  contact term `D₀ᵀ 𝐇₂ D₀`, singular at `p' ≡ 0, -p` only;
* `bareFeynmanGaugeFactorVertexSub`: the products with the internal lines at `p' - p`, singular
  at `p' ≡ 0, p` only;

and `bareFeynmanGaugeFactorSymbols_s₂_eq_add` writes the vertex as their sum.  The source
bounds the terms of its integrand `I(ℓ, ξ)` with `a = |ℓ|` and `a' = |ℓ + ξ|`; in the second
channel `a'` is `|ℓ - ξ|`.  The integrand, the trace formula `feynmanGaugeFactorIntegrandSymbol`,
splits accordingly (`feynmanGaugeFactorIntegrandSymbol_eq`, in
`Core/FeynmanGaugeFactorSplitting.lean`), with the three singular points `ℓ ≡ 0, ±ξ`; the bounds
of the channels are in `Core/BareFeynmanGaugeFactorBounds.lean`.

## Main definitions

* `VertexSymbols.CellMap D V D' W`: the linear maps between the cells, with the instances of the
  vertex symbols.
* `bareFeynmanGaugeFactorVertexAdd hG p' p μ ν X`, `bareFeynmanGaugeFactorVertexSub hG p' p μ ν X`:
  the two channels.

## Main statements

* `bareFeynmanGaugeFactorSymbols_s₂_eq_add`: the vertex of second order of `S_D 𝒲` is the sum of
  its two channels.

## Implementation notes

The channels are typed in `VertexSymbols.CellMap`, whose instances are those of the vertex
symbols, so that the sum of the channels and the vertex live in one type without the kernel
checking two instance paths of `𝔤^c` against each other (see the implementation notes of
`Core/BareFeynmanGaugeFactorBounds.lean`).  The products are written with the factors grouped as
in `bareFeynmanGaugeFactorSymbols_s₂_eq`.

## References

* Supplement `S-prop:bare-polarisation` (Step 2).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- The linear maps `(D → V) →ₗ[ℂ] (D' → W)` between the cells, with the additive monoids of the
additive groups `V` and `W`: the type of the symbols of `VertexSymbols`, whose cells carry these
instances (see the implementation note of `Core/BareFeynmanGaugeFactorBounds.lean`). -/
abbrev VertexSymbols.CellMap (D V D' W : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] : Type _ :=
  (D → V) →ₗ[ℂ] (D' → W)

namespace VertexSymbols.CellMap

variable {D D' D'' V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-- `LinearMap.comp_add` between the cells, with their instances (see the implementation note). -/
theorem comp_add (g : CellMap D' W D'' U) (a b : CellMap D V D' W) :
    (g ∘ₗ (a + b : CellMap D V D' W) : CellMap D V D'' U) =
      (g ∘ₗ a + g ∘ₗ b : CellMap D V D'' U) :=
  LinearMap.comp_add _ _ _

/-- `LinearMap.comp_sub` between the cells, with their instances. -/
theorem comp_sub (g : CellMap D' W D'' U) (a b : CellMap D V D' W) :
    (g ∘ₗ (a - b : CellMap D V D' W) : CellMap D V D'' U) =
      (g ∘ₗ a - g ∘ₗ b : CellMap D V D'' U) :=
  LinearMap.comp_sub _ _ _

end VertexSymbols.CellMap

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The channel of the vertex of second order of `S_D 𝒲` with the internal lines at `p' + p`**
(Supplement `S-prop:bare-polarisation`, Step 2): the products of
`bareFeynmanGaugeFactorSymbols_s₂_eq` in which the plane wave acts first, from the fibre `p'` to
`p' + p` and back,

`Γ⁻¹₁'(p' + p) s⁻¹ D₀ᵀ 𝐇_{S,1} D₀ + s⁻¹ Γ⁻¹₁'(p' + p) D₀ᵀ 𝐇_{S,1} D₀ + s⁻² Dᵀ₁'(p' + p) 𝐇_{S,1} D₀
  + s⁻² (D₀ᵀ 𝐇₂ D₀ - D₀ᵀ 𝐇₁'(p' + p) Π s⁻¹ Π 𝐇₁ D₀) + s⁻² D₀ᵀ 𝐇_{S,1}'(p' + p) D₁`,

`Γ⁻¹` the inverses of the ghost family, `s⁻¹` its propagator at `p'` (or at `p' + p` next to a
vertex at `p' + p`), and the contact term `D₀ᵀ 𝐇₂ D₀`, which has no internal line.  Its singular
points are `p' ≡ 0, -p`. -/
def bareFeynmanGaugeFactorVertexAdd (p' p : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4)
    (X : LieSpace hG) : VertexSymbols.CellMap Unit (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG) :=
  (bareGhostInverseSymbols hG).s₁' (p' + p) p μ X ∘ₗ
      (bareGhostInverseSymbols hG).f₀ (p' + p) ∘ₗ
        (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' + p) ∘ₗ
          (bareSchurHessianSymbols hG).s₁ p' p ν X ∘ₗ
            (bareCovariantDerivativeSymbols hG).f₀ p' +
    (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).s₁' (p' + p) p μ X ∘ₗ
      (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' + p) ∘ₗ
        (bareSchurHessianSymbols hG).s₁ p' p ν X ∘ₗ
          (bareCovariantDerivativeSymbols hG).f₀ p' +
    (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
      (bareAdjointCovariantDerivativeSymbols hG).s₁' (p' + p) p μ X ∘ₗ
        (bareSchurHessianSymbols hG).s₁ p' p ν X ∘ₗ
          (bareCovariantDerivativeSymbols hG).f₀ p' +
    (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
          (bareLevelHessianSymbols hG).s₂ p' p μ ν X ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p') -
    (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
          (bareLevelHessianSymbols hG).s₁' (p' + p) p μ X ∘ₗ
            (bareOneSubCosetRangeProjSymbols hG).f₀ (p' + p) ∘ₗ
              (bareCosetFeynmanInverseSymbols hG).f₀ (p' + p) ∘ₗ
                (bareOneSubCosetRangeProjSymbols hG).f₀ (p' + p) ∘ₗ
                  (bareLevelHessianSymbols hG).s₁ p' p ν X ∘ₗ
                    (bareCovariantDerivativeSymbols hG).f₀ p') +
    (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
        (bareSchurHessianSymbols hG).s₁' (p' + p) p μ X) ∘ₗ
          (bareCovariantDerivativeSymbols hG).s₁ p' p ν X

/-- **The channel of the vertex of second order of `S_D 𝒲` with the internal lines at `p' - p`**
(Supplement `S-prop:bare-polarisation`, Step 2): the products of
`bareFeynmanGaugeFactorSymbols_s₂_eq` in which the conjugate plane wave acts first, from the
fibre `p'` to `p' - p` and back,

`Γ⁻¹₁(p' - p) s⁻¹ D₀ᵀ 𝐇_{S,1}' D₀ + s⁻¹ Γ⁻¹₁(p' - p) D₀ᵀ 𝐇_{S,1}' D₀ + s⁻² Dᵀ₁(p' - p) 𝐇_{S,1}' D₀
  - s⁻² D₀ᵀ 𝐇₁(p' - p) Π s⁻¹ Π 𝐇₁' D₀ + s⁻² D₀ᵀ 𝐇_{S,1}(p' - p) D₁'`.

Its singular points are `p' ≡ 0, p`. -/
def bareFeynmanGaugeFactorVertexSub (p' p : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4)
    (X : LieSpace hG) : VertexSymbols.CellMap Unit (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG) :=
  (bareGhostInverseSymbols hG).s₁ (p' - p) p ν X ∘ₗ
      (bareGhostInverseSymbols hG).f₀ (p' - p) ∘ₗ
        (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' - p) ∘ₗ
          (bareSchurHessianSymbols hG).s₁' p' p μ X ∘ₗ
            (bareCovariantDerivativeSymbols hG).f₀ p' +
    (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).s₁ (p' - p) p ν X ∘ₗ
      (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' - p) ∘ₗ
        (bareSchurHessianSymbols hG).s₁' p' p μ X ∘ₗ
          (bareCovariantDerivativeSymbols hG).f₀ p' +
    (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
      (bareAdjointCovariantDerivativeSymbols hG).s₁ (p' - p) p ν X ∘ₗ
        (bareSchurHessianSymbols hG).s₁' p' p μ X ∘ₗ
          (bareCovariantDerivativeSymbols hG).f₀ p' -
    (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
        (bareLevelHessianSymbols hG).s₁ (p' - p) p ν X ∘ₗ
          (bareOneSubCosetRangeProjSymbols hG).f₀ (p' - p) ∘ₗ
            (bareCosetFeynmanInverseSymbols hG).f₀ (p' - p) ∘ₗ
              (bareOneSubCosetRangeProjSymbols hG).f₀ (p' - p) ∘ₗ
                (bareLevelHessianSymbols hG).s₁' p' p μ X ∘ₗ
                  (bareCovariantDerivativeSymbols hG).f₀ p') +
    (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
        (bareSchurHessianSymbols hG).s₁ (p' - p) p ν X) ∘ₗ
          (bareCovariantDerivativeSymbols hG).s₁' p' p μ X

/-- **The vertex of second order of `S_D 𝒲` is the sum of its two channels** (Supplement
`S-prop:bare-polarisation`, Step 2): the products of `bareFeynmanGaugeFactorSymbols_s₂_eq`, with
`D₀ᵀ 𝐇_{S,2} D₀ = D₀ᵀ (𝐇₂ - 𝐇₁' Π s⁻¹ Π 𝐇₁ - 𝐇₁ Π s⁻¹ Π 𝐇₁') D₀`
(`comp_bareSchurHessianSymbols_s₂_comp`), regrouped by the momentum of their internal lines. -/
theorem bareFeynmanGaugeFactorSymbols_s₂_eq_add (p' p : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4)
    (X : LieSpace hG) :
    (bareFeynmanGaugeFactorSymbols hG).s₂ p' p μ ν X =
      bareFeynmanGaugeFactorVertexAdd hG p' p μ ν X +
        bareFeynmanGaugeFactorVertexSub hG p' p μ ν X := by
  rw [bareFeynmanGaugeFactorSymbols_s₂_eq, comp_bareSchurHessianSymbols_s₂_comp,
    VertexSymbols.CellMap.comp_sub, VertexSymbols.CellMap.comp_sub,
    VertexSymbols.CellMap.comp_add, VertexSymbols.CellMap.comp_add,
    bareFeynmanGaugeFactorVertexAdd, bareFeynmanGaugeFactorVertexSub]
  -- the regrouping, on opaque symbols: the kernel never unfolds them
  generalize bareGhostInverseSymbols hG = Γi
  generalize bareAdjointCovariantDerivativeSymbols hG = Dt
  generalize bareCovariantDerivativeSymbols hG = D
  generalize bareSchurHessianSymbols hG = HS
  generalize bareLevelHessianSymbols hG = H
  generalize bareOneSubCosetRangeProjSymbols hG = P
  generalize bareCosetFeynmanInverseSymbols hG = Δi
  abel

end CoreLean.WilsonLoop
