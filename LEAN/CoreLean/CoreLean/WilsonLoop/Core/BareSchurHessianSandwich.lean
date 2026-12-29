module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeVertices

/-!
# The vertices of the Schur Hessian between the differences

Supplement `S-prop:bare-polarisation`, Step 2: the vertices of the factor `1 + S_D 𝒲` of the
Feynman gauge determinant, `𝒲 = Dᵀ 𝐇_S D`, are those of the Schur Hessian
`𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇` between the differences `D₀`, `D₀ᵀ` at `U = 1`.  The Hessian annihilates
the gradients, `𝐇₀ D₀ = 0` and `D₀ᵀ 𝐇₀ = 0` (`hessianSymbol_comp_forwardDifferenceSymbol`,
`backwardDifferenceSymbol_comp_hessianSymbol`), so most terms of the Leibniz rules of `𝐇_S`
vanish there: what remains has the internal line `Π s⁻¹ Π` only between two vertices of `𝐇`, or
next to `𝐇₀`.  These identities are what make the degrees of the five terms of `I(ℓ, ξ)` at most
`3`: counted by the norms of the factors alone, the vertices of `Π_D`, `O(d(p')⁻¹ + d(p' + p)⁻¹)`,
would give degree `4`.

## Main statements

* `VertexSymbols.comp_s₁_comp_of_f₀_comp_eq_zero`,
  `VertexSymbols.comp_comp_s₁_of_comp_f₀_eq_zero`,
  `VertexSymbols.comp_comp_s₂_comp_of_comp_f₀_eq_zero`: the Leibniz rules of a composite between
  maps which annihilate the symbols at `0` of its factors.
* `VertexSymbols.comp_s₁_of_f₀_eq_zero`, `VertexSymbols.comp_s₁_of_f₀_eq_zero_left` and their
  twins: the Leibniz rules of a composite with a factor whose symbol at `0` is `0`.
* `bareSchurHessianSymbols_s₁_comp`: `𝐇_{S,1} D₀ = 𝐇₁ D₀ - 𝐇₀ Π s⁻¹ Π 𝐇₁ D₀`, the operators at
  `p' + p`; `bareSchurHessianSymbols_s₁'_comp` at `p' - p`.
* `comp_bareSchurHessianSymbols_s₁`, `comp_bareSchurHessianSymbols_s₁'`:
  `D₀ᵀ 𝐇_{S,1} = D₀ᵀ 𝐇₁ - D₀ᵀ 𝐇₁ Π s⁻¹ Π 𝐇₀`.
* `comp_bareSchurHessianSymbols_s₂_comp`: `D₀ᵀ 𝐇_{S,2} D₀` is
  `D₀ᵀ (𝐇₂ - 𝐇₁' Π s⁻¹ Π 𝐇₁ - 𝐇₁ Π s⁻¹ Π 𝐇₁') D₀`, with the internal lines at `p' ± p`.
* `bareFeynmanGaugeFactorSymbols_s₁_eq`, `bareFeynmanGaugeFactorSymbols_s₁'_eq`,
  `bareFeynmanGaugeFactorSymbols_s₂_eq`: the vertices of `S_D 𝒲` as products of the propagators
  `s⁻¹`, the differences and the vertices of `𝐇_S`, `Dᵀ D`, `D`, `Dᵀ`, with `𝐇_S(1) = 0`.

## Implementation notes

The identities are stated with the symbols at `0` of the vertex symbols
(`(bareCovariantDerivativeSymbols hG).f₀` rather than `forwardDifferenceSymbol hG`, and so on),
so that all the maps carry the instances of `VertexSymbols`: the kernel checks the instances of
`𝔤^c` met through `Submodule.addCommGroup` and through `Submodule.addCommMonoid` against each other
too slowly in large composites.  The rules are proved for arbitrary vertex symbols and then
specialised.

## References

* Supplement `S-prop:bare-polarisation` (Step 2).
-/

@[expose] public section

open CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.WilsonLoop

namespace VertexSymbols

variable {E D V' D' W' D'' U' D₀ V₀ D₁ V₁ : Type*} [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [AddCommGroup V₀] [Module ℂ V₀]
  [AddCommGroup V₁] [Module ℂ V₁]
  (τ : VertexSymbols E D' W' D'' U') (σ : VertexSymbols E D V' D' W')
  (p' p : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) (X : E)

/-! ### The Leibniz rules between annihilators -/

section Annihilators

variable {d : (D₀ → V₀) →ₗ[ℂ] (D → V')} {d' : (D'' → U') →ₗ[ℂ] (D₁ → V₁)}

/-- If `d` annihilates the symbol at `0` of the right factor, it annihilates that of the
composite. -/
theorem comp_f₀_comp_of_f₀_comp_eq_zero (h : σ.f₀ p' ∘ₗ d = 0) :
    (τ.comp σ).f₀ p' ∘ₗ d = 0 := by
  rw [comp_f₀, LinearMap.comp_assoc, h, LinearMap.comp_zero]

/-- **The vertices of a composite on the kernel of the right factor at `0`**: if `σ.f₀ p' ∘ d = 0`,
`(τ σ)₁ d = τ₀(p' + p) σ₁ d`. -/
theorem comp_s₁_comp_of_f₀_comp_eq_zero (h : σ.f₀ p' ∘ₗ d = 0) :
    (τ.comp σ).s₁ p' p ν X ∘ₗ d = τ.f₀ (p' + p) ∘ₗ σ.s₁ p' p ν X ∘ₗ d := by
  rw [comp_s₁, LinearMap.add_comp, LinearMap.comp_assoc, h, LinearMap.comp_zero, zero_add,
    LinearMap.comp_assoc]

/-- The twin of `comp_s₁_comp_of_f₀_comp_eq_zero` at the conjugate plane waves. -/
theorem comp_s₁'_comp_of_f₀_comp_eq_zero (h : σ.f₀ p' ∘ₗ d = 0) :
    (τ.comp σ).s₁' p' p μ X ∘ₗ d = τ.f₀ (p' - p) ∘ₗ σ.s₁' p' p μ X ∘ₗ d := by
  rw [comp_s₁', LinearMap.add_comp, LinearMap.comp_assoc, h, LinearMap.comp_zero, zero_add,
    LinearMap.comp_assoc]

/-- **The vertices of a composite on the cokernel of the left factor**: if
`d' ∘ τ.f₀ (p' + p) = 0`, `d' (τ σ)₁ = d' τ₁ σ₀`. -/
theorem comp_comp_s₁_of_comp_f₀_eq_zero (h : d' ∘ₗ τ.f₀ (p' + p) = 0) :
    d' ∘ₗ (τ.comp σ).s₁ p' p ν X = d' ∘ₗ τ.s₁ p' p ν X ∘ₗ σ.f₀ p' := by
  rw [comp_s₁, LinearMap.comp_add, ← LinearMap.comp_assoc (σ.s₁ p' p ν X) (τ.f₀ (p' + p)) d', h,
    LinearMap.zero_comp, add_zero]

/-- The twin of `comp_comp_s₁_of_comp_f₀_eq_zero` at the conjugate plane waves. -/
theorem comp_comp_s₁'_of_comp_f₀_eq_zero (h : d' ∘ₗ τ.f₀ (p' - p) = 0) :
    d' ∘ₗ (τ.comp σ).s₁' p' p μ X = d' ∘ₗ τ.s₁' p' p μ X ∘ₗ σ.f₀ p' := by
  rw [comp_s₁', LinearMap.comp_add, ← LinearMap.comp_assoc (σ.s₁' p' p μ X) (τ.f₀ (p' - p)) d',
    h, LinearMap.zero_comp, add_zero]

/-- **The vertices of second order of a composite between annihilators**: if `d' ∘ τ.f₀ p' = 0`
and `σ.f₀ p' ∘ d = 0`, only the terms with one vertex of each factor remain,
`d' (τ σ)₂ d = d' τ₁'(p' + p) σ₁ d + d' τ₁(p' - p) σ₁' d`. -/
theorem comp_comp_s₂_comp_of_comp_f₀_eq_zero (hl : d' ∘ₗ τ.f₀ p' = 0)
    (hr : σ.f₀ p' ∘ₗ d = 0) :
    d' ∘ₗ (τ.comp σ).s₂ p' p μ ν X ∘ₗ d =
      d' ∘ₗ τ.s₁' (p' + p) p μ X ∘ₗ σ.s₁ p' p ν X ∘ₗ d +
        d' ∘ₗ τ.s₁ (p' - p) p ν X ∘ₗ σ.s₁' p' p μ X ∘ₗ d := by
  simp only [comp_s₂, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_assoc, hr,
    LinearMap.comp_zero, zero_add]
  rw [← LinearMap.comp_assoc (σ.s₂ p' p μ ν X ∘ₗ d) (τ.f₀ p') d', hl, LinearMap.zero_comp,
    add_zero]

end Annihilators

/-! ### Composites with a factor without symbol at `0` -/

section ZeroSymbol

/-- The composite with a right factor without symbol at `0` has no symbol at `0`. -/
theorem comp_f₀_of_f₀_eq_zero (h : σ.f₀ = 0) : (τ.comp σ).f₀ = 0 := by
  funext p'
  rw [comp_f₀, h, Pi.zero_apply, LinearMap.comp_zero, Pi.zero_apply]

/-- The vertices of a composite with a right factor without symbol at `0`. -/
theorem comp_s₁_of_f₀_eq_zero (h : σ.f₀ = 0) :
    (τ.comp σ).s₁ p' p ν X = τ.f₀ (p' + p) ∘ₗ σ.s₁ p' p ν X := by
  rw [comp_s₁, h, Pi.zero_apply, LinearMap.comp_zero, zero_add]

theorem comp_s₁'_of_f₀_eq_zero (h : σ.f₀ = 0) :
    (τ.comp σ).s₁' p' p μ X = τ.f₀ (p' - p) ∘ₗ σ.s₁' p' p μ X := by
  rw [comp_s₁', h, Pi.zero_apply, LinearMap.comp_zero, zero_add]

theorem comp_s₂_of_f₀_eq_zero (h : σ.f₀ = 0) :
    (τ.comp σ).s₂ p' p μ ν X = τ.s₁' (p' + p) p μ X ∘ₗ σ.s₁ p' p ν X +
      τ.s₁ (p' - p) p ν X ∘ₗ σ.s₁' p' p μ X + τ.f₀ p' ∘ₗ σ.s₂ p' p μ ν X := by
  rw [comp_s₂, h, Pi.zero_apply, LinearMap.comp_zero, zero_add]

/-- The composite with a left factor without symbol at `0` has no symbol at `0`. -/
theorem comp_f₀_of_f₀_eq_zero_left (h : τ.f₀ = 0) : (τ.comp σ).f₀ = 0 := by
  funext p'
  rw [comp_f₀, h, Pi.zero_apply, LinearMap.zero_comp, Pi.zero_apply]

/-- The vertices of a composite with a left factor without symbol at `0`. -/
theorem comp_s₁_of_f₀_eq_zero_left (h : τ.f₀ = 0) :
    (τ.comp σ).s₁ p' p ν X = τ.s₁ p' p ν X ∘ₗ σ.f₀ p' := by
  rw [comp_s₁, h, Pi.zero_apply, LinearMap.zero_comp, add_zero]

theorem comp_s₁'_of_f₀_eq_zero_left (h : τ.f₀ = 0) :
    (τ.comp σ).s₁' p' p μ X = τ.s₁' p' p μ X ∘ₗ σ.f₀ p' := by
  rw [comp_s₁', h, Pi.zero_apply, LinearMap.zero_comp, add_zero]

theorem comp_s₂_of_f₀_eq_zero_left (h : τ.f₀ = 0) :
    (τ.comp σ).s₂ p' p μ ν X = τ.s₂ p' p μ ν X ∘ₗ σ.f₀ p' +
      τ.s₁' (p' + p) p μ X ∘ₗ σ.s₁ p' p ν X + τ.s₁ (p' - p) p ν X ∘ₗ σ.s₁' p' p μ X := by
  rw [comp_s₂, h, Pi.zero_apply, LinearMap.zero_comp, add_zero]

end ZeroSymbol

end VertexSymbols

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) (p' p : EuclideanSpace ℝ (Fin 4))
  (μ ν : Fin 4) (X : LieSpace hG)

/-! ### The annihilators at `U = 1` -/

/-- **`𝐇₀ D₀ = 0`** on the symbols at `0` of the vertex symbols
(`hessianSymbol_comp_forwardDifferenceSymbol`). -/
theorem bareLevelHessianSymbols_f₀_comp_bareCovariantDerivativeSymbols_f₀ :
    (bareLevelHessianSymbols hG).f₀ p' ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p' = 0 := by
  rw [bareLevelHessianSymbols_f₀, bareCovariantDerivativeSymbols_f₀]
  exact hessianSymbol_comp_forwardDifferenceSymbol hG p'

/-- **`D₀ᵀ 𝐇₀ = 0`** on the symbols at `0` of the vertex symbols
(`backwardDifferenceSymbol_comp_hessianSymbol`). -/
theorem bareAdjointCovariantDerivativeSymbols_f₀_comp_bareLevelHessianSymbols_f₀ :
    (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ (bareLevelHessianSymbols hG).f₀ p' = 0 := by
  rw [bareLevelHessianSymbols_f₀, bareAdjointCovariantDerivativeSymbols_f₀]
  exact backwardDifferenceSymbol_comp_hessianSymbol hG p'

/-! ### The internal lines -/

/-- **The symbol at `0` of the internal lines**: `Π s⁻¹ Π 𝐇₀`, as the composite of the symbols at
`0` of its factors. -/
theorem bareSchurInternalLineSymbols_f₀_eq_comp :
    (bareSchurInternalLineSymbols hG).f₀ p' = (bareOneSubCosetRangeProjSymbols hG).f₀ p' ∘ₗ
      (bareCosetFeynmanInverseSymbols hG).f₀ p' ∘ₗ (bareOneSubCosetRangeProjSymbols hG).f₀ p' ∘ₗ
        (bareLevelHessianSymbols hG).f₀ p' := by
  rw [bareSchurInternalLineSymbols, VertexSymbols.comp_f₀, VertexSymbols.comp_f₀,
    VertexSymbols.comp_f₀]

/-- The symbol at `0` of the internal lines annihilates the gradients (`𝐇₀ D₀ = 0`). -/
theorem bareSchurInternalLineSymbols_f₀_comp :
    (bareSchurInternalLineSymbols hG).f₀ p' ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p' = 0 := by
  rw [bareSchurInternalLineSymbols]
  exact VertexSymbols.comp_f₀_comp_of_f₀_comp_eq_zero _ _ _
    (VertexSymbols.comp_f₀_comp_of_f₀_comp_eq_zero _ _ _
      (VertexSymbols.comp_f₀_comp_of_f₀_comp_eq_zero _ _ _
        (bareLevelHessianSymbols_f₀_comp_bareCovariantDerivativeSymbols_f₀ hG p')))

/-- **The vertices of the internal lines on the gradients**: `(Π h_⊥⁻¹ Π 𝐇)₁ D₀ = Π s⁻¹ Π 𝐇₁ D₀`
with the propagator at `p' + p`, every other term of the Leibniz rule ending with `𝐇₀ D₀ = 0`. -/
theorem bareSchurInternalLineSymbols_s₁_comp :
    (bareSchurInternalLineSymbols hG).s₁ p' p ν X ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p' =
      (bareOneSubCosetRangeProjSymbols hG).f₀ (p' + p) ∘ₗ
        (bareCosetFeynmanInverseSymbols hG).f₀ (p' + p) ∘ₗ
          (bareOneSubCosetRangeProjSymbols hG).f₀ (p' + p) ∘ₗ
            (bareLevelHessianSymbols hG).s₁ p' p ν X ∘ₗ
              (bareCovariantDerivativeSymbols hG).f₀ p' := by
  have h := bareLevelHessianSymbols_f₀_comp_bareCovariantDerivativeSymbols_f₀ hG p'
  rw [bareSchurInternalLineSymbols, VertexSymbols.comp_s₁_comp_of_f₀_comp_eq_zero _ _ _ _ _ _
      (VertexSymbols.comp_f₀_comp_of_f₀_comp_eq_zero _ _ _
        (VertexSymbols.comp_f₀_comp_of_f₀_comp_eq_zero _ _ _ h)),
    VertexSymbols.comp_s₁_comp_of_f₀_comp_eq_zero _ _ _ _ _ _
      (VertexSymbols.comp_f₀_comp_of_f₀_comp_eq_zero _ _ _ h),
    VertexSymbols.comp_s₁_comp_of_f₀_comp_eq_zero _ _ _ _ _ _ h]

/-- The twin of `bareSchurInternalLineSymbols_s₁_comp` at the conjugate plane waves, with the
propagator at `p' - p`. -/
theorem bareSchurInternalLineSymbols_s₁'_comp :
    (bareSchurInternalLineSymbols hG).s₁' p' p μ X ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p' =
      (bareOneSubCosetRangeProjSymbols hG).f₀ (p' - p) ∘ₗ
        (bareCosetFeynmanInverseSymbols hG).f₀ (p' - p) ∘ₗ
          (bareOneSubCosetRangeProjSymbols hG).f₀ (p' - p) ∘ₗ
            (bareLevelHessianSymbols hG).s₁' p' p μ X ∘ₗ
              (bareCovariantDerivativeSymbols hG).f₀ p' := by
  have h := bareLevelHessianSymbols_f₀_comp_bareCovariantDerivativeSymbols_f₀ hG p'
  rw [bareSchurInternalLineSymbols, VertexSymbols.comp_s₁'_comp_of_f₀_comp_eq_zero _ _ _ _ _ _
      (VertexSymbols.comp_f₀_comp_of_f₀_comp_eq_zero _ _ _
        (VertexSymbols.comp_f₀_comp_of_f₀_comp_eq_zero _ _ _ h)),
    VertexSymbols.comp_s₁'_comp_of_f₀_comp_eq_zero _ _ _ _ _ _
      (VertexSymbols.comp_f₀_comp_of_f₀_comp_eq_zero _ _ _ h),
    VertexSymbols.comp_s₁'_comp_of_f₀_comp_eq_zero _ _ _ _ _ _ h]

/-! ### The vertices of the Schur Hessian between the differences -/

/-- **The vertices of first order of the Schur Hessian on the gradients** (Supplement
`S-prop:bare-polarisation`, Step 2): `𝐇_{S,1} D₀ = 𝐇₁ D₀ - 𝐇₀ Π s⁻¹ Π 𝐇₁ D₀`, the operators of
the second term at `p' + p`; the term `𝐇₁ Π h_⊥⁻¹ Π 𝐇₀ D₀` vanishes (`𝐇₀ D₀ = 0`). -/
theorem bareSchurHessianSymbols_s₁_comp :
    (bareSchurHessianSymbols hG).s₁ p' p ν X ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p' =
      (bareLevelHessianSymbols hG).s₁ p' p ν X ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p' -
        (bareLevelHessianSymbols hG).f₀ (p' + p) ∘ₗ
          (bareOneSubCosetRangeProjSymbols hG).f₀ (p' + p) ∘ₗ
            (bareCosetFeynmanInverseSymbols hG).f₀ (p' + p) ∘ₗ
              (bareOneSubCosetRangeProjSymbols hG).f₀ (p' + p) ∘ₗ
                (bareLevelHessianSymbols hG).s₁ p' p ν X ∘ₗ
                  (bareCovariantDerivativeSymbols hG).f₀ p' := by
  rw [bareSchurHessianSymbols, VertexSymbols.withSymbolZero_s₁, VertexSymbols.sub_s₁,
    Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, LinearMap.sub_comp,
    VertexSymbols.comp_s₁_comp_of_f₀_comp_eq_zero _ _ _ _ _ _
      (bareSchurInternalLineSymbols_f₀_comp hG p'),
    bareSchurInternalLineSymbols_s₁_comp]

/-- The twin of `bareSchurHessianSymbols_s₁_comp` at the conjugate plane waves, the operators of
the second term at `p' - p`. -/
theorem bareSchurHessianSymbols_s₁'_comp :
    (bareSchurHessianSymbols hG).s₁' p' p μ X ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p' =
      (bareLevelHessianSymbols hG).s₁' p' p μ X ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p' -
        (bareLevelHessianSymbols hG).f₀ (p' - p) ∘ₗ
          (bareOneSubCosetRangeProjSymbols hG).f₀ (p' - p) ∘ₗ
            (bareCosetFeynmanInverseSymbols hG).f₀ (p' - p) ∘ₗ
              (bareOneSubCosetRangeProjSymbols hG).f₀ (p' - p) ∘ₗ
                (bareLevelHessianSymbols hG).s₁' p' p μ X ∘ₗ
                  (bareCovariantDerivativeSymbols hG).f₀ p' := by
  rw [bareSchurHessianSymbols, VertexSymbols.withSymbolZero_s₁', VertexSymbols.sub_s₁',
    Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, LinearMap.sub_comp,
    VertexSymbols.comp_s₁'_comp_of_f₀_comp_eq_zero _ _ _ _ _ _
      (bareSchurInternalLineSymbols_f₀_comp hG p'),
    bareSchurInternalLineSymbols_s₁'_comp]

/-- **The divergence of the vertices of first order of the Schur Hessian** (Supplement
`S-prop:bare-polarisation`, Step 2): `D₀ᵀ 𝐇_{S,1} = D₀ᵀ 𝐇₁ - D₀ᵀ 𝐇₁ Π s⁻¹ Π 𝐇₀`, with `D₀ᵀ` at
`p' + p` and the internal line at `p'`; the term `D₀ᵀ 𝐇₀ (Π h_⊥⁻¹ Π 𝐇)₁` vanishes
(`D₀ᵀ 𝐇₀ = 0`). -/
theorem comp_bareSchurHessianSymbols_s₁ :
    (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' + p) ∘ₗ
        (bareSchurHessianSymbols hG).s₁ p' p ν X =
      (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' + p) ∘ₗ
          (bareLevelHessianSymbols hG).s₁ p' p ν X -
        (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' + p) ∘ₗ
          (bareLevelHessianSymbols hG).s₁ p' p ν X ∘ₗ (bareSchurInternalLineSymbols hG).f₀ p' := by
  rw [bareSchurHessianSymbols, VertexSymbols.withSymbolZero_s₁, VertexSymbols.sub_s₁,
    Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, LinearMap.comp_sub,
    VertexSymbols.comp_comp_s₁_of_comp_f₀_eq_zero _ _ _ _ _ _
      (bareAdjointCovariantDerivativeSymbols_f₀_comp_bareLevelHessianSymbols_f₀ hG (p' + p))]

/-- The twin of `comp_bareSchurHessianSymbols_s₁` at the conjugate plane waves, with `D₀ᵀ` at
`p' - p`. -/
theorem comp_bareSchurHessianSymbols_s₁' :
    (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' - p) ∘ₗ
        (bareSchurHessianSymbols hG).s₁' p' p μ X =
      (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' - p) ∘ₗ
          (bareLevelHessianSymbols hG).s₁' p' p μ X -
        (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' - p) ∘ₗ
          (bareLevelHessianSymbols hG).s₁' p' p μ X ∘ₗ (bareSchurInternalLineSymbols hG).f₀ p' := by
  rw [bareSchurHessianSymbols, VertexSymbols.withSymbolZero_s₁', VertexSymbols.sub_s₁',
    Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, LinearMap.comp_sub,
    VertexSymbols.comp_comp_s₁'_of_comp_f₀_eq_zero _ _ _ _ _ _
      (bareAdjointCovariantDerivativeSymbols_f₀_comp_bareLevelHessianSymbols_f₀ hG (p' - p))]

/-- **The vertices of second order of the Schur Hessian between the differences** (Supplement
`S-prop:bare-polarisation`, Step 2):
`D₀ᵀ 𝐇_{S,2} D₀ = D₀ᵀ (𝐇₂ - 𝐇₁' Π s⁻¹ Π 𝐇₁ - 𝐇₁ Π s⁻¹ Π 𝐇₁') D₀` with the internal lines at
`p' + p` and `p' - p`: the terms ending with `𝐇₀ D₀` or starting with `D₀ᵀ 𝐇₀` vanish. -/
theorem comp_bareSchurHessianSymbols_s₂_comp :
    (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
        (bareSchurHessianSymbols hG).s₂ p' p μ ν X ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p' =
      (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
          (bareLevelHessianSymbols hG).s₂ p' p μ ν X ∘ₗ (bareCovariantDerivativeSymbols hG).f₀ p' -
        ((bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
            (bareLevelHessianSymbols hG).s₁' (p' + p) p μ X ∘ₗ
              (bareOneSubCosetRangeProjSymbols hG).f₀ (p' + p) ∘ₗ
                (bareCosetFeynmanInverseSymbols hG).f₀ (p' + p) ∘ₗ
                  (bareOneSubCosetRangeProjSymbols hG).f₀ (p' + p) ∘ₗ
                    (bareLevelHessianSymbols hG).s₁ p' p ν X ∘ₗ
                      (bareCovariantDerivativeSymbols hG).f₀ p' +
          (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
            (bareLevelHessianSymbols hG).s₁ (p' - p) p ν X ∘ₗ
              (bareOneSubCosetRangeProjSymbols hG).f₀ (p' - p) ∘ₗ
                (bareCosetFeynmanInverseSymbols hG).f₀ (p' - p) ∘ₗ
                  (bareOneSubCosetRangeProjSymbols hG).f₀ (p' - p) ∘ₗ
                    (bareLevelHessianSymbols hG).s₁' p' p μ X ∘ₗ
                      (bareCovariantDerivativeSymbols hG).f₀ p') := by
  rw [bareSchurHessianSymbols, VertexSymbols.withSymbolZero_s₂, VertexSymbols.sub_s₂,
    Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, LinearMap.sub_comp,
    LinearMap.comp_sub, VertexSymbols.comp_comp_s₂_comp_of_comp_f₀_eq_zero _ _ _ _ _ _ _
      (bareAdjointCovariantDerivativeSymbols_f₀_comp_bareLevelHessianSymbols_f₀ hG p')
      (bareSchurInternalLineSymbols_f₀_comp hG p'),
    bareSchurInternalLineSymbols_s₁_comp, bareSchurInternalLineSymbols_s₁'_comp]

/-- `comp_bareSchurHessianSymbols_s₁'` at the momentum `p' + p`: the divergence at `p'` of the
vertex from `p' + p` to `p'`. -/
theorem comp_bareSchurHessianSymbols_s₁'_add :
    (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
        (bareSchurHessianSymbols hG).s₁' (p' + p) p μ X =
      (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
          (bareLevelHessianSymbols hG).s₁' (p' + p) p μ X -
        (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
          (bareLevelHessianSymbols hG).s₁' (p' + p) p μ X ∘ₗ
            (bareSchurInternalLineSymbols hG).f₀ (p' + p) := by
  have h := comp_bareSchurHessianSymbols_s₁' hG (p' + p) p μ X
  rwa [add_sub_cancel_right] at h

/-- `comp_bareSchurHessianSymbols_s₁` at the momentum `p' - p`: the divergence at `p'` of the
vertex from `p' - p` to `p'`. -/
theorem comp_bareSchurHessianSymbols_s₁_sub :
    (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
        (bareSchurHessianSymbols hG).s₁ (p' - p) p ν X =
      (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
          (bareLevelHessianSymbols hG).s₁ (p' - p) p ν X -
        (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
          (bareLevelHessianSymbols hG).s₁ (p' - p) p ν X ∘ₗ
            (bareSchurInternalLineSymbols hG).f₀ (p' - p) := by
  have h := comp_bareSchurHessianSymbols_s₁ hG (p' - p) p ν X
  rwa [sub_add_cancel] at h

/-! ### The vertices of the inverses of the ghost family -/

/-- **The vertices of `(Dᵀ D)⁻¹` from `p' + p` to `p'`**: `-s(p')⁻¹ Γ₁' s(p' + p)⁻¹`, by the
expansion of the inverse (`VertexSymbols.inverse`). -/
theorem bareGhostInverseSymbols_s₁'_add :
    (bareGhostInverseSymbols hG).s₁' (p' + p) p μ X =
      -((bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostSymbols hG).s₁' (p' + p) p μ X ∘ₗ
        (bareGhostInverseSymbols hG).f₀ (p' + p)) := by
  rw [bareGhostInverseSymbols, VertexSymbols.inverse_s₁', VertexSymbols.inverse_f₀,
    VertexSymbols.inverse_f₀, add_sub_cancel_right]

/-- **The vertices of `(Dᵀ D)⁻¹` from `p' - p` to `p'`**: `-s(p')⁻¹ Γ₁ s(p' - p)⁻¹`. -/
theorem bareGhostInverseSymbols_s₁_sub :
    (bareGhostInverseSymbols hG).s₁ (p' - p) p ν X =
      -((bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostSymbols hG).s₁ (p' - p) p ν X ∘ₗ
        (bareGhostInverseSymbols hG).f₀ (p' - p)) := by
  rw [bareGhostInverseSymbols, VertexSymbols.inverse_s₁, VertexSymbols.inverse_f₀,
    VertexSymbols.inverse_f₀, sub_add_cancel]

/-! ### The vertices of the factor family -/

/-- **The vertices of first order of `S_D 𝒲`** (Supplement `S-prop:bare-polarisation`, Step 2:
`𝒲₁ = D₀ᵀ 𝐇_{S,1} D₀`, `𝐇_S(1) = 0`): `s(p' + p)⁻² D₀ᵀ 𝐇_{S,1} D₀`, with the ghost propagators
`(bareGhostInverseSymbols hG).f₀`. -/
theorem bareFeynmanGaugeFactorSymbols_s₁_eq :
    (bareFeynmanGaugeFactorSymbols hG).s₁ p' p ν X =
      (bareGhostInverseSymbols hG).f₀ (p' + p) ∘ₗ (bareGhostInverseSymbols hG).f₀ (p' + p) ∘ₗ
        (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' + p) ∘ₗ
          (bareSchurHessianSymbols hG).s₁ p' p ν X ∘ₗ
            (bareCovariantDerivativeSymbols hG).f₀ p' := by
  have h₁ := VertexSymbols.comp_f₀_of_f₀_eq_zero_left _ (bareCovariantDerivativeSymbols hG)
    (bareSchurHessianSymbols_f₀ hG)
  have h₂ := VertexSymbols.comp_f₀_of_f₀_eq_zero (bareAdjointCovariantDerivativeSymbols hG) _ h₁
  have h₃ := VertexSymbols.comp_f₀_of_f₀_eq_zero (bareGhostInverseSymbols hG) _ h₂
  rw [bareFeynmanGaugeFactorSymbols_s₁, VertexSymbols.comp_s₁_of_f₀_eq_zero _ _ _ _ _ _ h₃,
    VertexSymbols.comp_s₁_of_f₀_eq_zero _ _ _ _ _ _ h₂,
    VertexSymbols.comp_s₁_of_f₀_eq_zero _ _ _ _ _ _ h₁,
    VertexSymbols.comp_s₁_of_f₀_eq_zero_left _ _ _ _ _ _ (bareSchurHessianSymbols_f₀ hG)]

/-- The twin of `bareFeynmanGaugeFactorSymbols_s₁_eq` at the conjugate plane waves. -/
theorem bareFeynmanGaugeFactorSymbols_s₁'_eq :
    (bareFeynmanGaugeFactorSymbols hG).s₁' p' p μ X =
      (bareGhostInverseSymbols hG).f₀ (p' - p) ∘ₗ (bareGhostInverseSymbols hG).f₀ (p' - p) ∘ₗ
        (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' - p) ∘ₗ
          (bareSchurHessianSymbols hG).s₁' p' p μ X ∘ₗ
            (bareCovariantDerivativeSymbols hG).f₀ p' := by
  have h₁ := VertexSymbols.comp_f₀_of_f₀_eq_zero_left _ (bareCovariantDerivativeSymbols hG)
    (bareSchurHessianSymbols_f₀ hG)
  have h₂ := VertexSymbols.comp_f₀_of_f₀_eq_zero (bareAdjointCovariantDerivativeSymbols hG) _ h₁
  have h₃ := VertexSymbols.comp_f₀_of_f₀_eq_zero (bareGhostInverseSymbols hG) _ h₂
  rw [bareFeynmanGaugeFactorSymbols_s₁', VertexSymbols.comp_s₁'_of_f₀_eq_zero _ _ _ _ _ _ h₃,
    VertexSymbols.comp_s₁'_of_f₀_eq_zero _ _ _ _ _ _ h₂,
    VertexSymbols.comp_s₁'_of_f₀_eq_zero _ _ _ _ _ _ h₁,
    VertexSymbols.comp_s₁'_of_f₀_eq_zero_left _ _ _ _ _ _ (bareSchurHessianSymbols_f₀ hG)]

/-- **The vertices of second order of `S_D 𝒲`** (Supplement `S-prop:bare-polarisation`, Step 2:
`S_{D,1} 𝒲₁ + S_D 𝒲₂`, `𝒲₂ = D₁ᵀ 𝐇_{S,1} D₀ + D₀ᵀ 𝐇_{S,1} D₁ + D₀ᵀ 𝐇_{S,2} D₀`, `𝐇_S(1) = 0`), as
nine products: the vertices of `(Dᵀ D)⁻¹` (`bareGhostInverseSymbols`) at `p' ± p` against
`(Dᵀ D)⁻¹ D₀ᵀ 𝐇_{S,1} D₀` and against `D₀ᵀ 𝐇_{S,1} D₀`; and `s(p')⁻²` times the vertices of `Dᵀ`
against `𝐇_{S,1} D₀`, `D₀ᵀ 𝐇_{S,2} D₀`, and `D₀ᵀ 𝐇_{S,1}` against the vertices of `D`. -/
theorem bareFeynmanGaugeFactorSymbols_s₂_eq :
    (bareFeynmanGaugeFactorSymbols hG).s₂ p' p μ ν X =
      (bareGhostInverseSymbols hG).s₁' (p' + p) p μ X ∘ₗ
          (bareGhostInverseSymbols hG).f₀ (p' + p) ∘ₗ
            (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' + p) ∘ₗ
              (bareSchurHessianSymbols hG).s₁ p' p ν X ∘ₗ
                (bareCovariantDerivativeSymbols hG).f₀ p' +
        (bareGhostInverseSymbols hG).s₁ (p' - p) p ν X ∘ₗ
          (bareGhostInverseSymbols hG).f₀ (p' - p) ∘ₗ
            (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' - p) ∘ₗ
              (bareSchurHessianSymbols hG).s₁' p' p μ X ∘ₗ
                (bareCovariantDerivativeSymbols hG).f₀ p' +
        (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).s₁' (p' + p) p μ X ∘ₗ
          (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' + p) ∘ₗ
            (bareSchurHessianSymbols hG).s₁ p' p ν X ∘ₗ
              (bareCovariantDerivativeSymbols hG).f₀ p' +
        (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).s₁ (p' - p) p ν X ∘ₗ
          (bareAdjointCovariantDerivativeSymbols hG).f₀ (p' - p) ∘ₗ
            (bareSchurHessianSymbols hG).s₁' p' p μ X ∘ₗ
              (bareCovariantDerivativeSymbols hG).f₀ p' +
        (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
          (bareAdjointCovariantDerivativeSymbols hG).s₁' (p' + p) p μ X ∘ₗ
            (bareSchurHessianSymbols hG).s₁ p' p ν X ∘ₗ
              (bareCovariantDerivativeSymbols hG).f₀ p' +
        (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
          (bareAdjointCovariantDerivativeSymbols hG).s₁ (p' - p) p ν X ∘ₗ
            (bareSchurHessianSymbols hG).s₁' p' p μ X ∘ₗ
              (bareCovariantDerivativeSymbols hG).f₀ p' +
        (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
          (bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
            (bareSchurHessianSymbols hG).s₂ p' p μ ν X ∘ₗ
              (bareCovariantDerivativeSymbols hG).f₀ p' +
        (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
          ((bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
            (bareSchurHessianSymbols hG).s₁' (p' + p) p μ X) ∘ₗ
              (bareCovariantDerivativeSymbols hG).s₁ p' p ν X +
        (bareGhostInverseSymbols hG).f₀ p' ∘ₗ (bareGhostInverseSymbols hG).f₀ p' ∘ₗ
          ((bareAdjointCovariantDerivativeSymbols hG).f₀ p' ∘ₗ
            (bareSchurHessianSymbols hG).s₁ (p' - p) p ν X) ∘ₗ
              (bareCovariantDerivativeSymbols hG).s₁' p' p μ X := by
  have h₀ := bareSchurHessianSymbols_f₀ hG
  have h₁ := VertexSymbols.comp_f₀_of_f₀_eq_zero_left _ (bareCovariantDerivativeSymbols hG) h₀
  have h₂ := VertexSymbols.comp_f₀_of_f₀_eq_zero (bareAdjointCovariantDerivativeSymbols hG) _ h₁
  have h₃ := VertexSymbols.comp_f₀_of_f₀_eq_zero (bareGhostInverseSymbols hG) _ h₂
  rw [bareFeynmanGaugeFactorSymbols_s₂, VertexSymbols.comp_s₂_of_f₀_eq_zero _ _ _ _ _ _ _ h₃,
    VertexSymbols.comp_s₁_of_f₀_eq_zero _ _ _ _ _ _ h₂,
    VertexSymbols.comp_s₁'_of_f₀_eq_zero _ _ _ _ _ _ h₂,
    VertexSymbols.comp_s₂_of_f₀_eq_zero _ _ _ _ _ _ _ h₂,
    VertexSymbols.comp_s₁_of_f₀_eq_zero _ _ _ _ _ _ h₁,
    VertexSymbols.comp_s₁'_of_f₀_eq_zero _ _ _ _ _ _ h₁,
    VertexSymbols.comp_s₂_of_f₀_eq_zero _ _ _ _ _ _ _ h₁,
    VertexSymbols.comp_s₁_of_f₀_eq_zero_left _ _ _ _ _ _ h₀,
    VertexSymbols.comp_s₁'_of_f₀_eq_zero_left _ _ _ _ _ _ h₀,
    VertexSymbols.comp_s₂_of_f₀_eq_zero_left _ _ _ _ _ _ _ h₀]
  simp only [LinearMap.comp_add, ← add_assoc, LinearMap.comp_assoc]

end CoreLean.WilsonLoop
