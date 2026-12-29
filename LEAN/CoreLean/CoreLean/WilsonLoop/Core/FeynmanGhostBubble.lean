module

public import CoreLean.WilsonLoop.Core.FeynmanGaugeFamilyVertices
public import CoreLean.WilsonLoop.Core.FeynmanVertexSymbols
public import CoreLean.WilsonLoop.Core.MidpointPhase
public import CoreLean.WilsonLoop.Core.OneLoopTadpoleBubble
public import CoreLean.WilsonLoop.Core.SymbolsAtOne
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.KillingRealForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.RelativeTrace
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.ExpSubExp
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.TracePi
public import CoreLean.WilsonLoop.GaugeGroup.Killing

/-!
# The ghost bubble of the Feynman gauge functional

Supplement `S-lem:angular-coefficient`, steps "Expansion" and "Traces", `S-eq:bubble`,
`S-eq:vertex-symbols`: the bubble of the ghost family `Dᵀ D` of the Feynman gauge functional
`B_F` (`bareGhostSymbols`), whose numerator is the fibre trace of its two vertices of first order
(`oneLoopBubbleNumerator`), is exactly `κ` times the ghost bubble of the source in the midpoint
phases: `N(p', p) = κ D(p) N_gh(p', p) D(p)^*`, with `D(p) = diag(e^{ip_μ/2})`
(`midpointPhase`) and the ghost numerator `N_gh(ℓ, ξ)_{μν} = (2ℓ + ξ)^_μ (2ℓ + ξ)^_ν`
(`ghostBubbleNumerator`).

The two vertices of first order of `Dᵀ D` are, by the Leibniz rule (`VertexSymbols.comp`),
`t₁ f + f^* s₁` with the explicit symbols of `D` and `Dᵀ` (`bareCovariantDerivativeSymbols`,
`bareAdjointCovariantDerivativeSymbols`); with `⁅X, ·⁆ = i ad X` on `𝔤^c` (`extendAd`) they are
* `s₁(p', p)_ν[X] = -i e^{-ip_ν/2} · 2 sin(p'_ν + p_ν/2) ⁅X, ·⁆ = e^{-ip_ν/2} (2p' + p)^_ν ad X`;
* `s₁'(p', p)_μ[X] = -i e^{ip_μ/2} · 2 sin(p'_μ - p_μ/2) ⁅X, ·⁆`, the same vertex from `p' - p`,

that is, the source's ghost vertex `ghostVertexSymbol` in the midpoint phases
(`S-lem:naive-continuum`).  The fibre trace over an orthonormal basis `X_a` of `𝔤` then carries
the factor `(dim 𝔤)⁻¹ Σ_a tr_{𝔤^c}(⁅X_a, ⁅X_a, ·⁆⁆) = -κ`
(`RealForm.inv_finrank_mul_sum_trace_extend_ad_comp_self`), and `(-i)² (-κ) = κ`: "the vertex
factors being real and `Tr(ad b̂_μ(-ξ) ad b̂_ν(ξ)) = κ B_μν`" (step "Traces").

## Main statements

* `bareGhostSymbols_s₁_apply`, `bareGhostSymbols_s₁'_apply`: the vertices of first order of
  `Dᵀ D`, explicitly.
* `inv_finrank_mul_sum_trace_extendAd_comp_self`: `(dim 𝔤)⁻¹ Σ_a tr(⁅X_a, ⁅X_a, ·⁆⁆) = -κ`.
* `oneLoopBubbleNumerator_bareGhostSymbols`: `N(p', p) = κ D(p) N_gh(p', p) D(p)^*`.
* `latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols`: the bubble of `Dᵀ D` is
  `κ D(ξ) I_gh(ξ) D(ξ)^*`.

## Implementation notes

The Lean symbols carry the phases of the base points of the bonds (`Core/OneLoopSymbol.lean`),
the source's those of their midpoints; `midpointPhase` (`Core/MidpointPhase.lean`) is the change
between the two, the matrix `M` of the implementation notes of `Core/BarePolarisation.lean`.

## References

* Supplement `S-lem:angular-coefficient` (steps "Expansion", "Traces"), `S-eq:bubble`,
  `S-eq:vertex-symbols`, `S-lem:naive-continuum`.
-/

@[expose] public section

open Module Matrix MeasureTheory
open scoped Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The vertices of first order of the ghost family -/

section Vertices

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The vertex of first order of `Dᵀ D` at the plane waves** (Supplement `S-eq:vertex-symbols`,
`S-lem:naive-continuum`): `s₁(p', p)_ν[X] = -i e^{-ip_ν/2} W(p', p)_ν ⁅X, ·⁆` with the ghost
vertex `W(p', p)_ν = 2 sin(p'_ν + p_ν/2)` (`ghostVertexSymbol`) and `⁅X, ·⁆ = i ad X`
(`extendAd`): the source's ghost vertex `W ad X` in the midpoint phases.  By the Leibniz rule,
`t₁ f + f^* s₁ = (e^{-i(p'_ν + p_ν)} - e^{ip'_ν}) ⁅X, ·⁆`. -/
theorem bareGhostSymbols_s₁_apply (p' p : EuclideanSpace ℝ (Fin 4)) (ν : Fin 4)
    (X : LieSpace hG) :
    (bareGhostSymbols hG).s₁ p' p ν X =
      (-(Complex.I * Complex.exp (-(Complex.I * ((p ν / 2 : ℝ) : ℂ)))) *
          (ghostVertexSymbol p' p ν : ℂ)) •
        (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
          LinearMap.proj ()) := by
  have hc : Complex.exp (-(Complex.I * ((p' ν : ℂ) + (p ν : ℂ)))) -
      Complex.exp (Complex.I * (p' ν : ℂ)) =
        -(Complex.I * Complex.exp (-(Complex.I * ((p ν / 2 : ℝ) : ℂ)))) *
          (ghostVertexSymbol p' p ν : ℂ) := by
    rw [ghostVertexSymbol_apply, Complex.ofReal_mul, Complex.ofReal_sin,
      show ((p' ν + p ν / 2 : ℝ) : ℂ) = -((-((p' ν : ℂ) + p ν) - p' ν) / 2) by push_cast; ring,
      Complex.sin_neg]
    convert Complex.exp_mul_I_sub_exp_mul_I (-((p' ν : ℂ) + p ν)) (p' ν) using 1 <;>
      push_cast <;> ring_nf
  refine LinearMap.ext fun u ↦ funext fun _ ↦ ?_
  simp only [bareGhostSymbols_s₁, VertexSymbols.comp_s₁, bareAdjointCovariantDerivativeSymbols_s₁,
    Complex.ofReal_add, bareCovariantDerivativeSymbols_f₀, LinearMap.neg_comp,
    bareAdjointCovariantDerivativeSymbols_f₀, bareCovariantDerivativeSymbols_s₁,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.coe_comp, LinearMap.coe_smul,
    LinearMap.coe_single, LinearMap.coe_proj, Function.comp_apply, Pi.smul_apply, Function.eval,
    forwardDifferenceSymbol_apply, map_smul, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same,
    backwardDifferenceSymbol_apply, PiLp.add_apply, star_sub, RCLike.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_I, map_add, Complex.conj_ofReal, neg_mul, star_one,
    Pi.single_apply, Prod.mk.injEq, and_true, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, LinearMap.smul_apply]
  linear_combination (norm := module) hc • extendAd hG X (u ())

/-- **The vertex of first order of `Dᵀ D` at the conjugate plane waves** (Supplement
`S-eq:vertex-symbols`, `S-lem:naive-continuum`):
`s₁'(p', p)_μ[X] = -i e^{ip_μ/2} W(p' - p, p)_μ ⁅X, ·⁆`, the vertex from `p' - p` to `p'` in the
midpoint phases.  By the Leibniz rule, `t₁' f + f^* s₁' = (e^{i(p_μ - p'_μ)} - e^{ip'_μ}) ⁅X, ·⁆`.
-/
theorem bareGhostSymbols_s₁'_apply (p' p : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4)
    (X : LieSpace hG) :
    (bareGhostSymbols hG).s₁' p' p μ X =
      (-(Complex.I * Complex.exp (Complex.I * ((p μ / 2 : ℝ) : ℂ))) *
          (ghostVertexSymbol (p' - p) p μ : ℂ)) •
        (LinearMap.single ℂ (fun _ : Unit ↦ G.lieCSubmodule hG) () ∘ₗ extendAd hG X ∘ₗ
          LinearMap.proj ()) := by
  have hc : Complex.exp (Complex.I * ((p μ : ℂ) - (p' μ : ℂ))) -
      Complex.exp (Complex.I * (p' μ : ℂ)) =
        -(Complex.I * Complex.exp (Complex.I * ((p μ / 2 : ℝ) : ℂ))) *
          (ghostVertexSymbol (p' - p) p μ : ℂ) := by
    rw [ghostVertexSymbol_apply, PiLp.sub_apply, Complex.ofReal_mul, Complex.ofReal_sin,
      show ((p' μ - p μ + p μ / 2 : ℝ) : ℂ) = -(((p μ : ℂ) - p' μ - p' μ) / 2) by push_cast; ring,
      Complex.sin_neg]
    convert Complex.exp_mul_I_sub_exp_mul_I ((p μ : ℂ) - p' μ) (p' μ) using 1 <;>
      push_cast <;> ring_nf
  have h₁ : Complex.exp (Complex.I * ((p μ : ℂ) - (p' μ : ℂ))) *
      Complex.exp (Complex.I * (p' μ : ℂ)) = Complex.exp (Complex.I * (p μ : ℂ)) := by
    rw [← Complex.exp_add]
    ring_nf
  have h₂ : Complex.exp (Complex.I * (p' μ : ℂ)) *
      Complex.exp (-(Complex.I * ((p' μ : ℂ) - (p μ : ℂ)))) =
        Complex.exp (Complex.I * (p μ : ℂ)) := by
    rw [← Complex.exp_add]
    ring_nf
  refine LinearMap.ext fun u ↦ funext fun _ ↦ ?_
  simp only [bareGhostSymbols_s₁', VertexSymbols.comp_s₁',
    bareAdjointCovariantDerivativeSymbols_s₁', Complex.ofReal_sub,
    bareCovariantDerivativeSymbols_f₀, LinearMap.neg_comp,
    bareAdjointCovariantDerivativeSymbols_f₀, bareCovariantDerivativeSymbols_s₁',
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.coe_comp, LinearMap.coe_smul,
    LinearMap.coe_single, LinearMap.coe_proj, Function.comp_apply, Pi.smul_apply, Function.eval,
    forwardDifferenceSymbol_apply, map_smul, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same,
    backwardDifferenceSymbol_apply, PiLp.sub_apply, star_sub, RCLike.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_I, map_sub, Complex.conj_ofReal, neg_mul, star_one,
    Pi.single_apply, Prod.mk.injEq, and_true, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, LinearMap.smul_apply]
  linear_combination (norm := module) (hc - h₁ + h₂) • extendAd hG X (u ())

end Vertices

/-! ### The numerator and the bubble of the ghost family -/

section Bubble

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The Lie algebra trace of the ghost bubble** (Supplement `S-lem:angular-coefficient`, step
"Traces"): for the orthonormal basis `X_a` of `𝔤`, `(dim 𝔤)⁻¹ Σ_a tr_{𝔤^c}(⁅X_a, ⁅X_a, ·⁆⁆) = -κ`
(`RealForm.inv_finrank_mul_sum_trace_extend_ad_comp_self`), with `⁅X, ·⁆ = i ad X` on `𝔤^c`
(`extendAd`) and the constant `κ` of the Killing form (`killingConstant`).  It holds for every
compact `G`, simple or not. -/
theorem inv_finrank_mul_sum_trace_extendAd_comp_self :
    (finrank ℝ (LieSpace hG) : ℂ)⁻¹ * ∑ a, LinearMap.trace ℂ (G.lieCSubmodule hG)
        (extendAd hG (stdOrthonormalBasis ℝ (LieSpace hG) a) ∘ₗ
          extendAd hG (stdOrthonormalBasis ℝ (LieSpace hG) a)) =
      -(killingConstant hG : ℂ) := by
  classical
  have h := (LieSpace.realForm hG).inv_finrank_mul_sum_trace_extend_ad_comp_self
    (stdOrthonormalBasis ℝ (LieSpace hG)).innerₗ_toBasis_eq_ite
  simp only [OrthonormalBasis.coe_toBasis] at h
  exact h

/-- **The numerator of the ghost bubble of `B_F` is `κ D N_gh D^*`** (Supplement
`S-lem:angular-coefficient`, steps "Expansion" and "Traces"; `S-eq:bubble`): the fibre trace
`N(p', p)_{μν} = (dim 𝔤)⁻¹ Σ_a tr(s₁'(p' + p, p)_{μa} s₁(p', p)_{νa})` of the vertices of first
order of `Dᵀ D` (`oneLoopBubbleNumerator`) is `κ D(p) N_gh(p', p) D(p)^*`, with the ghost
numerator `N_gh(ℓ, ξ)_{μν} = W(ℓ, ξ)_μ W(ℓ, ξ)_ν` (`ghostBubbleNumerator`) and the change to the
midpoint phases `D(p) = diag(e^{ip_μ/2})` (`midpointPhase`).  The identity is exact: the
vertices of `Dᵀ D` are the source's ghost vertices (`bareGhostSymbols_s₁_apply`,
`bareGhostSymbols_s₁'_apply`). -/
theorem oneLoopBubbleNumerator_bareGhostSymbols (p' p : EuclideanSpace ℝ (Fin 4)) :
    oneLoopBubbleNumerator (bareGhostSymbols hG).s₁ (bareGhostSymbols hG).s₁' p' p =
      killingConstant hG • (midpointPhase p * ghostBubbleNumerator p' p * (midpointPhase p)ᴴ) := by
  ext μ ν
  simp only [oneLoopBubbleNumerator, of_apply, bareGhostSymbols_s₁_apply,
    bareGhostSymbols_s₁'_apply, add_sub_cancel_right, smul_mul_smul_comm,
    LinearMap.single_comp_comp_proj_mul_single_comp_comp_proj, map_smul,
    LinearMap.trace_single_comp_comp_proj, smul_eq_mul, ← Finset.mul_sum, mul_left_comm _ (_ * _)]
  simp only [Module.End.mul_eq_comp, inv_finrank_mul_sum_trace_extendAd_comp_self,
    Matrix.smul_apply, midpointPhase_mul_mul_conjTranspose_apply, ghostBubbleNumerator_apply,
    realOuterBilin_apply, vecMulVec_apply, Function.comp_apply, Complex.real_smul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The ghost bubble of `B_F` is `κ D I_gh D^*`** (Supplement `S-lem:angular-coefficient`,
steps "Expansion" and "Traces"; `S-eq:bubble`): the lattice bubble of the fibre trace of the
vertices of first order of `Dᵀ D` is `κ D(ξ) I_gh(ξ) D(ξ)^*`, with the lattice bubble `I_gh` of
the ghost numerator (`ghostBubbleNumerator`) and `D(ξ) = diag(e^{iξ_μ/2})`
(`oneLoopBubbleNumerator_bareGhostSymbols`).  The conjugation by `D(ξ)` is invertible
(`midpointPhaseConj`), so that no integrability is needed and the identity holds at every `ξ`
(`latticeBubble_eq_map_equiv`). -/
theorem latticeBubble_oneLoopBubbleNumerator_bareGhostSymbols (ξ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubble (oneLoopBubbleNumerator (bareGhostSymbols hG).s₁ (bareGhostSymbols hG).s₁') ξ =
      killingConstant hG •
        (midpointPhase ξ * latticeBubble ghostBubbleNumerator ξ * (midpointPhase ξ)ᴴ) := by
  rw [show oneLoopBubbleNumerator (bareGhostSymbols hG).s₁ (bareGhostSymbols hG).s₁' =
      fun ℓ ξ ↦ killingConstant hG • midpointPhaseConj ξ (ghostBubbleNumerator ℓ ξ) from
    funext₂ (oneLoopBubbleNumerator_bareGhostSymbols hG), latticeBubble_smul]
  exact congrArg _ (latticeBubble_eq_map_equiv ((midpointPhaseConj ξ).restrictScalars ℝ)
    fun _ ↦ rfl)

end Bubble

end CoreLean.WilsonLoop
