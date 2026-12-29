module

public import CoreLean.WilsonLoop.Core.FeynmanVertexSymbols
public import CoreLean.WilsonLoop.Core.OneLoopTadpoleBubble
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.SignedPerm

/-!
# The lattice symmetries of the one-loop integrals

The signed permutations `R = (σ, ε)` of the axes (`SignedPerm`, acting on the momenta by
`(R ξ)_{σ μ} = ε_μ ξ_μ`) are symmetries of the Brillouin zone `[-π, π]^ι` and of the lattice
Laplacian `s(ℓ) = Σ_μ 4 sin²(ℓ_μ/2)`.  The one-loop integrals are therefore covariant: if the
numerator is, `N(R ℓ, R ξ) = Φ(N'(ℓ, ξ))` for all `ℓ` with `Φ` a continuous linear equivalence,
then `I_N(R ξ) = Φ(I_{N'}(ξ))`, for the bubbles and the tadpoles alike.  The vertex symbols of
`S-eq:vertex-symbols` are covariant, `W(R ℓ, R ξ)_{σρ, στ} = ε_ρ ε_τ R W(ℓ, ξ)_{ρτ}`, and their
numerators `N = Σ W ⊗ W` transform by the conjugation `A ↦ P_R A P_Rᵀ` with the signed
permutation matrix `P_R` (`SignedPerm.conjMatrix`).  This is the covariance
`Ψ(R ξ) = R Ψ(ξ) R⁻¹` of the source (Supplement, proof of `S-lem:second-order-vanishing`, and the
remark after `S-lem:angular-coefficient`), for the bubbles `I_v` and `I_gh` of
`S-lem:angular-coefficient`, which are in the midpoint phases.

## Main statements

* `SignedPerm.preimage_cube`, `SignedPerm.setIntegral_cube_comp`: the Brillouin zone and the
  integrals over it are invariant.
* `infiniteVolumeIntegral_signedPerm`: the covariance of an infinite-volume integral.
* `Del0_signedPerm`: the invariance of `s(ℓ)`.
* `latticeBubble_signedPerm`, `latticeTadpole_signedPerm`: the covariance of the one-loop
  integrals.
* `latticeMomentum_signedPerm`, `ghostVertexSymbol_signedPerm`, `magneticVertex_signedPerm`,
  `vectorVertexSymbol_signedPerm`: the covariance of the vertex symbols.
* `realOuterBilin_signedPerm`, `vertexNumerator_signedPerm`: the covariance of the numerators of
  covariant vertices.
* `latticeBubble_ghostBubbleNumerator_signedPerm`, `latticeBubble_vectorBubbleNumerator_signedPerm`:
  `I(R ξ) = P_R I(ξ) P_Rᵀ` for the ghost and the vector bubbles.

## References

* Supplement `S-eq:vertex-symbols`, `S-eq:bubble-integral`, the proof of
  `S-lem:second-order-vanishing`, the remark after `S-lem:angular-coefficient`.
-/

@[expose] public section

open Set MeasureTheory Matrix EuclideanSpace CoreLean.MomentumSymbols
open scoped Real Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The Brillouin zone and the infinite-volume integrals -/

section InfiniteVolume

variable {ι : Type*} [Fintype ι]

/-- **The Brillouin zone is invariant under the signed permutations**:
`R⁻¹ [-a, a]^ι = [-a, a]^ι`. -/
theorem _root_.SignedPerm.preimage_cube (R : SignedPerm ι) (a : ℝ) :
    R.linearIsometryEquiv 2 ℝ ℝ ⁻¹' EuclideanSpace.cube ι a = EuclideanSpace.cube ι a := by
  ext x
  simp only [mem_preimage, mem_cube]
  rw [← R.perm.forall_congr_right]
  refine forall_congr' fun i ↦ ?_
  rcases Int.units_eq_one_or (R.sign i) with h | h <;> simp [h]

/-- **The integrals over the Brillouin zone are invariant under the signed permutations**:
`∫_{[-a, a]^ι} g(R q) dq = ∫_{[-a, a]^ι} g(q) dq`. -/
theorem _root_.SignedPerm.setIntegral_cube_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : SignedPerm ι) (a : ℝ) (g : EuclideanSpace ℝ ι → E) :
    ∫ q in EuclideanSpace.cube ι a, g (R.linearIsometryEquiv 2 ℝ ℝ q) =
      ∫ q in EuclideanSpace.cube ι a, g q := by
  have h := (R.linearIsometryEquiv 2 ℝ ℝ).measurePreserving.setIntegral_preimage_emb
    (R.linearIsometryEquiv 2 ℝ ℝ).toHomeomorph.measurableEmbedding g (EuclideanSpace.cube ι a)
  rwa [R.preimage_cube] at h

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The covariance of an infinite-volume integral**: if `M(R q, R p) = Φ(N(q, p))` for all `q`,
with `Φ` a continuous linear equivalence, then `∫ M(·, R p) = Φ(∫ N(·, p))`, by the substitution
`q ↦ R q` on the Brillouin zone. -/
theorem infiniteVolumeIntegral_signedPerm (R : SignedPerm ι) (Φ : E ≃L[ℝ] F)
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}
    {N : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} {p : EuclideanSpace ℝ ι}
    (h : ∀ q, M (R.linearIsometryEquiv 2 ℝ ℝ q) (R.linearIsometryEquiv 2 ℝ ℝ p) = Φ (N q p)) :
    infiniteVolumeIntegral M (R.linearIsometryEquiv 2 ℝ ℝ p) =
      Φ (infiniteVolumeIntegral N p) := by
  rw [infiniteVolumeIntegral, infiniteVolumeIntegral, map_smul, ← Φ.integral_comp_comm,
    ← R.setIntegral_cube_comp]
  simp only [h]

end InfiniteVolume

/-! ### The one-loop integrals -/

section OneLoop

/-- **The lattice Laplacian is invariant under the signed permutations**: `s(R ℓ) = s(ℓ)`. -/
theorem Del0_signedPerm (R : SignedPerm (Fin 4)) (ℓ : EuclideanSpace ℝ (Fin 4)) :
    Del0 (R.linearIsometryEquiv 2 ℝ ℝ ℓ).ofLp = Del0 ℓ.ofLp := by
  simp only [Del0_eq_sum_cos]
  rw [← Equiv.sum_comp R.perm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Int.units_eq_one_or (R.sign i) with h | h <;>
    simp [SignedPerm.linearIsometryEquiv_apply_perm, h]

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] (R : SignedPerm (Fin 4)) (Φ : V ≃L[ℝ] V')
  {N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}
  {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V'} {ξ : EuclideanSpace ℝ (Fin 4)}

/-- **The covariance of a lattice bubble**: if `M(R ℓ, R ξ) = Φ(N(ℓ, ξ))` for all `ℓ`, then
`I_M(R ξ) = Φ(I_N(ξ))`. -/
theorem latticeBubble_signedPerm
    (h : ∀ ℓ, M (R.linearIsometryEquiv 2 ℝ ℝ ℓ) (R.linearIsometryEquiv 2 ℝ ℝ ξ) = Φ (N ℓ ξ)) :
    latticeBubble M (R.linearIsometryEquiv 2 ℝ ℝ ξ) = Φ (latticeBubble N ξ) :=
  infiniteVolumeIntegral_signedPerm R Φ fun ℓ ↦ by
    rw [latticeBubbleIntegrand, latticeBubbleIntegrand, h, ← map_add, Del0_signedPerm,
      Del0_signedPerm, map_smul]

/-- **The covariance of a lattice tadpole**: if `M(R ℓ, R ξ) = Φ(N(ℓ, ξ))` for all `ℓ`, then
`T_M(R ξ) = Φ(T_N(ξ))`. -/
theorem latticeTadpole_signedPerm
    (h : ∀ ℓ, M (R.linearIsometryEquiv 2 ℝ ℝ ℓ) (R.linearIsometryEquiv 2 ℝ ℝ ξ) = Φ (N ℓ ξ)) :
    latticeTadpole M (R.linearIsometryEquiv 2 ℝ ℝ ξ) = Φ (latticeTadpole N ξ) :=
  infiniteVolumeIntegral_signedPerm R Φ fun ℓ ↦ by
    rw [latticeTadpoleIntegrand, latticeTadpoleIntegrand, h, Del0_signedPerm, map_smul]

end OneLoop

/-! ### The vertex symbols and their numerators -/

section Vertices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : SignedPerm ι)

/-- `cos(ε x / 2) = cos(x / 2)` for a sign `ε`. -/
private theorem cos_zsmul_div_two (u : ℤˣ) (x : ℝ) :
    Real.cos ((u : ℤ) • x / 2) = Real.cos (x / 2) := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, neg_div]

omit [DecidableEq ι] in
/-- **The lattice momentum is covariant**: `p̂(R p) = R p̂(p)`, the sine being odd. -/
theorem latticeMomentum_signedPerm (p : EuclideanSpace ℝ ι) :
    latticeMomentum (R.linearIsometryEquiv 2 ℝ ℝ p) =
      R.linearIsometryEquiv 2 ℝ ℝ (latticeMomentum p) := by
  ext j
  simp only [latticeMomentum_apply, SignedPerm.linearIsometryEquiv_apply]
  rcases Int.units_eq_one_or (R.sign (R.perm.symm j)) with h | h <;> simp [h, neg_div]

omit [DecidableEq ι] in
/-- **The ghost vertex is covariant**: `W(R ℓ, R ξ) = R W(ℓ, ξ)`. -/
theorem ghostVertexSymbol_signedPerm (ℓ ξ : EuclideanSpace ℝ ι) :
    ghostVertexSymbol (R.linearIsometryEquiv 2 ℝ ℝ ℓ) (R.linearIsometryEquiv 2 ℝ ℝ ξ) =
      R.linearIsometryEquiv 2 ℝ ℝ (ghostVertexSymbol ℓ ξ) := by
  rw [ghostVertexSymbol, ← map_smul, ← map_add, latticeMomentum_signedPerm, ghostVertexSymbol]

/-- **The magnetic vertex is covariant**: `m_{σρ, στ}(R x) = ε_ρ ε_τ R m_{ρτ}(x)`. -/
theorem magneticVertex_signedPerm (ρ τ : ι) (x : EuclideanSpace ℝ ι) :
    magneticVertex (R.perm ρ) (R.perm τ) (R.linearIsometryEquiv 2 ℝ ℝ x) =
      ((R.sign ρ * R.sign τ : ℤˣ) : ℤ) • R.linearIsometryEquiv 2 ℝ ℝ (magneticVertex ρ τ x) := by
  -- coordinatewise, an identity of real numbers with the signs `±1`
  ext j
  simp only [magneticVertex_apply, map_sub, map_smul, EuclideanSpace.single,
    SignedPerm.linearIsometryEquiv_single, PiLp.sub_apply, PiLp.smul_apply,
    SignedPerm.linearIsometryEquiv_apply_perm, PiLp.single_apply, Units.val_mul, zsmul_eq_mul,
    smul_eq_mul, Int.cast_mul]
  rcases Int.units_eq_one_or (R.sign ρ) with h | h <;>
    rcases Int.units_eq_one_or (R.sign τ) with h' | h' <;>
    simp only [h, h', Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] <;>
    split_ifs <;> ring

/-- **The vector vertex is covariant**: `W(R ℓ, R ξ)_{σρ, στ} = ε_ρ ε_τ R W(ℓ, ξ)_{ρτ}`. -/
theorem vectorVertexSymbol_signedPerm (ℓ ξ : EuclideanSpace ℝ ι) (ρ τ : ι) :
    vectorVertexSymbol (R.linearIsometryEquiv 2 ℝ ℝ ℓ) (R.linearIsometryEquiv 2 ℝ ℝ ξ) (R.perm ρ)
        (R.perm τ) =
      ((R.sign ρ * R.sign τ : ℤˣ) : ℤ) •
        R.linearIsometryEquiv 2 ℝ ℝ (vectorVertexSymbol ℓ ξ ρ τ) := by
  rw [vectorVertexSymbol, vectorVertexSymbol, ← map_add, latticeMomentum_signedPerm,
    magneticVertex_signedPerm, ghostVertexSymbol_signedPerm]
  simp only [SignedPerm.linearIsometryEquiv_apply_perm, cos_zsmul_div_two,
    R.perm.injective.eq_iff]
  by_cases h : ρ = τ
  · subst h
    simp [Int.units_mul_self]
  · simp only [h, ↓reduceIte, zero_add, map_smul]
    exact smul_comm _ _ _

/-- **The outer product is covariant**: `(R x)(R y)ᵀ = P_R (x yᵀ) P_Rᵀ`. -/
theorem realOuterBilin_signedPerm (x y : EuclideanSpace ℝ ι) :
    realOuterBilin ι (R.linearIsometryEquiv 2 ℝ ℝ x) (R.linearIsometryEquiv 2 ℝ ℝ y) =
      R.conjMatrix (realOuterBilin ι x y) := by
  have h (z : EuclideanSpace ℝ ι) : Complex.ofReal ∘ (R.linearIsometryEquiv 2 ℝ ℝ z).ofLp =
      R.toMatrix *ᵥ (Complex.ofReal ∘ z.ofLp) := by
    ext j
    simp [SignedPerm.toMatrix_mulVec, SignedPerm.linearIsometryEquiv_apply]
  rw [realOuterBilin_apply, realOuterBilin_apply, SignedPerm.conjMatrix_apply, mul_vecMulVec,
    vecMulVec_mul, vecMul_transpose, h, h]

/-- **The numerator of a covariant vertex is covariant**: if the vertex `W` is covariant,
`W(R ℓ, R ξ)_{e ρ, e τ} = c_{ρτ} R W(ℓ, ξ)_{ρτ}` with a bijection `e` of the indices and signs
`c_{ρτ} = c_{τρ}`, then `N(R ℓ, R ξ) = P_R N(ℓ, ξ) P_Rᵀ`. -/
theorem vertexNumerator_signedPerm {n : Type*} [Fintype n]
    {W : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → n → n → EuclideanSpace ℝ ι} (e : n ≃ n)
    (c : n → n → ℤˣ) (hc : ∀ ρ τ, c τ ρ = c ρ τ)
    (hW : ∀ ℓ ξ ρ τ, W (R.linearIsometryEquiv 2 ℝ ℝ ℓ) (R.linearIsometryEquiv 2 ℝ ℝ ξ) (e ρ) (e τ) =
      (c ρ τ : ℤ) • R.linearIsometryEquiv 2 ℝ ℝ (W ℓ ξ ρ τ)) (ℓ ξ : EuclideanSpace ℝ ι) :
    vertexNumerator W (R.linearIsometryEquiv 2 ℝ ℝ ℓ) (R.linearIsometryEquiv 2 ℝ ℝ ξ) =
      R.conjMatrix (vertexNumerator W ℓ ξ) := by
  simp only [vertexNumerator, map_sum]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← map_neg, ← map_add, hW, hW]
  simp only [map_zsmul, smul_apply, smul_smul, hc, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul, realOuterBilin_signedPerm]

/-- **The ghost numerator is covariant**: `N_gh(R ℓ, R ξ) = P_R N_gh(ℓ, ξ) P_Rᵀ`. -/
theorem ghostBubbleNumerator_signedPerm (ℓ ξ : EuclideanSpace ℝ ι) :
    ghostBubbleNumerator (R.linearIsometryEquiv 2 ℝ ℝ ℓ) (R.linearIsometryEquiv 2 ℝ ℝ ξ) =
      R.conjMatrix (ghostBubbleNumerator ℓ ξ) :=
  vertexNumerator_signedPerm R (Equiv.refl Unit) 1 (fun _ _ ↦ rfl)
    (fun ℓ ξ _ _ ↦ by simp [ghostVertexSymbol_signedPerm]) ℓ ξ

/-- **The vector numerator is covariant**: `N_v(R ℓ, R ξ) = P_R N_v(ℓ, ξ) P_Rᵀ`. -/
theorem vectorBubbleNumerator_signedPerm (ℓ ξ : EuclideanSpace ℝ ι) :
    vectorBubbleNumerator (R.linearIsometryEquiv 2 ℝ ℝ ℓ) (R.linearIsometryEquiv 2 ℝ ℝ ξ) =
      R.conjMatrix (vectorBubbleNumerator ℓ ξ) :=
  vertexNumerator_signedPerm R R.perm (fun ρ τ ↦ R.sign ρ * R.sign τ) (fun _ _ ↦ mul_comm _ _)
    (vectorVertexSymbol_signedPerm R) ℓ ξ

end Vertices

/-! ### The bubbles of `S-lem:angular-coefficient` -/

section Bubbles

variable (R : SignedPerm (Fin 4)) (ξ : EuclideanSpace ℝ (Fin 4))

/-- **The ghost bubble is covariant**: `I_gh(R ξ) = P_R I_gh(ξ) P_Rᵀ`. -/
theorem latticeBubble_ghostBubbleNumerator_signedPerm :
    latticeBubble ghostBubbleNumerator (R.linearIsometryEquiv 2 ℝ ℝ ξ) =
      R.toMatrix * latticeBubble ghostBubbleNumerator ξ * R.toMatrixᵀ :=
  latticeBubble_signedPerm R ((R.conjMatrix (α := ℂ)).restrictScalars ℝ).toContinuousLinearEquiv
    fun ℓ ↦ ghostBubbleNumerator_signedPerm R ℓ ξ

/-- **The vector bubble is covariant**: `I_v(R ξ) = P_R I_v(ξ) P_Rᵀ`. -/
theorem latticeBubble_vectorBubbleNumerator_signedPerm :
    latticeBubble vectorBubbleNumerator (R.linearIsometryEquiv 2 ℝ ℝ ξ) =
      R.toMatrix * latticeBubble vectorBubbleNumerator ξ * R.toMatrixᵀ :=
  latticeBubble_signedPerm R ((R.conjMatrix (α := ℂ)).restrictScalars ℝ).toContinuousLinearEquiv
    fun ℓ ↦ vectorBubbleNumerator_signedPerm R ℓ ξ

end Bubbles

end CoreLean.WilsonLoop
