module

public import CoreLean.WilsonLoop.Core.AngularCoefficient
public import CoreLean.WilsonLoop.Core.LatticeBubble
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The numerator of the bubble of a vertex

Supplement `S-eq:bubble`: a vertex symbol `v¹(ℓ, ξ)[β] = Σ_κ ad β_κ ⊗ W_κ(ℓ, ξ)`, with `W_κ(ℓ, ξ)`
a matrix on a fibre, gives the bubble with the numerator
`tr_f[v¹(ℓ + ξ, -ξ)[b̂(-ξ)] v¹(ℓ, ξ)[b̂(ξ)]] = κ Σ_κλ N(ℓ, ξ)_κλ B_κλ`, `B_κλ = ⟨b̄_κ, b_λ⟩`.  This
file defines the matrix `N` and shows that it satisfies the hypotheses of the infrared lemma
`S-lem:infrared` when the vertex is smooth and odd: "trigonometric polynomials, even because `v¹`
is odd, and zero at `0`.  Their `N₂` is the product of the linear parts of the two vertices".

## Main definitions

* `Matrix.realOuterBilin ι`: `(x, y) ↦ x yᵀ`, with values in the complex matrices; the contraction
  `Σ_κλ N_κλ B_κλ` of a matrix-valued numerator with the form `B_κλ = ⟨b̄_κ, b_λ⟩` of a mode.
* `vertexNumerator W`: the fibre trace `N(ℓ, ξ) = Σ_ρσ W(ℓ + ξ, -ξ)_σρ W(ℓ, ξ)_ρσᵀ`.

## Main statements

* `vertexNumerator_neg_neg`: the numerator of an odd vertex is even.
* `isLatticeBubbleNumerator_vertexNumerator`: the numerator of a `C³` odd vertex symbol whose
  linear part is `L` is a numerator of the infrared lemma, with the numerator of `L` as quadratic
  part.

## Implementation notes

* **Factors.**  The trace over the Lie algebra is `Tr(ad b̂_κ(-ξ) ad b̂_λ(ξ)) = κ B_κλ`, so the
  fibre trace of `S-eq:bubble` is `κ Σ_κλ N_κλ B_κλ`, `N = vertexNumerator W`: the factor
  `κ = Tr(ad X ad Y)/⟨X, Y⟩` of the Lie algebra is taken out of the numerator.
* **Hermitian vertices.**  For the vertices of the Feynman gauge,
  `W(ℓ + ξ, -ξ)_σρ = W(ℓ, ξ)_ρσ` (`Core/FeynmanVertexSymbols.lean`), and `N` is the Gram form
  `Σ_ρσ W_ρσ W_ρσᵀ` of the vertex, real and symmetric.

## References

* Supplement `S-eq:bubble`, `S-lem:infrared`.
-/

@[expose] public section

open Filter Asymptotics Matrix
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The outer form -/

section OuterForm

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The real outer product as a bilinear map** `(x, y) ↦ x yᵀ` on `EuclideanSpace ℝ ι`, with
values in the complex matrices (`Matrix.realOuterBilin_apply`): the matrix-valued numerators of
the symbols of the polarisation, whose contraction `Σ_μν N_μν B_μν` with the form
`B_μν = ⟨b̄_μ, b_ν⟩` of a mode is the second order of the functional, are the numerators of
`Core/AngularCoefficient.lean` at this bilinear map.  The topology on the matrices is that of the
`L²` operator norm (`Matrix.Norms.L2Operator`). -/
def _root_.Matrix.realOuterBilin :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] Matrix ι ι ℂ :=
  Matrix.toEuclideanBilin (Matrix.of fun μ ν ↦ Matrix.single μ ν (1 : ℂ))

variable {ι}

theorem _root_.Matrix.realOuterBilin_apply (x y : EuclideanSpace ℝ ι) :
    realOuterBilin ι x y = vecMulVec (Complex.ofReal ∘ x.ofLp) (Complex.ofReal ∘ y.ofLp) := by
  ext μ ν
  rw [realOuterBilin, toEuclideanBilin_apply]
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and, vecMulVec_apply]

/-- The trace of the outer product is the identity matrix, `Σ_μ e_μ e_μᵀ = 1`. -/
@[simp]
theorem _root_.Matrix.bilinTrace_realOuterBilin : (realOuterBilin ι).bilinTrace = 1 := by
  simp [realOuterBilin, Matrix.trace, Matrix.sum_single_one]

/-- **The transverse form at the outer product** is the matrix `|x|² δ - x xᵀ`. -/
theorem transverseForm_realOuterBilin_apply_self (x : EuclideanSpace ℝ ι) :
    transverseForm (realOuterBilin ι) x x = ‖x‖ ^ 2 • 1 - realOuterBilin ι x x := by
  rw [transverseForm_apply_self, bilinTrace_realOuterBilin]

end OuterForm

/-! ### The numerator of a vertex -/

section Numerator

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]

/-- **The numerator of the bubble of a vertex** (Supplement `S-eq:bubble`): for a vertex symbol
`v¹(ℓ, ξ)[β] = Σ_κ ad β_κ ⊗ W_κ(ℓ, ξ)`, with `W_κ(ℓ, ξ)` a matrix on the fibre indexed by `n` and
`W ℓ ξ ρ σ = (W_κ(ℓ, ξ)_ρσ)_κ`, the matrix `N(ℓ, ξ)_κλ = tr(W_κ(ℓ + ξ, -ξ) W_λ(ℓ, ξ))`, written
`Σ_ρσ W(ℓ + ξ, -ξ)_σρ W(ℓ, ξ)_ρσᵀ`.  The fibre trace of `S-eq:bubble` is
`tr_f[v¹(ℓ + ξ, -ξ)[b̂(-ξ)] v¹(ℓ, ξ)[b̂(ξ)]] = κ Σ_κλ N(ℓ, ξ)_κλ B_κλ`, by
`Tr(ad b̂_κ(-ξ) ad b̂_λ(ξ)) = κ B_κλ`. -/
def vertexNumerator (W : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → n → n → EuclideanSpace ℝ ι)
    (ℓ ξ : EuclideanSpace ℝ ι) : Matrix ι ι ℂ :=
  ∑ ρ, ∑ σ, realOuterBilin ι (W (ℓ + ξ) (-ξ) σ ρ) (W ℓ ξ ρ σ)

/-- **The numerator of a vertex is even if the vertex is odd** (Supplement `S-eq:bubble`: "even
because `v¹` is odd"). -/
theorem vertexNumerator_neg_neg
    {W : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → n → n → EuclideanSpace ℝ ι}
    (hW : ∀ ℓ ξ ρ σ, W (-ℓ) (-ξ) ρ σ = -W ℓ ξ ρ σ) (ℓ ξ : EuclideanSpace ℝ ι) :
    vertexNumerator W (-ℓ) (-ξ) = vertexNumerator W ℓ ξ := by
  unfold vertexNumerator
  refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  have h := hW (ℓ + ξ) (-ξ) σ ρ
  rw [neg_neg, neg_add] at h
  rw [neg_neg, h, hW]
  simp only [map_neg, _root_.neg_apply, neg_neg]

/-- **The numerator of an odd vertex is a numerator of the infrared lemma** (Supplement
`S-eq:bubble`: the numerators "satisfy the hypotheses of Lemma `S-lem:infrared`: trigonometric
polynomials, even because `v¹` is odd, and zero at `0`.  Their `N₂` is the product of the linear
parts of the two vertices"): if the vertex `W` is `C³` and odd, with the linear part `L`,
`W - L = O(|(ℓ, ξ)|²)`, then its numerator is a numerator of `S-lem:infrared` whose quadratic part
`N₂` is the numerator of `L`. -/
theorem isLatticeBubbleNumerator_vertexNumerator
    {W : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → n → n → EuclideanSpace ℝ ι}
    (L : n → n → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {N₂ : BubbleNumerator (EuclideanSpace ℝ ι) (Matrix ι ι ℂ)}
    (hW : ∀ ρ σ, ContDiff ℝ 3 fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ W q.1 q.2 ρ σ)
    (hodd : ∀ ℓ ξ ρ σ, W (-ℓ) (-ξ) ρ σ = -W ℓ ξ ρ σ)
    (hL : ∀ ρ σ, (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ W q.1 q.2 ρ σ - L ρ σ q)
      =O[𝓝 0] fun q ↦ ‖q‖ ^ 2)
    (hN₂ : ∀ ℓ ξ, N₂ ℓ ξ = ∑ ρ, ∑ σ, realOuterBilin ι (L σ ρ (ℓ + ξ, -ξ)) (L ρ σ (ℓ, ξ))) :
    IsLatticeBubbleNumerator (vertexNumerator W) N₂ where
  contDiff := by
    have hφ : ContDiff ℝ 3 fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (q.1 + q.2, -q.2) :=
      by fun_prop
    refine ContDiff.sum fun ρ _ ↦ ContDiff.sum fun σ _ ↦ ?_
    exact (realOuterBilin ι).isBoundedBilinearMap.contDiff.comp
      (((hW σ ρ).comp hφ).prodMk (hW ρ σ))
  apply_neg_neg := vertexNumerator_neg_neg hodd
  isBigO_sub := by
    set φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ]
        EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
      ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) +
          ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
        (-ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    have hφ (q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : φ q = (q.1 + q.2, -q.2) := rfl
    -- the vertex and its linear part at `(ℓ + ξ, -ξ)`
    have hLφ (ρ σ) : (fun q ↦ W (q.1 + q.2) (-q.2) ρ σ - L ρ σ (φ q)) =O[𝓝 0]
        fun q ↦ ‖q‖ ^ 2 := by
      have h := (hL ρ σ).comp_tendsto (φ.continuous.tendsto' 0 0 (map_zero φ))
      refine h.trans (IsBigO.of_bound (‖φ‖ ^ 2) (.of_forall fun q ↦ ?_))
      simp only [Function.comp_apply, norm_pow, norm_norm]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (φ.le_opNorm q) 2
    have hlin (ψ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
        (fun q ↦ ψ q) =O[𝓝 0] fun q ↦ ‖q‖ :=
      .of_bound ‖ψ‖ (.of_forall fun q ↦ by simpa using ψ.le_opNorm q)
    have hsq : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖q‖ ^ 2) =O[𝓝 0]
        fun q ↦ ‖q‖ := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ ι × _) one_pos] with q hq
      rw [mem_closedBall_zero_iff] at hq
      simp only [norm_pow, norm_norm, one_mul]
      rw [sq]
      exact mul_le_of_le_one_left (norm_nonneg _) hq
    have hWφ (ρ σ : n) : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        W (q.1 + q.2) (-q.2) ρ σ) =O[𝓝 0] fun q ↦ ‖q‖ := by
      refine (((hLφ ρ σ).trans hsq).add (hlin (L ρ σ ∘L φ))).congr_left fun q ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, sub_add_cancel]
    have hrate : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖‖q‖‖ * ‖‖q‖ ^ 2‖ + ‖‖q‖ ^ 2‖ * ‖‖q‖‖) =O[𝓝 0] fun q ↦ ‖q‖ ^ 3 :=
      ((isBigO_refl _ _).const_mul_left 2).congr_left fun q ↦ by
        simp only [norm_norm, norm_pow]
        ring
    have h := IsBigO.sum (s := Finset.univ) fun ρ _ ↦ IsBigO.sum (s := Finset.univ) fun σ _ ↦
      ((realOuterBilin ι).isBigO_apply_apply_sub_apply_apply (hLφ σ ρ) (hL ρ σ) (hWφ σ ρ)
        (hlin (L ρ σ))).trans hrate
    refine h.congr_left fun q ↦ ?_
    simp only [vertexNumerator, hN₂, ← Finset.sum_sub_distrib, hφ, Finset.sum_apply]

end Numerator

end CoreLean.WilsonLoop
