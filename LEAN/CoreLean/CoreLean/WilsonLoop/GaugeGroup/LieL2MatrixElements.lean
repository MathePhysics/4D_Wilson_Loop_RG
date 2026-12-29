module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimatesDiagonal
public import CoreLean.WilsonLoop.GaugeGroup.LieL2

/-!
# Holomorphic extensions of the matrix elements of diagonal compressions

The real linear maps of `𝔤` of the Core are often compressions `proj ∘ T ∘ val` of complex linear
maps `T` of `M_N(ℂ)` (`LieSpace.compress`), and operators on the `ℓ²` functions with values in `𝔤`
are often diagonal families of them: the map `ν ↦ (L q_c ν(c))_c` of the central bonds of the unit
lattice is one (Core `lem:unit-average-bond`(i), `def:unit-average`(ii)).  The matrix element
`⟪X, compress T Y⟫` is the real part of the complex number `ntr(X^* T Y)`, which is complex
linear in `T` (`LieSpace.inner_compress`).  So if the maps `T` depend holomorphically on a complex
parameter, the matrix elements of the diagonal operator are the real parts of the holomorphic
functions `Σ_c ntr(u_c^* T_c(z) w_c)`, bounded by `N sup_c ‖T_c(z)‖ ‖u‖ ‖w‖`; this is the hypothesis
of Cauchy's estimates for the operators (`HasBoundedHolomorphicMatrixElements`).

## Main statements

* `CoreLean.GaugeGroup.LieSpace.inner_compress`: `⟪X, compress T Y⟫ = Re ntr(X^* T Y)`.
* `CoreLean.GaugeGroup.LieSpace.norm_ntr_conjTranspose_val_mul_le`: `|ntr(X^* T Y)| ≤ N ‖T‖ |X| |Y|`
  for a complex linear map `T` of `M_N(ℂ)`, with the operator norm of `M_N(ℂ)`.
* `CoreLean.GaugeGroup.LieSpace.hasBoundedHolomorphicMatrixElements_of_compress`: the matrix
  elements of a family of diagonal operators on `ℓ²(ι, 𝔤)` whose blocks along every line are, near
  `x`, the compressions of complex linear maps holomorphic and bounded on a disc have bounded
  holomorphic extensions (`HasBoundedHolomorphicMatrixElements.of_diagonal`).

## References

* Supplement `S-lem:top-taylor`(ii), proof: the operators at the complex pairs are holomorphic and
  bounded, and Cauchy's estimate bounds their coefficients.
* Core `def:group`(ii) (the scalar product `Re tr X^* Y` of `𝔤`), `lem:unit-average-bond`(i).
-/

@[expose] public section

open Metric Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The matrix elements of a compression**: `⟪X, compress T Y⟫ = Re ntr(X^* T Y)`. -/
theorem inner_compress (T : Mat →ₗ[ℝ] Mat) (X Y : LieSpace hG) :
    inner ℝ X (compress hG T Y) = (ntr ((val X)ᴴ * T (val Y))).re := by
  rw [compress_apply, inner_proj, traceForm_apply]

/-- **The bound of the complex matrix elements of a complex linear map**:
`|ntr(X^* T Y)| ≤ N ‖T‖ |X| |Y|`, `‖T‖` the operator norm for the operator norm of `M_N(ℂ)` and
`|X|`, `|Y|` the norms of `𝔤` (`norm_val_le`). -/
theorem norm_ntr_conjTranspose_val_mul_le [NeZero N] (T : Mat →L[ℂ] Mat) (X Y : LieSpace hG) :
    ‖ntr ((val X)ᴴ * T (val Y))‖ ≤ N * ‖T‖ * ‖X‖ * ‖Y‖ := by
  have hN : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  calc ‖ntr ((val X)ᴴ * T (val Y))‖ ≤ ‖(val X)ᴴ * T (val Y)‖ :=
        (norm_ntr_le_hs (NeZero.pos N) _).trans (hs_le_opNorm (NeZero.pos N) _)
    _ ≤ ‖val X‖ * (‖T‖ * ‖val Y‖) := by
        rw [← l2_opNorm_conjTranspose (val X)]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
    _ ≤ (Real.sqrt N * ‖X‖) * (‖T‖ * (Real.sqrt N * ‖Y‖)) := by
        gcongr
        exacts [norm_val_le X, norm_val_le Y]
    _ = Real.sqrt N ^ 2 * ‖T‖ * ‖X‖ * ‖Y‖ := by ring
    _ = N * ‖T‖ * ‖X‖ * ‖Y‖ := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]

variable [NeZero N] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]
  {f : X → L2 hG ι →L[ℝ] L2 hG ι} {x : X} {ρ M : ℝ}

/-- **The matrix elements of diagonal compressions of bounded holomorphic maps extend
holomorphically**: let `f` be a family of operators on the `ℓ²` functions on `ι` with values in
`𝔤`.  If along every line `t ↦ x + t • v`, `‖v‖ ≤ 1`, there are complex linear maps `T_i(z)` of
`M_N(ℂ)`, `i ∈ ι`, complex differentiable in `z` and of norm at most `M` on the disc of radius `ρ`
about `0`, such that at the real `t` near `0` the operator `f (x + t • v)` acts at every `i` as the
compression of `T_i(t)` (`LieSpace.compress`), then the matrix elements of `f` extend
holomorphically to the disc with the bound `N M`: the blocks extend to `ntr(u^* T_i(z) w)`
(`inner_compress`, `norm_ntr_conjTranspose_val_mul_le`,
`HasBoundedHolomorphicMatrixElements.of_diagonal`). -/
theorem hasBoundedHolomorphicMatrixElements_of_compress (hM : 0 ≤ M)
    (h : ∀ v : X, ‖v‖ ≤ 1 → ∃ T : ι → ℂ → Mat →L[ℂ] Mat,
      (∀ i, DifferentiableOn ℂ (T i) (ball 0 ρ)) ∧ (∀ i, ∀ z ∈ ball (0 : ℂ) ρ, ‖T i z‖ ≤ M) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ w i, (f (x + t • v) w).ofLp i =
        compress hG ((T i t : Mat →ₗ[ℂ] Mat).restrictScalars ℝ) (w.ofLp i)) :
    HasBoundedHolomorphicMatrixElements f x ρ (N * M) := by
  refine HasBoundedHolomorphicMatrixElements.of_diagonal (by positivity) fun v hv ↦ ?_
  obtain ⟨T, hT, hTM, hf⟩ := h v hv
  refine ⟨fun i z u w ↦ ntr ((val u)ᴴ * T i z (val w)), fun i u w ↦ ?_,
    fun i z hz u w ↦ ?_, ?_⟩
  · -- complex differentiable: a complex linear function of the map `T_i(z)`
    have hl : Differentiable ℂ fun Z : Mat ↦ ntr ((val u)ᴴ * Z) := by
      simp only [ntr]
      exact (differentiable_const _).mul
        ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.differentiable.comp
          ((differentiable_const _).mul differentiable_id))
    exact hl.comp_differentiableOn ((hT i).clm_apply (differentiableOn_const _))
  · refine (norm_ntr_conjTranspose_val_mul_le _ _ _).trans ?_
    gcongr
    exact hTM i z hz
  · filter_upwards [hf] with t ht w i u
    rw [ht w i, inner_compress]
    rfl

end CoreLean.GaugeGroup.LieSpace
