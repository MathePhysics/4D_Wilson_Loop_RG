module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Bases

/-!
# Orthonormal families in separable spaces, and Parseval's identity in `ℝ≥0∞`

* `Orthonormal.countable`: an orthonormal family in a separable inner product space is indexed by
  a countable type; in particular every Hilbert basis of a separable Hilbert space is countable.
* `HilbertBasis.tsum_enorm_inner_sq`: Parseval's identity `∑ᵢ ‖⟪bᵢ, x⟫‖² = ‖x‖²`, as an
  equality in `ℝ≥0∞`, the form in which it meets integrals of nonnegative functions.

Mathlib candidates for `Mathlib/Analysis/InnerProductSpace/Orthonormal.lean` and
`Mathlib/Analysis/InnerProductSpace/l2Space.lean`.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **An orthonormal family in a separable inner product space is countable**: two distinct
vectors of the family are `√2` apart, so the balls of radius `1/2` about them are disjoint. -/
theorem Orthonormal.countable [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal 𝕜 v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have h : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq 𝕜, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v i - v j)]

/-- **Parseval's identity in `ℝ≥0∞`**: `∑ᵢ ‖⟪bᵢ, x⟫‖² = ‖x‖²` for a Hilbert basis `(bᵢ)`. -/
theorem HilbertBasis.tsum_enorm_inner_sq [CompleteSpace E] (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i, ‖⟪b i, x⟫_𝕜‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply,
    LinearIsometryEquiv.norm_map] at h
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable, h.tsum_eq]
