module

public import CoreLean.LocalInverse

@[expose] public section

/-! # `lem:block-inverse-walks`, (P4): a kernel on a subspace, extended to the whole space

The chart of `block_extension` gives the scaled kernel `𝒯₀` of the block form on the `𝔤^c`-valued values (`lieCE`); the
shifted operator `Y + m a²(1 − π)` acts on all matrix values. For a subspace `W` of a finite-dimensional Hilbert space
`V`, a kernel `K` on `W` is extended by `0` on `Wᗮ` (`embK`: `ι_W K[c, c'] P_W`), and `m` times the projection onto `Wᗮ`
is put on the diagonal (`compK`). Then:

* `kerApply_embK`, `kerApply_compK`: the operators act through `P_W` and `P_{Wᗮ}` pointwise;
* `opBound_embK`, `conjKer_embK`, `embK_sub`: norm bounds and the conjugation by `e^{θρ}` pass to the extension;
* `coercive_embK`: `Re⟨μ, (K̂ + m P_{Wᗮ})μ⟩ ≥ γ‖μ‖²` if `K` is coercive with `γ ≤ m` (Pythagoras for `P_W`);
* `decay_embK`: `‖(K̂ + m P_{Wᗮ})[c, c']‖ ≤ (κ + m)e^{-δd(c, c')}` if `‖K[c, c']‖ ≤ κe^{-δd(c, c')}` and `d(c, c) = 0`. -/

open scoped InnerProductSpace

noncomputable section

namespace CoreLean
namespace KernelEmbed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (W : Submodule ℂ V)

/-- **The extension by `0` on `Wᗮ`** of a kernel on `W`: `ι_W K[c, c'] P_W`. -/
def embK (K : ι → ι → (W →L[ℂ] W)) : ι → ι → (V →L[ℂ] V) :=
  fun c c' => W.subtypeL ∘L (K c c' ∘L W.orthogonalProjectionOnto)

/-- **`m` times the projection onto `Wᗮ`** on the diagonal. -/
def compK (m : ℝ) : ι → ι → (V →L[ℂ] V) :=
  fun c c' => if c = c' then ((m : ℝ) : ℂ) • Wᗮ.starProjection else 0

/-- The pointwise projection onto `W`. -/
def prL (μ : L2 ι V) : L2 ι W := WithLp.toLp 2 fun c => W.orthogonalProjectionOnto (μ.ofLp c)

lemma prL_apply (μ : L2 ι V) (c : ι) : (prL W μ).ofLp c = W.orthogonalProjectionOnto (μ.ofLp c) := rfl

lemma embK_apply (K : ι → ι → (W →L[ℂ] W)) (c c' : ι) (v : V) :
    embK W K c c' v = (K c c' (W.orthogonalProjectionOnto v) : V) := rfl

lemma kerApply_embK (K : ι → ι → (W →L[ℂ] W)) (μ : L2 ι V) (c : ι) :
    (kerApply (embK W K) μ).ofLp c = ((kerApply K (prL W μ)).ofLp c : V) := by
  rw [kerApply_apply, kerApply_apply, Submodule.coe_sum]
  rfl

lemma kerApply_compK (m : ℝ) (μ : L2 ι V) (c : ι) :
    (kerApply (compK (ι := ι) W m) μ).ofLp c = ((m : ℝ) : ℂ) • Wᗮ.starProjection (μ.ofLp c) := by
  rw [kerApply_apply, Finset.sum_eq_single c]
  · simp [compK]
  · intro c' _ hc'
    simp [compK, Ne.symm hc']
  · intro h
    exact absurd (Finset.mem_univ c) h

lemma norm_prL_le (μ : L2 ι V) : ‖prL W μ‖ ≤ ‖μ‖ := by
  have h : ‖prL W μ‖ ^ 2 ≤ ‖μ‖ ^ 2 := by
    rw [norm_sq_L2, norm_sq_L2]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [prL_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (W.norm_orthogonalProjectionOnto_apply_le _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The norm of the extended operator applied to `μ` is that of `K` applied to `P_Wμ`. -/
lemma norm_kerApply_embK (K : ι → ι → (W →L[ℂ] W)) (μ : L2 ι V) :
    ‖kerApply (embK W K) μ‖ = ‖kerApply K (prL W μ)‖ := by
  have h : ‖kerApply (embK W K) μ‖ ^ 2 = ‖kerApply K (prL W μ)‖ ^ 2 := by
    rw [norm_sq_L2, norm_sq_L2]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [kerApply_embK, Submodule.norm_coe]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- **Norm bounds pass to the extension.** -/
lemma opBound_embK {K : ι → ι → (W →L[ℂ] W)} {M : ℝ} (hM : 0 ≤ M) (hK : OpBound K M) :
    OpBound (embK W K) M := fun μ => by
  rw [norm_kerApply_embK]
  exact (hK _).trans (mul_le_mul_of_nonneg_left (norm_prL_le W μ) hM)

/-- **The conjugation by `e^{θρ}` commutes with the extension.** -/
lemma conjKer_embK (θ : ℝ) (ρ : ι → ℝ) (K : ι → ι → (W →L[ℂ] W)) :
    conjKer θ ρ (embK W K) = embK W (conjKer θ ρ K) := by
  funext c c'
  ext1 v
  simp only [conjKer, embK, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.coe_smul]

lemma embK_sub (K K' : ι → ι → (W →L[ℂ] W)) : embK W (K - K') = embK W K - embK W K' := by
  funext c c'
  ext1 v
  simp only [embK, Pi.sub_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.coe_sub]

lemma norm_embK_le (K : ι → ι → (W →L[ℂ] W)) (c c' : ι) : ‖embK W K c c'‖ ≤ ‖K c c'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (K c c')) fun v => ?_
  rw [embK_apply, Submodule.norm_coe]
  exact ((K c c').le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (W.norm_orthogonalProjectionOnto_apply_le v) (norm_nonneg _))

lemma norm_compK_le {m : ℝ} (hm : 0 ≤ m) (c c' : ι) : ‖compK W m c c'‖ ≤ m := by
  unfold compK
  split_ifs
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hm]
    exact mul_le_of_le_one_right hm (Submodule.starProjection_norm_le _)
  · rw [norm_zero]; exact hm

/-- `⟨v, P_{Wᗮ}v⟩ = ‖P_{Wᗮ}v‖²`. -/
lemma inner_starProjection_orth (v : V) :
    (inner ℂ v (Wᗮ.starProjection v) : ℂ) = ((‖Wᗮ.starProjection v‖ ^ 2 : ℝ) : ℂ) := by
  have h0 := Wᗮ.starProjection_inner_eq_zero v (Wᗮ.starProjection v) (Wᗮ.starProjection_apply_mem v)
  have e : (inner ℂ v (Wᗮ.starProjection v) : ℂ) =
      inner ℂ (v - Wᗮ.starProjection v) (Wᗮ.starProjection v) +
        inner ℂ (Wᗮ.starProjection v) (Wᗮ.starProjection v) := by
    rw [← inner_add_left, sub_add_cancel]
  rw [e, h0, zero_add, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **The coercivity of the extension**: if `Re⟨ν, Kν⟩ ≥ γ‖ν‖²` on `W` and `0 ≤ γ ≤ m`, then
`Re⟨μ, (K̂ + m P_{Wᗮ})μ⟩ ≥ γ‖μ‖²` on `V`. -/
theorem coercive_embK {K : ι → ι → (W →L[ℂ] W)} {γ m : ℝ} (hγ : 0 ≤ γ) (hγm : γ ≤ m)
    (hK : ∀ ν : L2 ι W, γ * ‖ν‖ ^ 2 ≤ RCLike.re (inner ℂ ν (kerApply K ν))) (μ : L2 ι V) :
    γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (embK W K + compK W m) μ)) := by
  -- the two parts of the scalar product
  have hsplit : (inner ℂ μ (kerApply (embK W K + compK W m) μ) : ℂ) =
      inner ℂ (prL W μ) (kerApply K (prL W μ)) +
        ((m * ∑ c, ‖Wᗮ.starProjection (μ.ofLp c)‖ ^ 2 : ℝ) : ℂ) := by
    rw [kerApply_add, inner_add_right, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [kerApply_embK, prL_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    · rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [kerApply_compK, inner_smul_right, inner_starProjection_orth]
  -- Pythagoras
  have hpy : ‖μ‖ ^ 2 = ‖prL W μ‖ ^ 2 + ∑ c, ‖Wᗮ.starProjection (μ.ofLp c)‖ ^ 2 := by
    rw [norm_sq_L2, norm_sq_L2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [prL_apply, W.norm_sq_eq_add_norm_sq_projection (μ.ofLp c)]
    rfl
  have hre : RCLike.re (inner ℂ μ (kerApply (embK W K + compK W m) μ)) =
      RCLike.re (inner ℂ (prL W μ) (kerApply K (prL W μ))) +
        m * ∑ c, ‖Wᗮ.starProjection (μ.ofLp c)‖ ^ 2 := by
    rw [hsplit, map_add]
    congr 1
  rw [hre, hpy, mul_add]
  have hs : 0 ≤ ∑ c, ‖Wᗮ.starProjection (μ.ofLp c)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := hK (prL W μ)
  have h2 := mul_le_mul_of_nonneg_right hγm hs
  linarith

/-- **The decay of the extension**: `‖(K̂ + m P_{Wᗮ})[c, c']‖ ≤ (κ + m)e^{-δd(c, c')}`. -/
theorem decay_embK {K : ι → ι → (W →L[ℂ] W)} {κ m δ : ℝ} (d : ι → ι → ℝ) (hd : ∀ c, d c c = 0) (hm : 0 ≤ m)
    (hK : ∀ c c', ‖K c c'‖ ≤ κ * Real.exp (-(δ * d c c'))) (c c' : ι) :
    ‖(embK W K + compK W m : ι → ι → (V →L[ℂ] V)) c c'‖ ≤ (κ + m) * Real.exp (-(δ * d c c')) := by
  rw [Pi.add_apply, Pi.add_apply]
  by_cases h : c = c'
  · subst h
    rw [hd, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have h1 := (norm_embK_le W K c c).trans (hK c c)
    rw [hd, mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    exact (norm_add_le _ _).trans (add_le_add h1 (norm_compK_le W hm c c))
  · have h0 : compK W m c c' = 0 := by simp [compK, h]
    rw [h0, add_zero]
    have hm' : 0 ≤ m * Real.exp (-(δ * d c c')) := mul_nonneg hm (Real.exp_pos _).le
    exact ((norm_embK_le W K c c').trans (hK c c')).trans (by nlinarith)

end KernelEmbed
end CoreLean

end
