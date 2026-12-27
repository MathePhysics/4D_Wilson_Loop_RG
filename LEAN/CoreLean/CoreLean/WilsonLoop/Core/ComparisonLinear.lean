module

public import CoreLean.WilsonLoop.Core.BlockPoint
public import CoreLean.WilsonLoop.Core.ComparisonAverages
public import CoreLean.WilsonLoop.Core.ComparisonNumbers
public import CoreLean.WilsonLoop.Core.PlaquetteActionExpansion
public import CoreLean.WilsonLoop.Core.WeightedActionGradient

/-!
# The linearised move of the comparison of two minimisers

For the family of moves `φ(B)` of `prop:comparison`(ii), (iii) on a support, the first order
`K = Dφ(0)[b]` at rows `b` of `𝔤^c` is bounded by the right side of `eq:comparison` at `b`, without
a restriction on the size of `b`; it takes its values in `𝔤` for rows of `𝔤`; and its linearised
averages vanish where `b` vanishes (`Core/ComparisonAverages.lean`).

## Main statements

* `CoreLean.fderiv_apply_mem_of_isClosed`: the derivative of `φ`, `φ(0) = 0`, in the direction `b`
  lies in every closed set which contains `t⁻¹φ(tb)` for small `t > 0`.
* `CoreLean.RetainedVariational.IsSupportedComparisonOn.fderiv_mem_lie`,
  `….fderiv_size_le`: the values and the bound of the first order of the moves.
* `CoreLean.WilsonLoop.IsPlaquetteFormBound.of_norm_add_le`,
  `CoreLean.RetainedVariational.isPlaquetteFormBound_of_size_le`,
  `….IsSupportedComparisonOn.isPlaquetteFormBound_fderiv`: the bounds at a plaquette.

## References

* Core, `prop:comparison`(ii), `eq:comparison`, `prop:wilson-local-complex`, Step A.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-- **The derivative as a limit in a closed set**: if `φ(0) = 0` and the quotients `t⁻¹φ(tb)` lie in
a closed set for the small numbers `t > 0`, so does the derivative of `φ` at `0` in the direction
`b`. -/
theorem fderiv_apply_mem_of_isClosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : E → F} (hφ : DifferentiableAt ℂ φ 0)
    (h0 : φ 0 = 0) {C : Set F} (hC : IsClosed C) {b : E}
    (hb : ∀ᶠ t : ℝ in 𝓝[>] 0, (t⁻¹ : ℂ) • φ ((t : ℂ) • b) ∈ C) : fderiv ℂ φ 0 b ∈ C := by
  have h1 : HasDerivAt (fun t : ℂ ↦ φ (t • b)) (fderiv ℂ φ 0 b) 0 := by
    have h2 : HasDerivAt (fun t : ℂ ↦ t • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const b
    exact HasFDerivAt.comp_hasDerivAt (l := φ) (l' := fderiv ℂ φ 0) (0 : ℂ)
      (by rw [zero_smul]; exact hφ.hasFDerivAt) h2
  have h3 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left
      nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.2 (ne_of_gt ht)⟩
  refine hC.mem_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 h1).comp h3) ?_
  filter_upwards [hb] with t ht
  simpa [h0] using ht

/-- **The bounds of a form at a plaquette from its size at the base point**: the first two terms of
`eq:comparison` at `x`, `a‖A(x)‖ + a²‖(∇_U A)(x)‖`, bound the values of the form at the bonds of the
plaquettes based at `x`, and its differences there. -/
theorem WilsonLoop.IsPlaquetteFormBound.of_norm_add_le {N n : ℕ} [NeZero n] {G : GaugeGroup N}
    {U : Config N n} (hU : LatticeKappa.IsGField G U) {A : Form1 N n} {x : Site n} {η a d : ℝ}
    (hη : 0 < η) (ha : η ≤ a) (hA : a * ‖fun i ↦ A i x‖ +
      a ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦ Dfw (η : ℂ) U i.1 (A i.2) x‖ ≤ d) (μ ν : Fin 4) :
    IsPlaquetteFormBound U A η a d μ ν x := by
  have ha₀ := hη.trans_le ha
  have hv (i : Fin 4) : a * ‖A i x‖ ≤ a * ‖fun i ↦ A i x‖ :=
    mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ A i x) i) ha₀.le
  have hd (k i : Fin 4) : a ^ 2 * ‖Dfw (η : ℂ) U k (A i) x‖ ≤
      a ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦ Dfw (η : ℂ) U i.1 (A i.2) x‖ :=
    mul_le_mul_of_nonneg_left (norm_le_pi_norm
      (fun i : Fin 4 × Fin 4 ↦ Dfw (η : ℂ) U i.1 (A i.2) x) (k, i)) (sq_nonneg _)
  have hp : 0 ≤ a * ‖fun i ↦ A i x‖ := by positivity
  have hq : 0 ≤ a ^ 2 * ‖fun i : Fin 4 × Fin 4 ↦ Dfw (η : ℂ) U i.1 (A i.2) x‖ := by positivity
  have hs (k i : Fin 4) := (mul_norm_apply_add_unit_le hU A k i x hη ha).trans
    (add_le_add (hv i) (hd k i))
  exact ⟨(hv μ).trans (by linarith), (hs μ ν).trans hA, (hs ν μ).trans hA,
    (hv ν).trans (by linarith), (hd μ ν).trans (by linarith), (hd ν μ).trans (by linarith)⟩

namespace RetainedVariational

open Lattices SequenceIndex SequenceAverages PairConcrete WilsonLoop WalkLocal
  SmallFieldBlocks WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {W : Set (Site (SequenceAverages.N0 S))} {Ω : Set (Tor (ellT S.L S.mT))}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₀ : Config N (SequenceAverages.N0 S)}
  {Q : ComparisonConstants}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {w : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 S) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- The small multiples of rows of `𝔤^c` lie in the polydisc. -/
theorem eventually_smul_mem_rowPolydiscC {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r)
    {b : ι → Matrix (Fin N) (Fin N) ℂ} (hG : G.LieInput) (hb : ∀ c, b c ∈ G.lieC) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) • b ∈ rowPolydiscC G ι r := by
  have h1 : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) • b‖) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ ‖(t : ℂ) • b‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [h1.eventually_le_const hr] with t ht
  exact ⟨fun c ↦ (G.lieCSubmodule hG).smul_mem _ (hb c), ht⟩

omit [NeZero N] in
/-- The bounds of a form at a plaquette in the units of `eq:comparison`, from its size at the base
point: `IsPlaquetteFormBound.of_norm_add_le` in the unit of the layer. -/
theorem isPlaquetteFormBound_of_size_le (hU : LatticeKappa.IsGField G U₀)
    {A : Form1 N (SequenceAverages.N0 S)} {x : Site (SequenceAverages.N0 S)} {d : ℝ}
    (hA : sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ A i x‖ +
      sp S.L S.k (S.toDomSeq.sc x) ^ 2 * ‖fun i ↦ retainedBackgroundGradient U₀ A i x‖ ≤ d)
    (μ ν : Fin 4) :
    IsPlaquetteFormBound U₀ A (a0 S) (sp S.L S.k (S.toDomSeq.sc x)) d μ ν x :=
  .of_norm_add_le hU (a0_pos S)
    ((a0_le_vectorBlockSpacing S x).trans_eq (vectorBlockSpacing_eq_sp S x)) hA μ ν

namespace IsSupportedComparisonOn

/-- **The first order of the moves is real** (Core, `prop:comparison`(iii)): for rows of `𝔤`,
`Dφ(0)[b]` takes its values in `𝔤`. -/
theorem fderiv_mem_lie (h : IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w)
    (hGc : IsClosed G.mats) {b : LBond S → Matrix (Fin N) (Fin N) ℂ} (hb : ∀ c, b c ∈ G.lie)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : fderiv ℂ φ 0 b μ x ∈ G.lie := by
  have h0 := h.analyticOnNhd 0 (zero_mem_rowPolydiscC Q.ρ_pos.le)
  have hC : IsClosed {A : Form1 N (SequenceAverages.N0 S) | A μ x ∈ G.lie} :=
    (G.isClosed_lie hGc).preimage (by fun_prop)
  refine fderiv_apply_mem_of_isClosed h0.differentiableAt h.map_zero hC ?_
  filter_upwards [eventually_smul_mem_rowPolydiscC Q.ρ_pos hG fun c ↦ G.lie_subset_lieC (hb c)]
    with t ht
  have h1 : ∀ c, ((t : ℂ) • b) c ∈ G.lie := fun c ↦ by
    rw [Pi.smul_apply, Complex.coe_smul]
    exact G.smul_mem_lie (hb c) t
  have e : ((t⁻¹ : ℂ) • φ ((t : ℂ) • b)) μ x = (t⁻¹ : ℝ) • φ ((t : ℂ) • b) μ x := by
    rw [← Complex.coe_smul, Complex.ofReal_inv]
    rfl
  rw [Set.mem_ofPred_eq, e]
  exact G.smul_mem_lie (h.mem_lie _ ⟨h1, ht.2⟩ μ x) t⁻¹

/-- **The bound of the first order of the moves** (Core, `eq:comparison`, the first line, for the
derivative at `0`): for all rows `b` of `𝔤^c`,
`a_x ‖K(x)‖ + a_x² ‖∇K(x)‖ ≤ 2B₆ ∑_c e^{-δ₂ d(x, c)} ‖b(c)‖` for `K = Dφ(0)[b]`. -/
theorem fderiv_size_le (h : IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w)
    {b : LBond S → Matrix (Fin N) (Fin N) ℂ} (hb : ∀ c, b c ∈ G.lieC)
    (x : Site (SequenceAverages.N0 S)) :
    sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ fderiv ℂ φ 0 b i x‖ +
        sp S.L S.k (S.toDomSeq.sc x) ^ 2 *
          ‖fun i ↦ retainedBackgroundGradient U₀ (fderiv ℂ φ 0 b) i x‖ ≤
      2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ Finset.univ b (blockPoint x) := by
  have h0C := zero_mem_rowPolydiscC (G := G) (ι := LBond S) Q.ρ_pos.le
  have h0 := h.analyticOnNhd 0 h0C
  have hD (i : Fin 4 × Fin 4) (t : ℂ) (A : Form1 N (SequenceAverages.N0 S)) :
      retainedBackgroundGradient U₀ (t • A) i x = t • retainedBackgroundGradient U₀ A i x :=
    DirectAction.Dcov_smul U₀ t A (a0 S) i.1 i.2 x
  have hC : IsClosed {A : Form1 N (SequenceAverages.N0 S) |
      sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ A i x‖ + sp S.L S.k (S.toDomSeq.sc x) ^ 2 *
        ‖fun i ↦ retainedBackgroundGradient U₀ A i x‖ ≤
      2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ Finset.univ b (blockPoint x)} := by
    refine isClosed_le ?_ continuous_const
    simp only [retainedBackgroundGradient, Dfw, Ad]
    fun_prop
  refine fderiv_apply_mem_of_isClosed h0.differentiableAt h.map_zero hC ?_
  filter_upwards [eventually_smul_mem_rowPolydiscC Q.ρ_pos hG hb, self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  have h1 := h.sub_size_le 0 h0C _ ht x
  rw [h.map_zero, sub_zero, sub_zero] at h1
  have hm : retainedComparisonMoment S Q.δ₂ Finset.univ ((t : ℂ) • b) (blockPoint x) =
      t * retainedComparisonMoment S Q.δ₂ Finset.univ b (blockPoint x) := by
    rw [retainedComparisonMoment, retainedComparisonMoment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0'.le]
    ring
  have hn : ‖(t⁻¹ : ℂ)‖ = t⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0'.le]
  have e1 : (fun i ↦ ((t⁻¹ : ℂ) • φ ((t : ℂ) • b)) i x) =
      (t⁻¹ : ℂ) • fun i ↦ φ ((t : ℂ) • b) i x := rfl
  have e2 : (fun i ↦ retainedBackgroundGradient U₀ ((t⁻¹ : ℂ) • φ ((t : ℂ) • b)) i x) =
      (t⁻¹ : ℂ) • fun i ↦ retainedBackgroundGradient U₀ (φ ((t : ℂ) • b)) i x :=
    funext fun i ↦ hD i _ _
  rw [e1, e2, norm_smul, norm_smul, hn]
  rw [hm] at h1
  calc _ = t⁻¹ * (sp S.L S.k (S.toDomSeq.sc x) * ‖fun i ↦ φ ((t : ℂ) • b) i x‖ +
        sp S.L S.k (S.toDomSeq.sc x) ^ 2 *
          ‖fun i ↦ retainedBackgroundGradient U₀ (φ ((t : ℂ) • b)) i x‖) := by ring
    _ ≤ t⁻¹ * (2 * Q.B₆ *
        (t * retainedComparisonMoment S Q.δ₂ Finset.univ b (blockPoint x))) := by gcongr
    _ = _ := by field_simp

/-- **The bound of the first order of the moves at a plaquette**, in the unit of the layer of its
base point. -/
theorem isPlaquetteFormBound_fderiv (h : IsSupportedComparisonOn S hG W Ω V₀ U₀ Q φ w)
    (hU : LatticeKappa.IsGField G U₀) {b : LBond S → Matrix (Fin N) (Fin N) ℂ}
    (hb : ∀ c, b c ∈ G.lieC) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    IsPlaquetteFormBound U₀ (fderiv ℂ φ 0 b) (a0 S) (sp S.L S.k (S.toDomSeq.sc x))
      (2 * Q.B₆ * retainedComparisonMoment S Q.δ₂ Finset.univ b (blockPoint x)) μ ν x :=
  isPlaquetteFormBound_of_size_le hU (h.fderiv_size_le hb x) μ ν

end IsSupportedComparisonOn

end RetainedVariational

end CoreLean
