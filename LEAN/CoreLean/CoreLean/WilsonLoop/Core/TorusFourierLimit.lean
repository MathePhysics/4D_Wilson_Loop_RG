module

public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.OneLoopReindex
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

/-!
# Functions of the momentum given by summable kernels on growing tori

A continuous function `f` of the momentum which on the momenta of every large torus is a finite sum
`Σ_y e^{ip·y} G_a(y)` over the points `y` of `ℤ^d`, with `Σ_y (1 + |y|) |G_a(y)| ≤ C` for a `C`
which does not depend on the torus, is the Fourier series `f(p) = Σ_y e^{ip·y} g(y)` of a kernel
`g` with the same bound, everywhere in the momentum.  In particular `f` is differentiable.  So the
symbol of a family of operators with uniformly summable kernels ("the fibre of each operator at
`U = 1` is its infinite-volume symbol", Supplement `S-sec:symbols`, "Symbols") has the kernel of
the infinite volume, also when the kernels on the tori are not known to converge: `g` is a limit
along an ultrafilter, and the tails are small uniformly in the torus.

## Main statements

* `exists_hasSum_intPhase_of_eventually_torusMomenta`: the Fourier series.
* `differentiable_of_eventually_torusMomenta`: `f` is differentiable.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter
open scoped Real Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {α F : Type*} {l : Filter α} [l.NeBot] {K : α → ℕ} [∀ a, NeZero (K a)]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [l.NeBot] [∀ a, NeZero (K a)] in
/-- A sum of phases over a finite family of integer vectors as a sum over the vectors. -/
private theorem exists_finsupp_sum_intPhase {d : ℕ} {β : Type*} [Fintype β] (y : β → Fin d → ℤ)
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F} {C : ℝ}
    (h : ∃ G : β → F, (∀ p ∈ s, f p = ∑ b, intPhase p (y b) • G b) ∧
      ∑ b, (1 + ‖y b‖) * ‖G b‖ ≤ C) :
    ∃ G : (Fin d → ℤ) →₀ F, (∀ p ∈ s, f p = G.sum fun y v ↦ intPhase p y • v) ∧
      (G.sum fun y v ↦ (1 + ‖y‖) * ‖v‖) ≤ C := by
  classical
  obtain ⟨G, hG, hC⟩ := h
  refine ⟨∑ b, Finsupp.single (y b) (G b), fun p hp ↦ ?_, le_trans ?_ hC⟩
  · rw [hG p hp, ← Finsupp.sum_finsetSum_index (by simp) (by simp [smul_add])]
    simp
  · refine (Finset.sum_le_sum (g := fun z ↦ ∑ b, (1 + ‖z‖) * ‖Finsupp.single (y b) (G b) z‖)
      fun z _ ↦ ?_).trans ?_
    · rw [← Finset.mul_sum, Finsupp.finsetSum_apply]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    · rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert (y b) _)
        fun _ _ _ ↦ by positivity).trans_eq ?_
      rw [Finset.sum_eq_single_of_mem (y b) (Finset.mem_insert_self _ _) fun z _ hz ↦ by
        rw [Finsupp.single_eq_of_ne hz, norm_zero, mul_zero], Finsupp.single_eq_same]

/-- **A function which is a sum of phases with uniformly summable coefficients on the momenta of
growing tori is the sum of a Fourier series** with the same bound of the coefficients. -/
theorem exists_hasSum_intPhase_of_eventually_torusMomenta {d : ℕ} [ProperSpace F]
    (hK : Tendsto K l atTop) {f : EuclideanSpace ℝ (Fin d) → F} (hf : Continuous f) {C : ℝ}
    {β : α → Type*} [∀ a, Fintype (β a)] {y : ∀ a, β a → Fin d → ℤ}
    (h : ∀ᶠ a in l, ∃ G : β a → F,
      (∀ p ∈ torusMomenta (Fin d) (K a), f p = ∑ b, intPhase p (y a b) • G b) ∧
      ∑ b, (1 + ‖y a b‖) * ‖G b‖ ≤ C) :
    ∃ g : (Fin d → ℤ) → F, (∀ S : Finset (Fin d → ℤ), ∑ y ∈ S, (1 + ‖y‖) * ‖g y‖ ≤ C) ∧
      ∀ p, HasSum (fun y ↦ intPhase p y • g y) (f p) := by
  classical
  obtain ⟨G, hG⟩ := (h.mono fun a ha ↦ exists_finsupp_sum_intPhase (y a) ha).choice
  -- the partial sums of the weighted norms
  have hS : ∀ᶠ a in l, ∀ S : Finset (Fin d → ℤ), ∑ y ∈ S, (1 + ‖y‖) * ‖G a y‖ ≤ C := by
    filter_upwards [hG] with a ha S
    refine le_trans ?_ ha.2
    rw [Finsupp.sum_of_support_subset (G a) (Finset.subset_union_right (s₁ := S)) _ (by simp)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ ↦ by positivity
  -- the limit of the coefficients along an ultrafilter
  let U := Ultrafilter.of l
  have hU : (U : Filter α) ≤ l := Ultrafilter.of_le l
  have hg (y : Fin d → ℤ) : ∃ v : F, Tendsto (fun a ↦ G a y) U (𝓝 v) := by
    obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : F) C).ultrafilter_le_nhds'
      (U.map fun a ↦ G a y) (hU (by
        filter_upwards [hS] with a ha
        rw [Set.mem_preimage, mem_closedBall_zero_iff]
        refine le_trans ?_ (ha {y})
        rw [Finset.sum_singleton]
        exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))))
    exact ⟨v, hv⟩
  choose g hg using hg
  refine ⟨g, fun S ↦ le_of_tendsto
    (tendsto_finsetSum S fun y _ ↦ (hg y).norm.const_mul _) ((hS.filter_mono hU).mono
      fun a ha ↦ ha S), fun p ↦ ?_⟩
  choose q hq hqp using fun a ↦ exists_mem_torusMomenta_norm_sub_le (N := K a) p
  have hqx : Tendsto q l (𝓝 p) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun a ↦ (norm_sub_rev _ _).trans_le (hqp a)) ?_)
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat π).comp hK).mul_const
      (√(Fintype.card (Fin d) : ℝ))
  -- the tails are small uniformly in the torus
  have key (R : ℕ) (S : Finset (Fin d → ℤ)) (hR : ∀ y ∉ S, (R : ℝ) ≤ ‖y‖) :
      ‖f p - ∑ y ∈ S, intPhase p y • g y‖ ≤ C / (1 + R) := by
    have h1 : Tendsto (fun a ↦ f (q a)) U (𝓝 (f p)) := (hf.tendsto p).comp (hqx.mono_left hU)
    have h2 (y : Fin d → ℤ) : Tendsto (fun a ↦ intPhase (q a) y • G a y) U
        (𝓝 (intPhase p y • g y)) :=
      (((continuous_intPhase y).tendsto p).comp (hqx.mono_left hU)).smul (hg y)
    refine le_of_tendsto (h1.sub (tendsto_finsetSum S fun y _ ↦ h2 y)).norm ?_
    filter_upwards [hG.filter_mono hU, hS.filter_mono hU] with a ha hSa
    rw [ha.1 _ (hq a),
      Finsupp.sum_of_support_subset (G a) (Finset.subset_union_right (s₁ := S)) _ (by simp),
      ← Finset.sum_sdiff (Finset.subset_union_left (s₁ := S) (s₂ := (G a).support))]
    rw [add_sub_cancel_right, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun y hy ↦ ?_).trans (hSa ((S ∪ (G a).support) \ S))
    rw [norm_smul, intPhase, Complex.norm_exp_I_mul_ofReal, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (hR y (Finset.mem_sdiff.1 hy).2) 1) (norm_nonneg _)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := ((tendsto_const_nhds (x := C)).div_atTop (tendsto_atTop_add_const_left _ 1
    tendsto_natCast_atTop_atTop)).eventually_lt_const hε |>.exists
  refine ⟨Finset.Icc (fun _ ↦ -(R : ℤ)) fun _ ↦ (R : ℤ), fun S hS' ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  refine (key R S fun y hy ↦ ?_).trans_lt hR
  by_contra! hlt
  refine hy (hS' (Finset.mem_Icc.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩)) <;>
  · have h1 := (norm_le_pi_norm y i).trans hlt.le
    rw [Int.norm_eq_abs, ← Int.cast_abs] at h1
    have h2 : |y i| ≤ R := by exact_mod_cast h1
    have := abs_le.1 h2
    first | exact this.1 | exact this.2

/-- **A function which is a sum of phases with uniformly summable coefficients, with the weight
`1 + |y|`, on the momenta of growing tori is differentiable.** -/
theorem differentiable_of_eventually_torusMomenta [ProperSpace F]
    (hK : Tendsto K l atTop) {f : EuclideanSpace ℝ (Fin 4) → F} (hf : Continuous f) {C : ℝ}
    {β : α → Type*} [∀ a, Fintype (β a)] {y : ∀ a, β a → Fin 4 → ℤ}
    (h : ∀ᶠ a in l, ∃ G : β a → F,
      (∀ p ∈ torusMomenta (Fin 4) (K a), f p = ∑ b, intPhase p (y a b) • G b) ∧
      ∑ b, (1 + ‖y a b‖) * ‖G b‖ ≤ C) : Differentiable ℝ f := by
  obtain ⟨g, hg, hs⟩ := exists_hasSum_intPhase_of_eventually_torusMomenta hK hf h
  have hsum : Summable fun y ↦ (1 + ‖y‖) * ‖g y‖ :=
    summable_of_sum_le (fun _ ↦ by positivity) hg
  rw [funext fun p ↦ (hs p).tsum_eq.symm]
  refine differentiable_tsum (𝕜 := ℝ) (hsum.mul_left 2)
    (fun y p ↦ (hasFDerivAt_intPhase p y).smul_const (g y)) fun y p ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, ← (hasFDerivAt_intPhase p y).fderiv]
  have h1 := norm_fderiv_intPhase_le p (norm_nonneg y) fun i ↦ by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm y i
  have h2 := (fderiv ℝ (fun p ↦ intPhase p y) p).le_of_opNorm_le h1 v
  calc _ ≤ 2 * ‖y‖ * ‖v‖ * ‖g y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ 2 * (1 + ‖y‖) * ‖v‖ * ‖g y‖ := by gcongr; linarith
    _ = _ := by ring

end CoreLean.WilsonLoop
