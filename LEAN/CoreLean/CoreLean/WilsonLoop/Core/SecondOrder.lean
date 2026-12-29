module

public import CoreLean.WilsonLoop.Core.AdEquivariant
public import CoreLean.WilsonLoop.Core.PolarisationDictionary
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Convex.Continuous

/-!
# The second order at the trivial pair

Core (`BALABAN_CORE.tex`) `lem:second-order`: a holomorphic function `F` of the functions on a finite
set `I` with values in `𝔤^c`, bounded by `ϱ` where `𝒩(A) < r` and invariant under the constant gauge
transformations at the functions with values in `𝔤`, has no first order at `0`, and
`|F(A₀ + H) - F(A₀)| ≤ (4ϱ/r²) 𝒩(H) (𝒩(A₀) + 2 𝒩(H))`.

* `realField`: a function with values in `𝔤` as one with values in `𝔤^c`.
* `fderiv_eq_zero_of_adInvariant`: the first derivative at zero.
* `norm_add_sub_le_of_adInvariant` (`eq:second-order`), `norm_sub_zero_le_of_adInvariant`.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology Matrix.Norms.L2Operator Nat

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

/-! ### Functions of one variable -/

/-- **Cauchy's estimate on an open disc**: the coefficients of a function bounded by `ϱ` on
`|z| < S` are at most `ϱ S^{-n}`. -/
theorem norm_taylorCoeff_le {f : ℂ → ℂ} {S ϱ : ℝ} (hS : 0 < S) (hf : DifferentiableOn ℂ f (ball 0 S))
    (hb : ∀ z ∈ ball (0 : ℂ) S, ‖f z‖ ≤ ϱ) (n : ℕ) :
    ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ ≤ ϱ / S ^ n := by
  have hlim : Tendsto (fun R : ℝ ↦ ϱ / R ^ n) (𝓝[<] S) (𝓝 (ϱ / S ^ n)) :=
    ((continuousAt_const.div (continuousAt_id.pow n) (pow_ne_zero n hS.ne')).tendsto).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hS] with R hR
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 S := closedBall_subset_ball hR.2
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR.1
    ((hf.mono hsub).diffContOnCl_ball Subset.rfl) fun z hz ↦ hb z (hsub (sphere_subset_closedBall hz))
  have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn]
  exact h.trans_eq (by ring)

/-- The remainder of the first order at `1` of a function bounded by `ϱ` on `|z| < S`, `S > 1`, is
at most `Σ_{n ≥ 2} ϱ S^{-n}`. -/
theorem norm_sub_sub_deriv_le {f : ℂ → ℂ} {S ϱ : ℝ} (hS : 1 < S)
    (hf : DifferentiableOn ℂ f (ball 0 S)) (hb : ∀ z ∈ ball (0 : ℂ) S, ‖f z‖ ≤ ϱ) :
    ‖f 1 - f 0 - deriv f 0‖ ≤ ϱ / S ^ 2 * (1 - S⁻¹)⁻¹ := by
  have hS0 : 0 < S := zero_lt_one.trans hS
  have h1 := Complex.hasSum_taylorSeries_on_ball hf (z := 1) (by simpa using hS)
  have h2 := (hasSum_nat_add_iff' 2).2 h1
  have e : f 1 - ∑ i ∈ Finset.range 2, (i ! : ℂ)⁻¹ • (1 - 0 : ℂ) ^ i • iteratedDeriv i f 0 =
      f 1 - f 0 - deriv f 0 := by
    simp [Finset.sum_range_succ, iteratedDeriv_one, sub_sub]
  rw [e] at h2
  have hg : HasSum (fun n : ℕ ↦ ϱ / S ^ 2 * S⁻¹ ^ n) (ϱ / S ^ 2 * (1 - S⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hS)).mul_left _
  refine h2.norm_le_of_bounded hg fun n ↦ ?_
  have := norm_taylorCoeff_le hS0 hf hb (n + 2)
  simp only [sub_zero, one_pow, smul_eq_mul, one_mul]
  refine this.trans_eq ?_
  rw [pow_add, inv_pow, div_mul_eq_div_div_swap, div_eq_mul_inv (ϱ / S ^ 2)]

/-! ### Invariant functions of the fields -/

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {I : Type*}

variable (hG I) in
/-- A function on `I` with values in `𝔤` as a function with values in `𝔤^c`. -/
def realField [Finite I] : (I → LieSpace hG) →L[ℝ] (I → G.lieCSubmodule hG) :=
  ContinuousLinearMap.pi fun b ↦ (LieSpace.toLieC hG).comp (ContinuousLinearMap.proj b)

variable [Fintype I]

/-- **The first derivative at zero vanishes** (the first step of the proof of `lem:second-order`). -/
theorem fderiv_eq_zero_of_adInvariant (hsimple : G.IsSimple) {F : (I → G.lieCSubmodule hG) → ℂ}
    (hF : DifferentiableAt ℂ F 0)
    (hinv : ∀ w : G.carrier, ∀ᶠ B in 𝓝 (0 : I → LieSpace hG),
      F (realField hG I (adField hG I w B)) = F (realField hG I B)) : fderiv ℂ F 0 = 0 := by
  -- the derivative vanishes at the functions with values in `𝔤`
  have hreal : ∀ B : I → LieSpace hG, fderiv ℂ F 0 (realField hG I B) = 0 := fun B ↦ by
    have h0 := fderiv_eq_zero_of_comp_adField hsimple (F := F ∘ realField hG I) hinv
    have hd : HasFDerivAt (F ∘ realField hG I)
        (((fderiv ℂ F 0).restrictScalars ℝ).comp (realField hG I)) 0 := by
      have h1 : HasFDerivAt F ((fderiv ℂ F 0).restrictScalars ℝ) (realField hG I 0) := by
        rw [map_zero]; exact hF.hasFDerivAt.restrictScalars ℝ
      exact h1.comp (0 : I → LieSpace hG) (realField hG I).hasFDerivAt
    rw [hd.fderiv] at h0
    exact congrArg (fun T : (I → LieSpace hG) →L[ℝ] ℂ ↦ T B) h0
  ext A
  choose p hp using fun b ↦ (LieSpace.prodEquivLieC hG).surjective (A b)
  have hA : A = realField hG I (fun b ↦ (p b).1) + Complex.I • realField hG I fun b ↦ (p b).2 := by
    funext b
    exact ((hp b).symm).trans (Subtype.ext rfl)
  rw [hA, map_add, map_smul, hreal, hreal, smul_zero, add_zero]
  rfl

/-- **`lem:second-order`** (`eq:second-order`): for a norm `𝒩` on the functions on `I` with values in
`𝔤^c` and a holomorphic function `F` on `𝒩(A) < r`, bounded by `ϱ` and invariant under the constant
gauge transformations at the functions with values in `𝔤`,
`|F(A₀ + H) - F(A₀)| ≤ (4ϱ/r²) 𝒩(H) (𝒩(A₀) + 2 𝒩(H))` for `𝒩(A₀) < r/2` and `𝒩(H) ≤ r/4`. -/
theorem norm_add_sub_le_of_adInvariant (hsimple : G.IsSimple)
    {𝒩 : Seminorm ℂ (I → G.lieCSubmodule hG)} (h𝒩 : ∀ A, 𝒩 A = 0 → A = 0) {r ϱ : ℝ} (hr : 0 < r)
    {F : (I → G.lieCSubmodule hG) → ℂ} (hF : AnalyticOnNhd ℂ F {A | 𝒩 A < r})
    (hb : ∀ A, 𝒩 A < r → ‖F A‖ ≤ ϱ)
    (hinv : ∀ w : G.carrier, ∀ B : I → LieSpace hG, 𝒩 (realField hG I B) < r →
      𝒩 (realField hG I (adField hG I w B)) < r →
        F (realField hG I (adField hG I w B)) = F (realField hG I B))
    {A₀ H : I → G.lieCSubmodule hG} (hA₀ : 𝒩 A₀ < r / 2) (hH : 𝒩 H ≤ r / 4) :
    ‖F (A₀ + H) - F A₀‖ ≤ 4 * ϱ / r ^ 2 * 𝒩 H * (𝒩 A₀ + 2 * 𝒩 H) := by
  have hcont : Continuous 𝒩 := by
    let _ : NormedSpace ℝ (I → G.lieCSubmodule hG) := NormedSpace.restrictScalars ℝ ℂ _
    exact continuousOn_univ.1 ((𝒩.restrictScalars ℝ).convexOn.continuousOn isOpen_univ)
  have hopen : IsOpen {A | 𝒩 A < r} := isOpen_lt hcont continuous_const
  have h0mem : (0 : I → G.lieCSubmodule hG) ∈ {A | 𝒩 A < r} := by simpa using hr
  have hϱ : 0 ≤ ϱ := (norm_nonneg _).trans (hb 0 h0mem)
  rcases (apply_nonneg 𝒩 H).eq_or_lt with hH0 | hH0
  · rw [h𝒩 H hH0.symm]; simp
  -- the first derivative at zero
  have hzero : fderiv ℂ F 0 = 0 := by
    refine fderiv_eq_zero_of_adInvariant hsimple (hF 0 h0mem).differentiableAt fun w ↦ ?_
    have hc1 : ContinuousAt (fun B ↦ 𝒩 (realField hG I B)) 0 :=
      (hcont.comp (realField hG I).continuous).continuousAt
    have hc2 : ContinuousAt (fun B ↦ 𝒩 (realField hG I (adField hG I w B))) 0 :=
      (hcont.comp ((realField hG I).continuous.comp (adField hG I w).continuous)).continuousAt
    filter_upwards [hc1.eventually_lt continuousAt_const (by simpa using hr),
      hc2.eventually_lt continuousAt_const (by simpa using hr)] with B h1 h2
    exact hinv w B h1 h2
  set S : ℝ := r / (2 * 𝒩 H) with hSdef
  have hS2 : 2 ≤ S := by rw [hSdef, le_div_iff₀ (by positivity)]; linarith only [hH]
  have hS0 : 0 < S := by linarith only [hS2]
  have hSH : S * 𝒩 H = r / 2 := by rw [hSdef]; field_simp
  -- the points `t A₀ + s H`
  have hmem : ∀ t s : ℂ, ‖t‖ * 𝒩 A₀ < r / 2 → ‖s‖ < S → 𝒩 (t • A₀ + s • H) < r := fun t s ht hs ↦ by
    refine (map_add_le_add 𝒩 _ _).trans_lt ?_
    rw [map_smul_eq_mul, map_smul_eq_mul]
    have := mul_lt_mul_of_pos_right hs hH0
    linarith only [ht, this, hSH]
  -- the function `s ↦ F(t A₀ + s H)`
  have hline : ∀ t : ℂ, ‖t‖ * 𝒩 A₀ < r / 2 →
      DifferentiableOn ℂ (fun s : ℂ ↦ F (t • A₀ + s • H)) (ball 0 S) := fun t ht s hs ↦ by
    have h1 := (hF _ (hmem t s ht (mem_ball_zero_iff.1 hs))).differentiableAt
    exact (h1.comp s ((differentiableAt_const _).add
      (differentiableAt_id.smul_const H))).differentiableWithinAt
  have hline_b : ∀ t : ℂ, ‖t‖ * 𝒩 A₀ < r / 2 → ∀ s ∈ ball (0 : ℂ) S, ‖F (t • A₀ + s • H)‖ ≤ ϱ :=
    fun t ht s hs ↦ hb _ (hmem t s ht (mem_ball_zero_iff.1 hs))
  -- its derivative at `0`
  set a : ℂ → ℂ := fun t ↦ fderiv ℂ F (t • A₀) H with ha
  have hderiv : ∀ t : ℂ, ‖t‖ * 𝒩 A₀ < r / 2 → deriv (fun s : ℂ ↦ F (t • A₀ + s • H)) 0 = a t :=
    fun t ht ↦ by
      have h1 := (hF _ (hmem t 0 ht (by simpa using hS0))).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun s : ℂ ↦ t • A₀ + s • H) H 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const H).const_add (t • A₀)
      have h3 := h1.comp_hasDerivAt (0 : ℂ) h2
      have h4 := h3.deriv
      rw [zero_smul, add_zero] at h4
      exact h4
  have ha_le : ∀ t : ℂ, ‖t‖ * 𝒩 A₀ < r / 2 → ‖a t‖ ≤ ϱ / S := fun t ht ↦ by
    have := norm_taylorCoeff_le hS0 (hline t ht) (hline_b t ht) 1
    simpa [iteratedDeriv_one, hderiv t ht] using this
  have ha0 : a 0 = 0 := by simp [ha, hzero]
  -- Schwarz's lemma
  have h1A : ‖(1 : ℂ)‖ * 𝒩 A₀ < r / 2 := by simpa using hA₀
  have hschwarz : ‖a 1‖ ≤ ϱ / S * (2 * 𝒩 A₀ / r) := by
    rcases (apply_nonneg 𝒩 A₀).eq_or_lt with hA0 | hA0
    · have : a 1 = 0 := by simp [ha, h𝒩 A₀ hA0.symm, hzero]
      rw [this, norm_zero, ← hA0]; simp
    · set T : ℝ := r / (2 * 𝒩 A₀) with hT
      have hT0 : 0 < T := by positivity
      have hTA : T * 𝒩 A₀ = r / 2 := by rw [hT]; field_simp
      have hball : ∀ t ∈ ball (0 : ℂ) T, ‖t‖ * 𝒩 A₀ < r / 2 := fun t ht ↦ by
        rw [← hTA]; exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 ht) hA0
      have hd : DifferentiableOn ℂ a (ball 0 T) := fun t ht ↦ by
        have h1 : 𝒩 (t • A₀) < r := by
          have := hmem t 0 (hball t ht) (by simpa using hS0)
          simpa using this
        have h2 := (hF.fderiv _ h1).differentiableAt
        exact ((h2.comp t (differentiableAt_id.smul_const A₀)).clm_apply
          (differentiableAt_const H)).differentiableWithinAt
      have hmaps : MapsTo a (ball 0 T) (closedBall (a 0) (ϱ / S)) := fun t ht ↦ by
        rw [ha0, mem_closedBall_zero_iff]; exact ha_le t (hball t ht)
      have h1T : (1 : ℂ) ∈ ball (0 : ℂ) T := by
        rw [mem_ball_zero_iff, norm_one, hT, lt_div_iff₀ (by positivity)]
        linarith only [hA₀]
      have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps h1T
      rw [ha0, dist_zero_right, dist_zero_right, norm_one, mul_one] at h
      refine h.trans_eq ?_
      rw [hT]; field_simp
  -- the bound
  have hrem := norm_sub_sub_deriv_le (by linarith only [hS2]) (hline 1 h1A) (hline_b 1 h1A)
  rw [hderiv 1 h1A] at hrem
  simp only [one_smul, zero_smul, add_zero] at hrem
  have hinv2 : (1 - S⁻¹)⁻¹ ≤ 2 := by
    have : S⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hS2
    rw [inv_le_comm₀ (by linarith only [this]) two_pos]
    linarith only [this]
  have hSinv : ϱ / S = 2 * ϱ * 𝒩 H / r := by rw [hSdef]; field_simp
  have hS2inv : ϱ / S ^ 2 = 4 * ϱ * 𝒩 H ^ 2 / r ^ 2 := by rw [hSdef]; field_simp; ring
  calc ‖F (A₀ + H) - F A₀‖ = ‖(F (A₀ + H) - F A₀ - a 1) + a 1‖ := by rw [sub_add_cancel]
    _ ≤ ϱ / S ^ 2 * (1 - S⁻¹)⁻¹ + ϱ / S * (2 * 𝒩 A₀ / r) :=
        (norm_add_le _ _).trans (add_le_add hrem hschwarz)
    _ ≤ ϱ / S ^ 2 * 2 + ϱ / S * (2 * 𝒩 A₀ / r) := by gcongr
    _ = 4 * ϱ / r ^ 2 * 𝒩 H * (𝒩 A₀ + 2 * 𝒩 H) := by rw [hSinv, hS2inv]; field_simp; ring

/-- **`lem:second-order`, the last statement**: `|F(H) - F(0)| ≤ 8ϱ 𝒩(H)²/r²` for `𝒩(H) ≤ r/4`. -/
theorem norm_sub_zero_le_of_adInvariant (hsimple : G.IsSimple)
    {𝒩 : Seminorm ℂ (I → G.lieCSubmodule hG)} (h𝒩 : ∀ A, 𝒩 A = 0 → A = 0) {r ϱ : ℝ} (hr : 0 < r)
    {F : (I → G.lieCSubmodule hG) → ℂ} (hF : AnalyticOnNhd ℂ F {A | 𝒩 A < r})
    (hb : ∀ A, 𝒩 A < r → ‖F A‖ ≤ ϱ)
    (hinv : ∀ w : G.carrier, ∀ B : I → LieSpace hG, 𝒩 (realField hG I B) < r →
      𝒩 (realField hG I (adField hG I w B)) < r →
        F (realField hG I (adField hG I w B)) = F (realField hG I B))
    {H : I → G.lieCSubmodule hG} (hH : 𝒩 H ≤ r / 4) :
    ‖F H - F 0‖ ≤ 8 * ϱ * 𝒩 H ^ 2 / r ^ 2 := by
  have h := norm_add_sub_le_of_adInvariant hsimple h𝒩 hr hF hb hinv (A₀ := 0) (H := H)
    (by simpa using half_pos hr) hH
  rw [zero_add, map_zero, zero_add] at h
  exact h.trans_eq (by ring)

end CoreLean.WilsonLoop

end
