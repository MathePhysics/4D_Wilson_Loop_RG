module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.KFunctional
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Expansion

/-!
# The interpolation distance of a derivative

Let `ev g : ℂ → W`, for `g` in a space `V` with seminorms `M` and `R`, be functions which are
holomorphic on the disc of radius `r` with `‖ev g z‖ ≤ M g` there, and with `R' (ev g x) ≤ R g` at
the real points `|x| ≤ δ` only, for a continuous seminorm `R'` of the Banach space `W`.  A
derivative of `ev g` at a real point has no bound by `R g` alone, but in the interpolation distance
it costs `C_k δ^{-k}`.  Each term of the Chebyshev expansion on `[-δ, δ]` has the bounds
`|m|^{2k} ρ^{-|m|}` in `M` and `|m|^{2k}` in `R`, hence `|m|^{2k} ρ^{-(1-θ)|m|}` in the
interpolation distance, and the distance is subadditive.

## Main statements

* `interpDist_le_tsum_map`: the interpolation distance of a series of linear maps.
* `interpDist_iteratedDeriv_le`: the estimate for an ellipse of parameter `ρ > 1` and `θ < 1`.
* `interpDist_iteratedDeriv_le_of_le_half`: the case `ρ = 2`, `δ = r / 2` of the Supplement, with a
  constant which depends on `k` only for `θ ≤ 1 / 2`.

## Implementation notes

The space `W` contains the dependence on the variables which are not differentiated: in the
Supplement its elements are pairs of readings with the other parameters still free.

In Mathlib the file would stand after that of `interpDist`, in a new folder
`Mathlib/Analysis/Interpolation/`, and `iteratedDeriv_comp_mul_left` in
`Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean`.

## References

Supplement, "Choice of radii" and `eq:interpolation-distance`.
-/

@[expose] public section

open Filter Metric Polynomial Set

open Polynomial.Chebyshev (T derivConst derivSum expansionCoeff)

open scoped Topology

/-- The iterated derivative of `z ↦ f (c z)`: Mathlib's `iteratedDeriv_comp_const_smul` without the
hypothesis `ContDiff`. -/
theorem iteratedDeriv_comp_mul_left {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (f : 𝕜 → E) (k : ℕ) :
    iteratedDeriv k (fun z ↦ f (c * z)) = fun z ↦ c ^ k • iteratedDeriv k f (c * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext z
    rw [iteratedDeriv_succ, ih, deriv_fun_const_smul_field, deriv_comp_mul_left,
      ← iteratedDeriv_succ, smul_smul, pow_succ]

/-- **The interpolation distance of a series of linear maps**: if `w = ∑ T_i f` in `M'` and `T_i`
has the bounds `A_i` in `M` and `B_i` in `R`, then `D_θ(w) ≤ ∑ A_i^{1-θ} B_i^θ D_θ(f)`. -/
theorem interpDist_le_tsum_map {V W F G F' G' ι : Type*} [AddCommGroup V] [AddCommGroup W]
    [FunLike F V ℝ] [AddGroupSeminormClass F V ℝ] [FunLike G V ℝ] [AddGroupSeminormClass G V ℝ]
    [FunLike F' W ℝ] [AddGroupSeminormClass F' W ℝ] [FunLike G' W ℝ]
    [AddGroupSeminormClass G' W ℝ] {M : F} {R : G} {M' : F'} {R' : G'} {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) {S : ι → V →+ W} {A B : ι → ℝ} (hA : ∀ i, 0 ≤ A i)
    (hB : ∀ i, 0 ≤ B i) (hM : ∀ i g, M' (S i g) ≤ A i * M g) (hR : ∀ i g, R' (S i g) ≤ B i * R g)
    (hs : Summable fun i ↦ A i ^ (1 - θ) * B i ^ θ) {f : V} {w : W}
    (hw : Tendsto (fun s : Finset ι ↦ M' (w - ∑ i ∈ s, S i f)) atTop (𝓝 0)) :
    interpDist M' R' θ w ≤ (∑' i, A i ^ (1 - θ) * B i ^ θ) * interpDist M R θ f := by
  have h (i : ι) := interpDist_map_le (T := S i) hθ (hA i) (hB i) (hM i) (hR i) f
  have hs' := hs.mul_right (interpDist M R θ f)
  have hs'' := hs'.of_nonneg_of_le (fun i ↦ interpDist_nonneg M' R' θ (S i f)) h
  rw [← tsum_mul_right]
  exact (interpDist_le_tsum hθ hw hs'').trans (hs''.tsum_le_tsum h hs')

section Deriv

variable {V W F G : Type*} [AddCommGroup V] [FunLike F V ℝ] [AddGroupSeminormClass F V ℝ]
  [FunLike G V ℝ] [AddGroupSeminormClass G V ℝ] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [CompleteSpace W] {M : F} {R : G} {R' : Seminorm ℂ W} {ev : V →+ ℂ → W} {θ r : ℝ}

/-- The interpolation of the two bounds of a term. -/
private theorem mul_rpow_mul_rpow_eq {a ρ θ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (n : ℕ) :
    (a * ρ⁻¹ ^ n) ^ (1 - θ) * a ^ θ = a * (ρ ^ (-(1 - θ))) ^ n := by
  rw [Real.mul_rpow ha (by positivity), mul_right_comm, ← Real.rpow_add' ha (by simp),
    sub_add_cancel, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_natCast, Real.inv_rpow hρ.le,
    ← Real.rpow_neg hρ.le, ← Real.rpow_mul hρ.le, ← Real.rpow_mul hρ.le]
  ring_nf

/-- The case `δ = 1` of `interpDist_iteratedDeriv_le`. -/
private theorem interpDist_iteratedDeriv_le_one (hR' : Continuous R') {ρ : ℝ} (hρ : 1 < ρ)
    (hr : (ρ + ρ⁻¹) / 2 < r) (hd : ∀ g, DifferentiableOn ℂ (ev g) (ball 0 r))
    (hM : ∀ g, ∀ z ∈ ball 0 r, ‖ev g z‖ ≤ M g) (hR : ∀ g, ∀ x : ℝ, |x| ≤ 1 → R' (ev g x) ≤ R g)
    (hθ : θ ∈ Ico (0 : ℝ) 1) (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) (f : V) :
    interpDist (normSeminorm ℂ W) R' θ (iteratedDeriv k (ev f) x) ≤
      derivSum k (ρ ^ (-(1 - θ))) * interpDist M R θ f := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hr1 : 1 < r := (Chebyshev.one_lt_add_inv_div_two hρ).trans hr
  have hc (g : V) : ContinuousOn (ev g) (closedBall 0 1) :=
    (hd g).continuousOn.mono (closedBall_subset_ball hr1)
  -- The terms of the expansion.
  let S (m : ℤ) : V →+ W := AddMonoidHom.mk'
    (fun g ↦ (derivative^[k] (T ℂ m)).eval (x : ℂ) • expansionCoeff (ev g) m) fun g₁ g₂ ↦ by
      rw [map_add, Chebyshev.expansionCoeff_add (hc g₁) (hc g₂), smul_add]
  have hSM (m : ℤ) (g : V) :
      normSeminorm ℂ W (S m g) ≤ |(m : ℝ)| ^ (2 * k) * ρ⁻¹ ^ m.natAbs * M g :=
    Chebyshev.norm_iterate_derivative_smul_expansionCoeff_le hρ.le hr (hd g) (hM g) k hx m
  have hSR (m : ℤ) (g : V) : R' (S m g) ≤ |(m : ℝ)| ^ (2 * k) * R g := by
    refine (map_smul_eq_mul R' _ _).trans_le ?_
    exact mul_le_mul (Chebyshev.norm_iterate_derivative_T_complex_le_pow m k hx)
      (Chebyshev.apply_expansionCoeff_le hR' (hR g) m) (apply_nonneg R' _) (by positivity)
  have hq : ρ ^ (-(1 - θ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hρ (by linarith [hθ.2])
  have hpow (m : ℤ) := mul_rpow_mul_rpow_eq (θ := θ) (pow_nonneg (abs_nonneg (m : ℝ)) (2 * k)) hρ0
    m.natAbs
  have hlim : Tendsto (fun s : Finset ℤ ↦ normSeminorm ℂ W
      (iteratedDeriv k (ev f) x - ∑ m ∈ s, S m f)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := iteratedDeriv k (ev f) x)).sub
      (Chebyshev.hasSum_expansionCoeff hr1 (hd f) k hx)
    rw [sub_self] at h
    exact tendsto_zero_iff_norm_tendsto_zero.1 h
  have h := interpDist_le_tsum_map (M := M) (R := R) (R' := R') (f := f) (Ico_subset_Icc_self hθ)
    (fun m ↦ by positivity) (fun m ↦ by positivity) hSM hSR
    (by simpa only [hpow] using
      Chebyshev.summable_derivSum k (by positivity) hq) hlim
  simpa only [hpow, derivSum] using h

/-- **The interpolation distance of a derivative** (Supplement, "Choice of radii").  Let `ev g` be
holomorphic on the disc of radius `r` with `‖ev g z‖ ≤ M g` there, and let `R' (ev g x) ≤ R g` for
real `|x| ≤ δ`.  If the disc contains the ellipse `{δ (z + z⁻¹) / 2 : |z| = ρ}`, the `k`-th
derivative at a real point `|x| ≤ δ` costs at most `δ^{-k} ∑_{m ∈ ℤ} |m|^{2k} ρ^{-(1-θ)|m|}`. -/
theorem interpDist_iteratedDeriv_le (hR' : Continuous R') {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 1 < ρ)
    (hr : δ * ((ρ + ρ⁻¹) / 2) < r) (hd : ∀ g, DifferentiableOn ℂ (ev g) (ball 0 r))
    (hM : ∀ g, ∀ z ∈ ball 0 r, ‖ev g z‖ ≤ M g) (hR : ∀ g, ∀ x : ℝ, |x| ≤ δ → R' (ev g x) ≤ R g)
    (hθ : θ ∈ Ico (0 : ℝ) 1) (k : ℕ) {x : ℝ} (hx : |x| ≤ δ) (f : V) :
    interpDist (normSeminorm ℂ W) R' θ (iteratedDeriv k (ev f) x) ≤
      δ⁻¹ ^ k * derivSum k (ρ ^ (-(1 - θ))) * interpDist M R θ f := by
  let ev' : V →+ ℂ → W := AddMonoidHom.mk' (fun g z ↦ ev g (δ * z)) fun g₁ g₂ ↦ by
    ext z
    simp
  have hmaps : MapsTo (fun z : ℂ ↦ (δ : ℂ) * z) (ball 0 (r / δ)) (ball 0 r) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, ← lt_div_iff₀' hδ]
  have h := interpDist_iteratedDeriv_le_one (M := M) (R := R) (ev := ev') hR' hρ
    ((lt_div_iff₀' hδ).2 hr) (fun g ↦ (hd g).comp (by fun_prop) hmaps)
    (fun g z hz ↦ hM g _ (hmaps hz))
    (fun g y hy ↦ by
      have := hR g (δ * y) (by
        rw [abs_mul, abs_of_pos hδ]
        exact mul_le_of_le_one_right hδ.le hy)
      simpa [ev'] using this) hθ k (x := x / δ)
    (by rwa [abs_div, abs_of_pos hδ, div_le_one hδ]) f
  have hderiv : iteratedDeriv k (ev' f) ((x / δ : ℝ) : ℂ) =
      (δ : ℂ) ^ k • iteratedDeriv k (ev f) x := by
    refine (congrFun (iteratedDeriv_comp_mul_left (δ : ℂ) (ev f) k) _).trans ?_
    simp only [← Complex.ofReal_mul, mul_div_cancel₀ _ hδ.ne']
  have hδk : (0 : ℝ) < δ ^ k := by positivity
  rw [hderiv, interpDist_smul (Ico_subset_Icc_self hθ), norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hδ.le, ← le_inv_mul_iff₀ hδk] at h
  rwa [inv_pow, mul_assoc]

/-- **The interpolation distance of a derivative, uniformly in `θ ≤ 1 / 2`** (Supplement, "Choice of
radii"): with the real bound on the half ball, the `k`-th derivative at a point of the half ball,
such as zero, costs `C_k r^{-k}`, with the constant `C_k` of
`Polynomial.Chebyshev.derivConst`. -/
theorem interpDist_iteratedDeriv_le_of_le_half (hR' : Continuous R') (hr : 0 < r)
    (hd : ∀ g, DifferentiableOn ℂ (ev g) (ball 0 r)) (hM : ∀ g, ∀ z ∈ ball 0 r, ‖ev g z‖ ≤ M g)
    (hR : ∀ g, ∀ x : ℝ, |x| ≤ r / 2 → R' (ev g x) ≤ R g) (hθ : θ ∈ Icc (0 : ℝ) (1 / 2)) (k : ℕ)
    {x : ℝ} (hx : |x| ≤ r / 2) (f : V) :
    interpDist (normSeminorm ℂ W) R' θ (iteratedDeriv k (ev f) x) ≤
      derivConst k * r⁻¹ ^ k * interpDist M R θ f := by
  refine (interpDist_iteratedDeriv_le hR' (half_pos hr) one_lt_two (by linarith) hd hM hR
    ⟨hθ.1, by linarith [hθ.2]⟩ k hx f).trans
    (mul_le_mul_of_nonneg_right ?_ (interpDist_nonneg M R θ f))
  have hsum : derivSum k ((2 : ℝ) ^ (-(1 - θ))) ≤ derivSum k (2 ^ (-(1 / 2) : ℝ)) :=
    Chebyshev.derivSum_mono k (by positivity)
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hθ.2]))
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  rw [inv_div, div_eq_mul_inv, mul_pow, derivConst, mul_right_comm]
  gcongr

end Deriv
