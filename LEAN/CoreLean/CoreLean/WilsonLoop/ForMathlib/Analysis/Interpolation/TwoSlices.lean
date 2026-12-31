module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValueSeminorm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.LocallyConvex.FiniteDimensional
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.PairedDeriv

/-!
# A difference along two holomorphic slices in the interpolation distance

Let `ev g : ℂ → W`, for `g` in a space `V` with seminorms `M` and `R`, be holomorphic on the disc of
radius `r ≥ 2` with `‖ev g z‖ ≤ M g` there, and let `U (ev g x) ≤ R g` at the real points
`|x| ≤ r / 2` only, for a seminorm `U ≤ 2 ‖·‖` of the Banach space `W`.  The derivatives of `ev f`
on the real segment cost `C_k r^{-k}` in the interpolation distance `D_θ(f)`
(`interpDist_iteratedDeriv_le_of_le_half`), hence `2 C_k r^{-k} D_θ(f)` in `U`.  Integrating along
the real segment, in the seminorm `U` (`Seminorm.apply_comp_ofReal_sub_le_of_apply_deriv_le`),
bounds the first-order difference and the second-order Taylor remainder of `ev f` on `[0, r / 2]`.

Two such slices `A` and `B`, of radii `s` and `t`, are chained: if the adjusted difference `f` has a
vanishing jet of order one at the start of `A` in `U`, and the end of `A` joins the start of `B`,
then the end of `B` costs `2 (C_2 s^{-2} + C_1 t^{-1}) D_θ(f)`.  Only the difference `f` being
estimated has the vanishing jet: the approximants `g` in the K-functional have none, since the
interpolation estimate bounds the derivatives of `ev f` themselves.

## Main statements

* `apply_iteratedDeriv_le_two_mul_interpDist`: a derivative on the real half segment in `U`.
* `apply_sub_apply_zero_le_interpDist`: the first-order difference on `[0, r / 2]`.
* `apply_sub_apply_zero_sub_smul_deriv_le_interpDist`: the second-order Taylor remainder on
  `[0, r / 2]`.
* `le_interpDist_of_two_slices`: the two slices chained.
* `IsHolomorphicSlicing.pairedOsc_le_of_two_slices`: the same for two slicings of the readings, in
  the oscillation over the real paired readings.

## Implementation notes

The constants of the two slices stay distinct: in the Supplement the inverse radii have the orders
`k_m L^{-m}` and `d_W k_m L^{-2m}`, which gives `(k_m^2 + d_W k_m) L^{-2m}` after both are put
together.  In Mathlib the file would stand after that of `interpDist_iteratedDeriv_le`, in
`Mathlib/Analysis/Interpolation/`.

## References

Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `lem:carried-differences`
("Cauchy's estimate, to second order in the constant and first order in the remainder and source")
and `eq:interpolation-distance`.
-/

@[expose] public section

open Metric Set

open Polynomial.Chebyshev (derivConst)

open scoped ENNReal

section Slices

variable {V W F G : Type*} [AddCommGroup V] [FunLike F V ℝ] [AddGroupSeminormClass F V ℝ]
  [FunLike G V ℝ] [AddGroupSeminormClass G V ℝ] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [CompleteSpace W] {M : F} {R : G} {U : Seminorm ℂ W} {ev : V →+ ℂ → W} {θ r : ℝ}

/-- A real point of the half segment lies in the disc. -/
theorem ofReal_mem_ball_of_abs_le_half (hr : 0 < r) {x : ℝ} (hx : |x| ≤ r / 2) :
    (x : ℂ) ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- **A derivative on the real half segment in the seminorm `U`** (Supplement, "Choice of radii"):
`U (ev_f^{(k)}(x)) ≤ 2 C_k r^{-k} D_θ(f)` for `|x| ≤ r / 2`, by `U ≤ 2 ‖·‖`
(`le_two_mul_interpDist`) and `interpDist_iteratedDeriv_le_of_le_half`. -/
theorem apply_iteratedDeriv_le_two_mul_interpDist (hU : ∀ y, U y ≤ 2 * ‖y‖) (hr : 0 < r)
    (hd : ∀ g, DifferentiableOn ℂ (ev g) (ball 0 r)) (hM : ∀ g, ∀ z ∈ ball 0 r, ‖ev g z‖ ≤ M g)
    (hR : ∀ g, ∀ x : ℝ, |x| ≤ r / 2 → U (ev g x) ≤ R g) (hθ : θ ∈ Icc (0 : ℝ) (1 / 2)) (k : ℕ)
    {x : ℝ} (hx : |x| ≤ r / 2) (f : V) :
    U (iteratedDeriv k (ev f) x) ≤ 2 * (derivConst k * r⁻¹ ^ k) * interpDist M R θ f := by
  refine (le_two_mul_interpDist (M := normSeminorm ℂ W) ⟨hθ.1, by linarith [hθ.2]⟩ hU _).trans ?_
  rw [mul_assoc]
  gcongr
  exact interpDist_iteratedDeriv_le_of_le_half (U.continuous_of_le_mul_norm hU) hr hd hM hR
    hθ k hx f

/-- **The first-order difference along a slice** (Supplement, `lem:carried-differences`): on the
real segment `0 ≤ x ≤ r / 2`, `U (ev_f(x) - ev_f(0)) ≤ 2 C_1 r^{-1} D_θ(f) x`. -/
theorem apply_sub_apply_zero_le_interpDist (hU : ∀ y, U y ≤ 2 * ‖y‖) (hr : 0 < r)
    (hd : ∀ g, DifferentiableOn ℂ (ev g) (ball 0 r)) (hM : ∀ g, ∀ z ∈ ball 0 r, ‖ev g z‖ ≤ M g)
    (hR : ∀ g, ∀ x : ℝ, |x| ≤ r / 2 → U (ev g x) ≤ R g) (hθ : θ ∈ Icc (0 : ℝ) (1 / 2))
    {x : ℝ} (hx : x ∈ Icc 0 (r / 2)) (f : V) :
    U (ev f x - ev f 0) ≤ 2 * (derivConst 1 * r⁻¹) * interpDist M R θ f * x := by
  have habs {y : ℝ} (hy : y ∈ Icc 0 (r / 2)) : |y| ≤ r / 2 := (abs_of_nonneg hy.1).trans_le hy.2
  have h := U.apply_comp_ofReal_sub_le_of_apply_deriv_le (U.continuous_of_le_mul_norm hU)
    (h := ev f) (fun y hy ↦ (hd f).differentiableAt
      (isOpen_ball.mem_nhds (ofReal_mem_ball_of_abs_le_half hr (habs hy))))
    (fun y hy ↦ by
      simpa [iteratedDeriv_one, pow_one] using
        apply_iteratedDeriv_le_two_mul_interpDist hU hr hd hM hR hθ 1 (habs hy) f) hx
  simpa using h

/-- **The second-order Taylor remainder along a slice** (Supplement, `lem:carried-differences`): on
the real segment `0 ≤ x ≤ r / 2`, `U (ev_f(x) - ev_f(0) - x ev_f'(0)) ≤ 2 C_2 r^{-2} D_θ(f) x^2`.
The derivative `ev_f'` moves by at most `2 C_2 r^{-2} D_θ(f) y` on `[0, y]`, and integrating once
more costs the factor `x`. -/
theorem apply_sub_apply_zero_sub_smul_deriv_le_interpDist (hU : ∀ y, U y ≤ 2 * ‖y‖) (hr : 0 < r)
    (hd : ∀ g, DifferentiableOn ℂ (ev g) (ball 0 r)) (hM : ∀ g, ∀ z ∈ ball 0 r, ‖ev g z‖ ≤ M g)
    (hR : ∀ g, ∀ x : ℝ, |x| ≤ r / 2 → U (ev g x) ≤ R g) (hθ : θ ∈ Icc (0 : ℝ) (1 / 2))
    {x : ℝ} (hx : x ∈ Icc 0 (r / 2)) (f : V) :
    U (ev f x - ev f 0 - (x : ℂ) • deriv (ev f) 0) ≤
      2 * (derivConst 2 * r⁻¹ ^ 2) * interpDist M R θ f * x ^ 2 := by
  have hUc := U.continuous_of_le_mul_norm hU
  have habs {y : ℝ} (hy : y ∈ Icc 0 (r / 2)) : |y| ≤ r / 2 := (abs_of_nonneg hy.1).trans_le hy.2
  have hdiff {y : ℝ} (hy : y ∈ Icc 0 (r / 2)) {h : ℂ → W} (hh : DifferentiableOn ℂ h (ball 0 r)) :
      DifferentiableAt ℂ h y :=
    hh.differentiableAt (isOpen_ball.mem_nhds (ofReal_mem_ball_of_abs_le_half hr (habs hy)))
  have hd' : DifferentiableOn ℂ (deriv (ev f)) (ball 0 r) := (hd f).deriv isOpen_ball
  have hC₂ : ∀ y ∈ Icc 0 (r / 2), U (deriv (deriv (ev f)) y) ≤
      2 * (derivConst 2 * r⁻¹ ^ 2) * interpDist M R θ f := fun y hy ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      apply_iteratedDeriv_le_two_mul_interpDist hU hr hd hM hR hθ 2 (habs hy) f
  have hC : 0 ≤ 2 * (derivConst 2 * r⁻¹ ^ 2) * interpDist M R θ f := by
    have := Polynomial.Chebyshev.derivConst_nonneg 2
    have := interpDist_nonneg M R θ f
    positivity
  generalize 2 * (derivConst 2 * r⁻¹ ^ 2) * interpDist M R θ f = C at hC₂ hC ⊢
  -- the derivative moves by at most `C y ≤ C x` on `[0, y]`
  have hderiv {y : ℝ} (hy : y ∈ Icc 0 x) : U (deriv (ev f) y - deriv (ev f) 0) ≤ C * x := by
    have h := U.apply_comp_ofReal_sub_le_of_apply_deriv_le hUc (h := deriv (ev f))
      (fun z hz ↦ hdiff hz hd') hC₂ ⟨hy.1, hy.2.trans hx.2⟩
    rw [sub_zero, Complex.ofReal_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hy.2 hC)
  -- the Taylor remainder `z ↦ ev_f(z) - z ev_f'(0)` has the derivative `ev_f'(z) - ev_f'(0)`
  have htaylor {y : ℝ} (hy : y ∈ Icc 0 (r / 2)) :
      HasDerivAt (fun z : ℂ ↦ ev f z - z • deriv (ev f) 0) (deriv (ev f) y - deriv (ev f) 0) y := by
    simpa using (hdiff hy (hd f)).hasDerivAt.fun_sub ((hasDerivAt_id (y : ℂ)).smul_const _)
  have h := U.apply_comp_ofReal_sub_le_of_apply_deriv_le hUc
    (h := fun z : ℂ ↦ ev f z - z • deriv (ev f) 0) (a := 0) (b := x)
    (fun y hy ↦ (htaylor ⟨hy.1, hy.2.trans hx.2⟩).differentiableAt)
    (fun y hy ↦ by rw [(htaylor ⟨hy.1, hy.2.trans hx.2⟩).deriv]; exact hderiv hy)
    (right_mem_Icc.2 hx.1)
  rw [sub_right_comm]
  simpa [sq, mul_assoc] using h

/-- **The two slices chained** (Supplement, `lem:carried-differences`, "Cauchy's estimate, to
second order in the constant and first order in the remainder and source").  Let `A` and `B` be
slices of radii `s, t ≥ 2`, with the separate bounds `M` on their discs and the real bounds `R` on
their real half segments.  If `f` has a vanishing jet of order one at the start of `A` in `U`, and
the end of `A` joins the start of `B` in `U`, then
`U (B_f(1)) ≤ 2 (C_2 s^{-2} + C_1 t^{-1}) D_θ(f)`.  No vanishing is asked of the approximants. -/
theorem le_interpDist_of_two_slices {A B : V →+ ℂ → W} {s t : ℝ} (hU : ∀ y, U y ≤ 2 * ‖y‖)
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hθ : θ ∈ Icc (0 : ℝ) (1 / 2))
    (hdA : ∀ g, DifferentiableOn ℂ (A g) (ball 0 s))
    (hdB : ∀ g, DifferentiableOn ℂ (B g) (ball 0 t))
    (hMA : ∀ g, ∀ z ∈ ball 0 s, ‖A g z‖ ≤ M g) (hMB : ∀ g, ∀ z ∈ ball 0 t, ‖B g z‖ ≤ M g)
    (hRA : ∀ g, ∀ x : ℝ, |x| ≤ s / 2 → U (A g x) ≤ R g)
    (hRB : ∀ g, ∀ x : ℝ, |x| ≤ t / 2 → U (B g x) ≤ R g) {f : V} (hA₀ : U (A f 0) = 0)
    (hA₁ : U (deriv (A f) 0) = 0) (hAB : U (B f 0 - A f 1) = 0) :
    U (B f 1) ≤ 2 * (derivConst 2 * s⁻¹ ^ 2 + derivConst 1 * t⁻¹) * interpDist M R θ f := by
  have hA := apply_sub_apply_zero_sub_smul_deriv_le_interpDist hU (by linarith) hdA hMA hRA hθ
    (x := 1) ⟨zero_le_one, by linarith⟩ f
  have hB := apply_sub_apply_zero_le_interpDist hU (by linarith) hdB hMB hRB hθ
    (x := 1) ⟨zero_le_one, by linarith⟩ f
  simp only [Complex.ofReal_one, one_smul, one_pow, mul_one] at hA hB
  have hsplit : B f 1 = (B f 1 - B f 0) + (B f 0 - A f 1) + (A f 1 - A f 0 - deriv (A f) 0) +
      A f 0 + deriv (A f) 0 := by abel
  have htri : U (B f 1) ≤ U (B f 1 - B f 0) + U (B f 0 - A f 1) +
      U (A f 1 - A f 0 - deriv (A f) 0) + U (A f 0) + U (deriv (A f) 0) := by
    conv_lhs => rw [hsplit]
    refine (map_add_le_add U _ _).trans ?_
    gcongr
    refine (map_add_le_add U _ _).trans ?_
    gcongr
    refine (map_add_le_add U _ _).trans ?_
    gcongr
    exact map_add_le_add U _ _
  rw [hA₀, hA₁, hAB] at htri
  linarith

end Slices

section Paired

variable {𝓣 P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : Submodule ℂ (lp (fun _ : 𝓣 ↦ E) ∞)} {V' : Submodule ℂ (lp (fun _ : P ↦ E) ∞)}
  [CompleteSpace V'] {Q : Set (𝓣 × 𝓣)} {Q' : Set (P × P)} {φ ψ : ℂ → P → 𝓣}
  {S T : V →ₗ[ℂ] ℂ → V'} {θ s t : ℝ}

/-- **The two slices chained, for pairs of readings** (Supplement, `lem:carried-differences`):
`le_interpDist_of_two_slices` for two slicings `S` and `T` of the readings, of radii `s, t ≥ 2`,
in the oscillation over the real paired readings `Q'` of the other arguments.  The pairs `Q'` give
pairs in `Q` at the real points of the half segments. -/
theorem IsHolomorphicSlicing.pairedOsc_le_of_two_slices (hS : IsHolomorphicSlicing φ s S)
    (hT : IsHolomorphicSlicing ψ t T) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hQS : ∀ x : ℝ, |x| ≤ s / 2 → ∀ p p', (p, p') ∈ Q' → (φ x p, φ x p') ∈ Q)
    (hQT : ∀ x : ℝ, |x| ≤ t / 2 → ∀ p p', (p, p') ∈ Q' → (ψ x p, ψ x p') ∈ Q)
    (hθ : θ ∈ Icc (0 : ℝ) (1 / 2)) {f : V} (hS₀ : pairedOsc V' Q' (S f 0) = 0)
    (hS₁ : pairedOsc V' Q' (deriv (S f) 0) = 0) (hST : pairedOsc V' Q' (T f 0 - S f 1) = 0) :
    pairedOsc V' Q' (T f 1) ≤
      2 * (derivConst 2 * s⁻¹ ^ 2 + derivConst 1 * t⁻¹) * pairedDist V Q θ f :=
  le_interpDist_of_two_slices (M := normSeminorm ℂ V) (R := pairedOsc V Q)
    (A := S.toAddMonoidHom) (B := T.toAddMonoidHom)
    (fun y ↦ lp.oscSeminorm_le_two_mul_norm (𝕜 := ℂ) (Q := Q') (y : lp (fun _ : P ↦ E) ∞)) hs ht hθ
    hS.differentiableOn hT.differentiableOn hS.norm_le hT.norm_le
    (fun g x hx ↦ hS.oscSeminorm_le
      (ofReal_mem_ball_of_abs_le_half (by linarith) hx) (hQS x hx) g)
    (fun g x hx ↦ hT.oscSeminorm_le
      (ofReal_mem_ball_of_abs_le_half (by linarith) hx) (hQT x hx) g) hS₀ hS₁ hST

end Paired
