module

public import CoreLean.ParameterExpansion

@[expose] public section

/-!
# The expansion in parameters on the open polydisc — Core `lem:parameter-expansion`

Upstream's `CoreLean/ParameterExpansion.lean` proves the expansion in parameters
(`ParamExp.expansion`, `ParamExp.norm_term_le_div_pow`, `ParamExp.term_eq_zero`,
`ParamExp.parameter_expansion`) for a function `f : (ι → ℂ) → E` with values in a complex Banach
space, analytic and bounded on a *closed* polydisc. The Core (`lem:parameter-expansion`) asks for
holomorphy and the bound on the *open* polydisc `|s(Δ)| < e^{κ₁}` only, and this is what its
applications provide (the form `𝓗°(s)` is holomorphic on the open polydisc, Core §12.2). This file
states the lemma in the Core's form, on the open ball `ball 0 r` of `ι → ℂ` with the sup norm (the
open polydisc of radius `r`), and derives it from upstream's statements.

## Main statements

* `ParamExp.poly_const_eq_closedBall`: upstream's polydisc of constant radius is the closed ball.
* `ParamExp.expansion_of_ball`: `eq:parameter-expansion`, first part, `f(s_l = 1) = Σ_{σ ⊆ l} f_σ`,
  for `f` analytic on the open polydisc of a radius `r > 1`, at a base point `s` of the polydisc
  (the values of the variables outside `l`).
* `ParamExp.norm_term_le_div_pow_of_ball`: `|f_σ| ≤ F (r - 1)^{-#σ}` for `f` bounded by `F` on the
  open polydisc of radius `r > 1`, at a base point of the polydisc.
* `ParamExp.norm_term_le_of_ball`: the Core's bound `|f_σ| ≤ F e^{-(κ₁ - 1)#σ}` for `κ₁ ≥ 1`.
* `ParamExp.term_eq_zero_of_ball`: the last statement of the lemma, `f_σ = 0` if `f(s_σ)` does not
  depend on `s(Δ)` for some `Δ ∈ σ`.
* `ParamExp.parameter_expansion_of_ball`: the lemma for all the variables of `ι`, as the Core states
  it.

## Implementation notes

As upstream, `f` is a function of all the parameters `s ∈ ℂ^ι`, the parameters of the expansion are
listed by a list `l` without repetitions (the Core's `σ₀ = l.toFinset`), and `f_σ = term l σ f 0`
is the iterated integral over `[0,1]^σ` in the order of `l` of the derivatives in the variables of
`σ`, at the point which vanishes outside `σ`. The parameters outside `l` are kept at the values of
a base point `s` of the polydisc (`term l σ f s`), as when the Core expands in some parameters with
the others fixed; at `s = 0` and for `l` listing all of `ι` this is the Core's statement on
`ℂ^{σ₀}`. `term` iterates the expansion in the order of `l`; it is the Core's integral of the
mixed derivative over `[0,1]^σ` (`ParamExp.coeff`), and so independent of the order of `l`, by
`ParamExp.term_eq_coeff` and `ParamExp.term_eq_of_perm` in `Core/ParameterCoefficient.lean`,
which also states the lemma with the Core's coefficients. Holomorphy on the open polydisc is
analyticity at each of its points (`AnalyticOnNhd`). The bound is upstream's at each radius
`R ∈ (1, r)`, and its limit as `R → r`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-expansion`,
  `eq:parameter-expansion`.
-/

open Metric Filter Topology

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [DecidableEq ι] in
/-- Upstream's closed polydisc of constant radius `R ≥ 0` is the closed ball of radius `R` of
`ι → ℂ` with the sup norm. -/
theorem poly_const_eq_closedBall {R : ℝ} (hR : 0 ≤ R) :
    Poly (fun _ : ι => R) = closedBall (0 : ι → ℂ) R := by
  ext p
  simp [Poly, pi_norm_le_iff_of_nonneg hR]

omit [DecidableEq ι] in
/-- The closed polydisc of a radius `R ∈ [0, r)` lies in the open polydisc of radius `r`. -/
theorem poly_const_subset_ball {R r : ℝ} (hR : 0 ≤ R) (hRr : R < r) :
    Poly (fun _ : ι => R) ⊆ ball (0 : ι → ℂ) r := by
  rw [poly_const_eq_closedBall hR]
  exact closedBall_subset_ball hRr

omit [DecidableEq ι] [Fintype ι] in
/-- The origin lies in the closed polydisc of a radius `R ≥ 0`. -/
theorem zero_mem_poly_const {R : ℝ} (hR : 0 ≤ R) : (0 : ι → ℂ) ∈ Poly (fun _ : ι => R) :=
  fun _ => by simpa using hR

omit [DecidableEq ι] in
/-- A point of the open polydisc of a radius `r > 1` lies in the closed polydisc of some radius
`R ∈ (1, r)`, which lies in the open one. -/
theorem exists_mem_poly_const_subset_ball {r : ℝ} (hr : 1 < r) {s : ι → ℂ}
    (hs : s ∈ ball (0 : ι → ℂ) r) :
    ∃ R, 1 < R ∧ s ∈ Poly (fun _ : ι => R) ∧ Poly (fun _ : ι => R) ⊆ ball (0 : ι → ℂ) r := by
  have hs' : ‖s‖ < r := by simpa using hs
  obtain ⟨R, hR, hRr⟩ := exists_between (max_lt hr hs')
  have hR0 : 0 ≤ R := zero_le_one.trans ((le_max_left _ _).trans hR.le)
  refine ⟨R, (le_max_left _ _).trans_lt hR, ?_, poly_const_subset_ball hR0 hRr⟩
  rw [poly_const_eq_closedBall hR0]
  simpa using (le_max_right _ _).trans hR.le

/-- `eq:parameter-expansion`, first part, on the open polydisc, at a base point: for `f` analytic on
the open polydisc of a radius `r > 1` and `s` in it, `f(s') = Σ_{σ ⊆ l} f_σ(s)` at the point `s'`
which is `1` in the variables of `l` and `s` elsewhere, the terms being formed with the variables
outside `l` kept at their values in `s`. -/
theorem expansion_of_ball (l : List ι) (hl : l.Nodup) {r : ℝ} (hr : 1 < r) (f : (ι → ℂ) → E)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (s : ι → ℂ) (hs : s ∈ ball (0 : ι → ℂ) r) :
    f (setOne l s) = ∑ σ ∈ l.toFinset.powerset, term l σ f s := by
  obtain ⟨R, h1R, hsR, hsub⟩ := exists_mem_poly_const_subset_ball hr hs
  exact expansion l hl (fun _ _ => h1R.le) f (fun p hp => hf p (hsub hp)) s hsR

/-- `eq:parameter-expansion`, the bound at the radius `r` of the open polydisc: for `f` analytic
and bounded by `F` on the open polydisc of a radius `r > 1` and a base point `s` in it,
`|f_σ| ≤ F (r - 1)^{-#σ}`. -/
theorem norm_term_le_div_pow_of_ball (l : List ι) (hl : l.Nodup) {r : ℝ} (hr : 1 < r)
    (f : (ι → ℂ) → E) (hf : AnalyticOnNhd ℂ f (ball 0 r)) {F : ℝ}
    (hF : ∀ p ∈ ball (0 : ι → ℂ) r, ‖f p‖ ≤ F) {σ : Finset ι} (hσ : σ ⊆ l.toFinset)
    (s : ι → ℂ) (hs : s ∈ ball (0 : ι → ℂ) r) :
    ‖term l σ f s‖ ≤ F / (r - 1) ^ σ.card := by
  have hs' : ‖s‖ < r := by simpa using hs
  -- the bound at each radius `R ∈ (max 1 ‖s‖, r)`
  have hR : ∀ R ∈ Set.Ioo (max 1 ‖s‖) r, ‖term l σ f s‖ ≤ F / (R - 1) ^ σ.card := fun R hR => by
    have h1R : 1 < R := (le_max_left _ _).trans_lt hR.1
    have hR0 : 0 ≤ R := zero_le_one.trans h1R.le
    have hsub := poly_const_subset_ball (ι := ι) hR0 hR.2
    refine norm_term_le_div_pow l hl h1R (fun _ _ => rfl) f (fun p hp => hf p (hsub hp))
      (fun p hp => hF p (hsub hp)) σ hσ s ?_
    rw [poly_const_eq_closedBall hR0]
    simpa using (le_max_right _ _).trans hR.1.le
  -- and its limit as `R → r`
  have hcont : ContinuousAt (fun R : ℝ => F / (R - 1) ^ σ.card) r :=
    continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow _)
      (pow_ne_zero _ (by linarith))
  exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT (max_lt hr hs')) hR)

/-- `eq:parameter-expansion`, the bound: for `κ₁ ≥ 1`, `f` analytic and bounded by `F` on the
open polydisc `|s(Δ)| < e^{κ₁}`, and a base point `s` in it, `|f_σ| ≤ F e^{-(κ₁ - 1)#σ}`. -/
theorem norm_term_le_of_ball (l : List ι) (hl : l.Nodup) {κ₁ : ℝ} (hκ : 1 ≤ κ₁)
    (f : (ι → ℂ) → E) (hf : AnalyticOnNhd ℂ f (ball 0 (Real.exp κ₁))) {F : ℝ}
    (hF : ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖f p‖ ≤ F) {σ : Finset ι}
    (hσ : σ ⊆ l.toFinset) (s : ι → ℂ) (hs : s ∈ ball (0 : ι → ℂ) (Real.exp κ₁)) :
    ‖term l σ f s‖ ≤ F * Real.exp (-(κ₁ - 1) * σ.card) := by
  have he : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 (by linarith)
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF s hs)
  exact (norm_term_le_div_pow_of_ball l hl he f hf hF hσ s hs).trans
    (div_exp_sub_one_pow_le hκ hF0 _)

/-- `lem:parameter-expansion`, the last statement, on the open polydisc: if `f` is analytic on the
open polydisc of a radius `r > 1` and, at the points of the polydisc which vanish outside `σ`,
`f` does not depend on `s(Δ)` for some `Δ ∈ σ`, then `f_σ = 0`. -/
theorem term_eq_zero_of_ball (l : List ι) {σ : Finset ι} (hσ : σ ⊆ l.toFinset) {r : ℝ}
    (hr : 1 < r) (f : (ι → ℂ) → E) (hf : AnalyticOnNhd ℂ f (ball 0 r)) {Δ : ι} (hΔ : Δ ∈ σ)
    (hind : ∀ p ∈ ball (0 : ι → ℂ) r, (∀ i ∉ σ, p i = 0) → f p = f (Function.update p Δ 0)) :
    term l σ f 0 = 0 := by
  obtain ⟨R, h1R, hRr⟩ := exists_between hr
  have hsub := poly_const_subset_ball (ι := ι) (zero_le_one.trans h1R.le) hRr
  exact term_eq_zero l hσ h1R f (fun p hp => hf p (hsub hp)) hΔ fun p hp => hind p (hsub hp)

/-- `lem:parameter-expansion`, `eq:parameter-expansion`, as the Core states it: for `κ₁ ≥ 1` and
`f` analytic and bounded by `F` on the open polydisc `|s(Δ)| < e^{κ₁}` of `ℂ^ι`, and the variables
listed by `l`, `f(1, …, 1) = Σ_{σ ⊆ ι} f_σ` and `|f_σ| ≤ F e^{-(κ₁ - 1)#σ}`, where
`f_σ = term l σ f 0`. The last statement of the lemma is `term_eq_zero_of_ball`; the forms at a
base point are `expansion_of_ball` and `norm_term_le_of_ball`. Here `term l σ f 0` iterates the
expansion in the order of `l`; it is the Core's integral of the mixed derivative over `[0,1]^σ`
(`ParamExp.term_eq_coeff`), and the lemma with the Core's coefficients is
`ParamExp.parameter_expansion_coeff_of_ball` (`Core/ParameterCoefficient.lean`). -/
theorem parameter_expansion_of_ball (l : List ι) (hl : l.Nodup) (hlu : ∀ i, i ∈ l) {κ₁ : ℝ}
    (hκ : 1 ≤ κ₁) (f : (ι → ℂ) → E) (hf : AnalyticOnNhd ℂ f (ball 0 (Real.exp κ₁))) {F : ℝ}
    (hF : ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖f p‖ ≤ F) :
    f (fun _ => 1) = ∑ σ ∈ (Finset.univ : Finset ι).powerset, term l σ f 0 ∧
      ∀ σ : Finset ι, ‖term l σ f 0‖ ≤ F * Real.exp (-(κ₁ - 1) * σ.card) := by
  have hfin : l.toFinset = Finset.univ := by ext i; simp [hlu i]
  have hset : setOne l 0 = fun _ => (1 : ℂ) := by funext i; simp [setOne, hlu i]
  have he : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 (by linarith)
  have h0 : (0 : ι → ℂ) ∈ ball (0 : ι → ℂ) (Real.exp κ₁) := mem_ball_self (by linarith)
  refine ⟨?_, fun σ => norm_term_le_of_ball l hl hκ f hf hF (by simp [hfin]) 0 h0⟩
  rw [← hset, ← hfin]
  exact expansion_of_ball l hl he f hf 0 h0

end ParamExp

end CoreLean
