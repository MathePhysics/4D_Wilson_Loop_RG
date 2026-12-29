module

public import CoreLean.WilsonLoop.Core.ParameterCoefficientHolomorphy
public import CoreLean.WilsonLoop.Core.ParameterCoefficientProd
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz

/-!
# The coefficients of the expansion in parameters: Cauchy and Schwarz on closed polydiscs

The Core's coefficient `f_σ = ∫_{[0,1]^σ} (∏_{Δ ∈ σ} ∂/∂s(Δ)) f(s_σ) ds` (`ParamExp.coeff`) is
bounded by Cauchy's estimate in each parameter of `σ` on the circle of radius `R - 1` about a
point of `[0, 1]`: `|f_σ| ≤ F (R - 1)^{-#σ}` if `f` is analytic and bounded by `F` on the closed
polydisc `|s(Δ)| ≤ R` of the parameters of `σ`, the other parameters being fixed.  If `f = Φ(t; ·)`
depends holomorphically on further variables `t = (t_Y)_Y` on a closed polydisc `|t_Y| ≤ T_Y`,
and `Φ(t; ·)` does not depend on some parameter of `σ` as soon as one `t_Y` vanishes, the
coefficient vanishes there, and the lemma of Schwarz in each `t_Y` adds the factor
`∏_Y |t_Y| / T_Y`.  This is the analytic part of the proofs of `[WL]` `lem:tensor-size` and
`lem:tensor-members`: there `Φ(s, t)` is the tensor product of the transports at the
configuration `e^{iη 𝐇(s, t B')} e^{iη a'} U`, the variable `t_Y` scales the fluctuation field on
the component `Y`, `T_Y = ε_H / |B'|_Y`, and the tensor `Y_G` is the coefficient at `t = 1`.

## Main definitions

* `ParamExp.closedPolydisc σ R s`: the points of `ℂ^ι` with `|p(Δ)| ≤ R` for `Δ ∈ σ` which agree
  with `s` outside `σ`; `ParamExp.closedPolydisc_eq_pi` writes it as a product set, as
  `ParamExp.poly_eq_pi` does upstream's `Poly ρ`.

## Main statements

* `ParamExp.norm_coeff_le_div_pow_of_closedPolydisc`: `|f_σ| ≤ F (R - 1)^{-#σ}` for `f` analytic
  and bounded by `F` on the closed polydisc of a radius `R > 1` (`eq:parameter-expansion`, at
  any base point, with analyticity on the slice through the base point only);
  `ParamExp.norm_coeff_le_of_closedPolydisc` is the form `F e^{-(κ₁ - 1)#σ}` at `R = e^{κ₁}`.
* `ParamExp.norm_coeff_le_div_pow_mul_prod`: the coefficient of `Φ(t; ·)` is at most
  `F (R - 1)^{-#σ} ∏_Y |t_Y| / T_Y` (the first two steps of the proof of `lem:tensor-size`);
  `ParamExp.norm_coeff_one_le_mul_exp_mul_prod_inv` is its form at `t = 1`, `R = e^{κ₁}`,
  `F e^{-(κ₁ - 1)#σ} ∏_Y T_Y⁻¹`.

## Implementation notes

Upstream's `ParamExp.Poly ρ` is the closed polydisc in all the parameters; `closedPolydisc σ R s`
is its slice through `s` in the parameters of `σ`, on which alone the coefficient at `s` reads
`f`, so the analyticity and the bound are asked there only.

The source applies the lemma of Schwarz to the integrand `∏_{Δ} ∂_{s(Δ)} Φ(s, t)` at each real
`s` and Cauchy's estimate afterwards; here Cauchy's estimate bounds the coefficient first, for each
`t`, and the lemma of Schwarz is applied to the coefficient as a function of `t`, which is
holomorphic in `t` (`ParamExp.differentiableOn_coeff`).  The bound is the same.

## References

* `[WL]` (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), the proofs of
  `lem:tensor-size` and `lem:tensor-members`.
* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-expansion`.
-/

@[expose] public section

open Metric Set Function

noncomputable section

namespace CoreLean.ParamExp

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### The closed polydisc through a base point -/

/-- The closed polydisc of radius `R` in the parameters of `σ` through the base point `s`: the
points `p` of `ℂ^ι` with `|p(Δ)| ≤ R` for `Δ ∈ σ` and `p = s` outside `σ`. -/
def closedPolydisc (σ : Finset ι) (R : ℝ) (s : ι → ℂ) : Set (ι → ℂ) :=
  {p | (∀ i ∈ σ, ‖p i‖ ≤ R) ∧ ∀ i ∉ σ, p i = s i}

@[simp]
theorem mem_closedPolydisc {σ : Finset ι} {R : ℝ} {s p : ι → ℂ} :
    p ∈ closedPolydisc σ R s ↔ (∀ i ∈ σ, ‖p i‖ ≤ R) ∧ ∀ i ∉ σ, p i = s i :=
  Iff.rfl

/-- The closed polydisc reads the base point outside `σ` only. -/
theorem closedPolydisc_congr {σ : Finset ι} {R : ℝ} {s s' : ι → ℂ}
    (h : ∀ i ∉ σ, s i = s' i) : closedPolydisc σ R s = closedPolydisc σ R s' := by
  ext p
  simp +contextual [h]

section Pi

variable [DecidableEq ι]

/-- The closed polydisc through `s` is the product of the closed discs `B̄(0, R)` in the
parameters of `σ` and of the points `{s i}` outside `σ`. -/
theorem closedPolydisc_eq_pi (σ : Finset ι) (R : ℝ) (s : ι → ℂ) :
    closedPolydisc σ R s = univ.pi fun i ↦ if i ∈ σ then closedBall 0 R else {s i} := by
  ext p
  simp only [mem_closedPolydisc, mem_pi, mem_univ, true_implies]
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · by_cases hi : i ∈ σ
    · simpa [hi] using h.1 i hi
    · simpa [hi] using h.2 i hi
  · simpa [hi] using h i
  · simpa [hi] using h i

/-- The point `p` on `σ` completed by `s'` lies in the closed polydisc through `s` iff `p` is in
the disc of radius `R` on `σ` and `s'` agrees with `s` outside `σ`. -/
@[simp]
theorem piecewise_mem_closedPolydisc_iff {σ : Finset ι} {R : ℝ} {p s s' : ι → ℂ} :
    σ.piecewise p s' ∈ closedPolydisc σ R s ↔ (∀ i ∈ σ, ‖p i‖ ≤ R) ∧ ∀ i ∉ σ, s' i = s i := by
  simp +contextual [mem_closedPolydisc, Finset.piecewise_eq_of_mem,
    Finset.piecewise_eq_of_notMem]

/-- The point which vanishes in the parameters of `σ` and is `s` elsewhere lies in the closed
polydisc of a radius `R ≥ 0`. -/
theorem piecewise_zero_mem_closedPolydisc {σ : Finset ι} {R : ℝ} (hR : 0 ≤ R)
    (s : ι → ℂ) : σ.piecewise (0 : ι → ℂ) s ∈ closedPolydisc σ R s :=
  piecewise_mem_closedPolydisc_iff.2 ⟨fun i _ ↦ by simpa using hR, fun _ _ ↦ rfl⟩

end Pi

/-- Upstream's closed polydisc `Poly ρ` is the product of the closed discs `B̄(0, ρ i)`. -/
theorem poly_eq_pi (ρ : ι → ℝ) : Poly ρ = univ.pi fun i ↦ closedBall (0 : ℂ) (ρ i) := by
  ext p
  simp [Poly]

/-- The closed polydisc through `s` lies in upstream's polydisc `Poly ρ` if `R ≤ ρ` on `σ` and
`‖s‖ ≤ ρ` outside `σ`. -/
theorem closedPolydisc_subset_poly {σ : Finset ι} {R : ℝ} {s : ι → ℂ} {ρ : ι → ℝ}
    (hσ : ∀ i ∈ σ, R ≤ ρ i) (hs : ∀ i ∉ σ, ‖s i‖ ≤ ρ i) : closedPolydisc σ R s ⊆ Poly ρ := by
  classical
  rw [closedPolydisc_eq_pi, poly_eq_pi]
  refine pi_mono fun i _ ↦ ?_
  by_cases hi : i ∈ σ
  · simpa [hi] using closedBall_subset_closedBall (hσ i hi)
  · simpa [hi] using hs i hi

/-- For `R ≥ 1` the unit box of `σ` at `s` lies in the closed polydisc of radius `R`. -/
theorem unitBox_subset_closedPolydisc {σ : Finset ι} {R : ℝ} (hR : 1 ≤ R) (s : ι → ℂ) :
    unitBox σ s ⊆ closedPolydisc σ R s := by
  rintro p ⟨hp, hp'⟩
  refine ⟨fun i hi ↦ ?_, hp'⟩
  obtain ⟨t, ht, e⟩ := hp i hi
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2.trans hR

/-! ### Cauchy's estimate on the closed polydisc -/

variable [DecidableEq ι] [Fintype ι] [CompleteSpace E]

/-- `eq:parameter-expansion`, the bound, on the closed polydisc through the base point: if `f` is
analytic and bounded by `F` on the closed polydisc of a radius `R > 1` in the parameters of `σ`
through `s`, then `|f_σ| ≤ F (R - 1)^{-#σ}`.  Cauchy's estimate in each parameter of `σ`, on the
circle of radius `R - 1` about a point of `[0, 1]` (upstream's `ParamExp.norm_term_le_div_pow`). -/
theorem norm_coeff_le_div_pow_of_closedPolydisc (σ : Finset ι) {R : ℝ} (hR : 1 < R)
    {f : (ι → ℂ) → E} {s : ι → ℂ} (hf : AnalyticOnNhd ℂ f (closedPolydisc σ R s)) {F : ℝ}
    (hF : ∀ p ∈ closedPolydisc σ R s, ‖f p‖ ≤ F) :
    ‖coeff σ f s‖ ≤ F / (R - 1) ^ σ.card := by
  -- the base point with the parameters of `σ` at `0`, and `f` read on the slice through it
  set s' : ι → ℂ := σ.piecewise (0 : ι → ℂ) s
  have hs' : ∀ i ∉ σ, s i = s' i := fun i hi ↦ by simp [s', hi]
  rw [closedPolydisc_congr hs'] at hf hF
  set ρ : ι → ℝ := fun i ↦ if i ∈ σ then R else ‖s' i‖
  set g : (ι → ℂ) → E := fun p ↦ f (σ.piecewise p s')
  have hmem : ∀ p ∈ Poly ρ, σ.piecewise p s' ∈ closedPolydisc σ R s' := fun p hp ↦
    piecewise_mem_closedPolydisc_iff.2 ⟨fun i hi ↦ by simpa [hi, ρ] using hp i, fun _ _ ↦ rfl⟩
  have hg : ∀ p ∈ Poly ρ, AnalyticAt ℂ g p := fun p hp ↦
    (hf _ (hmem p hp)).comp (f := fun q : ι → ℂ ↦ σ.piecewise q s')
      (analyticAt_id.finsetPiecewise analyticAt_const)
  have hsub : closedPolydisc σ R s' ⊆ Poly ρ :=
    closedPolydisc_subset_poly (fun i hi ↦ by simp [ρ, hi]) fun i hi ↦ by simp [ρ, hi]
  have hbox := (unitBox_subset_closedPolydisc hR.le s').trans hsub
  rw [coeff_congr_base hs', ← coeff_comp_piecewise
    (hf.mono (unitBox_subset_closedPolydisc hR.le s')), ← term_eq_coeff (Finset.nodup_toList σ)
    (by simp) (fun i hi hiσ ↦ absurd (Finset.mem_toList.1 hi) hiσ) fun p hp ↦ hg p (hbox hp)]
  exact norm_term_le_div_pow _ (Finset.nodup_toList σ) hR (fun i hi ↦ by
    simp [ρ, Finset.mem_toList.1 hi]) g hg (fun p hp ↦ hF _ (hmem p hp)) σ (by simp) s'
    (hsub ⟨fun i hi ↦ by simpa [s', hi] using (zero_lt_one.trans hR).le, fun _ _ ↦ rfl⟩)

/-- `eq:parameter-expansion`, the bound in the Core's form on the closed polydisc through the
base point: `|f_σ| ≤ F e^{-(κ₁ - 1)#σ}` for `κ₁ ≥ 1` and `f` analytic and bounded by `F` on the
closed polydisc `|s(Δ)| ≤ e^{κ₁}` of the parameters of `σ` through `s`. -/
theorem norm_coeff_le_of_closedPolydisc (σ : Finset ι) {κ₁ : ℝ} (hκ : 1 ≤ κ₁)
    {f : (ι → ℂ) → E} {s : ι → ℂ} (hf : AnalyticOnNhd ℂ f (closedPolydisc σ (Real.exp κ₁) s))
    {F : ℝ} (hF : ∀ p ∈ closedPolydisc σ (Real.exp κ₁) s, ‖f p‖ ≤ F) :
    ‖coeff σ f s‖ ≤ F * Real.exp (-(κ₁ - 1) * σ.card) := by
  have he : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 (by linarith)
  have hF0 : 0 ≤ F := (norm_nonneg _).trans
    (hF _ (piecewise_zero_mem_closedPolydisc (Real.exp_pos κ₁).le s))
  exact (norm_coeff_le_div_pow_of_closedPolydisc σ he hf hF).trans
    (div_exp_sub_one_pow_le hκ hF0 _)

/-! ### The lemma of Schwarz in further variables -/

variable {Γ : Type*} [Fintype Γ]

/-- **The coefficient of a function of further variables which kill parameters**, the first two
steps of the proof of `[WL]` `lem:tensor-size`: let `Φ(t; ·)` depend on `t ∈ ℂ^Γ` in the closed
polydisc `P = ∏_Y B̄(0, T_Y)`, `T_Y > 0`, be analytic and bounded by `F` on the closed polydisc of
a radius `R > 1` in the parameters of `σ` through `s` for each `t ∈ P`, and be holomorphic in
`t ∈ P` at each point of the unit box.  If, whenever one `t_Y` vanishes, `Φ(t; ·)` takes the same
values at `s(Δ) = 0` and `s(Δ) = 1` on the box for some `Δ ∈ σ` (in the source it does not depend
on the parameters of the cubes of `Y` at all), then for `t ∈ P`
`|Φ(t; ·)_σ| ≤ F (R - 1)^{-#σ} ∏_Y |t_Y| / T_Y`.  Cauchy's estimate in the parameters bounds the
coefficient by `F (R - 1)^{-#σ}`; it is holomorphic in `t` and vanishes where one `t_Y` vanishes,
and the lemma of Schwarz in each `t_Y` gives the product. -/
theorem norm_coeff_le_div_pow_mul_prod {σ : Finset ι} {R F : ℝ} (hR : 1 < R) {T : Γ → ℝ}
    (hT : ∀ Y, 0 < T Y) {Φ : (Γ → ℂ) → (ι → ℂ) → E} {s : ι → ℂ}
    (hΦ : ∀ t ∈ univ.pi fun Y ↦ closedBall (0 : ℂ) (T Y),
      AnalyticOnNhd ℂ (Φ t) (closedPolydisc σ R s))
    (hd : ∀ p ∈ unitBox σ s,
      DifferentiableOn ℂ (fun t ↦ Φ t p) (univ.pi fun Y ↦ closedBall (0 : ℂ) (T Y)))
    (hF : ∀ t ∈ univ.pi (fun Y ↦ closedBall (0 : ℂ) (T Y)), ∀ p ∈ closedPolydisc σ R s,
      ‖Φ t p‖ ≤ F)
    (h0 : ∀ t ∈ univ.pi (fun Y ↦ closedBall (0 : ℂ) (T Y)), ∀ Y, t Y = 0 →
      ∃ Δ ∈ σ, ∀ p ∈ unitBox σ s, Φ t (update p Δ 1) = Φ t (update p Δ 0))
    {t : Γ → ℂ} (ht : t ∈ univ.pi fun Y ↦ closedBall (0 : ℂ) (T Y)) :
    ‖coeff σ (Φ t) s‖ ≤ F / (R - 1) ^ σ.card * ∏ Y, ‖t Y‖ / T Y := by
  have hbox := unitBox_subset_closedPolydisc (σ := σ) hR.le s
  refine Complex.norm_le_mul_prod_div_of_eq_zero (g := fun t ↦ coeff σ (Φ t) s) Finset.univ
    (fun Y _ ↦ hT Y) (differentiableOn_coeff (fun t ht ↦ (hΦ t ht).mono hbox) hd)
    (fun t ht ↦ norm_coeff_le_div_pow_of_closedPolydisc σ hR (hΦ t ht) (hF t ht))
    (fun t ht Y _ hY ↦ ?_) ht
  obtain ⟨Δ, hΔ, h⟩ := h0 t ht Y hY
  exact coeff_eq_zero_of_update hΔ ((hΦ t ht).mono hbox) h

/-- **The coefficient at `t = 1`**, the bound of the proof of `[WL]` `lem:tensor-size` before the
transports are estimated (with `T_Y = ε_H / |B'|_Y` and `F = sup ‖Φ‖`; in `lem:tensor-members`,
`T_Y = min(ε_H, r_α) / |B'|_Y`): under the hypotheses of `norm_coeff_le_div_pow_mul_prod` with
`R = e^{κ₁}`, `κ₁ ≥ 1` and `T_Y ≥ 1`, `|Φ(1; ·)_σ| ≤ F e^{-(κ₁ - 1)#σ} ∏_Y T_Y⁻¹`.  The source's
`T_Y = ε_H / |B'|_Y` is infinite when `|B'|_Y = 0`; the radii here are finite, and that case needs
no estimate: `Φ(1; ·)` then does not depend on the parameters of the cubes of `Y`, and
`coeff_eq_zero_of_update` gives `Φ(1; ·)_σ = 0`, which is `eq:tensor-size` there. -/
theorem norm_coeff_one_le_mul_exp_mul_prod_inv {σ : Finset ι} {κ₁ F : ℝ} (hκ : 1 ≤ κ₁)
    {T : Γ → ℝ} (hT : ∀ Y, 1 ≤ T Y) {Φ : (Γ → ℂ) → (ι → ℂ) → E} {s : ι → ℂ}
    (hΦ : ∀ t ∈ univ.pi fun Y ↦ closedBall (0 : ℂ) (T Y),
      AnalyticOnNhd ℂ (Φ t) (closedPolydisc σ (Real.exp κ₁) s))
    (hd : ∀ p ∈ unitBox σ s,
      DifferentiableOn ℂ (fun t ↦ Φ t p) (univ.pi fun Y ↦ closedBall (0 : ℂ) (T Y)))
    (hF : ∀ t ∈ univ.pi (fun Y ↦ closedBall (0 : ℂ) (T Y)),
      ∀ p ∈ closedPolydisc σ (Real.exp κ₁) s, ‖Φ t p‖ ≤ F)
    (h0 : ∀ t ∈ univ.pi (fun Y ↦ closedBall (0 : ℂ) (T Y)), ∀ Y, t Y = 0 →
      ∃ Δ ∈ σ, ∀ p ∈ unitBox σ s, Φ t (update p Δ 1) = Φ t (update p Δ 0)) :
    ‖coeff σ (Φ 1) s‖ ≤ F * Real.exp (-(κ₁ - 1) * σ.card) * ∏ Y, (T Y)⁻¹ := by
  have he : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 (by linarith)
  have h1 : (1 : Γ → ℂ) ∈ univ.pi fun Y ↦ closedBall (0 : ℂ) (T Y) := fun Y _ ↦ by simpa using hT Y
  have hF0 : 0 ≤ F := (norm_nonneg _).trans
    (hF 1 h1 _ (piecewise_zero_mem_closedPolydisc (Real.exp_pos κ₁).le s))
  refine (norm_coeff_le_div_pow_mul_prod he (fun Y ↦ zero_lt_one.trans_le (hT Y)) hΦ hd hF h0
    h1).trans ?_
  simp only [Pi.one_apply, norm_one, one_div]
  gcongr
  · exact Finset.prod_nonneg fun Y _ ↦ inv_nonneg.2 (zero_le_one.trans (hT Y))
  · exact div_exp_sub_one_pow_le hκ hF0 _

end CoreLean.ParamExp
