module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.OneChange
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.MixedCauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz

/-!
# Norms for comparing pairs of values and bounded functions

## Main definitions

* `pairNorm 𝕜 R` adds `R` times the norm of the difference to the usual product norm.
* `lp.pairNorm 𝕜 R e` compares bounded functions on two domains along a map `e : S → T`.
  For nested sets use `Set.inclusion`. The second supremum ranges over all of `T`.
* `pairSup R s` compares two functions on one set, without a bound, in `ℝ≥0∞`.

## Main statements

* `ContinuousMultilinearMap.pairNorm_le` and `ContinuousMultilinearMap.lp_pairNorm_le`
  preserve the operator norm bound. `pairNorm_le_add_mul` and `lp.pairNorm_le_add_mul`
  bound the norms by bounds on the values and on their difference.
  `Multiset.pairNorm_prod_map_le` is the case of a product over a multiset in a normed
  commutative algebra. `FormalMultilinearSeries.pairNorm_sum_le` gives the series estimate,
  including the boundary of convergence of the majorant.
  `lp.pairNorm_tsum_mul_pow_le` gives the power series estimate for bounded functions.
* `LinearMap.lp_pairNorm_le₂` and `lp.pairNorm_smul_le` give the two-factor estimate for
  contractive bilinear maps and scalar multiplication.
* `lp.pairNorm_sub_smul_add_le` bounds the cost of subtracting matching transports scaled by
  the two flat values.
* `ContinuousMultilinearMap.norm_image_sub_le_of_eqOn` bounds the difference of two values when
  some of the variables agree.
* `AnalyticOnNhd.pairNorm_mixedFDeriv_le_of_polydisc` and
  `Complex.pairNorm_le_mul_prod_div_of_eq_zero` give the mixed Cauchy and Schwarz
  estimates with one radius per coordinate.
* `MeasureTheory.pairNorm_integral_le` bounds the pair of integrals by the mass times `𝒩`.
* `iSup_ofReal_pairNorm_le_pairSup` and `pairSup_le_two_mul_iSup_ofReal_pairNorm` compare
  `pairSup` with the supremum of the pointwise norm up to a factor of two.
  `pairSup_le_mul_add_mul` bounds it from estimates of both functions and of their difference.

## Implementation notes

Both norms are definite seminorms obtained from one linear comparison map. This keeps the
usual product topology and avoids competing norm instances. Bounded functions are elements
of `lp` at exponent infinity, with no topology required on their domains. To apply the
analytic estimates to insertions, supply the two functions `u`, `v` of the complex parameters.
At each parameter they must agree with the readings at some `t` and its lift `e t`.
For a polydisc contained in `S`, take `t` to be the parameter itself.

The pullback `lp.funLeftₗ` belongs with `Mathlib/Analysis/Normed/Lp/lpSpace.lean`, and
the product inequality with `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`.

## References

[WL] `lem:pair-norm`, `eq:pair-norm`, used in `prop:torus-consistency`(iii).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Finset Set

section Norms

variable {𝕜 E F S T : Type*} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The two norms of [WL] `lem:pair-norm`(i) with an arbitrary linear comparison map. -/
def pairSeminorm (R : ℝ≥0) (p : F →ₗ[𝕜] E) : Seminorm 𝕜 (E × F) :=
  normSeminorm 𝕜 _ + R • (normSeminorm 𝕜 E).comp
    (LinearMap.fst 𝕜 E F - p.comp (LinearMap.snd 𝕜 E F))

variable (R : ℝ≥0) (p : F →ₗ[𝕜] E)

-- Prefer the two specialisations below, whose right sides omit the scalar field.
@[simp low] theorem pairSeminorm_apply (z : E × F) :
    pairSeminorm R p z = ‖z‖ + R * ‖z.1 - p z.2‖ := rfl

theorem norm_le_pairSeminorm (z : E × F) : ‖z‖ ≤ pairSeminorm R p z := by
  rw [pairSeminorm_apply]
  exact le_add_of_nonneg_right (by positivity)

/-- The weighted difference is at most the norm of the pair ([WL] `eq:pair-norm`). -/
theorem mul_norm_sub_le_pairSeminorm (z : E × F) : R * ‖z.1 - p z.2‖ ≤ pairSeminorm R p z :=
  le_add_of_nonneg_left (norm_nonneg z)

/-- Both seminorms are definite, including at weight zero ([WL] `lem:pair-norm`(i)). -/
@[simp] theorem pairSeminorm_eq_zero_iff {z : E × F} : pairSeminorm R p z = 0 ↔ z = 0 :=
  ⟨fun h ↦ norm_le_zero_iff.mp ((norm_le_pairSeminorm R p z).trans_eq h),
    fun h ↦ h ▸ map_zero _⟩

/-- Increasing the weight increases both norms ([WL] `lem:pair-norm`(i)). -/
theorem monotone_pairSeminorm : Monotone fun r ↦ pairSeminorm r p := by
  intro r r' h z
  rw [pairSeminorm_apply, pairSeminorm_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) (norm_nonneg _)) _

/-- The pair seminorm is continuous for continuous comparisons ([WL] `lem:pair-norm`(i)). -/
theorem continuous_pairSeminorm (hp : Continuous p) : Continuous (pairSeminorm R p) := by
  change Continuous fun z : E × F ↦ ‖z‖ + R * ‖z.1 - p z.2‖
  fun_prop

variable (𝕜)

/-- The norm `N` of a pair of values ([WL] `lem:pair-norm`(i)). -/
abbrev pairNorm (R : ℝ≥0) : Seminorm 𝕜 (E × E) :=
  pairSeminorm R LinearMap.id

@[simp] theorem pairNorm_apply (x y : E) : pairNorm 𝕜 R (x, y) = max ‖x‖ ‖y‖ + R * ‖x - y‖ := rfl

/-- The weighted difference is at most the norm `N` of the pair ([WL] `eq:pair-norm`). -/
theorem mul_norm_sub_le_pairNorm (x y : E) : R * ‖x - y‖ ≤ pairNorm 𝕜 R (x, y) :=
  mul_norm_sub_le_pairSeminorm R LinearMap.id (x, y)

variable {𝕜} in
/-- Bounds of both values and of their difference bound the norm `N` of the pair
([WL] `eq:pair-norm`). -/
theorem pairNorm_le_add_mul {x y : E} {A B : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (h : ‖x - y‖ ≤ B) :
    pairNorm 𝕜 R (x, y) ≤ A + R * B :=
  add_le_add (max_le hx hy) (mul_le_mul_of_nonneg_left h R.coe_nonneg)

/-- The norm `𝒩(f, f') = max(sup_s ‖f‖, sup_s ‖f'‖) + R sup_s ‖f - f'‖` of two functions on one set
([WL] `eq:pair-norm`), in `ℝ≥0∞`. For bounded functions on two domains see `lp.pairNorm`. -/
def pairSup {D E : Type*} [NormedAddCommGroup E] (R : ℝ≥0) (s : Set D) (f f' : D → E) : ℝ≥0∞ :=
  (⨆ x ∈ s, max ‖f x‖ₑ ‖f' x‖ₑ) + R * ⨆ x ∈ s, ‖f x - f' x‖ₑ

section PairSup

variable {D D' D'' E : Type*} [NormedAddCommGroup E] {R : ℝ≥0} {s : Set D} {f f' : D → E}

/-- For one function and `R = 0` the norm `𝒩` of [WL] `eq:pair-norm` is the supremum. -/
@[simp] theorem pairSup_zero_self (s : Set D) (f : D → E) :
    pairSup 0 s f f = ⨆ x ∈ s, ‖f x‖ₑ := by
  simp [pairSup]

/-- The pointwise norm in [WL] `eq:pair-norm`, expressed in `ℝ≥0∞` for taking suprema. -/
private theorem ofReal_pairNorm_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E]
    (R : ℝ≥0) (x y : E) :
    ENNReal.ofReal (pairNorm 𝕜 R (x, y)) = max ‖x‖ₑ ‖y‖ₑ + R * ‖x - y‖ₑ := by
  rw [pairNorm_apply, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_max,
    ENNReal.ofReal_mul R.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm, ofReal_norm,
    ofReal_norm]

/-- The supremum of the norm `N` of the two values at one point is at most the norm `𝒩` of the two
functions ([WL] `eq:pair-norm`). -/
theorem iSup_ofReal_pairNorm_le_pairSup (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E] (R : ℝ≥0)
    (s : Set D) (f f' : D → E) :
    ⨆ x ∈ s, ENNReal.ofReal (pairNorm 𝕜 R (f x, f' x)) ≤ pairSup R s f f' := by
  refine iSup₂_le fun x hx ↦ ?_
  rw [ofReal_pairNorm_apply]
  exact add_le_add (le_iSup₂ (f := fun x (_ : x ∈ s) ↦ max ‖f x‖ₑ ‖f' x‖ₑ) x hx)
    (mul_le_mul' le_rfl (le_iSup₂ (f := fun x (_ : x ∈ s) ↦ ‖f x - f' x‖ₑ) x hx))

/-- On a common set, the norm `𝒩` of [WL] `eq:pair-norm` is at most twice the supremum
of the pointwise norm `N`. Each of the two summands of `𝒩` is bounded by that supremum. -/
theorem pairSup_le_two_mul_iSup_ofReal_pairNorm (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E]
    (R : ℝ≥0) (s : Set D) (f f' : D → E) :
    pairSup R s f f' ≤ 2 * ⨆ x ∈ s, ENNReal.ofReal (pairNorm 𝕜 R (f x, f' x)) := by
  simp only [ofReal_pairNorm_apply, pairSup, two_mul, ENNReal.mul_iSup]
  exact add_le_add (iSup₂_mono fun _ _ ↦ le_self_add) (iSup₂_mono fun _ _ ↦ le_add_self)

/-- A linear bound of suprema which holds for two functions and for their difference holds for the
norm `𝒩`, with the same constants ([WL] `lem:pair-norm`(iii)). -/
theorem pairSup_le_mul_add_mul {t : Set D'} {u : Set D''} {g g' : D' → E} {h h' : D'' → E}
    {a b : ℝ≥0∞}
    (h₁ : ⨆ x ∈ s, ‖f x‖ₑ ≤ a * (⨆ x ∈ t, ‖g x‖ₑ) + b * ⨆ x ∈ u, ‖h x‖ₑ)
    (h₂ : ⨆ x ∈ s, ‖f' x‖ₑ ≤ a * (⨆ x ∈ t, ‖g' x‖ₑ) + b * ⨆ x ∈ u, ‖h' x‖ₑ)
    (h₃ : ⨆ x ∈ s, ‖f x - f' x‖ₑ ≤
      a * (⨆ x ∈ t, ‖g x - g' x‖ₑ) + b * ⨆ x ∈ u, ‖h x - h' x‖ₑ) :
    pairSup R s f f' ≤ a * pairSup R t g g' + b * pairSup R u h h' := by
  have hmax : ⨆ x ∈ s, max ‖f x‖ₑ ‖f' x‖ₑ ≤ a * (⨆ x ∈ t, max ‖g x‖ₑ ‖g' x‖ₑ) +
      b * ⨆ x ∈ u, max ‖h x‖ₑ ‖h' x‖ₑ := by
    refine iSup₂_le fun x hx ↦ max_le ?_ ?_
    · refine ((le_iSup₂ (f := fun x (_ : x ∈ s) ↦ ‖f x‖ₑ) x hx).trans h₁).trans ?_
      gcongr <;> exact le_max_left _ _
    · refine ((le_iSup₂ (f := fun x (_ : x ∈ s) ↦ ‖f' x‖ₑ) x hx).trans h₂).trans ?_
      gcongr <;> exact le_max_right _ _
  exact (add_le_add hmax (mul_le_mul' le_rfl h₃)).trans_eq (by unfold pairSup; ring)

end PairSup

/-- Pull back bounded functions along the map of domains in [WL] `lem:pair-norm`. -/
def lp.funLeftₗ (e : S → T) : lp (fun _ : T ↦ E) ∞ →ₗ[𝕜] lp (fun _ : S ↦ E) ∞ where
  toFun g := ⟨fun s ↦ g (e s), memℓp_infty ⟨‖g‖, forall_mem_range.2 fun s ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero g (e s)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem lp.funLeftₗ_apply (e : S → T) (g : lp (fun _ : T ↦ E) ∞) (s : S) :
    lp.funLeftₗ 𝕜 e g s = g (e s) := rfl

/-- Pullback is a contraction in the supremum norm ([WL] `lem:pair-norm`(i)). -/
theorem lp.norm_funLeftₗ_le (e : S → T) (g : lp (fun _ : T ↦ E) ∞) :
    ‖lp.funLeftₗ 𝕜 e g‖ ≤ ‖g‖ :=
  lp.norm_le_of_forall_le (norm_nonneg _) fun s ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero g (e s)

/-- Pullback is continuous in the supremum norm ([WL] `lem:pair-norm`(ii)). -/
@[fun_prop] theorem lp.continuous_funLeftₗ (e : S → T) :
    Continuous (lp.funLeftₗ 𝕜 e (E := E)) :=
  AddMonoidHomClass.continuous_of_bound (lp.funLeftₗ 𝕜 e) 1 fun u ↦ by
    simpa only [one_mul] using lp.norm_funLeftₗ_le 𝕜 e u

/-- The norm `𝒩` of two bounded functions compared along `e` ([WL] `lem:pair-norm`(i)). -/
abbrev lp.pairNorm (R : ℝ≥0) (e : S → T) :
    Seminorm 𝕜 (lp (fun _ : S ↦ E) ∞ × lp (fun _ : T ↦ E) ∞) :=
  pairSeminorm R (lp.funLeftₗ 𝕜 e)

@[simp] theorem lp.pairNorm_apply (e : S → T) (f : lp (fun _ : S ↦ E) ∞)
    (g : lp (fun _ : T ↦ E) ∞) :
    lp.pairNorm 𝕜 R e (f, g) = max ‖f‖ ‖g‖ + R * ⨆ s, ‖f s - g (e s)‖ := rfl

/-- Uniform bounds on the two functions and on their difference at corresponding points bound
`𝒩` ([WL] `eq:pair-norm`): the two suprema are taken separately. -/
theorem lp.pairNorm_le_add_mul {e : S → T} {f : lp (fun _ : S ↦ E) ∞}
    {g : lp (fun _ : T ↦ E) ∞} {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hf : ∀ s, ‖f s‖ ≤ α)
    (hg : ∀ t, ‖g t‖ ≤ α) (hfg : ∀ s, ‖f s - g (e s)‖ ≤ δ) :
    lp.pairNorm 𝕜 R e (f, g) ≤ α + R * δ :=
  add_le_add (max_le (lp.norm_le_of_forall_le hα hf) (lp.norm_le_of_forall_le hα hg))
    (mul_le_mul_of_nonneg_left (lp.norm_le_of_forall_le hδ hfg) R.coe_nonneg)

/-- Evaluating both functions at corresponding points costs at most `𝒩`
([WL] `eq:pair-norm`, `lem:pair-norm`(i)). -/
theorem lp.pairNorm_apply_le (e : S → T) (f : lp (fun _ : S ↦ E) ∞)
    (g : lp (fun _ : T ↦ E) ∞) (t : S) :
    _root_.pairNorm 𝕜 R (f t, g (e t)) ≤ lp.pairNorm 𝕜 R e (f, g) :=
  add_le_add (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero f t)
    (lp.norm_apply_le_norm ENNReal.top_ne_zero g (e t)))
    (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (f - lp.funLeftₗ 𝕜 e g) t) R.coe_nonneg)

variable {𝕜} {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The two-factor case of [WL] `lem:pair-norm`(ii) for a contractive bilinear map.
The two input spaces may live in different universes. -/
theorem LinearMap.lp_pairNorm_le₂ (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (ρ : ℝ≥0) (e : S → T)
    (f : lp (fun _ : S ↦ E) ∞) (f' : lp (fun _ : T ↦ E) ∞)
    (g : lp (fun _ : S ↦ F) ∞) (g' : lp (fun _ : T ↦ F) ∞)
    {Y : lp (fun _ : S ↦ G) ∞} {Y' : lp (fun _ : T ↦ G) ∞}
    (h : ∀ s, Y s = B (f s) (g s)) (h' : ∀ t, Y' t = B (f' t) (g' t)) :
    lp.pairNorm 𝕜 ρ e (Y, Y') ≤ lp.pairNorm 𝕜 ρ e (f, f') * lp.pairNorm 𝕜 ρ e (g, g') := by
  let d := f - lp.funLeftₗ 𝕜 e f'
  let d' := g - lp.funLeftₗ 𝕜 e g'
  have bound {x : E} {y : F} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖B x y‖ ≤ a * b :=
    (hB x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have hf (s) := le_max_of_le_left (c := ‖f'‖) (lp.norm_apply_le_norm ENNReal.top_ne_zero f s)
  have hg (s) := le_max_of_le_left (c := ‖g'‖) (lp.norm_apply_le_norm ENNReal.top_ne_zero g s)
  have hf' (t) := le_max_of_le_right (b := ‖f‖) (lp.norm_apply_le_norm ENNReal.top_ne_zero f' t)
  have hg' (t) := le_max_of_le_right (b := ‖g‖) (lp.norm_apply_le_norm ENNReal.top_ne_zero g' t)
  have hmax : max ‖Y‖ ‖Y'‖ ≤ max ‖f‖ ‖f'‖ * max ‖g‖ ‖g'‖ :=
    max_le (lp.norm_le_of_forall_le (by positivity) fun s ↦ by rw [h]; exact bound (hf s) (hg s))
      (lp.norm_le_of_forall_le (by positivity) fun t ↦ by rw [h']; exact bound (hf' t) (hg' t))
  have hdiff : ‖Y - lp.funLeftₗ 𝕜 e Y'‖ ≤ ‖d‖ * max ‖g‖ ‖g'‖ + max ‖f‖ ‖f'‖ * ‖d'‖ := by
    refine lp.norm_le_of_forall_le (by positivity) fun s ↦ ?_
    have he : Y s - Y' (e s) = B (d s) (g s) + B (f' (e s)) (d' s) := by
      change _ = B (f s - f' (e s)) (g s) + B (f' (e s)) (g s - g' (e s))
      rw [h, h', map_sub, LinearMap.sub_apply, map_sub]
      abel
    change ‖Y s - Y' (e s)‖ ≤ _
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      (bound (lp.norm_apply_le_norm ENNReal.top_ne_zero d s) (hg s))
      (bound (hf' (e s)) (lp.norm_apply_le_norm ENNReal.top_ne_zero d' s)))
  refine (add_le_add hmax (mul_le_mul_of_nonneg_left hdiff ρ.coe_nonneg)).trans ?_
  change _ ≤ (max ‖f‖ ‖f'‖ + ρ * ‖d‖) * (max ‖g‖ ‖g'‖ + ρ * ‖d'‖)
  linarith only [show 0 ≤ (ρ : ℝ) ^ 2 * ‖d‖ * ‖d'‖ by positivity]

/-- Pointwise scalar multiplication in [WL] `lem:pair-norm`(ii). -/
theorem lp.pairNorm_smul_le (ρ : ℝ≥0) (e : S → T)
    (a : lp (fun _ : S ↦ 𝕜) ∞) (a' : lp (fun _ : T ↦ 𝕜) ∞)
    (f : lp (fun _ : S ↦ E) ∞) (f' : lp (fun _ : T ↦ E) ∞)
    {Y : lp (fun _ : S ↦ E) ∞} {Y' : lp (fun _ : T ↦ E) ∞}
    (h : ∀ s, Y s = a s • f s) (h' : ∀ t, Y' t = a' t • f' t) :
    lp.pairNorm 𝕜 ρ e (Y, Y') ≤ lp.pairNorm 𝕜 ρ e (a, a') * lp.pairNorm 𝕜 ρ e (f, f') :=
  (LinearMap.lsmul 𝕜 E).lp_pairNorm_le₂ (fun x y ↦ norm_smul_le x y) ρ e a a' f f' h h'

/-- For functions agreeing along the lift, only the scalar difference contributes to the
difference term of [WL] `eq:pair-norm`. -/
theorem lp.pairNorm_const_smul_le_of_eq (ρ : ℝ≥0) (e : S → T) (z z' : 𝕜)
    {U : lp (fun _ : S ↦ E) ∞} {U' : lp (fun _ : T ↦ E) ∞} {c : ℝ}
    (hU : ‖U‖ ≤ c) (hU' : ‖U'‖ ≤ c) (he : ∀ s, U' (e s) = U s) :
    lp.pairNorm 𝕜 ρ e (z • U, z' • U') ≤ _root_.pairNorm 𝕜 ρ (z, z') * c := by
  let a : lp (fun _ : S ↦ 𝕜) ∞ :=
    ⟨fun _ ↦ z, memℓp_infty ⟨‖z‖, forall_mem_range.2 fun _ ↦ le_rfl⟩⟩
  let a' : lp (fun _ : T ↦ 𝕜) ∞ :=
    ⟨fun _ ↦ z', memℓp_infty ⟨‖z'‖, forall_mem_range.2 fun _ ↦ le_rfl⟩⟩
  refine (lp.pairNorm_smul_le ρ e a a' U U' (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
  refine mul_le_mul ?_ ?_ (apply_nonneg _ _) (apply_nonneg _ _)
  · exact add_le_add (max_le_max (lp.norm_le_of_forall_le (norm_nonneg _) fun _ ↦ le_rfl)
      (lp.norm_le_of_forall_le (norm_nonneg _) fun _ ↦ le_rfl))
      (mul_le_mul_of_nonneg_left (lp.norm_le_of_forall_le (norm_nonneg _) fun _ ↦ le_rfl) ρ.2)
  · rw [pairSeminorm_apply, show lp.funLeftₗ 𝕜 e U' = U from lp.ext (funext he),
      sub_self, norm_zero, mul_zero, add_zero]
    exact max_le hU hU'

end Norms

section Pair

variable {V S T : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Flat subtraction in [WL] `cor:production-bound` for the pair of `prop:torus-consistency`(iii).
The two transports agree along the lift. If the flat scalars are the coefficients of a
common unit-norm transport at matching reference points, `lp.pairNorm_apply_le` there
gives the scalar bound `hz`. -/
theorem lp.pairNorm_sub_smul_add_le (ρ : ℝ≥0) (e : S → T)
    (Y U : lp (fun _ : S ↦ V) ∞) (Y' U' : lp (fun _ : T ↦ V) ∞) {z z' : ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hU : ‖U‖ ≤ Real.exp x) (hU' : ‖U'‖ ≤ Real.exp x) (he : ∀ s, U' (e s) = U s)
    (hz : _root_.pairNorm ℂ ρ (z, z') ≤ lp.pairNorm ℂ ρ e (Y, Y')) :
    lp.pairNorm ℂ ρ e (Y - z • U, Y' - z' • U') + _root_.pairNorm ℂ ρ (z, z') ≤
      3 * Real.exp x * lp.pairNorm ℂ ρ e (Y, Y') := by
  have hsmul := lp.pairNorm_const_smul_le_of_eq ρ e z z' hU hU' he
  have hsub := map_sub_le_add (lp.pairNorm ℂ ρ e) (Y, Y') (z • U, z' • U')
  have hexp := Real.one_le_exp hx
  have hnorm : 0 ≤ lp.pairNorm ℂ ρ e (Y, Y') := apply_nonneg _ _
  rw [Prod.mk_sub_mk] at hsub
  linarith only [hsub, hsmul, hz, mul_le_mul_of_nonneg_right hz (Real.exp_pos x).le,
    mul_le_mul_of_nonneg_left hexp hnorm]

end Pair

section Multilinear

variable {ι : Type*}

/-- Exchange the variables outside `p` one at a time when those in `p` agree ([WL]
`lem:pair-norm`(ii)). The variables in `p` contribute their bounds `c`. Each term of the sum has
the bound `d i` of one difference and the bounds `a j` of the other variables. This sharpens
`norm_image_sub_le'` for variables known to be equal. -/
theorem ContinuousMultilinearMap.norm_image_sub_le_of_eqOn {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : ι → Type*} {F : Type*} [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]
    (m : ContinuousMultilinearMap 𝕜 E F) (p : ι → Prop) [DecidablePred p] [DecidableEq {i // ¬p i}]
    {x y : ∀ i, E i} {c : {i // p i} → ℝ} {a d : {i // ¬p i} → ℝ}
    (hxy : ∀ i : {i // p i}, x i.1 = y i.1) (hc : ∀ i : {i // p i}, ‖x i.1‖ ≤ c i)
    (hx : ∀ i : {i // ¬p i}, ‖x i.1‖ ≤ a i) (hy : ∀ i : {i // ¬p i}, ‖y i.1‖ ≤ a i)
    (hd : ∀ i : {i // ¬p i}, ‖x i.1 - y i.1‖ ≤ d i) :
    ‖m x - m y‖ ≤ ‖m‖ * ((∏ i, c i) * ∑ i, ∏ j, if j = i then d j else a j) := by
  classical
  refine (m.norm_image_sub_le' x y).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg m))
  have hnonneg (i j : ι) : 0 ≤ if j = i then ‖x i - y i‖ else max ‖x j‖ ‖y j‖ := by
    split_ifs
    exacts [norm_nonneg _, le_max_of_le_left (norm_nonneg _)]
  have hzero (i : {i // p i}) :
      (∏ j, if j = i.1 then ‖x i.1 - y i.1‖ else max ‖x j‖ ‖y j‖) = 0 :=
    prod_eq_zero (mem_univ i.1) (by simp [hxy i])
  rw [← Fintype.sum_subtype_add_sum_subtype p, sum_eq_zero fun i _ ↦ hzero i, zero_add, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  refine mul_le_mul (prod_le_prod₀ (fun j _ ↦ hnonneg _ _) fun j _ ↦ ?_)
    (prod_le_prod₀ (fun j _ ↦ hnonneg _ _) fun j _ ↦ ?_)
    (prod_nonneg fun j _ ↦ hnonneg _ _)
    (prod_nonneg fun j _ ↦ (norm_nonneg _).trans (hc j))
  · have hj : j.1 ≠ i.1 := fun hj ↦ i.2 (hj ▸ j.2)
    rw [ite_eq_right hj, ← hxy j, max_self]
    exact hc j
  · by_cases hj : j = i
    · subst hj
      simpa using hd j
    · rw [ite_eq_right (Subtype.coe_ne_coe.2 hj), ite_eq_right hj]
      exact max_le (hx j) (hy j)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {F S T : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι]

namespace ContinuousMultilinearMap

variable (m : ContinuousMultilinearMap 𝕜 E F) (R : ℝ≥0)

private theorem weighted_le_prod [DecidableEq ι] {a d : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hd : ∀ i, 0 ≤ d i) {u v : ℝ} (hu : u ≤ ‖m‖ * ∏ j, a j)
    (hv : v ≤ ‖m‖ * ∑ i, ∏ j, if j = i then d i else a j) :
    u + R * v ≤ ‖m‖ * ∏ j, (a j + R * d j) := by
  refine (add_le_add hu (mul_le_mul_of_nonneg_left hv R.coe_nonneg)).trans ?_
  rw [mul_left_comm (R : ℝ), ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_add_mul_sum_le_prod_add_mul _ (fun i _ ↦ ha i) (fun i _ ↦ hd i)
      R.coe_nonneg) (norm_nonneg _)

/-- The telescoping bound `ContinuousMultilinearMap.norm_image_sub_le'` with bounds `a i` of
both arguments and `d i` of their difference ([WL] `lem:pair-norm`(ii)). -/
theorem norm_image_sub_le_of_le [DecidableEq ι] {x y : ∀ i, E i} {a d : ι → ℝ}
    (hx : ∀ i, ‖x i‖ ≤ a i) (hy : ∀ i, ‖y i‖ ≤ a i) (hxy : ∀ i, ‖x i - y i‖ ≤ d i) :
    ‖m x - m y‖ ≤ ‖m‖ * ∑ i, ∏ j, if j = i then d i else a j := by
  refine (m.norm_image_sub_le' x y).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦
    prod_le_prod₀ (fun j _ ↦ by split <;> positivity) fun j _ ↦ ?_) (norm_nonneg _))
  split
  · exact hxy i
  · exact max_le (hx j) (hy j)

/-- Multilinear maps obey their usual operator norm bound on pairs of values
([WL] `lem:pair-norm`(ii), with the factor `‖m‖` retained). -/
theorem pairNorm_le (x y : ∀ i, E i) :
    pairNorm 𝕜 R (m x, m y) ≤ ‖m‖ * ∏ i, pairNorm 𝕜 R (x i, y i) := by
  classical
  simp only [pairNorm_apply]
  refine m.weighted_le_prod R (fun i ↦ le_max_of_le_left (norm_nonneg _))
    (fun i ↦ norm_nonneg _) (max_le ?_ ?_) (m.norm_image_sub_le' x y)
  · exact m.le_opNorm_mul_prod_of_le fun _ ↦ le_max_left _ _
  · exact m.le_opNorm_mul_prod_of_le fun _ ↦ le_max_right _ _

/-- The pointwise image in `ℓ^∞` ([WL] `lem:pair-norm`(ii)). -/
def mapBounded (f : ∀ i, lp (fun _ : S ↦ E i) ∞) : lp (fun _ : S ↦ F) ∞ :=
  ⟨fun s ↦ m (fun i ↦ f i s), memℓp_infty ⟨‖m‖ * ∏ i, ‖f i‖, forall_mem_range.2 fun s ↦
    m.le_opNorm_mul_prod_of_le fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero (f i) s⟩⟩

@[simp] theorem mapBounded_apply (f : ∀ i, lp (fun _ : S ↦ E i) ∞) (s : S) :
    m.mapBounded f s = m (fun i ↦ f i s) := rfl

/-- Uniform estimates on the arguments bound the pointwise image ([WL] `lem:pair-norm`(ii)). -/
theorem norm_mapBounded_le (f : ∀ i, lp (fun _ : S ↦ E i) ∞) {a : ι → ℝ}
    (h : ∀ i, ‖f i‖ ≤ a i) : ‖m.mapBounded f‖ ≤ ‖m‖ * ∏ i, a i :=
  lp.norm_le_of_forall_le
    (mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ ↦ (norm_nonneg _).trans (h i)))
    fun s ↦ m.le_opNorm_mul_prod_of_le (m := fun i ↦ f i s) fun i ↦
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (f i) s).trans (h i)

/-- The multilinear estimate on bounded functions ([WL] `lem:pair-norm`(ii)). Only the
difference uses the pullback, so the second function is controlled on all of `T`. -/
theorem lp_pairNorm_le (e : S → T) (f : ∀ i, lp (fun _ : S ↦ E i) ∞)
    (g : ∀ i, lp (fun _ : T ↦ E i) ∞) :
    lp.pairNorm 𝕜 R e (m.mapBounded f, m.mapBounded g) ≤
      ‖m‖ * ∏ i, lp.pairNorm 𝕜 R e (f i, g i) := by
  classical
  let a := fun i ↦ max ‖f i‖ ‖g i‖
  let d := fun i ↦ ‖f i - lp.funLeftₗ 𝕜 e (g i)‖
  have ha (i) : 0 ≤ a i := le_max_of_le_left (norm_nonneg _)
  have hd (i) : 0 ≤ d i := norm_nonneg _
  refine m.weighted_le_prod R ha hd (max_le (m.norm_mapBounded_le f fun _ ↦ le_max_left _ _)
    (m.norm_mapBounded_le g fun _ ↦ le_max_right _ _)) ?_
  refine lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg _)
    (sum_nonneg fun i _ ↦ prod_nonneg fun j _ ↦ by split <;> first | exact hd i | exact ha j))
    fun s ↦ m.norm_image_sub_le_of_le
      (fun i ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero (f i) s).trans (le_max_left _ _))
      (fun i ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero (g i) (e s)).trans (le_max_right _ _))
      fun i ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero (f i - lp.funLeftₗ 𝕜 e (g i)) s

end ContinuousMultilinearMap

/-- The norm of a pair of products is at most the product of bounds on the pairs of factors,
counted with multiplicity ([WL] `lem:pair-norm`(ii) for the multiplication). -/
theorem Multiset.pairNorm_prod_map_le {ι A : Type*} (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedCommRing A] [NormedAlgebra 𝕜 A] [NormOneClass A] (s : Multiset ι) (R : ℝ≥0)
    {x y : ι → A} {w : ι → ℝ} (hw : ∀ i ∈ s, pairNorm 𝕜 R (x i, y i) ≤ w i) :
    pairNorm 𝕜 R ((s.map x).prod, (s.map y).prod) ≤ (s.map w).prod := by
  classical
  have h := (ContinuousMultilinearMap.mkPiAlgebra 𝕜 s A).pairNorm_le R (fun i ↦ x i) fun i ↦ y i
  rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul] at h
  rw [← s.map_univ x, ← s.map_univ y, ← s.map_univ w]
  exact h.trans (prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun i _ ↦ hw i Multiset.coe_mem)

end Multilinear

section Series

variable {R : ℝ≥0}

section Majorant

variable {𝕜 E F ι : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace E] [CompleteSpace F] {b : ι → ℝ}

/-- Sum a majorant for pairs with any continuous comparison ([WL] `lem:pair-norm`(ii)). -/
theorem pairSeminorm_tsum_le {p : F →ₗ[𝕜] E} (hp : Continuous p) {f : ι → E} {g : ι → F}
    (hb : Summable b) (h : ∀ i, pairSeminorm R p (f i, g i) ≤ b i) :
    pairSeminorm R p (∑' i, f i, ∑' i, g i) ≤ ∑' i, b i := by
  have hs : ∀ i, ‖(f i, g i)‖ ≤ b i := fun i ↦ (norm_le_pairSeminorm R p _).trans (h i)
  have hf : Summable f := hb.of_norm_bounded fun i ↦ (le_max_left _ _).trans (hs i)
  have hg : Summable g := hb.of_norm_bounded fun i ↦ (le_max_right _ _).trans (hs i)
  have hc := continuous_pairSeminorm R p hp
  refine le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp (hf.hasSum.prodMk hg.hasSum))
    hb.hasSum (Filter.Eventually.of_forall fun s ↦ ?_)
  exact (Finset.le_sum_of_subadditive (pairSeminorm R p) (map_zero _).le
    (map_add_le_add _) s (fun i ↦ (f i, g i))).trans (sum_le_sum fun i _ ↦ h i)

/-- A summable majorant for pairs controls their sum ([WL] `lem:pair-norm`(ii)). -/
theorem pairNorm_tsum_le {f g : ι → F}
    (hb : Summable b) (h : ∀ i, pairNorm 𝕜 R (f i, g i) ≤ b i) :
    pairNorm 𝕜 R (∑' i, f i, ∑' i, g i) ≤ ∑' i, b i :=
  pairSeminorm_tsum_le (p := LinearMap.id) continuous_id hb h

/-- Sum a majorant for bounded functions on two domains ([WL] `lem:pair-norm`(ii)). -/
theorem lp.pairNorm_tsum_le {S T : Type*} {e : S → T}
    {f : ι → lp (fun _ : S ↦ E) ∞} {g : ι → lp (fun _ : T ↦ E) ∞}
    (hb : Summable b) (h : ∀ i, lp.pairNorm 𝕜 R e (f i, g i) ≤ b i) :
    lp.pairNorm 𝕜 R e (∑' i, f i, ∑' i, g i) ≤ ∑' i, b i :=
  pairSeminorm_tsum_le (lp.continuous_funLeftₗ 𝕜 e (E := E)) hb h

end Majorant

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The radial majorant bounds a power series at a pair ([WL] `lem:pair-norm`(ii)).
Convergence of the majorant at the pair norm suffices, even on the boundary. -/
theorem FormalMultilinearSeries.pairNorm_sum_le (p : FormalMultilinearSeries 𝕜 E F) {x y : E}
    (h : Summable fun n ↦ ‖p n‖ * pairNorm 𝕜 R (x, y) ^ n) :
    pairNorm 𝕜 R (p.sum x, p.sum y) ≤ ∑' n, ‖p n‖ * pairNorm 𝕜 R (x, y) ^ n := by
  refine pairNorm_tsum_le h fun n ↦ ?_
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    (p n).pairNorm_le R (fun _ ↦ x) (fun _ ↦ y)

/-- The scalar series of [WL] `lem:pair-norm`(ii), including the complex case. -/
theorem pairNorm_tsum_mul_pow_le [CompleteSpace 𝕜] (a : ℕ → 𝕜) {x y : 𝕜}
    (h : Summable fun n ↦ ‖a n‖ * pairNorm 𝕜 R (x, y) ^ n) :
    pairNorm 𝕜 R (∑' n, a n * x ^ n, ∑' n, a n * y ^ n) ≤
      ∑' n, ‖a n‖ * pairNorm 𝕜 R (x, y) ^ n := by
  simpa only [FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, FormalMultilinearSeries.ofScalars_norm] using
    (FormalMultilinearSeries.ofScalars 𝕜 a).pairNorm_sum_le (R := R) (x := x) (y := y)
      (by simpa only [FormalMultilinearSeries.ofScalars_norm])

/-- A scalar monomial acts pointwise on bounded functions ([WL] `lem:pair-norm`(ii)). -/
@[simp]
theorem ContinuousMultilinearMap.mapBounded_ofScalars {U : Type*} (a : ℕ → 𝕜) (n : ℕ)
    (u : lp (fun _ : U ↦ 𝕜) ∞) :
    (FormalMultilinearSeries.ofScalars 𝕜 a n).mapBounded (fun _ ↦ u) = a n • u ^ n := by
  ext t
  simp only [mapBounded_apply, FormalMultilinearSeries.ofScalars_apply_eq,
    lp.coeFn_smul, lp.infty_coeFn_pow, Pi.smul_apply, Pi.pow_apply]

/-- The power series estimate of [WL] `lem:pair-norm`(ii) for bounded functions.
Powers and sums are taken in `ℓ^∞` on the two domains separately. -/
theorem lp.pairNorm_tsum_mul_pow_le [CompleteSpace 𝕜] {S T : Type*} (a : ℕ → 𝕜)
    {e : S → T} {f : lp (fun _ : S ↦ 𝕜) ∞} {g : lp (fun _ : T ↦ 𝕜) ∞}
    (h : Summable fun n ↦ ‖a n‖ * lp.pairNorm 𝕜 R e (f, g) ^ n) :
    lp.pairNorm 𝕜 R e (∑' n, a n • f ^ n, ∑' n, a n • g ^ n) ≤
      ∑' n, ‖a n‖ * lp.pairNorm 𝕜 R e (f, g) ^ n := by
  refine lp.pairNorm_tsum_le h fun n ↦ ?_
  simpa only [ContinuousMultilinearMap.mapBounded_ofScalars,
    FormalMultilinearSeries.ofScalars_norm, prod_const, card_univ,
    Fintype.card_fin] using
    (FormalMultilinearSeries.ofScalars 𝕜 a n).lp_pairNorm_le R e (fun _ ↦ f) (fun _ ↦ g)

end Series

section Estimates

variable {𝕜 E F S T D : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (R : ℝ≥0)
  {e : S → T} {f : lp (fun _ : S ↦ E) ∞} {g : lp (fun _ : T ↦ E) ∞}

/-- Transfer a uniform estimate on a common set to the norm of a pair
([WL] `lem:pair-norm`(iii)–(iv)). It suffices to estimate the two quantities and their
difference with the same factor. Matching on `s` allows arbitrary extensions outside `s`. -/
theorem lp.pairNorm_le_of_bounds {s : Set D} {u v : D → E} {x y : F} {c : ℝ}
    (h : ∀ z ∈ s, ∃ t, u z = f t ∧ v z = g (e t)) (hc : 0 ≤ c)
    (hx : ∀ M, (∀ z ∈ s, ‖u z‖ ≤ M) → ‖x‖ ≤ M * c)
    (hy : ∀ M, (∀ z ∈ s, ‖v z‖ ≤ M) → ‖y‖ ≤ M * c)
    (hsub : ∀ M, (∀ z ∈ s, ‖(u - v) z‖ ≤ M) → ‖x - y‖ ≤ M * c) :
    _root_.pairNorm 𝕜 R (x, y) ≤ lp.pairNorm 𝕜 R e (f, g) * c := by
  rw [_root_.pairNorm_apply, pairSeminorm_apply, Prod.norm_def, add_mul, mul_assoc,
    max_mul_of_nonneg _ _ hc]
  refine add_le_add (max_le_max (hx _ ?_) (hy _ ?_))
    (mul_le_mul_of_nonneg_left (hsub _ ?_) R.coe_nonneg)
  · intro z hz
    obtain ⟨t, ht, _⟩ := h z hz
    rw [ht]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f t
  · intro z hz
    obtain ⟨t, _, ht⟩ := h z hz
    rw [ht]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero g (e t)
  · intro z hz
    obtain ⟨t, hu, hv⟩ := h z hz
    rw [Pi.sub_apply, hu, hv]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (f - lp.funLeftₗ 𝕜 e g) t

section ComplexEstimates

open Metric

variable [NormedSpace ℂ E]

section Cauchy

variable {ι : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {s : Set D} {u v : D → E} (w : ι → D) (n : ι → ℕ)

/-- Mixed Cauchy estimates on a polydisc with `𝒩` on the right and `N` on the left
([WL] `lem:pair-norm`(iii)). For each coordinate the cost is `n i ! / r i ^ n i`. -/
theorem AnalyticOnNhd.pairNorm_mixedFDeriv_le_of_polydisc (hu : AnalyticOnNhd ℂ u s)
    (hv : AnalyticOnNhd ℂ v s) (hs : IsOpen s)
    (h : ∀ z ∈ s, ∃ t, u z = f t ∧ v z = g (e t))
    {l : List ι} (hl : l.Nodup) {r : ι → ℝ} (hr : ∀ i ∈ l, 0 < r i)
    {x : D} (hdisc : ∀ z : ι → ℂ, (∀ i ∈ l, ‖z i‖ < r i) →
      x + (l.map fun i ↦ z i • w i).sum ∈ s) :
    pairNorm ℂ R (_root_.mixedFDeriv ℂ w n l u x, _root_.mixedFDeriv ℂ w n l v x) ≤
      lp.pairNorm ℂ R e (f, g) * (l.map fun i ↦ (n i).factorial / r i ^ n i).prod := by
  have hx : x ∈ s := by simpa using hdisc 0 (fun i hi ↦ by simpa using hr i hi)
  refine lp.pairNorm_le_of_bounds R h (List.prod_nonneg ?_)
    (fun _ ↦ hu.norm_mixedFDeriv_le_of_polydisc w n hs hl hr hdisc)
    (fun _ ↦ hv.norm_mixedFDeriv_le_of_polydisc w n hs hl hr hdisc) ?_
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have := hr i hi
    positivity
  · intro M hM
    rw [← Pi.sub_apply, ← mixedFDeriv_sub w n hu hv hs l hx]
    exact (hu.sub hv).norm_mixedFDeriv_le_of_polydisc w n hs hl hr hdisc hM

end Cauchy

/-- Schwarz on a polydisc, with the product of the radius ratios for all the coordinates
on whose zero sets both functions vanish ([WL] `lem:pair-norm`(iii)). -/
theorem Complex.pairNorm_le_mul_prod_div_of_eq_zero {ι : Type*} [Finite ι]
    {u v : (ι → ℂ) → E} {r : ι → ℝ} {x : ι → ℂ} (K : Finset ι) (hr : ∀ i ∈ K, 0 < r i)
    (hu : DifferentiableOn ℂ u (Set.univ.pi fun i ↦ closedBall 0 (r i)))
    (hv : DifferentiableOn ℂ v (Set.univ.pi fun i ↦ closedBall 0 (r i)))
    (h : ∀ z ∈ Set.univ.pi (fun i ↦ closedBall (0 : ℂ) (r i)),
      ∃ t, u z = f t ∧ v z = g (e t))
    (h0 : ∀ z ∈ Set.univ.pi (fun i ↦ closedBall (0 : ℂ) (r i)), ∀ i ∈ K, z i = 0 →
      u z = 0 ∧ v z = 0)
    (hx : x ∈ Set.univ.pi fun i ↦ closedBall (0 : ℂ) (r i)) :
    pairNorm ℂ R (u x, v x) ≤ lp.pairNorm ℂ R e (f, g) * ∏ i ∈ K, ‖x i‖ / r i := by
  refine lp.pairNorm_le_of_bounds R h
    (prod_nonneg fun i hi ↦ div_nonneg (norm_nonneg _) (hr i hi).le) ?_ ?_ ?_
  · exact fun _ hM ↦ Complex.norm_le_mul_prod_div_of_eq_zero K hr hu hM
      (fun z hz i hi he ↦ (h0 z hz i hi he).1) hx
  · exact fun _ hM ↦ Complex.norm_le_mul_prod_div_of_eq_zero K hr hv hM
      (fun z hz i hi he ↦ (h0 z hz i hi he).2) hx
  · intro M hM
    let := Fintype.ofFinite ι
    refine Complex.norm_le_mul_prod_div_of_eq_zero K hr (hu.sub hv) hM ?_ hx
    intro z hz i hi he
    obtain ⟨hu0, hv0⟩ := h0 z hz i hi he
    exact sub_eq_zero.mpr (hu0.trans hv0.symm)

open Filter Topology

/-- Schwarz with the same sharp factors on an open polydisc ([WL] `lem:pair-norm`(iii)).
Apply the closed version inside the domain and let the radii increase. -/
theorem Complex.pairNorm_le_mul_prod_div_of_eq_zero_of_ball {ι : Type*} [Finite ι]
    {u v : (ι → ℂ) → E} {r : ι → ℝ} {x : ι → ℂ} (K : Finset ι)
    (hu : DifferentiableOn ℂ u (Set.univ.pi fun i ↦ ball 0 (r i)))
    (hv : DifferentiableOn ℂ v (Set.univ.pi fun i ↦ ball 0 (r i)))
    (h : ∀ z ∈ Set.univ.pi (fun i ↦ ball (0 : ℂ) (r i)), ∃ t, u z = f t ∧ v z = g (e t))
    (h0 : ∀ z ∈ Set.univ.pi (fun i ↦ ball (0 : ℂ) (r i)), ∀ i ∈ K, z i = 0 →
      u z = 0 ∧ v z = 0)
    (hx : x ∈ Set.univ.pi fun i ↦ ball (0 : ℂ) (r i)) :
    pairNorm ℂ R (u x, v x) ≤ lp.pairNorm ℂ R e (f, g) * ∏ i ∈ K, ‖x i‖ / r i := by
  have ht (i) : Tendsto (fun ε ↦ r i - ε) (𝓝[>] (0 : ℝ)) (𝓝 (r i)) := by
    simpa using (tendsto_const_nhds (x := r i)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
  have hi (i) : ‖x i‖ < r i := mem_ball_zero_iff.mp (hx i (mem_univ _))
  have hp := tendsto_finsetProd K fun i _ ↦
    (tendsto_const_nhds (x := ‖x i‖)).div (ht i) ((norm_nonneg _).trans_lt (hi i)).ne'
  refine ge_of_tendsto (tendsto_const_nhds.mul hp) ?_
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun i ↦
    (ht i).eventually (lt_mem_nhds (hi i))] with ε hε hxe
  have hsub : Set.univ.pi (fun i ↦ closedBall (0 : ℂ) (r i - ε)) ⊆
      Set.univ.pi (fun i ↦ ball 0 (r i)) :=
    pi_mono fun i _ ↦ closedBall_subset_ball (sub_lt_self _ hε)
  exact Complex.pairNorm_le_mul_prod_div_of_eq_zero R K
    (fun i _ ↦ (norm_nonneg _).trans_lt (hxe i)) (hu.mono hsub) (hv.mono hsub)
    (fun z hz ↦ h z (hsub hz)) (fun z hz ↦ h0 z (hsub hz))
    (fun i _ ↦ mem_closedBall_zero_iff.mpr (hxe i).le)

end ComplexEstimates

open MeasureTheory

/-- Integrating along any map into the smaller domain costs at most the total mass
([WL] `lem:pair-norm`(iv)). For a subset use its inclusion. -/
theorem MeasureTheory.pairNorm_integral_le [MeasurableSpace D] [NormedSpace ℝ E]
    (μ : Measure D) [IsFiniteMeasure μ] (p : D → S)
    (hf : Integrable (fun z ↦ f (p z)) μ) (hg : Integrable (fun z ↦ g (e (p z))) μ) :
    pairNorm 𝕜 R (∫ z, f (p z) ∂μ, ∫ z, g (e (p z)) ∂μ) ≤
      lp.pairNorm 𝕜 R e (f, g) * μ.real Set.univ := by
  have bound (a : D → E) (M : ℝ) (hM : ∀ z ∈ Set.univ, ‖a z‖ ≤ M) :
      ‖∫ z, a z ∂μ‖ ≤ M * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z ↦ hM z trivial)
  refine lp.pairNorm_le_of_bounds R (u := fun z ↦ f (p z)) (v := fun z ↦ g (e (p z)))
    (s := Set.univ) (fun z _ ↦ ⟨p z, rfl, rfl⟩) (by positivity) (bound _) (bound _) ?_
  rw [← integral_sub hf hg]
  exact bound (fun z ↦ f (p z) - g (e (p z)))

end Estimates
