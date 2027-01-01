module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.MixedCauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz

/-!
# Norms for comparing pairs of values and bounded functions

## Main definitions

* `pairNorm 𝕜 R` adds `R` times the norm of the difference to the usual product norm.
* `lp.pairNorm 𝕜 R e` compares bounded functions on two domains along a map `e : S → T`.
  For nested sets use `Set.inclusion`. The second supremum ranges over all of `T`.

## Main statements

* `ContinuousMultilinearMap.pairNorm_le` and `ContinuousMultilinearMap.lp_pairNorm_le`
  preserve the operator norm bound. `Multiset.pairNorm_prod_map_le` is the case of a product
  over a multiset in a normed commutative algebra. `FormalMultilinearSeries.pairNorm_sum_le` gives
  the series estimate, including the boundary of convergence of the majorant.
  `lp.pairNorm_tsum_mul_pow_le` gives the power series estimate for bounded functions.
* `AnalyticOnNhd.pairNorm_mixedFDeriv_le_of_polydisc` and
  `Complex.pairNorm_le_mul_prod_div_of_eq_zero` give the mixed Cauchy and Schwarz
  estimates with one radius per coordinate.
* `MeasureTheory.pairNorm_integral_le` bounds the pair of integrals by the mass times `𝒩`.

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

/-- Evaluating both functions at corresponding points costs at most `𝒩`
([WL] `eq:pair-norm`, `lem:pair-norm`(i)). -/
theorem lp.pairNorm_apply_le (e : S → T) (f : lp (fun _ : S ↦ E) ∞)
    (g : lp (fun _ : T ↦ E) ∞) (t : S) :
    _root_.pairNorm 𝕜 R (f t, g (e t)) ≤ lp.pairNorm 𝕜 R e (f, g) :=
  add_le_add (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero f t)
    (lp.norm_apply_le_norm ENNReal.top_ne_zero g (e t)))
    (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (f - lp.funLeftₗ 𝕜 e g) t) R.coe_nonneg)

end Norms

section Multilinear

variable {ι : Type*}

/-- The constant and linear terms in a product with nonnegative increments are bounded
by the full product ([WL] `lem:pair-norm`(ii)). The conditional factors match the terms in
`ContinuousMultilinearMap.norm_image_sub_le'`. -/
theorem Finset.prod_add_mul_sum_le_prod_add_mul [DecidableEq ι] (s : Finset ι)
    {a d : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i) {r : ℝ} (hr : 0 ≤ r) :
    (∏ j ∈ s, a j) + r * (∑ i ∈ s, ∏ j ∈ s, if j = i then d i else a j) ≤
      ∏ j ∈ s, (a j + r * d j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hprod : (∏ j ∈ s, if j = k then d k else a j) = ∏ j ∈ s, a j :=
      prod_congr rfl fun j hj ↦ ite_eq_right (ne_of_mem_of_not_mem hj hk)
    have hsum :
        (∑ i ∈ s, ∏ j ∈ insert k s, if j = i then d i else a j) =
          a k * (∑ i ∈ s, ∏ j ∈ s, if j = i then d i else a j) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [prod_insert hk, ite_eq_right (ne_of_mem_of_not_mem hi hk).symm]
    rw [prod_insert hk, sum_insert hk, prod_insert hk, ite_eq_left rfl, hprod, hsum,
      prod_insert hk, add_mul]
    have hle : (∏ j ∈ s, a j) ≤ ∏ j ∈ s, (a j + r * d j) :=
      prod_le_prod₀ (fun j _ ↦ ha j) fun j _ ↦ le_add_of_nonneg_right (mul_nonneg hr (hd j))
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ih (ha k))
      (mul_le_mul_of_nonneg_left hle (mul_nonneg hr (hd k))))
    exact le_of_eq (by ring)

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
    (Finset.prod_add_mul_sum_le_prod_add_mul _ ha hd R.coe_nonneg) (norm_nonneg _)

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
    fun s ↦ (m.norm_image_sub_le' (fun i ↦ f i s) (fun i ↦ g i (e s))).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ prod_le_prod₀
    (fun j _ ↦ by split <;> positivity) fun j _ ↦ ?_) (norm_nonneg _)
  split
  · exact lp.norm_apply_le_norm ENNReal.top_ne_zero (f i - lp.funLeftₗ 𝕜 e (g i)) s
  · exact max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)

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
