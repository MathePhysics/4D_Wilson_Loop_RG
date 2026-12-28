module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValue

/-!
# The affine part of a function at a point

A function `f : E → F` has the affine part `a₀ + a₁ (x - x₀)` at `x₀` along a filter `l` if
`f x = a₀ + a₁ (x - x₀) + O(‖x - x₀‖²)` along `l` (`Asymptotics.HasAffinePart`); for `l = 𝓝 x₀`
or `l = 𝓝[≠] x₀` this is a first-order Taylor expansion at `x₀` with a quadratic remainder.  Along
`𝓝[≠] x₀` the affine part is unique (`Asymptotics.HasAffinePart.unique`), so that "the affine
part of `f` at `x₀`" is well defined, and a function of class `C²` at `x₀` has the affine part
`f x₀ + Df(x₀) (x - x₀)` (`ContDiffAt.hasAffinePart`).  The functions with some affine part form a
vector space (`Asymptotics.AdmitsAffinePart`), which contains the functions `O(‖x - x₀‖²)`.

## Main definitions

* `Asymptotics.HasAffinePart f a₀ a₁ x₀ l`: `f x - a₀ - a₁ (x - x₀) = O(‖x - x₀‖²)` along `l`.
* `Asymptotics.AdmitsAffinePart 𝕜 f x₀ l`: `f` has some affine part at `x₀` along `l`.

## Main statements

* `Asymptotics.hasAffinePart_zero_zero_iff`: the affine part is `0` iff `f = O(‖x - x₀‖²)`.
* `Asymptotics.admitsAffinePart_const`, `ContinuousLinearMap.admitsAffinePart`,
  `Asymptotics.admitsAffinePart_of_isBigO`: the constants, the continuous linear maps and the
  functions `O(‖x - x₀‖²)` have affine parts.
* `Asymptotics.HasAffinePart.add`, `.sub`, `.const_smul`, `.map`, `.add_isBigO`,
  `.congr_of_isBigO`: the affine parts are additive, homogeneous, and do not see the functions
  `O(‖x - x₀‖²)`; the same for `Asymptotics.AdmitsAffinePart`.
* `Asymptotics.HasAffinePart.unique`: along `𝓝[≠] x₀`, in a nontrivial space, the affine part is
  unique; `Asymptotics.HasAffinePart.tendsto`: `f` tends to `a₀`.
* `LinearMap.eq_zero_of_isLittleO`: a linear map which is `o(‖x‖)` at `0` is `0`.
* `ContDiffAt.hasAffinePart`: a function of class `C²` at `x₀` has the affine part
  `f x₀ + Df(x₀) (x - x₀)` along `𝓝 x₀`.

## Implementation notes

The filter `l` is arbitrary, the definition being meaningful for `l ≤ 𝓝 x₀`; along `𝓝[≠] x₀` it
allows functions which are not defined, or not regular, at `x₀` itself.  The remainder is measured
by `‖x - x₀‖²`, so that a vanishing affine part means `f = O(‖x - x₀‖²)`.  This is the language of
the remark after `S-lem:angular-coefficient` of the Balaban supplement.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Asymptotics

section Basic

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f g : E → F} {a₀ b₀ : F} {a₁ b₁ : E →L[𝕜] F} {x₀ : E} {l l' : Filter E}

variable (f a₀ a₁ x₀ l) in
/-- **`f` has the affine part `a₀ + a₁ (x - x₀)` at `x₀` along `l`**:
`f x = a₀ + a₁ (x - x₀) + O(‖x - x₀‖²)` along `l`, a first-order expansion at `x₀` with a
quadratic remainder when `l ≤ 𝓝 x₀`. -/
def HasAffinePart : Prop :=
  (fun x ↦ f x - a₀ - a₁ (x - x₀)) =O[l] fun x ↦ ‖x - x₀‖ ^ 2

variable (𝕜 f x₀ l) in
/-- **`f` has an affine part at `x₀` along `l`**: `f x = a₀ + a₁ (x - x₀) + O(‖x - x₀‖²)` along
`l` for some `a₀` and some continuous `𝕜`-linear `a₁` (`HasAffinePart`). -/
def AdmitsAffinePart : Prop :=
  ∃ (a₀ : F) (a₁ : E →L[𝕜] F), HasAffinePart f a₀ a₁ x₀ l

theorem HasAffinePart.isBigO (h : HasAffinePart f a₀ a₁ x₀ l) :
    (fun x ↦ f x - a₀ - a₁ (x - x₀)) =O[l] fun x ↦ ‖x - x₀‖ ^ 2 :=
  h

theorem HasAffinePart.admitsAffinePart (h : HasAffinePart f a₀ a₁ x₀ l) :
    AdmitsAffinePart 𝕜 f x₀ l :=
  ⟨a₀, a₁, h⟩

/-- At the base point `0`, the affine part is an expansion in `‖x‖`. -/
theorem hasAffinePart_at_zero_iff {f : E → F} :
    HasAffinePart f a₀ a₁ 0 l ↔ (fun x ↦ f x - a₀ - a₁ x) =O[l] fun x ↦ ‖x‖ ^ 2 := by
  simp only [HasAffinePart, sub_zero]

/-- **The affine part of `f` is `0` iff `f = O(‖x - x₀‖²)`.** -/
theorem hasAffinePart_zero_zero_iff :
    HasAffinePart f 0 (0 : E →L[𝕜] F) x₀ l ↔ f =O[l] fun x ↦ ‖x - x₀‖ ^ 2 := by
  simp only [HasAffinePart, sub_zero, _root_.zero_apply]

theorem HasAffinePart.mono (h : HasAffinePart f a₀ a₁ x₀ l) (hl : l' ≤ l) :
    HasAffinePart f a₀ a₁ x₀ l' :=
  IsBigO.mono h hl

theorem HasAffinePart.congr' (h : HasAffinePart f a₀ a₁ x₀ l) (hfg : f =ᶠ[l] g) :
    HasAffinePart g a₀ a₁ x₀ l :=
  IsBigO.congr' h (hfg.mono fun x hx ↦ by simp only [hx]) EventuallyEq.rfl

/-- **A function `O(‖x - x₀‖²)` does not change the affine part.** -/
theorem HasAffinePart.add_isBigO (h : HasAffinePart f a₀ a₁ x₀ l)
    (hg : g =O[l] fun x ↦ ‖x - x₀‖ ^ 2) : HasAffinePart (fun x ↦ f x + g x) a₀ a₁ x₀ l :=
  (IsBigO.add h hg).congr_left fun x ↦ by
    dsimp only
    abel

/-- **Functions which differ by `O(‖x - x₀‖²)` have the same affine parts.** -/
theorem HasAffinePart.congr_of_isBigO (h : HasAffinePart f a₀ a₁ x₀ l)
    (hfg : (fun x ↦ g x - f x) =O[l] fun x ↦ ‖x - x₀‖ ^ 2) : HasAffinePart g a₀ a₁ x₀ l :=
  (h.add_isBigO hfg).congr' (.of_eq (funext fun x ↦ add_sub_cancel (f x) (g x)))

/-- A constant is its own affine part. -/
theorem hasAffinePart_const (c : F) :
    HasAffinePart (fun _ : E ↦ c) c (0 : E →L[𝕜] F) x₀ l :=
  (isBigO_zero _ _).congr_left fun x ↦ by simp

/-- A continuous linear map `L` has the affine part `L x₀ + L (x - x₀)`. -/
theorem _root_.ContinuousLinearMap.hasAffinePart (L : E →L[𝕜] F) : HasAffinePart L (L x₀) L x₀ l :=
  (isBigO_zero _ _).congr_left fun x ↦ by simp

theorem HasAffinePart.add (hf : HasAffinePart f a₀ a₁ x₀ l) (hg : HasAffinePart g b₀ b₁ x₀ l) :
    HasAffinePart (fun x ↦ f x + g x) (a₀ + b₀) (a₁ + b₁) x₀ l :=
  (IsBigO.add hf hg).congr_left fun x ↦ by
    simp only [_root_.add_apply]
    abel

theorem HasAffinePart.neg (hf : HasAffinePart f a₀ a₁ x₀ l) :
    HasAffinePart (fun x ↦ -f x) (-a₀) (-a₁) x₀ l :=
  (IsBigO.neg_left hf).congr_left fun x ↦ by
    simp only [_root_.neg_apply]
    abel

theorem HasAffinePart.sub (hf : HasAffinePart f a₀ a₁ x₀ l) (hg : HasAffinePart g b₀ b₁ x₀ l) :
    HasAffinePart (fun x ↦ f x - g x) (a₀ - b₀) (a₁ - b₁) x₀ l := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem HasAffinePart.const_smul (hf : HasAffinePart f a₀ a₁ x₀ l) (c : 𝕜) :
    HasAffinePart (fun x ↦ c • f x) (c • a₀) (c • a₁) x₀ l :=
  (IsBigO.const_smul_left hf c).congr_left fun x ↦ by
    simp only [Pi.smul_apply, _root_.smul_apply, smul_sub]

/-- The affine part of `L ∘ f` is `L` of that of `f`, for a continuous linear map `L`. -/
theorem HasAffinePart.map (hf : HasAffinePart f a₀ a₁ x₀ l) (L : F →L[𝕜] G) :
    HasAffinePart (fun x ↦ L (f x)) (L a₀) (L.comp a₁) x₀ l :=
  (L.isBigO_comp _ l).trans hf |>.congr_left fun x ↦ by
    simp only [map_sub, ContinuousLinearMap.comp_apply]

/-- **A function with an affine part tends to its constant term** along any `l ≤ 𝓝 x₀`. -/
theorem HasAffinePart.tendsto (h : HasAffinePart f a₀ a₁ x₀ l) (hl : l ≤ 𝓝 x₀) :
    Tendsto f l (𝓝 a₀) := by
  have hr : Tendsto (fun x ↦ f x - a₀ - a₁ (x - x₀)) l (𝓝 0) := by
    refine h.trans_tendsto ?_
    have hc : Continuous fun x : E ↦ ‖x - x₀‖ ^ 2 := by fun_prop
    exact (hc.tendsto' x₀ 0 (by simp)).mono_left hl
  have ha : Tendsto (fun x ↦ a₀ + a₁ (x - x₀)) l (𝓝 a₀) := by
    have hc : Continuous fun x ↦ a₀ + a₁ (x - x₀) := by fun_prop
    exact (hc.tendsto' x₀ a₀ (by simp)).mono_left hl
  simpa using hr.add ha

/-- **A linear map which is `o(‖x‖)` as `x → 0`, `x ≠ 0`, is `0`**: along the line `t v`,
`‖t‖ ‖f v‖ = ‖f (t v)‖ ≤ ε ‖t‖ ‖v‖` for small `t ≠ 0`. -/
theorem _root_.LinearMap.eq_zero_of_isLittleO (f : E →ₗ[𝕜] F)
    (h : (f : E → F) =o[𝓝[≠] 0] fun x ↦ x) : f = 0 := by
  ext v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have ht : Tendsto (fun t : 𝕜 ↦ t • v) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun t : 𝕜 ↦ t • v := continuous_id.smul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      exact smul_ne_zero ht hv
  refine norm_le_zero_iff.1 <| le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨t, ht, ht0⟩ := ((h.comp_tendsto ht).bound (c := ε / (‖v‖ + 1)) (by positivity)).and
    self_mem_nhdsWithin |>.exists
  simp only [Function.comp_apply, map_smul, norm_smul] at ht
  have htp : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hv' : ε / (‖v‖ + 1) * ‖v‖ ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  rw [zero_add]
  have h' : ‖t‖ * ‖f v‖ ≤ ‖t‖ * (ε / (‖v‖ + 1) * ‖v‖) := ht.trans_eq (by ring)
  linarith [le_of_mul_le_mul_left h' htp]

/-- **The affine part along `𝓝[≠] x₀` is unique** in a nontrivial space: if
`a₀ + a₁ (x - x₀) + O(‖x - x₀‖²) = b₀ + b₁ (x - x₀) + O(‖x - x₀‖²)` for `x → x₀`, `x ≠ x₀`, then
`a₀ = b₀` (the limit at `x₀`) and `a₁ = b₁` (the derivative at `x₀`,
`Asymptotics.IsBigO.hasFDerivAt`). -/
theorem HasAffinePart.unique [Nontrivial E] (hf : HasAffinePart f a₀ a₁ x₀ (𝓝[≠] x₀))
    (hg : HasAffinePart f b₀ b₁ x₀ (𝓝[≠] x₀)) : a₀ = b₀ ∧ a₁ = b₁ := by
  have := Module.punctured_nhds_neBot 𝕜 E x₀
  set L : E → F := fun x ↦ (b₁ - a₁) (x - x₀)
  have hd : (fun x ↦ (b₀ - a₀) + L x) =O[𝓝[≠] x₀] fun x ↦ ‖x - x₀‖ ^ 2 :=
    (IsBigO.sub hf hg).congr_left fun x ↦ by
      simp only [L, _root_.sub_apply]
      abel
  -- the constant term: the limit at `x₀`
  have h₀ : b₀ - a₀ = 0 := sub_eq_zero.2 <|
    tendsto_nhds_unique (hg.tendsto nhdsWithin_le_nhds) (hf.tendsto nhdsWithin_le_nhds)
  -- the linear term: the derivative at `x₀`, the bound holding at `x₀` as well
  have hO : L =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 2 := by
    obtain ⟨C, hC⟩ := hd.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_nhdsWithin_iff.1 hC] with x hx
    rcases eq_or_ne x x₀ with rfl | hx₀
    · simp [L]
    · simpa [h₀] using hx hx₀
  have hD : HasFDerivAt L (b₁ - a₁) x₀ := by
    have := (b₁ - a₁).hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)
    rwa [ContinuousLinearMap.comp_id] at this
  have h₁ := (hO.hasFDerivAt one_lt_two).unique hD
  exact ⟨(sub_eq_zero.1 h₀).symm, (sub_eq_zero.1 h₁.symm).symm⟩

/-- A constant has an affine part. -/
theorem admitsAffinePart_const (c : F) : AdmitsAffinePart 𝕜 (fun _ : E ↦ c) x₀ l :=
  (hasAffinePart_const c).admitsAffinePart

/-- A continuous linear map has an affine part. -/
theorem _root_.ContinuousLinearMap.admitsAffinePart (L : E →L[𝕜] F) :
    AdmitsAffinePart 𝕜 L x₀ l :=
  L.hasAffinePart.admitsAffinePart

/-- A function `O(‖x - x₀‖²)` has an affine part, `0`. -/
theorem admitsAffinePart_of_isBigO (hf : f =O[l] fun x ↦ ‖x - x₀‖ ^ 2) :
    AdmitsAffinePart 𝕜 f x₀ l :=
  (hasAffinePart_zero_zero_iff (𝕜 := 𝕜).2 hf).admitsAffinePart

namespace AdmitsAffinePart

theorem mono (h : AdmitsAffinePart 𝕜 f x₀ l) (hl : l' ≤ l) : AdmitsAffinePart 𝕜 f x₀ l' :=
  let ⟨_, _, h⟩ := h; (h.mono hl).admitsAffinePart

theorem congr' (h : AdmitsAffinePart 𝕜 f x₀ l) (hfg : f =ᶠ[l] g) : AdmitsAffinePart 𝕜 g x₀ l :=
  let ⟨_, _, h⟩ := h; (h.congr' hfg).admitsAffinePart

theorem congr_of_isBigO (h : AdmitsAffinePart 𝕜 f x₀ l)
    (hfg : (fun x ↦ g x - f x) =O[l] fun x ↦ ‖x - x₀‖ ^ 2) : AdmitsAffinePart 𝕜 g x₀ l :=
  let ⟨_, _, h⟩ := h; (h.congr_of_isBigO hfg).admitsAffinePart

theorem add (hf : AdmitsAffinePart 𝕜 f x₀ l) (hg : AdmitsAffinePart 𝕜 g x₀ l) :
    AdmitsAffinePart 𝕜 (fun x ↦ f x + g x) x₀ l :=
  let ⟨_, _, hf⟩ := hf; let ⟨_, _, hg⟩ := hg; (hf.add hg).admitsAffinePart

theorem neg (hf : AdmitsAffinePart 𝕜 f x₀ l) : AdmitsAffinePart 𝕜 (fun x ↦ -f x) x₀ l :=
  let ⟨_, _, hf⟩ := hf; hf.neg.admitsAffinePart

theorem sub (hf : AdmitsAffinePart 𝕜 f x₀ l) (hg : AdmitsAffinePart 𝕜 g x₀ l) :
    AdmitsAffinePart 𝕜 (fun x ↦ f x - g x) x₀ l :=
  let ⟨_, _, hf⟩ := hf; let ⟨_, _, hg⟩ := hg; (hf.sub hg).admitsAffinePart

theorem const_smul (hf : AdmitsAffinePart 𝕜 f x₀ l) (c : 𝕜) :
    AdmitsAffinePart 𝕜 (fun x ↦ c • f x) x₀ l :=
  let ⟨_, _, hf⟩ := hf; (hf.const_smul c).admitsAffinePart

end AdmitsAffinePart

end Basic

/-! ### Functions of class `C²` -/

section ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {x₀ : E}

/-- **A function of class `C²` at `x₀` has the affine part `f x₀ + Df(x₀) (x - x₀)`** along
`𝓝 x₀`: near `x₀` its derivative is Lipschitz (`ContDiffAt.exists_lipschitzOnWith`), and the
first-order Taylor estimate (`Convex.norm_image_sub_sub_le_of_lipschitzOnWith`) bounds the
remainder by `K/2 ‖x - x₀‖²`. -/
theorem _root_.ContDiffAt.hasAffinePart (hf : ContDiffAt ℝ 2 f x₀) :
    HasAffinePart f (f x₀) (fderiv ℝ f x₀) x₀ (𝓝 x₀) := by
  obtain ⟨K, t, ht, hK⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem ht (hf.eventually_differentiableAt (by norm_num)))
  refine IsBigO.of_bound (K / 2) ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  have hb := Convex.norm_image_sub_sub_le_of_lipschitzOnWith (convex_ball x₀ r)
    (fun z hz ↦ (hrt hz).2.hasFDerivAt.hasFDerivWithinAt) (hK.mono fun z hz ↦ (hrt hz).1)
    (Metric.mem_ball_self hr) hx
  rw [norm_pow, norm_norm]
  exact hb

theorem _root_.ContDiffAt.admitsAffinePart (hf : ContDiffAt ℝ 2 f x₀) :
    AdmitsAffinePart ℝ f x₀ (𝓝 x₀) :=
  hf.hasAffinePart.admitsAffinePart

end ContDiff

end Asymptotics
