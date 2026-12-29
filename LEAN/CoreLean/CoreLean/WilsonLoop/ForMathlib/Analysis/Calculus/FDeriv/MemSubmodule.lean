module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Derivatives of functions with values in a closed submodule, or slopes in a closed set

If a function `f` takes its values in a closed submodule `K` along the line `x + 𝕜u` near `x`, its
derivative at `x` in the direction `u` lies in `K`: it is the limit of the slopes
`t⁻¹ (f(x + tu) - f x)`, which lie in `K` (`fderiv_apply_mem_of_eventually_add_smul_mem`).  So it
does if `f` takes its values in `K` on the whole line (`fderiv_apply_mem_of_forall_add_smul_mem`),
or near `x` (`fderiv_apply_mem_of_eventually_mem`).  The second derivative follows in the same
two cases.  No differentiability is assumed: where `f` is not differentiable, `fderiv` is `0`,
which lies in `K`.

The typical application is to an identity `Λ (f y) = 0` for a continuous linear map `Λ`, whose
kernel is closed: the derivatives of `f` lie in the kernel of `Λ`
(`ContinuousLinearMap.comp_fderiv_eq_zero`, `ContinuousLinearMap.map_fderiv_fderiv_apply_eq_zero`).

For a closed set `C` instead of a submodule the slopes themselves have to lie in `C`, for some
arbitrarily small `t` (`HasLineDerivAt.mem_of_isClosed`).

## Main statements

* `HasLineDerivAt.mem_of_isClosed`: a line derivative lies in every closed set which contains the
  slopes `t⁻¹ (f(x + tu) - f x)` for arbitrarily small `t ≠ 0`.
* `fderiv_apply_mem_of_isClosed`: `Df(0)[u] ∈ C` for a complex function with `f 0 = 0` if
  `t⁻¹ f(tu) ∈ C` for small real `t > 0`.
* `fderiv_apply_mem_of_eventually_add_smul_mem`: `Df(x)[u] ∈ K` if `f(x + tu) ∈ K` for small `t`.
* `fderiv_apply_mem_of_forall_add_smul_mem`, `fderiv_apply_mem_of_eventually_mem`: the cases of
  the whole line and of a neighbourhood of `x`.
* `fderiv_fderiv_apply_mem_of_forall_add_smul_add_smul_mem`: `D²f(x)[u, v] ∈ K` if
  `f(x + tu + sv) ∈ K` for all `t`, `s`.
* `fderiv_fderiv_apply_mem_of_eventually_mem`: `D²f(x)[u, v] ∈ K` if `f(y) ∈ K` for `y` near `x`.
* `ContinuousLinearMap.comp_fderiv_eq_zero`,
  `ContinuousLinearMap.map_fderiv_fderiv_apply_eq_zero`: if `T ∘ f` vanishes near `x`, for a
  continuous linear map `T`, then so do `T ∘ Df(x)` and `T (D²f(x)[u, v])`.
-/

@[expose] public section

open Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {K : Submodule 𝕜 F} {f : E → F} {x u v : E}

/-- **A line derivative lies in every closed set which contains the slopes**
`t⁻¹ (f(x + tu) - f x)` for arbitrarily small `t ≠ 0`. -/
theorem HasLineDerivAt.mem_of_isClosed {f' : F} (h : HasLineDerivAt 𝕜 f f' x u) {C : Set F}
    (hC : IsClosed C) (hf : ∃ᶠ t : 𝕜 in 𝓝[≠] 0, t⁻¹ • (f (x + t • u) - f x) ∈ C) : f' ∈ C :=
  hC.mem_of_frequently_of_tendsto hf h.tendsto_slope_zero

/-- **The derivative at `0` as a limit in a closed set**: if `f 0 = 0` and the quotients
`t⁻¹ f(tu)` lie in a closed set for small real `t > 0`, so does the complex derivative of `f` at
`0` in the direction `u`. -/
theorem fderiv_apply_mem_of_isClosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} (hf : DifferentiableAt ℂ f 0)
    (h0 : f 0 = 0) {C : Set F} (hC : IsClosed C) {u : E}
    (hu : ∀ᶠ t : ℝ in 𝓝[>] 0, (t⁻¹ : ℂ) • f ((t : ℂ) • u) ∈ C) : fderiv ℂ f 0 u ∈ C := by
  have h : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left
      nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.2 (ne_of_gt ht)⟩
  refine (hf.hasFDerivAt.hasLineDerivAt u).mem_of_isClosed hC (h.frequently ?_)
  exact (hu.mono fun t ht ↦ by simpa [h0] using ht).frequently

/-- **The derivative of a function with values in a closed submodule along a line lies in it**: if
`f(x + tu) ∈ K` for small `t`, then `Df(x)[u] ∈ K`, the limit of the slopes
`t⁻¹ (f(x + tu) - f x) ∈ K`. -/
theorem fderiv_apply_mem_of_eventually_add_smul_mem (hK : IsClosed (K : Set F))
    (hf : ∀ᶠ t : 𝕜 in 𝓝 0, f (x + t • u) ∈ K) : fderiv 𝕜 f x u ∈ K := by
  by_cases hd : DifferentiableAt 𝕜 f x
  · have hx : f x ∈ K := by simpa using hf.self_of_nhds
    exact (hd.hasFDerivAt.hasLineDerivAt u).mem_of_isClosed hK (Eventually.filter_mono
      nhdsWithin_le_nhds (hf.mono fun t ht ↦ K.smul_mem t⁻¹ (K.sub_mem ht hx))).frequently
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact K.zero_mem

/-- **The derivative of a function with values in a closed submodule on a line lies in it**: if
`f(x + tu) ∈ K` for all `t`, then `Df(x)[u] ∈ K`. -/
theorem fderiv_apply_mem_of_forall_add_smul_mem (hK : IsClosed (K : Set F))
    (hf : ∀ t : 𝕜, f (x + t • u) ∈ K) : fderiv 𝕜 f x u ∈ K :=
  fderiv_apply_mem_of_eventually_add_smul_mem hK (Eventually.of_forall hf)

/-- **The derivative of a function with values in a closed submodule near `x` lies in it**: if
`f(y) ∈ K` for `y` near `x`, then `Df(x)[u] ∈ K`. -/
theorem fderiv_apply_mem_of_eventually_mem (hK : IsClosed (K : Set F))
    (hf : ∀ᶠ y in 𝓝 x, f y ∈ K) (u : E) : fderiv 𝕜 f x u ∈ K := by
  have hl : Tendsto (fun t : 𝕜 ↦ x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add ((tendsto_id (x := 𝓝 (0 : 𝕜))).smul_const u)
  exact fderiv_apply_mem_of_eventually_add_smul_mem hK (hl.eventually hf)

/-- `D²f(x)[u, v]` is the derivative at `x` in the direction `u` of `y ↦ Df(y)[v]` where `Df` is
differentiable at `x`; so it lies in a closed submodule which contains the latter derivative, and
which contains `0`. -/
theorem fderiv_fderiv_apply_mem_of_fderiv_apply_mem
    (h : fderiv 𝕜 (fun y ↦ fderiv 𝕜 f y v) x u ∈ K) : fderiv 𝕜 (fderiv 𝕜 f) x u v ∈ K := by
  by_cases hd : DifferentiableAt 𝕜 (fderiv 𝕜 f) x
  · rwa [fderiv_clm_apply hd (differentiableAt_const v), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact K.zero_mem

/-- **The second derivative of a function with values in a closed submodule on a plane lies in
it**: if `f(x + tu + sv) ∈ K` for all `t`, `s`, then `D²f(x)[u, v] ∈ K`.  The derivatives
`Df(x + tu)[v]` lie in `K` (`fderiv_apply_mem_of_forall_add_smul_mem`), hence so does the
derivative of `y ↦ Df(y)[v]` at `x` in the direction `u`. -/
theorem fderiv_fderiv_apply_mem_of_forall_add_smul_add_smul_mem (hK : IsClosed (K : Set F))
    (hf : ∀ t s : 𝕜, f (x + t • u + s • v) ∈ K) : fderiv 𝕜 (fderiv 𝕜 f) x u v ∈ K :=
  fderiv_fderiv_apply_mem_of_fderiv_apply_mem <| fderiv_apply_mem_of_forall_add_smul_mem hK
    fun t ↦ fderiv_apply_mem_of_forall_add_smul_mem hK fun s ↦ hf t s

/-- **The second derivative of a function with values in a closed submodule near `x` lies in it**:
if `f(y) ∈ K` for `y` near `x`, then `D²f(x)[u, v] ∈ K`.  The derivatives `Df(y)[v]` for `y` near
`x` lie in `K` (`fderiv_apply_mem_of_eventually_mem`), hence so does the derivative of
`y ↦ Df(y)[v]` at `x`. -/
theorem fderiv_fderiv_apply_mem_of_eventually_mem (hK : IsClosed (K : Set F))
    (hf : ∀ᶠ y in 𝓝 x, f y ∈ K) (u v : E) : fderiv 𝕜 (fderiv 𝕜 f) x u v ∈ K :=
  fderiv_fderiv_apply_mem_of_fderiv_apply_mem <| fderiv_apply_mem_of_eventually_mem hK
    (hf.eventually_nhds.mono fun _ hy ↦ fderiv_apply_mem_of_eventually_mem hK hy v) u

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The derivative of a function which a continuous linear map kills near `x` is killed by it**:
if `T (f y) = 0` for `y` near `x`, then `T ∘ Df(x) = 0` (`fderiv_apply_mem_of_eventually_mem` with
`K = ker T`). -/
theorem ContinuousLinearMap.comp_fderiv_eq_zero (T : F →L[𝕜] G) (h : ∀ᶠ y in 𝓝 x, T (f y) = 0) :
    T ∘L fderiv 𝕜 f x = 0 :=
  ContinuousLinearMap.ext fun u ↦ by
    simpa using fderiv_apply_mem_of_eventually_mem (K := LinearMap.ker (T : F →ₗ[𝕜] G))
      T.isClosed_ker h u

/-- **The second derivative of a function which a continuous linear map kills near `x` is killed by
it**: if `T (f y) = 0` for `y` near `x`, then `T (D²f(x)[u, v]) = 0`
(`fderiv_fderiv_apply_mem_of_eventually_mem` with `K = ker T`). -/
theorem ContinuousLinearMap.map_fderiv_fderiv_apply_eq_zero (T : F →L[𝕜] G)
    (h : ∀ᶠ y in 𝓝 x, T (f y) = 0) (u v : E) : T (fderiv 𝕜 (fderiv 𝕜 f) x u v) = 0 :=
  fderiv_fderiv_apply_mem_of_eventually_mem (K := LinearMap.ker (T : F →ₗ[𝕜] G))
    T.isClosed_ker h u v
