module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.TraceLog

@[expose] public section

/-!
# Holomorphic families of operators on an invariant subspace, and `tr log (1 + T)`

Let `S` be a closed complemented subspace of a normed space `F`, for instance a finite-dimensional
subspace over `ℝ` or `ℂ`, and `T(p)` a family of operators of `F`, depending holomorphically on a
parameter `p`, each of which maps `S` to itself.  The restrictions of `T(p)` to `S` are then a
holomorphic family of operators of `S`: on the operators which map `S` to itself, restriction is
the compression `T ↦ π ∘ T ∘ ι` (`Submodule.ClosedComplemented.compressL`), a continuous linear map
of the operators of `F`, for the inclusion `ι` of `S` and a continuous projection `π` onto `S`.
Composing with the analytic map `T ↦ tr log (1 + T)` of the unit ball of the operators
(`ContinuousLinearMap.analyticOnNhd_traceLogOneAdd`), the trace of the logarithm of `1 + T(p)|_S`
is holomorphic in `p` where the restrictions have a norm less than `1`.

## Main definitions

* `Submodule.ClosedComplemented.compressL hS`: for a closed complemented subspace `S`, the
  compression `T ↦ π ∘ T ∘ ι : (F →L F) →L (S →L S)` along a chosen continuous projection `π`.

## Main statements

* `Submodule.ClosedComplemented.coe_compressL_apply_of_mem`: the compression of `T` is `T` at the
  vectors of `S` which `T` maps into `S`.
* `DifferentiableOn.clm_restrict`, `AnalyticAt.clm_restrict`: a family of operators of a closed
  complemented subspace `S` which agrees on `S` with a holomorphic (analytic) family of operators
  of `F` is holomorphic (analytic).
* `DifferentiableOn.traceLogOneAdd_restrict`: `p ↦ tr log (1 + T(p)|_S)` is holomorphic where
  `‖T(p) x‖ ≤ ε ‖x‖` on the finite-dimensional subspace `S` for some `ε < 1`.

## Implementation notes

The family on `S` is given as a separate family `R(p)` of linear maps of `S` with
`R(p) x = T(p) x` on `S`, so that no proof that `T(p)` maps `S` to itself enters the function
whose holomorphy is stated.  This is the form in which the Core's map `E_c` of `𝔤^c` arises
(`CoreLean.WilsonLoop.jacobianMap`, the restriction of a map of the matrices).

In an inner product space the orthogonal projection gives the compression `LinearMap.compress`
(`ForMathlib/Analysis/InnerProductSpace/Compression.lean`); the norm of the matrices here is the
operator norm, not an inner product norm, so a projection of Hahn–Banach is used instead
(`Submodule.ClosedComplemented.of_finiteDimensional`).

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:jacobian-factor`(iii): `tr log (I + E_c)`
  is holomorphic in the configuration, with `E_c` holomorphic and of norm at most `1/4`.
-/

open Filter Topology ContinuousLinearMap

noncomputable section

namespace Submodule.ClosedComplemented

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {S : Submodule 𝕜 F}

/-- **The compression to a closed complemented subspace** `S`: the continuous linear map
`T ↦ π ∘ T ∘ ι` of the operators of `F` to the operators of `S`, for the inclusion `ι` of `S` and
the continuous projection `π` onto `S` chosen from `hS`.  On the operators which map `S` to itself
it is the restriction (`coe_compressL_apply_of_mem`). -/
def compressL (hS : S.ClosedComplemented) : (F →L[𝕜] F) →L[𝕜] (S →L[𝕜] S) :=
  compL 𝕜 S F S hS.choose ∘L (compL 𝕜 S F F).flip S.subtypeL

theorem compressL_apply_apply (hS : S.ClosedComplemented) (T : F →L[𝕜] F) (x : S) :
    hS.compressL T x = hS.choose (T x) :=
  rfl

/-- The compression of `T` is `T` at the vectors `x ∈ S` with `T x ∈ S`. -/
theorem coe_compressL_apply_of_mem (hS : S.ClosedComplemented) (T : F →L[𝕜] F) (x : S)
    (hx : T x ∈ S) : (hS.compressL T x : F) = T x :=
  congrArg Subtype.val (hS.choose_spec ⟨T x, hx⟩)

end Submodule.ClosedComplemented

section Restrict

variable {𝕜 F P : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] {S : Submodule 𝕜 F}

/-- **A family of operators of a closed complemented subspace `S` which agrees on `S` with a
holomorphic family of operators of `F` is holomorphic**: it is the compression of that family
(`Submodule.ClosedComplemented.compressL`). -/
theorem DifferentiableOn.clm_restrict (hS : S.ClosedComplemented) {T : P → F →L[𝕜] F}
    {R : P → S →L[𝕜] S} {s : Set P} (hT : DifferentiableOn 𝕜 T s)
    (hR : ∀ p ∈ s, ∀ x : S, (R p x : F) = T p x) : DifferentiableOn 𝕜 R s := by
  refine (hS.compressL.differentiable.comp_differentiableOn hT).congr fun p hp ↦
    ext fun x ↦ Subtype.ext ?_
  rw [hR p hp x, Function.comp_apply,
    hS.coe_compressL_apply_of_mem _ _ (hR p hp x ▸ (R p x).2)]

/-- **A family of operators of a closed complemented subspace `S` which agrees on `S`, near `p₀`,
with a family of operators of `F` analytic at `p₀` is analytic at `p₀`**: it is the compression of
that family near `p₀` (`Submodule.ClosedComplemented.compressL`). -/
theorem AnalyticAt.clm_restrict (hS : S.ClosedComplemented) {T : P → F →L[𝕜] F}
    {R : P → S →L[𝕜] S} {p₀ : P} (hT : AnalyticAt 𝕜 T p₀)
    (hR : ∀ᶠ p in 𝓝 p₀, ∀ x : S, (R p x : F) = T p x) : AnalyticAt 𝕜 R p₀ := by
  refine (hS.compressL.analyticAt _ |>.comp hT).congr ?_
  filter_upwards [hR] with p hp
  refine ext fun x ↦ Subtype.ext ?_
  rw [hp x, Function.comp_apply, hS.coe_compressL_apply_of_mem _ _ (hp x ▸ (R p x).2)]

end Restrict

variable {𝕜 F P : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] {S : Submodule 𝕜 F} [FiniteDimensional 𝕜 S]

/-- **`tr log (1 + T(p)|_S)` is holomorphic** (Core, the proof of `lem:jacobian-factor`(iii)): for a
holomorphic family `T(p)` of operators of `F` and linear maps `R(p)` of the finite-dimensional
subspace `S` which agree with `T(p)` on `S`, with `‖T(p) x‖ ≤ ε ‖x‖` on `S` for some `ε < 1`, the
map `p ↦ tr log (1 + R(p))` (`LinearMap.traceLogOneAdd`) is holomorphic: it composes the
holomorphic family `R(p)` (`DifferentiableOn.clm_restrict`) with the map `T ↦ tr log (1 + T)`,
analytic on the unit ball of the operators of `S`
(`ContinuousLinearMap.analyticOnNhd_traceLogOneAdd`). -/
theorem DifferentiableOn.traceLogOneAdd_restrict {T : P → F →L[𝕜] F} {R : P → Module.End 𝕜 S}
    {s : Set P} (hT : DifferentiableOn 𝕜 T s) (hR : ∀ p ∈ s, ∀ x, (R p x : F) = T p x)
    (hn : ∀ p ∈ s, ∃ ε < 1, ∀ x : S, ‖T p x‖ ≤ ε * ‖(x : F)‖) :
    DifferentiableOn 𝕜 (fun p ↦ (R p).traceLogOneAdd) s := by
  set R' : P → S →L[𝕜] S := fun p ↦ LinearMap.toContinuousLinearMap (R p)
  have hR' : DifferentiableOn 𝕜 R' s :=
    hT.clm_restrict (.of_finiteDimensional S) fun p hp x ↦ hR p hp x
  have hball : Set.MapsTo R' s (Metric.ball 0 1) := fun p hp ↦ by
    obtain ⟨ε, hε, h⟩ := hn p hp
    refine mem_ball_zero_iff.2 (norm_lt_one_of_norm_apply_le hε fun x ↦ ?_)
    simpa only [R', LinearMap.coe_toContinuousLinearMap', ← Submodule.norm_coe, hR p hp x] using
      h x
  refine (analyticOnNhd_traceLogOneAdd.differentiableOn.comp hR' hball).congr fun p _ ↦ ?_
  simp only [Function.comp_apply, R', LinearMap.coe_toContinuousLinearMap]
