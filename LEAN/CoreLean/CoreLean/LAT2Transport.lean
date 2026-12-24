module

public import CoreLean.RemainderTaylor

@[expose] public section

/-! # The second-order part of a function under a linear change of variables

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the potentials subtract the second-order parts
`T₂f(A) = f(0) + Df(0)A + ½D²f(0)(A, A)` of the terms. If `f'(TA) = f(A)` for `A` near `0` with a continuous linear map
`T` and `f'` is analytic at `0`, the derivatives of `f' ∘ T` at `0` are those of `f'` composed with `T` (the chain
rule, twice), and those of `f`, since the functions agree near `0`; so `T₂f'(TA) = T₂f(A)` for every `A` (`T2_comp`).
* `T2_comp`. -/

open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {ι ι' E E' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- **The second-order part under a linear change of variables** (see the module documentation). -/
theorem T2_comp (T : (ι → E) →L[ℂ] (ι' → E')) (f : (ι → E) → ℂ) (f' : (ι' → E') → ℂ) (hf' : AnalyticAt ℂ f' 0)
    (hrel : ∀ᶠ A in 𝓝 (0 : ι → E), f' (T A) = f A) (A : ι → E) : T2 f' (T A) = T2 f A := by
  have hT0 : T 0 = 0 := map_zero T
  -- `f' ∘ T` agrees with `f` near `0`
  have hev : (f' ∘ T) =ᶠ[𝓝 (0 : ι → E)] f := hrel
  have h0 : f' 0 = f 0 := by
    have := hev.self_of_nhds
    simpa [hT0] using this
  -- `f'` is analytic near `0`, so differentiable at `T x` for `x` near `0`
  have hTc : Tendsto T (𝓝 0) (𝓝 0) := by
    have := T.continuous.tendsto 0
    rwa [hT0] at this
  have hanl : ∀ᶠ x in 𝓝 (0 : ι → E), AnalyticAt ℂ f' (T x) :=
    hTc.eventually hf'.eventually_analyticAt
  -- the first derivative of `f' ∘ T`
  have hd1 : ∀ᶠ x in 𝓝 (0 : ι → E), fderiv ℂ (f' ∘ T) x = (fderiv ℂ f' (T x)).comp T := by
    filter_upwards [hanl] with x hx
    rw [fderiv_comp x hx.differentiableAt T.differentiableAt, T.fderiv]
  have hD1 : fderiv ℂ f 0 = (fderiv ℂ f' 0).comp T := by
    rw [← hev.fderiv_eq, hd1.self_of_nhds, hT0]
  -- the second derivative of `f' ∘ T`
  set P : ((ι' → E') →L[ℂ] ℂ) →L[ℂ] ((ι → E) →L[ℂ] ℂ) := (ContinuousLinearMap.compL ℂ (ι → E) (ι' → E') ℂ).flip T
    with hP
  have hd1' : fderiv ℂ (f' ∘ T) =ᶠ[𝓝 (0 : ι → E)] P ∘ fderiv ℂ f' ∘ T := by
    filter_upwards [hd1] with x hx
    rw [hx]
    rfl
  have hD2 : fderiv ℂ (fderiv ℂ f) 0 = P.comp ((fderiv ℂ (fderiv ℂ f') 0).comp T) := by
    have e1 : fderiv ℂ (fderiv ℂ f) 0 = fderiv ℂ (fderiv ℂ (f' ∘ T)) 0 :=
      (hev.fderiv (𝕜 := ℂ)).fderiv_eq.symm
    rw [e1, hd1'.fderiv_eq]
    have hdf : DifferentiableAt ℂ (fderiv ℂ f') (T 0) := by rw [hT0]; exact hf'.fderiv.differentiableAt
    have hg : DifferentiableAt ℂ (fderiv ℂ f' ∘ T) 0 := hdf.comp (0 : ι → E) T.differentiableAt
    show fderiv ℂ (P ∘ (fderiv ℂ f' ∘ T)) 0 = _
    rw [fderiv_comp (0 : ι → E) P.differentiableAt hg, fderiv_comp (0 : ι → E) hdf T.differentiableAt, P.fderiv,
      T.fderiv, hT0]
  unfold T2
  rw [h0, hD1, hD2]
  rfl

end RemainderLocal
end CoreLean
