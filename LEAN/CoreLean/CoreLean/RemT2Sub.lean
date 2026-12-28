module

public import CoreLean.RemainderTaylor
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.VW4d1
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # `T₂f` along a linear map

`lem:remainder-local`(i) holds for `A` with values in `𝔤^c` (`eq_of_real_polydisc`: the identity of holomorphic
functions at the `𝔤`-valued `A` extends to the `𝔤^c`-valued `A`). The Taylor polynomial `T₂f(A)` at such an `A` reads
the derivatives of `f` at `0` in the directions of `A` only, so it depends only on `f` along the subspace of the
`𝔤^c`-valued forms near `0`:
* `fderiv2_comp_clm`: `(f ∘ L)''(0)(v, u) = f''(0)(Lv, Lu)` for a continuous linear map `L`;
* `T2_congr_on_range`: if `f ∘ L = g ∘ L` near `0`, then `T₂f(Lw) = T₂g(Lw)`. -/

open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The second derivative of `f ∘ L` at `0`** for a continuous linear map `L`. -/
theorem fderiv2_comp_clm (L : W →L[ℂ] V) {f : V → ℂ} (hf : ContDiffAt ℂ 2 f 0) (v u : W) :
    fderiv ℂ (fderiv ℂ (f ∘ L)) 0 v u = fderiv ℂ (fderiv ℂ f) 0 (L v) (L u) := by
  have hdf : ∀ᶠ y in 𝓝 (0 : V), DifferentiableAt ℂ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hdf' : ∀ᶠ x in 𝓝 (0 : W), DifferentiableAt ℂ f (L x) := by
    have hc : Tendsto L (𝓝 0) (𝓝 0) := by
      have := L.continuous.tendsto 0
      rwa [map_zero] at this
    exact hc.eventually hdf
  have hEq : fderiv ℂ (f ∘ L) =ᶠ[𝓝 0] fun x => (fderiv ℂ f (L x)).comp L := by
    filter_upwards [hdf'] with x hx
    rw [fderiv_comp x hx L.differentiableAt, L.fderiv]
  rw [hEq.fderiv_eq]
  have hD1 : DifferentiableAt ℂ (fderiv ℂ f) (L 0) := by
    rw [map_zero]
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : HasFDerivAt (fun x => fderiv ℂ f (L x)) ((fderiv ℂ (fderiv ℂ f) (L 0)).comp L) 0 :=
    hD1.hasFDerivAt.comp 0 L.hasFDerivAt
  have hB := (((ContinuousLinearMap.compL ℂ W V ℂ).flip L).hasFDerivAt).comp (0 : W) hA
  have e : (fun x => (fderiv ℂ f (L x)).comp L) =
      (((ContinuousLinearMap.compL ℂ W V ℂ).flip L)) ∘ fun x => fderiv ℂ f (L x) := by
    funext x; rfl
  rw [e, hB.fderiv]
  simp [map_zero]

/-- **`T₂f(Lw)` depends only on `f ∘ L` near `0`.** -/
theorem T2_congr_on_range {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : W →L[ℂ] (ι → E)) {f g : (ι → E) → ℂ} (hf : ContDiffAt ℂ 2 f 0) (hg : ContDiffAt ℂ 2 g 0)
    (hfg : ∀ᶠ w in 𝓝 (0 : W), f (L w) = g (L w)) (w : W) : T2 f (L w) = T2 g (L w) := by
  have hfg' : f ∘ L =ᶠ[𝓝 0] g ∘ L := hfg
  have h0 : f 0 = g 0 := by
    have := hfg.self_of_nhds
    rwa [map_zero] at this
  have h1 : ∀ F : (ι → E) → ℂ, ContDiffAt ℂ 2 F 0 →
      fderiv ℂ (F ∘ L) (0 : W) = (fderiv ℂ F (0 : ι → E)).comp L := fun F hF => by
    have hd : DifferentiableAt ℂ F (L 0) := by rw [map_zero]; exact hF.differentiableAt (by norm_num)
    rw [fderiv_comp (0 : W) hd L.differentiableAt, L.fderiv, map_zero]
  have hd1 : fderiv ℂ f 0 (L w) = fderiv ℂ g 0 (L w) := by
    have e := hfg'.fderiv_eq (𝕜 := ℂ)
    rw [h1 f hf, h1 g hg] at e
    exact congrArg (fun T : W →L[ℂ] ℂ => T w) e
  have hd2 : fderiv ℂ (fderiv ℂ f) 0 (L w) (L w) = fderiv ℂ (fderiv ℂ g) 0 (L w) (L w) := by
    rw [← fderiv2_comp_clm L hf, ← fderiv2_comp_clm L hg, (hfg'.fderiv (𝕜 := ℂ)).fderiv_eq (𝕜 := ℂ)]
  unfold T2
  rw [h0, hd1, hd2]

end RemainderLocal
end CoreLean
