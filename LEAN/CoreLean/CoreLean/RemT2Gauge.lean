module

public import CoreLean.RemVCongr

@[expose] public section

/-! # `T₂` and the local terms under a linear change of the variables

`lem:remainder-local`(ii), invariance: "the parameter expansion and `T₂` commute with these substitutions". For a
continuous linear equivalence `L` of the functions `A` (the action `A(b) ↦ Ad_{u(b₋)}A(b)`):
* `T₂(f ∘ L)(A) = T₂f(LA)` (`T2_comp_cle`), by the chain rule for continuous linear equivalences, which holds without
  differentiability;
* hence `𝐕_g(Y)` and `𝐕_J(Y)` formed with terms `t'`, `G'`, `J'` satisfy `𝐕(Y; LA) = 𝐕(Y; A)` for the terms `t`, `G`,
  `J` with `t' ∘ L = t` near `0` and at `A`, for the terms with the union `Y` (`Vg_gauge`, `VJ_gauge`).
* `T2_comp_cle`, `Vg_gauge`, `VJ_gauge`, `T2_comp_clm`, `Vg_gauge_sub`. -/

open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **`T₂(f ∘ L)(A) = T₂f(LA)`** for a continuous linear equivalence `L`. -/
theorem T2_comp_cle (L : (ι → F) ≃L[ℂ] (ι → F)) (f : (ι → F) → ℂ) (A : ι → F) :
    T2 (f ∘ L) A = T2 f (L A) := by
  -- the first derivative of `f ∘ L` is `x ↦ (Df(Lx)) ∘ L`, the image of `Df ∘ L` under `T ↦ T ∘ L`
  set Φ : ((ι → F) →L[ℂ] ℂ) ≃L[ℂ] ((ι → F) →L[ℂ] ℂ) :=
    ContinuousLinearEquiv.arrowCongr L.symm (ContinuousLinearEquiv.refl ℂ ℂ) with hΦd
  have hΦ : ∀ T : (ι → F) →L[ℂ] ℂ, Φ T = T.comp (L : (ι → F) →L[ℂ] (ι → F)) := fun T => by
    ext x
    simp [hΦd, ContinuousLinearEquiv.arrowCongr_apply]
  have h1 : ∀ x, fderiv ℂ (f ∘ L) x = (fderiv ℂ f (L x)).comp (L : (ι → F) →L[ℂ] (ι → F)) := fun x =>
    L.comp_right_fderiv
  have h1' : fderiv ℂ (f ∘ L) = Φ ∘ (fderiv ℂ f ∘ L) := funext fun x => by
    rw [h1, Function.comp_apply, Function.comp_apply, hΦ]
  have h2 : fderiv ℂ (fderiv ℂ (f ∘ L)) 0 =
      (Φ : ((ι → F) →L[ℂ] ℂ) →L[ℂ] ((ι → F) →L[ℂ] ℂ)).comp
        ((fderiv ℂ (fderiv ℂ f) (L 0)).comp (L : (ι → F) →L[ℂ] (ι → F))) := by
    rw [h1', Φ.comp_fderiv, L.comp_right_fderiv]
  unfold T2
  rw [h2, h1, Function.comp_apply, map_zero]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hΦ]

variable {α κ π ρ : Type*} [DecidableEq α]

/-- **`𝐕_g(Y)` under a linear change of the variables**: `𝐕_g(Y; t', G'; LA) = 𝐕_g(Y; t, G; A)` where `t' ∘ L = t`
and `G' ∘ L = G` near `0` and at `A`, for the terms with the union `Y`. -/
theorem Vg_gauge (L : (ι → F) ≃L[ℂ] (ι → F)) (g : ℂ) (K : Finset κ) (Yc : κ → Finset α)
    (t t' : κ → Finset α → (ι → F) → ℂ) (Py : Finset π) (Yy : π → Finset α) (Gy Gy' : π → (ι → F) → ℂ)
    (Y : Finset α) (A : ι → F)
    (ht : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), (t' k (Y \ Yc k) ∘ L) =ᶠ[𝓝 0] t k (Y \ Yc k))
    (htA : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), t' k (Y \ Yc k) (L A) = t k (Y \ Yc k) A)
    (hG : ∀ y ∈ Py.filter (fun y => Yy y = Y), (Gy' y ∘ L) =ᶠ[𝓝 0] Gy y)
    (hGA : ∀ y ∈ Py.filter (fun y => Yy y = Y), Gy' y (L A) = Gy y A) :
    Vg g K Yc t' Py Yy Gy' Y (L A) = Vg g K Yc t Py Yy Gy Y A := by
  unfold Vg
  congr 2
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [htA k hk, ← T2_comp_cle, T2_congr_nhds (ht k hk)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [hGA y hy, ← T2_comp_cle, T2_congr_nhds (hG y hy)]

/-- **`𝐕_J(Y)` under a linear change of the variables.** -/
theorem VJ_gauge (L : (ι → F) ≃L[ℂ] (ι → F)) (R : Finset ρ) (Yr : ρ → Finset α) (Jr Jr' : ρ → (ι → F) → ℂ)
    (Y : Finset α) (A : ι → F) (hJ : ∀ r ∈ R.filter (fun r => Yr r = Y), Jr' r (L A) = Jr r A) :
    VJ R Yr Jr' Y (L A) = VJ R Yr Jr Y A := by
  unfold VJ
  exact Finset.sum_congr rfl hJ

/-- **`T₂(f ∘ P)(A) = T₂f(PA)`** for a continuous linear map `P` and `f` twice differentiable at `0`. -/
theorem T2_comp_clm (P : (ι → F) →L[ℂ] (ι → F)) {f : (ι → F) → ℂ} (hf : ContDiffAt ℂ 2 f 0) (A : ι → F) :
    T2 (f ∘ P) A = T2 f (P A) := by
  have hP0 : P 0 = 0 := map_zero P
  -- `f` is differentiable near `0`, `Df` at `0`
  have hd : ∀ᶠ x in 𝓝 (0 : ι → F), DifferentiableAt ℂ f x :=
    hf.eventually (by simp) |>.mono fun x hx => hx.differentiableAt (by norm_num)
  have hdP : ∀ᶠ x in 𝓝 (0 : ι → F), DifferentiableAt ℂ f (P x) := by
    have : Filter.Tendsto P (𝓝 0) (𝓝 0) := by
      simpa [hP0] using P.continuous.tendsto (0 : ι → F)
    exact this.eventually hd
  have hD1 : DifferentiableAt ℂ (fderiv ℂ f) 0 := by
    have h1 : ContDiffAt ℂ 1 (fderiv ℂ f) 0 := hf.fderiv_right (by norm_num)
    exact h1.differentiableAt one_ne_zero
  -- precomposition with `P` on the derivatives
  set Φ : ((ι → F) →L[ℂ] ℂ) →L[ℂ] ((ι → F) →L[ℂ] ℂ) :=
    (ContinuousLinearMap.compL ℂ (ι → F) (ι → F) ℂ).flip P with hΦd
  have hΦ : ∀ T : (ι → F) →L[ℂ] ℂ, Φ T = T.comp P := fun T => rfl
  have hev : fderiv ℂ (f ∘ P) =ᶠ[𝓝 0] Φ ∘ (fderiv ℂ f ∘ P) := hdP.mono fun x hx => by
    show fderiv ℂ (f ∘ P) x = Φ (fderiv ℂ f (P x))
    rw [hΦ, fderiv_comp x hx P.differentiableAt, P.fderiv]
  have h1 : fderiv ℂ (f ∘ P) 0 = (fderiv ℂ f 0).comp P := by
    rw [hev.eq_of_nhds, Function.comp_apply, Function.comp_apply, hP0, hΦ]
  have hD1' : DifferentiableAt ℂ (fderiv ℂ f) (P 0) := by rw [hP0]; exact hD1
  have h2 : fderiv ℂ (fderiv ℂ (f ∘ P)) 0 = Φ.comp ((fderiv ℂ (fderiv ℂ f) 0).comp P) := by
    rw [hev.fderiv_eq, fderiv_comp (0 : ι → F) Φ.differentiableAt (hD1'.comp (0 : ι → F) P.differentiableAt),
      Φ.fderiv, fderiv_comp (0 : ι → F) hD1' P.differentiableAt, P.fderiv, hP0]
  unfold T2
  rw [h2, h1, Function.comp_apply, hP0]
  simp only [ContinuousLinearMap.comp_apply, hΦ]

/-- **`𝐕_g(Y)` under a linear change of the variables, along a subspace**: where `PA = A` for a continuous linear map
`P`, the terms are twice differentiable at `0`, `t' ∘ L ∘ P = t ∘ P` and `G' ∘ L ∘ P = G ∘ P` near `0`, and the terms
agree at `A`, for the terms with the union `Y`: `𝐕_g(Y; t', G'; LA) = 𝐕_g(Y; t, G; A)`. -/
theorem Vg_gauge_sub (L : (ι → F) ≃L[ℂ] (ι → F)) (P : (ι → F) →L[ℂ] (ι → F)) (g : ℂ) (K : Finset κ)
    (Yc : κ → Finset α) (t t' : κ → Finset α → (ι → F) → ℂ) (Py : Finset π) (Yy : π → Finset α)
    (Gy Gy' : π → (ι → F) → ℂ) (Y : Finset α) (A : ι → F) (hPA : P A = A)
    (htd : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), ContDiffAt ℂ 2 (t k (Y \ Yc k)) 0 ∧
      ContDiffAt ℂ 2 (t' k (Y \ Yc k) ∘ L) 0)
    (ht : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), (t' k (Y \ Yc k) ∘ L ∘ P) =ᶠ[𝓝 0] (t k (Y \ Yc k) ∘ P))
    (htA : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), t' k (Y \ Yc k) (L A) = t k (Y \ Yc k) A)
    (hGd : ∀ y ∈ Py.filter (fun y => Yy y = Y), ContDiffAt ℂ 2 (Gy y) 0 ∧ ContDiffAt ℂ 2 (Gy' y ∘ L) 0)
    (hG : ∀ y ∈ Py.filter (fun y => Yy y = Y), (Gy' y ∘ L ∘ P) =ᶠ[𝓝 0] (Gy y ∘ P))
    (hGA : ∀ y ∈ Py.filter (fun y => Yy y = Y), Gy' y (L A) = Gy y A) :
    Vg g K Yc t' Py Yy Gy' Y (L A) = Vg g K Yc t Py Yy Gy Y A := by
  unfold Vg
  congr 2
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [htA k hk, ← T2_comp_cle]
    have e1 := T2_comp_clm P (htd k hk).2 A
    have e2 := T2_comp_clm P (htd k hk).1 A
    rw [hPA] at e1 e2
    rw [← e1, ← e2]
    exact congrArg _ (T2_congr_nhds (ht k hk) A)
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [hGA y hy, ← T2_comp_cle]
    have e1 := T2_comp_clm P (hGd y hy).2 A
    have e2 := T2_comp_clm P (hGd y hy).1 A
    rw [hPA] at e1 e2
    rw [← e1, ← e2]
    exact congrArg _ (T2_congr_nhds (hG y hy) A)

end RemainderLocal
end CoreLean
