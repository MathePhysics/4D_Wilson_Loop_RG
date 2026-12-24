module

public import CoreLean.RemSumLocal
public import CoreLean.RemT2Family
public import CoreLean.RemCubeLift
public import CoreLean.RemLocalI

@[expose] public section

/-! # The local terms depend on their constituents near `A = 0` and at `A`

`lem:remainder-local`: the functions `𝐕_g(Y)` and `𝐕_J(Y)` at a quadruple are formed from the cube terms (of the
function with parameters of each lift, F597), the gauge-fixing terms and the Jacobian terms; at the background these
constituents agree with those of (i) on a neighbourhood of `0` (the cube terms by `cube_term_sigma`), and so do
`𝐕_g` and `𝐕_J`: `T₂f` depends on the germ of `f` at `0` only (`T2_congr_nhds`).
* `cubeTQ`, `cubeT_eq_cubeTQ`, `T2_congr_nhds`, `Vg_congr`, `VJ_congr`. -/

open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **`T₂f` depends on the germ of `f` at `0`.** -/
theorem T2_congr_nhds {f g : (ι → F) → ℂ} (h : f =ᶠ[𝓝 0] g) (A : ι → F) : T2 f A = T2 g A := by
  unfold T2
  rw [h.eq_of_nhds, h.fderiv_eq, h.fderiv.fderiv_eq]


/-- **`T₂` of two functions which agree near `0` through an idempotent projection**: if `f₁(A) = f₂(A')` for `A, A'`
in a neighbourhood `D` of `0` stable under `P` with `PA = PA'`, and `f₂` is twice differentiable at `0`, then
`T₂f₁(A₁) = T₂f₂(A₂)` whenever `PA₁ = PA₂`. -/
theorem T2_congr_proj [CompleteSpace F] (P : (ι → F) →L[ℂ] (ι → F)) (hP : P.comp P = P) {f₁ f₂ : (ι → F) → ℂ}
    (hf₂ : ContDiffAt ℂ 2 f₂ 0) {D : Set (ι → F)} (hD : D ∈ 𝓝 (0 : ι → F)) (hPD : ∀ A ∈ D, P A ∈ D)
    (hf : ∀ A ∈ D, ∀ A' ∈ D, P A = P A' → f₁ A = f₂ A') {A₁ A₂ : ι → F} (hAA : P A₁ = P A₂) :
    T2 f₁ A₁ = T2 f₂ A₂ := by
  have hPP : ∀ A, P (P A) = P A := fun A => by
    have := congrArg (fun L : (ι → F) →L[ℂ] (ι → F) => L A) hP
    simpa using this
  -- the germs: `f₁ = f₂ = f₂ ∘ P` near `0`
  have h12 : f₁ =ᶠ[𝓝 0] f₂ := Filter.eventually_of_mem hD fun A hA => hf A hA A hA rfl
  have h2P : f₂ =ᶠ[𝓝 0] (f₂ ∘ P) := Filter.eventually_of_mem hD fun A hA =>
    ((hf A hA A hA rfl).symm.trans (hf A hA (P A) (hPD A hA) (hPP A).symm))
  have hP0 : P 0 = 0 := map_zero P
  have hfP : ContDiffAt ℂ 2 (f₂ ∘ P) 0 := by
    have h : ContDiffAt ℂ 2 f₂ (P 0) := by rw [hP0]; exact hf₂
    exact h.comp 0 P.contDiff.contDiffAt
  have hloc : ∀ A, (f₂ ∘ P) (P A) = (f₂ ∘ P) A := fun A => by simp only [Function.comp_apply, hPP]
  rw [T2_congr_nhds h12, T2_congr_nhds h2P, T2_congr_nhds h2P, T2_local P hfP hloc hAA]

variable {α κ π ρ : Type*} [DecidableEq α]

/-- **`𝐕_g(Y)` at `A` depends on its constituents near `0` and at `A`.** -/
theorem Vg_congr (g : ℂ) (K : Finset κ) (Yc : κ → Finset α) (t t' : κ → Finset α → (ι → F) → ℂ) (Py : Finset π)
    (Yy : π → Finset α) (Gy Gy' : π → (ι → F) → ℂ) (Y : Finset α) (A : ι → F)
    (ht : ∀ k σ, t k σ =ᶠ[𝓝 0] t' k σ) (htA : ∀ k σ, t k σ A = t' k σ A)
    (hG : ∀ y, Gy y =ᶠ[𝓝 0] Gy' y) (hGA : ∀ y, Gy y A = Gy' y A) :
    Vg g K Yc t Py Yy Gy Y A = Vg g K Yc t' Py Yy Gy' Y A := by
  unfold Vg
  congr 2
  · exact Finset.sum_congr rfl fun k _ => by rw [htA, T2_congr_nhds (ht k _)]
  · exact Finset.sum_congr rfl fun y _ => by rw [hGA, T2_congr_nhds (hG y)]

/-- **`𝐕_J(Y)` at `A` depends on its constituents at `A`.** -/
theorem VJ_congr (R : Finset ρ) (Yr : ρ → Finset α) (Jr Jr' : ρ → (ι → F) → ℂ) (Y : Finset α) (A : ι → F)
    (hJ : ∀ r, Jr r A = Jr' r A) : VJ R Yr Jr Y A = VJ R Yr Jr' Y A := by
  unfold VJ
  exact Finset.sum_congr rfl fun r _ => hJ r

end RemainderLocal

namespace RetainedUnit

open RemainderLocal ParamExp

/-- **The cube term at a quadruple**: the term of the lift `σ'` of `σ`, formed from a function `F_{σ'}` of the lift. -/
def cubeTQ {β : Type*} [DecidableEq β] {W : Type*} (σ₀ : Finset β) (P : Finset σ₀ → Prop) [DecidablePred P]
    (l : List σ₀) (FQ : Finset σ₀ → W → (σ₀ → ℂ) → ℂ) (σ : Finset β) (A : W) : ℂ :=
  liftT σ₀ P (fun σ' => term l σ' (FQ σ' A) 0) σ

/-- **The cube terms agree** where the terms of the lifts do. -/
theorem cubeT_eq_cubeTQ {β : Type*} [DecidableEq β] {W : Type*} (σ₀ : Finset β) (P : Finset σ₀ → Prop)
    [DecidablePred P] (l : List σ₀) (F : W → (σ₀ → ℂ) → ℂ) (FQ : Finset σ₀ → W → (σ₀ → ℂ) → ℂ) (A : W)
    (h : ∀ σ', P σ' → term l σ' (F A) 0 = term l σ' (FQ σ' A) 0) (σ : Finset β) :
    cubeT σ₀ P l F σ A = cubeTQ σ₀ P l FQ σ A := by
  unfold cubeT cubeTQ liftT
  split_ifs with hσ
  · exact h _ hσ.2
  · rfl

end RetainedUnit
end CoreLean
