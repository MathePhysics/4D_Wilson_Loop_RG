import CoreLean.RemSumLocal
import CoreLean.RemCubeLift
import CoreLean.RemLocalI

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
