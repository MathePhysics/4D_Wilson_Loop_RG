/-
`lem:vertex` of BALABAN_CORE.tex, the conclusion of the proof, in abstract form: from `eq:vertex-polarised`
(`2⟨A₁, Δ'_πA₂⟩ = ⟨Ξ^a, 𝐉⟩ + ⟨Ξ, 𝐉⟩`), the terms with `A₁` (`⟨Ξ^a, 𝐉⟩ = ⟨A₁, m⟩`,
`m = D^*(2i[K, λ₂]) + D(2i[ψ, λ₂]) + m̃`), and `eq:vertex-weak`
(`⟨Ξ, 𝐉⟩ = -i⟨Δ_𝐔λ₁, [ψ, λ₂]⟩ + ⟨λ₁, k₀⟩ + Σ_μ⟨D_μλ₁, k_μ⟩`), with `λ₁ = G'RD^*A₁`, `Δ_𝐔λ₁ = RD^*A₁` on the support
of `[ψ, λ₂]`, and `G'`, `R` symmetric:
`Δ'_πA₂ = D^*(i[K, λ₂]) + Dψ_s + ½m̃`, `ψ_s = (i/2)[ψ, λ₂] + (i/2)P[ψ, λ₂] + ½RG'(k₀ + Σ_μD^*_μk_μ)` (`eq:vertex`),
using `2i[ψ, λ₂] - iR[ψ, λ₂] = i[ψ, λ₂] + iP[ψ, λ₂]`, `P = I - R`.

* `vertex_conclusion`.
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace CoreLean
namespace VertexConclusion

variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]

/-- **The conclusion of `lem:vertex`.** -/
theorem vertex_conclusion (B₀ : LinearMap.BilinForm ℂ V₀) (B₁ : LinearMap.BilinForm ℂ V₁)
    (hnd : ∀ X Y : V₁, (∀ A, B₁ A X = B₁ A Y) → X = Y)
    (D : V₀ →ₗ[ℂ] V₁) (Ds : V₁ →ₗ[ℂ] V₀) (hD : ∀ A f, B₁ A (D f) = B₀ (Ds A) f)
    {ι : Type*} (s : Finset ι) (Dμ Dsμ : ι → V₀ →ₗ[ℂ] V₀) (hDμ : ∀ μ f g, B₀ (Dμ μ f) g = B₀ f (Dsμ μ g))
    (Gp R : V₀ →ₗ[ℂ] V₀) (hG : ∀ f g, B₀ (Gp f) g = B₀ f (Gp g)) (hR : ∀ f g, B₀ (R f) g = B₀ f (R g))
    (Lap : V₀ →ₗ[ℂ] V₀) (Dp : V₁ →ₗ[ℂ] V₁) (A₂ : V₁) (w k₀ : V₀) (kμ : ι → V₀) (T m mt : V₁)
    (hm : m = (2 : ℂ) • T + D ((2 * Complex.I) • w) + mt)
    (hlap : ∀ A₁, B₀ (Lap (Gp (R (Ds A₁)))) w = B₀ (R (Ds A₁)) w)
    (hpol : ∀ A₁, (2 : ℂ) * B₁ A₁ (Dp A₂) = B₁ A₁ m +
      (-Complex.I * B₀ (Lap (Gp (R (Ds A₁)))) w + B₀ (Gp (R (Ds A₁))) k₀ +
        ∑ μ ∈ s, B₀ (Dμ μ (Gp (R (Ds A₁)))) (kμ μ))) :
    Dp A₂ = T + D ((Complex.I / 2) • w + (Complex.I / 2) • (w - R w) +
      (1 / 2 : ℂ) • R (Gp (k₀ + ∑ μ ∈ s, Dsμ μ (kμ μ)))) + (1 / 2 : ℂ) • mt := by
  set k := k₀ + ∑ μ ∈ s, Dsμ μ (kμ μ) with hk
  -- the pairings of `λ₁ = G'RD^*A₁` moved onto `A₁`
  have hlam : ∀ A₁ g, B₀ (Gp (R (Ds A₁))) g = B₁ A₁ (D (R (Gp g))) := fun A₁ g => by
    rw [hG, hR, ← hD]
  have hweak : ∀ A₁, -Complex.I * B₀ (Lap (Gp (R (Ds A₁)))) w + B₀ (Gp (R (Ds A₁))) k₀ +
      ∑ μ ∈ s, B₀ (Dμ μ (Gp (R (Ds A₁)))) (kμ μ) = B₁ A₁ (D (-Complex.I • R w + R (Gp k))) := fun A₁ => by
    have e1 : B₀ (Lap (Gp (R (Ds A₁)))) w = B₁ A₁ (D (R w)) := by rw [hlap, hR, ← hD]
    have e2 : ∑ μ ∈ s, B₀ (Dμ μ (Gp (R (Ds A₁)))) (kμ μ) = B₀ (Gp (R (Ds A₁))) (∑ μ ∈ s, Dsμ μ (kμ μ)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun μ _ => hDμ μ _ _
    have e3 : B₀ (Gp (R (Ds A₁))) k₀ + B₀ (Gp (R (Ds A₁))) (∑ μ ∈ s, Dsμ μ (kμ μ)) = B₀ (Gp (R (Ds A₁))) k := by
      rw [hk, LinearMap.map_add (B₀ (Gp (R (Ds A₁)))) k₀]
    rw [e1, e2, add_assoc, e3, hlam]
    simp only [map_add, map_smul, smul_eq_mul]
  have h2 : (2 : ℂ) • Dp A₂ = m + D (-Complex.I • R w + R (Gp k)) :=
    hnd _ _ fun A₁ => by rw [map_smul, smul_eq_mul, hpol, hweak, LinearMap.map_add (B₁ A₁) m]
  have h3 : Dp A₂ = (1 / 2 : ℂ) • (m + D (-Complex.I • R w + R (Gp k))) := by
    rw [← h2, smul_smul]; norm_num
  rw [h3, hm]
  simp only [map_add, map_sub, map_smul, smul_add]
  module

end VertexConclusion
end CoreLean

end
