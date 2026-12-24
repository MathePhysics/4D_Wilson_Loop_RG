module

public import CoreLean.RemSumLocal

@[expose] public section

/-! # `lem:remainder-local`(iv): the dependence on `gA` only

"At a fixed quadruple, `g²𝐕_g(Y; A)` and `𝐕_J(Y; A)` depend on `g` and `A` through `gA` only: they are `ψ(gA)` with
functions `ψ` which do not depend on `g`." The terms are `ψ(gA)` (they are formed from `B = gCA`), and the Taylor
polynomial of the degree `2` in `A` of `ψ(gA)` is the Taylor polynomial of `ψ` at `0` evaluated at `gA`
(`T2_comp_smul`).
* `Vg_scaling`, `VJ_scaling`. -/

open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {α κ π ρ : Type*} [DecidableEq α]

/-- **`g²𝐕_g(Y; A) = ψ_Y(gA)`** for terms of the form `ψ(gA)`, with `ψ_Y` independent of `g`. -/
theorem Vg_scaling {g : ℂ} (hg : g ≠ 0) (K : Finset κ) (Yc : κ → Finset α) (tψ : κ → Finset α → (ι → F) → ℂ)
    (Py : Finset π) (Yy : π → Finset α) (Gψ : π → (ι → F) → ℂ) (htψ : ∀ k σ, AnalyticAt ℂ (tψ k σ) 0)
    (hGψ : ∀ y, AnalyticAt ℂ (Gψ y) 0) (Y : Finset α) (A : ι → F) :
    g ^ 2 * Vg g K Yc (fun k σ A => tψ k σ (g • A)) Py Yy (fun y A => Gψ y (g • A)) Y A =
      -((∑ k ∈ K.filter (fun k => Yc k ⊆ Y), (tψ k (Y \ Yc k) (g • A) - T2 (tψ k (Y \ Yc k)) (g • A))) +
        ∑ y ∈ Py.filter (fun y => Yy y = Y), (Gψ y (g • A) - T2 (Gψ y) (g • A))) := by
  unfold Vg
  simp only [T2_comp_smul g (htψ _ _), T2_comp_smul g (hGψ _)]
  field_simp

/-- **`𝐕_J(Y; A) = ψ_Y(gA)`** for terms of the form `ψ(gA)`. -/
theorem VJ_scaling (g : ℂ) (R : Finset ρ) (Yr : ρ → Finset α) (Jψ : ρ → (ι → F) → ℂ) (Y : Finset α) (A : ι → F) :
    VJ R Yr (fun r A => Jψ r (g • A)) Y A = VJ R Yr Jψ Y (g • A) := rfl

end RemainderLocal
end CoreLean
