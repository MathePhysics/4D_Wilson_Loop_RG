module

public import CoreLean.BGA7
public import CoreLean.LACubeSplit
public import CoreLean.ParamLocR

@[expose] public section

/-! # The bound of a cube constituent: the four parts

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind", after
`eq:cube-constituent-split`: "We bound the four parts with the numbers `S_τ ≔ |w_τ|S_𝖥` of Lemma `lem:box-function`(iii).
[…] *First*, `|N_{□,j}| ≤ …`. *Second*, […] each term of the sum `⁽¹⁾` is at most […]. *Third*, […] *Fourth*, […]."

`split_bound`: for the terms `A` of the sum at one scale, the near terms `𝒩` with `Σ_{𝒩}w𝗇 = N`, and bounds `a` of
`|N|`, `b_τ` of `|w_τ(𝖼_τ − 𝗇_τ)|` on `A ∩ 𝒩`, `d_τ` of `|w_τ𝗇_τ|` on `𝒩 ∖ A`, and `e_τ` of `|w_τ𝖼_τ|` on `A ∖ 𝒩`,
`|Σ_A w𝖼| ≤ a + Σ_{A∩𝒩}b + Σ_{𝒩∖A}d + Σ_{A∖𝒩}e` (`sum_split` and the triangle inequality). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- **The four parts of `eq:cube-constituent-split` bound the sum at one scale.** -/
theorem split_bound {ι : Type*} [DecidableEq ι] (A Nset : Finset ι) (w c nv : ι → ℂ) {NB : ℂ}
    (hN : ∑ τ ∈ Nset, w τ * nv τ = NB) {a : ℝ} (b d e : ι → ℝ) (ha : ‖NB‖ ≤ a)
    (hb : ∀ τ ∈ A ∩ Nset, ‖w τ * (c τ - nv τ)‖ ≤ b τ) (hd : ∀ τ ∈ Nset \ A, ‖w τ * nv τ‖ ≤ d τ)
    (he : ∀ τ ∈ A \ Nset, ‖w τ * c τ‖ ≤ e τ) :
    ‖∑ τ ∈ A, w τ * c τ‖ ≤ a + ∑ τ ∈ A ∩ Nset, b τ + ∑ τ ∈ Nset \ A, d τ + ∑ τ ∈ A \ Nset, e τ := by
  rw [sum_split A Nset w c nv hN]
  have h1 := norm_sum_le (A ∩ Nset) fun τ => w τ * (c τ - nv τ)
  have h2 := norm_sum_le (Nset \ A) fun τ => w τ * nv τ
  have h3 := norm_sum_le (A \ Nset) fun τ => w τ * c τ
  have t1 : ∑ τ ∈ A ∩ Nset, ‖w τ * (c τ - nv τ)‖ ≤ ∑ τ ∈ A ∩ Nset, b τ := Finset.sum_le_sum hb
  have t2 : ∑ τ ∈ Nset \ A, ‖w τ * nv τ‖ ≤ ∑ τ ∈ Nset \ A, d τ := Finset.sum_le_sum hd
  have t3 : ∑ τ ∈ A \ Nset, ‖w τ * c τ‖ ≤ ∑ τ ∈ A \ Nset, e τ := Finset.sum_le_sum he
  calc ‖NB + ∑ τ ∈ A ∩ Nset, w τ * (c τ - nv τ) - ∑ τ ∈ Nset \ A, w τ * nv τ + ∑ τ ∈ A \ Nset, w τ * c τ‖
      ≤ ‖NB‖ + ‖∑ τ ∈ A ∩ Nset, w τ * (c τ - nv τ)‖ + ‖∑ τ ∈ Nset \ A, w τ * nv τ‖ +
          ‖∑ τ ∈ A \ Nset, w τ * c τ‖ := by
        have e1 := norm_add_le (NB + ∑ τ ∈ A ∩ Nset, w τ * (c τ - nv τ) - ∑ τ ∈ Nset \ A, w τ * nv τ)
          (∑ τ ∈ A \ Nset, w τ * c τ)
        have e2 := norm_sub_le (NB + ∑ τ ∈ A ∩ Nset, w τ * (c τ - nv τ)) (∑ τ ∈ Nset \ A, w τ * nv τ)
        have e3 := norm_add_le NB (∑ τ ∈ A ∩ Nset, w τ * (c τ - nv τ))
        linarith
    _ ≤ _ := by linarith

end RetainedSmallField
end CoreLean
