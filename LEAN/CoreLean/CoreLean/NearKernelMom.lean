module

public import CoreLean.NearThirdMoment
public import CoreLean.NC6b

@[expose] public section

/-! # The moments of the torus kernel up to the order three

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the torus kernel": "the moments of the orders `0`,
`1`, `2` of `K_𝕋` … are at most `η_m` … so the third moments are at most `Cη_m`."

A multi-index of the order `1` is `e_κ`, one of the order `2` is `e_κ + e_λ` (`order_one`, `order_two`), so bounds of the
moments `Σ_xK(x)`, `Σ_xK(x)x_κ`, `Σ_xK(x)x_κx_λ` bound all the moments of the orders at most two
(`moments_le_two`); with `third_moment_le` and `third_moment_wrap` for a reflection-symmetric kernel, the moments of the
orders at most three are at most `4η + w` (`moments_le_three`).
* `order_one`, `order_two`, `moments_le_two`, `moments_le_three`. -/

open Finset

noncomputable section

namespace CoreLean
namespace VanishingMoments

open Polarisation RetainedNear

lemma exists_pos_of_sum_pos {α : Fin 4 → ℕ} (h : 0 < ∑ i, α i) : ∃ κ, 1 ≤ α κ := by
  by_contra hc
  push Not at hc
  have : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ => by have := hc i; omega
  omega

lemma sub_single_add {α : Fin 4 → ℕ} {κ : Fin 4} (h : 1 ≤ α κ) : α = (α - (Pi.single κ 1 : Fin 4 → ℕ)) + (Pi.single κ 1 : Fin 4 → ℕ) := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hi : i = κ
  · subst hi; simp; omega
  · simp [Pi.single_eq_of_ne hi]

lemma sum_sub_single {α : Fin 4 → ℕ} {κ : Fin 4} (h : 1 ≤ α κ) : ∑ i, (α - (Pi.single κ 1 : Fin 4 → ℕ)) i = ∑ i, α i - 1 := by
  have e := congrArg (fun a : Fin 4 → ℕ => ∑ i, a i) (sub_single_add h)
  simp only [Pi.add_apply, Finset.sum_add_distrib] at e
  have : ∑ i, (Pi.single κ 1 : Fin 4 → ℕ) i = 1 := by simp
  omega

lemma order_zero {α : Fin 4 → ℕ} (h : ∑ i, α i = 0) : α = 0 := by
  funext i
  have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [Pi.zero_apply]; omega

lemma order_one {α : Fin 4 → ℕ} (h : ∑ i, α i = 1) : ∃ κ, α = (Pi.single κ 1 : Fin 4 → ℕ) := by
  obtain ⟨κ, hκ⟩ := exists_pos_of_sum_pos (by omega : 0 < ∑ i, α i)
  refine ⟨κ, ?_⟩
  have h0 := order_zero (by rw [sum_sub_single hκ, h] : ∑ i, (α - (Pi.single κ 1 : Fin 4 → ℕ)) i = 0)
  rw [sub_single_add hκ, h0, zero_add]

lemma order_two {α : Fin 4 → ℕ} (h : ∑ i, α i = 2) : ∃ κ l, α = (Pi.single κ 1 : Fin 4 → ℕ) + (Pi.single l 1 : Fin 4 → ℕ) := by
  obtain ⟨κ, hκ⟩ := exists_pos_of_sum_pos (by omega : 0 < ∑ i, α i)
  obtain ⟨l, hl⟩ := order_one (by rw [sum_sub_single hκ, h] : ∑ i, (α - (Pi.single κ 1 : Fin 4 → ℕ)) i = 1)
  refine ⟨κ, l, ?_⟩
  rw [sub_single_add hκ, hl, add_comm]

variable {n : ℕ} [NeZero n]

/-- **The moments of the orders at most two from the components.** -/
lemma moments_le_two (KT : (Fin 4 → ZMod n) → ℂ) {η : ℝ}
    (h0 : ‖∑ x, KT x‖ ≤ η) (h1 : ∀ κ, ‖∑ x, KT x * (nc x κ : ℂ)‖ ≤ η)
    (h2 : ∀ κ l, ‖∑ x, KT x * ((nc x κ : ℂ) * (nc x l : ℂ))‖ ≤ η) :
    ∀ α : Fin 4 → ℕ, ∑ i, α i < 3 → ‖∑ x, mono α (nc x) • KT x‖ ≤ η := by
  intro α hα
  have hsm : ∀ x : Fin 4 → ZMod n, mono α (nc x) • KT x = KT x * (mono α (nc x) : ℂ) := fun x => by
    rw [Complex.real_smul, mul_comm]
  simp_rw [hsm]
  interval_cases hs : ∑ i, α i
  · rw [order_zero hs]; simpa [mono_zero] using h0
  · obtain ⟨κ, rfl⟩ := order_one hs; simpa [mono_single] using h1 κ
  · obtain ⟨κ, l, rfl⟩ := order_two hs; simpa [mono_add, mono_single] using h2 κ l

/-- **The moments of the orders at most three** of a reflection-symmetric kernel. -/
lemma moments_le_three (KT : (Fin 4 → ZMod n) → ℂ) (σ : Fin 4 → ZMod n) (hsym : ∀ x, KT (σ - x) = KT x)
    (hs : ∀ i, |((nc σ) i : ℝ)| ≤ 1) {η δ C : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hdec : ∀ x, ‖KT x‖ ≤ C * Real.exp (-δ * n1 (nc x)))
    (h0 : ‖∑ x, KT x‖ ≤ η) (h1 : ∀ κ, ‖∑ x, KT x * (nc x κ : ℂ)‖ ≤ η)
    (h2 : ∀ κ l, ‖∑ x, KT x * ((nc x κ : ℂ) * (nc x l : ℂ))‖ ≤ η) :
    ∀ α : Fin 4 → ℕ, ∑ i, α i < 4 → ‖∑ x, mono α (nc x) • KT x‖ ≤
      4 * η + (n : ℝ) ^ 4 * (2 * ((n : ℝ) / 2 + 1) ^ 3 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 1)))) := by
  intro α hα
  have hw0 : 0 ≤ (n : ℝ) ^ 4 * (2 * ((n : ℝ) / 2 + 1) ^ 3 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 1)))) := by
    positivity
  have hlow := moments_le_two KT h0 h1 h2
  by_cases h3 : ∑ i, α i < 3
  · exact (hlow α h3).trans (by linarith)
  · have hα3 : ∑ i, α i = 3 := by omega
    have := third_moment_le KT σ hsym hs α hα3 hη hlow (third_moment_wrap KT σ hs α hα3 hδ hC hdec)
    linarith

end VanishingMoments
end CoreLean

end
