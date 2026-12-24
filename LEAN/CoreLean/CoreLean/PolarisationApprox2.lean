module

public import CoreLean.PolarisationApprox
public import CoreLean.PolarisationWard

@[expose] public section

/-! # `prop:polarisation`(iv): the algebra with approximate symmetries

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(iv): on the torus the symmetries of the second moments
under the signed permutations hold up to an error `ε` ("`m²_{μν;κλ} = ε_με_νε_κε_λm²_{πμπν;πκπλ} + ε`"), as does the
cyclic relation `eq:polarisation-cyclic`. With the symmetries up to `η` and the cyclic relation up to `ω`, the second
moments are `β(δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} − 2δ_{μν}δ_{κλ})` up to `η + ω`, `β = m_{01;01}`
(`second_moments_approx'`): a moment with an index which occurs once is at most `η/2`, `|m_{aa;aa}| ⩽ ω/3`,
`|m_{ab;ab} − β| ⩽ η`, and `|m_{aa;bb} + 2β| ⩽ η + ω`. The Ward sum of the cubic polynomial is the cyclic sum of the
second moments plus first and zeroth moments (`ward_cubic_gen`, the identity of `ward_cubic` before the moments are
set to `0`).
* `second_moments_approx'`, `ward_cubic_gen`. -/

open Finset

noncomputable section

namespace CoreLean
namespace Polarisation

variable (m : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)

/-- **The second moments with approximate symmetries** (see the module documentation). -/
theorem second_moments_approx' {η ω : ℝ} (hsym : ∀ μ ν κ l, m μ ν κ l = m μ ν l κ)
    (hperm : ∀ (π : Equiv.Perm (Fin 4)) μ ν κ l, |m (π μ) (π ν) (π κ) (π l) - m μ ν κ l| ≤ η)
    (hrefl : ∀ σ μ ν κ l, |m μ ν κ l - sgn σ μ * sgn σ ν * sgn σ κ * sgn σ l * m μ ν κ l| ≤ η)
    (hcyc : ∀ μ κ l s, |m μ κ l s + m μ l κ s + m μ s κ l| ≤ ω) (μ ν κ l : Fin 4) :
    |m μ ν κ l - m 0 1 0 1 * ((if μ = κ ∧ ν = l then 1 else 0) + (if μ = l ∧ ν = κ then 1 else 0) -
      2 * (if μ = ν ∧ κ = l then 1 else 0))| ≤ η + ω := by
  have hω : 0 ≤ ω := (abs_nonneg _).trans (hcyc 0 0 0 0)
  have hη : 0 ≤ η := (abs_nonneg _).trans (hrefl 0 0 0 0 0)
  -- an index which occurs once: `|m| ⩽ η/2`
  have once : ∀ σ a b c d : Fin 4, sgn σ a * sgn σ b * sgn σ c * sgn σ d = -1 → |m a b c d| ≤ η := by
    intro σ a b c d hs
    have h := hrefl σ a b c d
    rw [hs, show m a b c d - -1 * m a b c d = 2 * m a b c d by ring, abs_mul] at h
    have : |(2 : ℝ)| = 2 := by norm_num
    rw [this] at h
    linarith [abs_nonneg (m a b c d)]
  have u1 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → |m a b c d| ≤ η := fun a b c d h1 h2 h3 =>
    once a a b c d (by simp only [sgn, ↓reduceIte, Ne.symm h1, Ne.symm h2, Ne.symm h3]; norm_num)
  have u2 : ∀ a b c d : Fin 4, b ≠ a → b ≠ c → b ≠ d → |m a b c d| ≤ η := fun a b c d h1 h2 h3 =>
    once b a b c d (by simp only [sgn, ↓reduceIte, Ne.symm h1, Ne.symm h2, Ne.symm h3]; norm_num)
  have u3 : ∀ a b c d : Fin 4, c ≠ a → c ≠ b → c ≠ d → |m a b c d| ≤ η := fun a b c d h1 h2 h3 =>
    once c a b c d (by simp only [sgn, ↓reduceIte, Ne.symm h1, Ne.symm h2, Ne.symm h3]; norm_num)
  have u4 : ∀ a b c d : Fin 4, d ≠ a → d ≠ b → d ≠ c → |m a b c d| ≤ η := fun a b c d h1 h2 h3 =>
    once d a b c d (by simp only [sgn, ↓reduceIte, Ne.symm h1, Ne.symm h2, Ne.symm h3]; norm_num)
  -- the patterns
  have hD : ∀ a : Fin 4, |m a a a a| ≤ ω := fun a => by
    have h := hcyc a a a a
    rw [show m a a a a + m a a a a + m a a a a = 3 * m a a a a by ring, abs_mul] at h
    have : |(3 : ℝ)| = 3 := by norm_num
    rw [this] at h
    linarith [abs_nonneg (m a a a a)]
  have hB : ∀ a b : Fin 4, a ≠ b → |m a b a b - m 0 1 0 1| ≤ η := fun a b hab => by
    obtain ⟨π, h0, h1⟩ := perm_to a b hab
    have h := hperm π a b a b
    rw [h0, h1, abs_sub_comm] at h
    exact h
  have hA : ∀ a b : Fin 4, a ≠ b → |m a a b b + 2 * m 0 1 0 1| ≤ η + ω := fun a b hab => by
    obtain ⟨π, h0, h1⟩ := perm_to a b hab
    have hp := hperm π a a b b
    rw [h0, h1] at hp
    have h := hcyc 0 0 1 1
    have hs := hsym 0 1 1 0
    rw [show m 0 0 1 1 + m 0 1 0 1 + m 0 1 0 1 = m 0 0 1 1 + 2 * m 0 1 0 1 by ring] at h
    calc |m a a b b + 2 * m 0 1 0 1| = |(m 0 0 1 1 + 2 * m 0 1 0 1) - (m 0 0 1 1 - m a a b b)| := by ring_nf
      _ ≤ |m 0 0 1 1 + 2 * m 0 1 0 1| + |m 0 0 1 1 - m a a b b| := abs_sub _ _
      _ ≤ ω + η := add_le_add h hp
      _ = η + ω := add_comm _ _
  rcases eq_or_ne μ ν with hμν | hμν
  · subst hμν
    rcases eq_or_ne μ κ with hμκ | hμκ
    · subst hμκ
      rcases eq_or_ne μ l with hμl | hμl
      · subst hμl; simp only [and_self, ↓reduceIte]; norm_num; linarith [hD μ]
      · have := u4 μ μ μ l (Ne.symm hμl) (Ne.symm hμl) (Ne.symm hμl)
        simp only [hμl, and_false, ↓reduceIte, and_true]
        norm_num; linarith
    · rcases eq_or_ne κ l with hκl | hκl
      · subst hκl
        simp only [hμκ, false_and, and_true, ↓reduceIte]
        have := hA μ κ hμκ
        rw [show m μ μ κ κ - m 0 1 0 1 * (0 + 0 - 2 * 1) = m μ μ κ κ + 2 * m 0 1 0 1 by ring]
        exact this
      · have := u3 μ μ κ l (Ne.symm hμκ) (Ne.symm hμκ) hκl
        simp only [hμκ, hκl, false_and, and_false, ↓reduceIte]
        norm_num; linarith
  · rcases eq_or_ne μ κ with hμκ | hμκ
    · subst hμκ
      rcases eq_or_ne ν l with hνl | hνl
      · subst hνl
        have := hB μ ν hμν
        simp only [and_self, ↓reduceIte, hμν, Ne.symm hμν]
        rw [show m μ ν μ ν - m 0 1 0 1 * (1 + 0 - 2 * 0) = m μ ν μ ν - m 0 1 0 1 by ring]
        linarith
      · have := u2 μ ν μ l (Ne.symm hμν) (Ne.symm hμν) hνl
        simp only [hνl, and_false, false_and, ↓reduceIte, hμν, Ne.symm hμν]
        norm_num; linarith
    · rcases eq_or_ne μ l with hμl | hμl
      · subst hμl
        rcases eq_or_ne ν κ with hνκ | hνκ
        · subst hνκ
          have := hB μ ν hμν
          rw [hsym]
          simp only [hμν, and_self, ↓reduceIte, Ne.symm hμν]
          rw [show m μ ν μ ν - m 0 1 0 1 * (0 + 1 - 2 * 0) = m μ ν μ ν - m 0 1 0 1 by ring]
          linarith
        · have := u2 μ ν κ μ (Ne.symm hμν) hνκ (Ne.symm hμν)
          simp only [hμκ, hνκ, hμν, false_and, and_false, ↓reduceIte]
          norm_num; linarith
      · have := u1 μ ν κ l hμν hμκ hμl
        simp only [hμκ, hμl, hμν, false_and, ↓reduceIte]
        norm_num; linarith

variable (S : Finset (Fin 4 → ℤ)) (P : Fin 4 → Fin 4 → (Fin 4 → ℤ) → ℝ)

/-- **The cubic polynomial**: `ward(x_κx_λx_σ)` is the cyclic sum of the second moments plus first and zeroth moments. -/
lemma ward_cubic_gen (μ κ l σ : Fin 4) :
    ward S P μ (fun x => (x κ : ℝ) * (x l : ℝ) * (x σ : ℝ)) =
      m2 S P μ κ l σ + m2 S P μ l κ σ + m2 S P μ σ κ l +
        ((if κ = l then m1 S P μ κ σ else 0) + (if κ = σ then m1 S P μ κ l else 0) +
          (if l = σ then m1 S P μ l κ else 0) + (if κ = l then (if l = σ then m0 S P μ κ else 0) else 0)) := by
  unfold ward
  have e : ∀ x : Fin 4 → ℤ, ∑ ν, P μ ν x * ((((x + Pi.single ν 1 : Fin 4 → ℤ) κ : ℤ) : ℝ) *
      (((x + Pi.single ν 1 : Fin 4 → ℤ) l : ℤ) : ℝ) * (((x + Pi.single ν 1 : Fin 4 → ℤ) σ : ℤ) : ℝ) -
        (x κ : ℝ) * (x l : ℝ) * (x σ : ℝ)) =
      P μ κ x * ((x l : ℝ) * (x σ : ℝ)) + P μ l x * ((x κ : ℝ) * (x σ : ℝ)) +
        P μ σ x * ((x κ : ℝ) * (x l : ℝ)) +
      ((if κ = l then P μ κ x * (x σ : ℝ) else 0) + (if κ = σ then P μ κ x * (x l : ℝ) else 0) +
        (if l = σ then P μ l x * (x κ : ℝ) else 0) +
        (if κ = l then (if l = σ then P μ κ x else 0) else 0)) := by
    intro x
    simp only [shift]
    have : ∀ ν, P μ ν x * (((x κ : ℝ) + if κ = ν then 1 else 0) * ((x l : ℝ) + if l = ν then 1 else 0) *
        ((x σ : ℝ) + if σ = ν then 1 else 0) - (x κ : ℝ) * (x l : ℝ) * (x σ : ℝ)) =
        (if κ = ν then P μ ν x * ((x l : ℝ) * (x σ : ℝ)) else 0) +
        (if l = ν then P μ ν x * ((x κ : ℝ) * (x σ : ℝ)) else 0) +
        (if σ = ν then P μ ν x * ((x κ : ℝ) * (x l : ℝ)) else 0) +
        ((if κ = ν ∧ l = ν then P μ ν x * (x σ : ℝ) else 0) +
          (if κ = ν ∧ σ = ν then P μ ν x * (x l : ℝ) else 0) +
          (if l = ν ∧ σ = ν then P μ ν x * (x κ : ℝ) else 0) +
          (if κ = ν ∧ l = ν then (if σ = ν then P μ ν x else 0) else 0)) := by
      intro ν
      by_cases h1 : κ = ν <;> by_cases h2 : l = ν <;> by_cases h3 : σ = ν <;>
        simp only [h1, h2, h3, ite_true, ite_false, and_self, and_false, false_and, add_zero, zero_add] <;> ring
    rw [Finset.sum_congr rfl fun ν _ => this ν]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ite_true, sum_pair]
    congr 1
    by_cases hκl : κ = l
    · subst hκl
      by_cases hls : κ = σ
      · subst hls; simp
      · simp [hls, Ne.symm hls]
    · simp [hκl]
  rw [Finset.sum_congr rfl fun x _ => e x]
  simp only [Finset.sum_add_distrib]
  unfold m2 m1 m0
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]

end Polarisation
end CoreLean

end
