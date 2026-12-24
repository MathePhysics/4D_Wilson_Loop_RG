module

public import CoreLean.PolTorusMoments

@[expose] public section

/-! # The moments of a complex kernel on the torus

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(iv). The numbers `Π(b, b')` are complex; the Ward
identity (iii), with real functions `λ`, the symmetries (ii), with real signs, and the decay (i) hold for the real and
the imaginary parts of the kernel separately, and the relations between the moments are linear. So the moments of
the complex kernel are those of its two parts (`torus_moments_decay`), with twice the error.

The coefficient `β(𝐄)` is the moment `Σ_xΠ_{12}(x)x₁x₂/a_j²` of `def:polarisation`(iii); `torus_moments_decay`
normalises the second moments by the moment of `Π_{01}`. These two differ by at most the error (the case
`μ = κ = 1`, `ν = λ = 2`), and the invariant tensor `δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} − 2δ_{μν}δ_{κλ}` has the modulus at
most `2`, so that the normalisation by `β(𝐄)` costs a factor `3` (`moments_complex`).
* `invTensor`, `abs_invTensor_le`, `invTensor_1212`, `moments_complex`. -/

open Finset

noncomputable section

namespace CoreLean
namespace Polarisation

variable {n : ℕ} [NeZero n]

/-- The invariant tensor `δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} − 2δ_{μν}δ_{κλ}`. -/
def invTensor (μ ν κ l : Fin 4) : ℝ :=
  (if μ = κ ∧ ν = l then 1 else 0) + (if μ = l ∧ ν = κ then 1 else 0) - 2 * (if μ = ν ∧ κ = l then 1 else 0)

lemma abs_invTensor_le (μ ν κ l : Fin 4) : |invTensor μ ν κ l| ≤ 2 := by
  unfold invTensor
  rw [abs_le]
  constructor <;> split_ifs <;> norm_num

lemma invTensor_1212 : invTensor 1 2 1 2 = 1 := by
  unfold invTensor; simp

/-- **The moments of a complex kernel** with the Ward identity, the symmetries, and the decay. -/
theorem moments_complex (Kc : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → ℂ) (hn : Even n)
    (hWr : ∀ μ (lam : (Fin 4 → ZMod n) → ℝ), ∑ x, ∑ ν, (Kc μ ν x).re * (lam (x + Pi.single ν 1) - lam x) = 0)
    (hWi : ∀ μ (lam : (Fin 4 → ZMod n) → ℝ), ∑ x, ∑ ν, (Kc μ ν x).im * (lam (x + Pi.single ν 1) - lam x) = 0)
    (hS : ∀ (ε : Fin 4 → ℤ) (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (x : Fin 4 → ZMod n),
      Kc μ ν x = (ε μ : ℂ) * (ε ν : ℂ) * Kc (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x))
    {C δ : ℝ} (hδ : 0 < δ) (hD : ∀ μ ν (y : Fin 4 → ZMod n) i, ‖Kc μ ν y‖ ≤ C * Real.exp (-δ * |(nc y i : ℝ)|)) :
    let e := 51 * 5040 * (4 / δ) ^ 7 * Real.exp (5 * δ / 2) * C * Real.exp (-(δ * n / 4))
    (∀ μ ν, ‖∑ x, Kc μ ν x‖ ≤ 2 * e) ∧
    (∀ μ ν κ, ‖∑ x, Kc μ ν x * (nc x κ : ℂ)‖ ≤ 2 * e) ∧
    (∀ μ ν κ l, ‖∑ x, Kc μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ)) -
      (∑ x, Kc 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))) * (invTensor μ ν κ l : ℂ)‖ ≤ 6 * e) := by
  intro e
  -- the two real kernels
  have hSr : ∀ (ε : Fin 4 → ℤ) (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (x : Fin 4 → ZMod n),
      (Kc μ ν x).re = ε μ * ε ν * (Kc (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x)).re := fun ε hε π μ ν x => by
    rw [hS ε hε π μ ν x]; simp [Complex.mul_re]
  have hSi : ∀ (ε : Fin 4 → ℤ) (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (x : Fin 4 → ZMod n),
      (Kc μ ν x).im = ε μ * ε ν * (Kc (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x)).im := fun ε hε π μ ν x => by
    rw [hS ε hε π μ ν x]; simp [Complex.mul_im]
  obtain ⟨r0, r1, r2⟩ := torus_moments_decay (fun μ ν x => (Kc μ ν x).re) hn hWr hSr hδ
    fun μ ν y i => (Complex.abs_re_le_norm _).trans (hD μ ν y i)
  obtain ⟨i0, i1, i2⟩ := torus_moments_decay (fun μ ν x => (Kc μ ν x).im) hn hWi hSi hδ
    fun μ ν y i => (Complex.abs_im_le_norm _).trans (hD μ ν y i)
  simp only [m0_eq, m1_eq, m2_eq] at r0 r1 r2 i0 i1 i2
  have hsplit : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im
  refine ⟨fun μ ν => ?_, fun μ ν κ => ?_, fun μ ν κ l => ?_⟩
  · refine (hsplit _).trans ?_
    rw [Complex.re_sum, Complex.im_sum]
    linarith only [r0 μ ν, i0 μ ν]
  · refine (hsplit _).trans ?_
    have hr : (∑ x, Kc μ ν x * (nc x κ : ℂ)).re = ∑ x, (Kc μ ν x).re * (nc x κ : ℝ) := by
      rw [Complex.re_sum]; simp [Complex.mul_re]
    have hi : (∑ x, Kc μ ν x * (nc x κ : ℂ)).im = ∑ x, (Kc μ ν x).im * (nc x κ : ℝ) := by
      rw [Complex.im_sum]; simp [Complex.mul_im]
    rw [hr, hi]
    linarith only [r1 μ ν κ, i1 μ ν κ]
  · -- the moments `m(μνκλ)` and the normalisation by `Π_{12}`
    set M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ := fun μ ν κ l => ∑ x, Kc μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ))
      with hMd
    have hMr : ∀ μ ν κ l, (M μ ν κ l).re = ∑ x, (Kc μ ν x).re * ((nc x κ : ℝ) * (nc x l : ℝ)) :=
      fun μ ν κ l => by rw [hMd]; simp only; rw [Complex.re_sum]; simp [Complex.mul_re]
    have hMi : ∀ μ ν κ l, (M μ ν κ l).im = ∑ x, (Kc μ ν x).im * ((nc x κ : ℝ) * (nc x l : ℝ)) :=
      fun μ ν κ l => by rw [hMd]; simp only; rw [Complex.im_sum]; simp [Complex.mul_im]
    have he0 : 0 ≤ e := (abs_nonneg _).trans (r0 0 0)
    have hT := abs_invTensor_le μ ν κ l
    -- one part at a time: `|m − m₁₂D| ⩽ |m − m₀₁D| + |D||m₀₁ − m₁₂| ⩽ 3e`
    have part : ∀ (m : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∀ μ ν κ l, |m μ ν κ l - m 0 1 0 1 * invTensor μ ν κ l| ≤ e) →
        |m μ ν κ l - m 1 2 1 2 * invTensor μ ν κ l| ≤ 3 * e := fun m hm => by
      have h1 := hm μ ν κ l
      have h2 := hm 1 2 1 2
      rw [invTensor_1212, mul_one] at h2
      have e1 : m μ ν κ l - m 1 2 1 2 * invTensor μ ν κ l =
          (m μ ν κ l - m 0 1 0 1 * invTensor μ ν κ l) - (m 1 2 1 2 - m 0 1 0 1) * invTensor μ ν κ l := by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      nlinarith only [h1, h2, hT, abs_nonneg (m 1 2 1 2 - m 0 1 0 1), abs_nonneg (invTensor μ ν κ l)]
    have hr := part (fun μ ν κ l => (M μ ν κ l).re) fun μ ν κ l => by
      simp only [hMr]
      have := r2 μ ν κ l
      unfold invTensor
      exact this
    have hi := part (fun μ ν κ l => (M μ ν κ l).im) fun μ ν κ l => by
      simp only [hMi]
      have := i2 μ ν κ l
      unfold invTensor
      exact this
    refine (hsplit _).trans ?_
    have ere : (M μ ν κ l - M 1 2 1 2 * (invTensor μ ν κ l : ℂ)).re =
        (M μ ν κ l).re - (M 1 2 1 2).re * invTensor μ ν κ l := by simp [Complex.mul_re]
    have eim : (M μ ν κ l - M 1 2 1 2 * (invTensor μ ν κ l : ℂ)).im =
        (M μ ν κ l).im - (M 1 2 1 2).im * invTensor μ ν κ l := by simp [Complex.mul_im]
    show |(M μ ν κ l - M 1 2 1 2 * (invTensor μ ν κ l : ℂ)).re| +
      |(M μ ν κ l - M 1 2 1 2 * (invTensor μ ν κ l : ℂ)).im| ≤ 6 * e
    rw [ere, eim]
    linarith only [hr, hi]

end Polarisation
end CoreLean

end
