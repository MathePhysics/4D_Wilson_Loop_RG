/-
A modulus of continuity from a Hölder norm (for the input norm of `lem:walk-units`(iii), BALABAN_CORE.tex): the Hölder
norm of `f` at the scale `i` formed with the transports of `V = id^u`, `u` unitary, bounds the differences of
`Ad_{u⁻¹}f` at the pairs of sites with `|x - x'|₁ ≤ a_i` (`holderNorm_gauge_unitary`, a shortest path by
`exists_shortest`, the transports of the trivial configuration are `1`, `hs ≤ ‖·‖`); combined with
`holderNorm_cmp` this gives the modulus from the norm formed with the transports of `𝐔`.

* `mod_of_holder`.
-/
module

public import CoreLean.ShortestExists
public import CoreLean.SFGaugeTransfer
public import CoreLean.SFHolder
public import CoreLean.OpNorm

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Transports

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Blocks

/-- **The modulus of `Ad_{u⁻¹}f`** from the Hölder norm of `f` formed with the transports of `id^u`. -/
theorem mod_of_holder (hN : 0 < N) {L i : ℕ} (u : Site n → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {β : ℝ} (f : Site n → Mat) {Hf : ℝ}
    (hH : holderNorm L i ((SmallPlaquettes.triv : Config N n).gauge u) β (fun (_ : Unit) => f) ≤ Hf)
    (a b : Site n) (hab : Blocks.d1 a b ≤ L ^ i) :
    hs (Ad (u a)⁻¹ (f a) - Ad (u b)⁻¹ (f b)) ≤ Hf * ((Blocks.d1 a b : ℝ) / (L : ℝ) ^ i) ^ β := by
  set g : Site n → Mat := fun x => Ad (u x)⁻¹ (f x) with hg
  have hfg : (fun (_ : Unit) => f) = (fun (_ : Unit) x => Ad (u x) (g x)) := by
    funext _ x
    simp only [hg]
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [hfg, SFBounds.holderNorm_gauge_unitary L i SmallPlaquettes.triv u hu β (fun (_ : Unit) => g)] at hH
  have hHf : 0 ≤ Hf := holderNorm_nonneg.trans hH
  by_cases hab' : a = b
  · subst hab'
    rw [sub_self, CoreLean.SupportCont.hs_zero]
    have : (0 : ℝ) ≤ ((Blocks.d1 a a : ℝ) / (L : ℝ) ^ i) ^ β := Real.rpow_nonneg (by positivity) β
    positivity
  obtain ⟨γ, hγ⟩ := exists_shortest a b
  have h1 := le_holderNorm (U := SmallPlaquettes.triv) (β := β) (f := fun (_ : Unit) => g) () hab' hab hγ
  rw [SFBounds.hol_triv, Ad_one] at h1
  have hd0 : (0 : ℝ) < (Blocks.d1 a b : ℝ) / (L : ℝ) ^ i := by
    have hd : (0 : ℝ) < Blocks.d1 a b := by
      have : Blocks.d1 a b ≠ 0 := fun h0 => hab' (by
        funext ν
        have h0' : cd (a ν - b ν) = 0 := Nat.eq_zero_of_le_zero (h0 ▸ cd_le_d1 a b ν)
        exact sub_eq_zero.1 (cd_eq_zero h0'))
      exact_mod_cast Nat.pos_of_ne_zero this
    have hL : (0 : ℝ) < (L : ℝ) ^ i := by
      rcases Nat.eq_zero_or_pos L with hL0 | hL0
      · subst hL0
        rcases Nat.eq_zero_or_pos i with hi | hi
        · subst hi; simp
        · exfalso
          have : Blocks.d1 a b ≤ 0 := by simpa [zero_pow hi.ne'] using hab
          exact hab' (by
            funext ν
            have h0' : cd (a ν - b ν) = 0 := Nat.eq_zero_of_le_zero ((cd_le_d1 a b ν).trans this)
            exact sub_eq_zero.1 (cd_eq_zero h0'))
      · positivity
    positivity
  set t := (Blocks.d1 a b : ℝ) / (L : ℝ) ^ i
  have ht : t ^ (-β) * t ^ β = 1 := by rw [← Real.rpow_add hd0, neg_add_cancel, Real.rpow_zero]
  have hnorm : ‖g b - g a‖ ≤ Hf * t ^ β := by
    have htb : 0 < t ^ β := Real.rpow_pos_of_pos hd0 β
    calc ‖g b - g a‖ = (t ^ (-β) * ‖g b - g a‖) * t ^ β := by
          rw [mul_comm (t ^ (-β)), mul_assoc, ht, mul_one]
      _ ≤ Hf * t ^ β := mul_le_mul_of_nonneg_right (h1.trans hH) htb.le
  calc hs (g a - g b) = hs (g b - g a) := by
        rw [show g a - g b = -(g b - g a) by abel, SupportCont.hs_neg]
    _ ≤ ‖g b - g a‖ := hs_le_opNorm hN _
    _ ≤ Hf * t ^ β := hnorm

end Transports
end CoreLean

end
