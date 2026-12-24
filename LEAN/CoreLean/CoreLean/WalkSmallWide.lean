/-
`lem:walk-small` of BALABAN_CORE.tex, in the covering space of `WideClassCover`: the step "The cube is in the wide
class". A box of side `20Ma_i` aligned to the grid of side `Ma_i` which contains a point of the layer `i` is a cube of
the wide class of the index `i` (side between `10Ma_i` and `20LMa_i`), or `i ≥ 1` and it is one of the index `i - 1` (side
`20LMa_{i-1}`), by the separation `RM ≥ 21LM` (`wide_class_lift20`, the argument of `wide_class_lift` for the side `20Ma_i`).
-/
module

public import CoreLean.WideClassCover

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Blocks

variable {N : ℕ} [NeZero N]

namespace DomSeq

variable (S : DomSeq N)

/-- The step "The cube is in the wide class" of `lem:walk-small`: a box of the grid of side `Ma_i` of side
`20Ma_i` which contain a point of the layer `i`: such a box is a cube of the wide class of the index `i`,
or `i ≥ 1` and it is one of the index `i - 1`. -/
theorem wide_class_lift20 {m : ℕ} (hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ m ≤ S.RM) {i : ℕ}
    (hi : i ≤ S.k) {c : Zp} (hc : ∀ ν, (c ν + half S.L (i + m)) % (S.L ^ (i + m) : ℤ) = 0)
    {z₀ : Zp} (hz₀ : z₀ ∈ Box c (20 * S.L ^ m * S.L ^ i)) (hz₀i : proj z₀ ∈ S.Ω i)
    (hz₀i1 : proj z₀ ∉ S.Ω (i + 1)) :
    S.LiftCube m i (20 * S.L * S.L ^ m * S.L ^ i) c (20 * S.L ^ m * S.L ^ i) ∨
      (1 ≤ i ∧ S.LiftCube m (i - 1) (20 * S.L * S.L ^ m * S.L ^ (i - 1)) c
        (20 * S.L ^ m * S.L ^ i)) := by
  have hL := S.L_pos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hLm : (0 : ℝ) < (S.L : ℝ) ^ m := pow_pos hL _
  have hLi : (0 : ℝ) < (S.L : ℝ) ^ i := pow_pos hL _
  set s := 20 * S.L ^ m * S.L ^ i
  have hspos : 0 < s := by have := S.three_le_L; positivity
  have hdiam : ∀ z ∈ Box c s, ∀ z' ∈ Box c s, (supZ z z' : ℝ) < 20 * (S.L : ℝ) ^ m * (S.L : ℝ) ^ i := by
    intro z hz z' hz'
    have := supZ_lt_of_box hz hz' hspos
    have : (supZ z z' : ℝ) < (s : ℝ) := by exact_mod_cast this
    simpa [s] using this
  have hdvd : S.L ^ (i + m) ∣ s := ⟨20, by simp only [s]; ring⟩
  by_cases hsub : ∀ z ∈ Box c s, proj z ∈ S.Ω i
  · left
    refine ⟨hc, hdvd, by simp only [s]; gcongr; norm_num, ?_, fun z hz => ⟨hsub z hz, fun hz2 => ?_⟩, z₀, hz₀, hz₀i, hz₀i1⟩
    · have := S.three_le_L
      calc s = 20 * S.L ^ m * S.L ^ i * 1 := by simp only [s]; ring
        _ ≤ 20 * S.L ^ m * S.L ^ i * S.L := Nat.mul_le_mul_left _ (by omega)
        _ = 20 * S.L * S.L ^ m * S.L ^ i := by ring
    · have hsep := S.sep_lift (i + 1) hz₀i1 hz2
      have hd := hdiam z₀ hz₀ z hz
      have : 20 * (S.L : ℝ) ^ m * (S.L : ℝ) ^ i ≤ S.RM * (S.L : ℝ) ^ (i + 1) := by
        rw [pow_succ]
        have h1 : 20 * (S.L : ℝ) ^ m * (S.L : ℝ) ^ i ≤ 21 * S.L * (S.L : ℝ) ^ m * ((S.L : ℝ) ^ i * S.L) := by
          have hP := mul_pos hLm hLi
          have h10 : (20 : ℝ) ≤ 21 * S.L * S.L := by nlinarith
          calc 20 * (S.L : ℝ) ^ m * (S.L : ℝ) ^ i = 20 * ((S.L : ℝ) ^ m * (S.L : ℝ) ^ i) := by ring
            _ ≤ (21 * S.L * S.L) * ((S.L : ℝ) ^ m * (S.L : ℝ) ^ i) :=
                mul_le_mul_of_nonneg_right h10 hP.le
            _ = 21 * S.L * (S.L : ℝ) ^ m * ((S.L : ℝ) ^ i * S.L) := by ring
        nlinarith [mul_le_mul_of_nonneg_right hRM (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ i * S.L)]
      linarith
  · right
    push_neg at hsub
    obtain ⟨z₁, hz₁, hz₁i⟩ := hsub
    have hi1 : 1 ≤ i := by
      by_contra h
      have : i = 0 := by omega
      subst this
      exact hz₁i (by rw [S.Ω_zero]; trivial)
    have e : (S.L : ℝ) ^ i = S.L * (S.L : ℝ) ^ (i - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hLi1 : (0 : ℝ) < (S.L : ℝ) ^ (i - 1) := pow_pos hL _
    have hin : ∀ z ∈ Box c s, proj z ∈ S.Ω (i - 1) := by
      intro z hz
      by_contra h'
      have hsep := S.sep_lift (i - 1) h' (by rwa [Nat.sub_add_cancel hi1])
      have hd := hdiam z hz z₀ hz₀
      rw [e] at hd
      nlinarith [mul_le_mul_of_nonneg_right hRM hLi1.le, mul_pos hLm hLi1]
    refine ⟨hi1, ?_, ?_, ?_, ?_, fun z hz => ⟨hin z hz, fun hz2 => ?_⟩, z₁, hz₁, hin z₁ hz₁, ?_⟩
    · intro ν
      have h1 := hc ν
      -- the grid of side `Ma_{i-1}` refines that of side `Ma_i`
      have hodd1 := two_half_add_one S.L_odd (i + m)
      have hodd2 := two_half_add_one S.L_odd (i - 1 + m)
      have hpow : S.L ^ (i + m) = S.L ^ (i - 1 + m) * S.L := by
        rw [← pow_succ]; congr 1; omega
      obtain ⟨l, hl⟩ := S.L_odd
      -- `h_{i+m} = L^{i-1+m} l + h_{i-1+m}`
      have hh : half S.L (i + m) = S.L ^ (i - 1 + m) * l + half S.L (i - 1 + m) := by
        generalize half S.L (i + m) = H at *
        generalize half S.L (i - 1 + m) = H' at *
        rw [hpow] at hodd1
        generalize S.L ^ (i - 1 + m) = A at *
        rw [hl] at hodd1
        nlinarith
      have hdv : (S.L ^ (i - 1 + m) : ℤ) ∣ c ν + half S.L (i + m) := by
        have := Int.dvd_of_emod_eq_zero h1
        exact (Int.natCast_dvd_natCast.mpr ⟨S.L, hpow⟩).trans this
      rw [hh] at hdv
      push_cast at hdv
      have : (S.L ^ (i - 1 + m) : ℤ) ∣ c ν + half S.L (i - 1 + m) := by
        have := dvd_sub hdv (dvd_mul_right (S.L ^ (i - 1 + m) : ℤ) (l : ℤ))
        simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using this
      exact Int.emod_eq_zero_of_dvd this
    · rw [show i - 1 + m = i + m - 1 by omega]
      exact (pow_dvd_pow _ (by omega)).trans hdvd
    · calc 10 * S.L ^ m * S.L ^ (i - 1) ≤ 20 * S.L ^ m * S.L ^ i := by
            have h1 : S.L ^ (i - 1) ≤ S.L ^ i := Nat.pow_le_pow_right (by have := S.three_le_L; omega) (by omega)
            calc 10 * S.L ^ m * S.L ^ (i - 1) ≤ 10 * S.L ^ m * S.L ^ i := Nat.mul_le_mul_left _ h1
              _ ≤ 20 * S.L ^ m * S.L ^ i := by gcongr; norm_num
        _ = s := rfl
    · have e : s = 20 * S.L * S.L ^ m * S.L ^ (i - 1) := by
        simp only [s]; rw [show i = i - 1 + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
      exact e.le
    · rw [show i - 1 + 2 = i + 1 by omega] at hz2
      have hsep := S.sep_lift i hz₁i hz2
      have hd := hdiam z₁ hz₁ z hz
      have : 20 * (S.L : ℝ) ^ m * (S.L : ℝ) ^ i ≤ S.RM * (S.L : ℝ) ^ i := by
        nlinarith [mul_le_mul_of_nonneg_right hRM hLi.le, mul_pos hLm hLi]
      linarith
    · rwa [Nat.sub_add_cancel hi1]


end DomSeq
end Blocks
end CoreLean

end
