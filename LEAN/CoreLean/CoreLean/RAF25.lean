module

public import CoreLean.RAF24

@[expose] public section

/-! # `prop:action-fluctuation`, RAF25: regularity for the new sequence

Proof of `prop:action-fluctuation`, *the last statement*: the moved minimiser "lies in the set `𝔘(L³ε'₀) ⊂ 𝔘(a^v_0)`
of the new sequence, because the bounds of the index `n` on `Ω_{n+1}` are `L²` and `L³` times those of the index
`n + 1`". A field regular with the constant `α` for the old sequence is regular with any `β ≥ L³α` for the new one when
`Ω_{n+2} = ∅`: on the indices `j ≤ n` the domains agree; `Ω_{n+1} ⊂ Ω_n`, and `a_{n+1} = La_n` turns the bounds
`α(a₀/a_n)²` and `α/a_n³` into `L²α(a₀/a_{n+1})²` and `L³α/a_{n+1}³`; above `n + 1` the domains are empty.
* `regularField_new_of_old`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

/-- **Regularity for the new sequence from regularity for the old one.** -/
theorem regularField_new_of_old {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ}
    (hΩ2 : S.Ω (n + 2) = ∅) {X : Config N (SequenceAverages.N0 S)} {α β : ℝ} (hα : 0 ≤ α)
    (hβ : (S.L : ℝ) ^ 3 * α ≤ β) (hX : RegularField (oldSeq S n) hG X α) : RegularField S hG X β := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL2 : (S.L : ℝ) ^ 2 * α ≤ β := by
    have : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    nlinarith
  have hαβ : α ≤ β := by
    have : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL1
    nlinarith
  refine ⟨hX.1, fun j hj => ?_⟩
  by_cases hjn : j ≤ n
  · have e : (oldSeq S n).Ω j = S.Ω j := if_pos hjn
    have hO := hX.2 j hj
    refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx hx' => ?_⟩
    · refine ((hO.1 μ ν x hμν (by rwa [e])).trans ?_)
      exact mul_le_mul_of_nonneg_right hαβ (sq_nonneg _)
    · refine (hO.2 μ x (by rwa [e]) (by rwa [e])).trans ?_
      exact div_le_div_of_nonneg_right hαβ (pow_nonneg (Lattices.sp_pos S.Lpos j).le _)
  · by_cases hj1 : j = n + 1
    · subst hj1
      have hn : n ≤ S.k := by omega
      have e : (oldSeq S n).Ω n = S.Ω n := if_pos le_rfl
      have hO := hX.2 n hn
      have hsub : S.Ω (n + 1) ⊆ S.Ω n := S.Ω_anti (Nat.le_succ n)
      have hsp : sp S.L S.k (n + 1) = S.L * sp S.L S.k n := SeqDom.sp_succ S.L S.k n
      have hsp0 : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
      refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx hx' => ?_⟩
      · have hP' : LatticePaths.PlaqIn (S.ef ⁻¹' S.Ω n) μ ν x :=
          ⟨hsub hP.1, hsub hP.2.1, hsub hP.2.2.1, hsub hP.2.2.2⟩
        refine (hO.1 μ ν x hμν (by rw [e]; exact hP')).trans ?_
        change α * (a0 S / sp S.L S.k n) ^ 2 ≤ _
        rw [hsp]
        have ha0 := a0_pos S
        have hLpos : (0 : ℝ) < S.L := by linarith
        have e1 : α * (a0 S / sp S.L S.k n) ^ 2 = ((S.L : ℝ) ^ 2 * α) * (a0 S / (S.L * sp S.L S.k n)) ^ 2 := by
          field_simp
        rw [e1]
        exact mul_le_mul_of_nonneg_right hL2 (sq_nonneg _)
      · have hx1 : S.ef x ∈ (oldSeq S n).Ω n := by rw [e]; exact hsub hx
        have hx2 : S.ef (x + unit (SequenceAverages.N0 S) μ) ∈ (oldSeq S n).Ω n := by rw [e]; exact hsub hx'
        refine (hO.2 μ x hx1 hx2).trans ?_
        change α / sp S.L S.k n ^ 3 ≤ _
        rw [hsp]
        have hLpos : (0 : ℝ) < S.L := by linarith
        have e1 : α / sp S.L S.k n ^ 3 = ((S.L : ℝ) ^ 3 * α) / (S.L * sp S.L S.k n) ^ 3 := by
          field_simp
        rw [e1]
        exact div_le_div_of_nonneg_right hβ (by positivity)
    · have hj2 : n + 2 ≤ j := by omega
      have hsub : S.Ω j ⊆ S.Ω (n + 2) := S.Ω_anti hj2
      rw [hΩ2] at hsub
      refine ⟨fun μ ν x _ hP => ?_, fun μ x hx _ => ?_⟩
      · exact (hsub hP.1).elim
      · exact (hsub hx).elim

end

end RetainedUnit
end CoreLean
