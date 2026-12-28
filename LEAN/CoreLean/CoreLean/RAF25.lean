module

public import CoreLean.RetainedUnitForm
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.P3B8
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `prop:action-fluctuation`, RAF25: regularity for the new sequence

Proof of `prop:action-fluctuation`, *the last statement*: the moved minimiser "lies in the set `𝔘(L³ε'₀) ⊂ 𝔘(a^v_0)`
of the new sequence, because the bounds of the index `n` on `Ω_{n+1}` are `L²` and `L³` times those of the index
`n + 1`". A field regular on a support with the constant `α` for the old sequence is regular there with any `β ≥ L³α` for the new one when
`Ω_{n+2} = ∅`: on the indices `j ≤ n` the domains agree; `Ω_{n+1} ⊂ Ω_n`, and `a_{n+1} = La_n` turns the bounds
`α(a₀/a_n)²` and `α/a_n³` into `L²α(a₀/a_{n+1})²` and `L³α/a_{n+1}³`; above `n + 1` the domains are empty.
* `baseFieldBounds_new_of_old`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

/-- **Regularity on the support for the new sequence from regularity for the old one.** -/
theorem baseFieldBounds_new_of_old {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ}
    (hΩ2 : S.Ω (n + 2) = ∅) {W : Set (Site (SequenceAverages.N0 S))} {X : Config N (SequenceAverages.N0 S)}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : (S.L : ℝ) ^ 3 * α ≤ β)
    (hX : WalkLocal.RetainedBaseFieldBounds (S := oldSeq S n) hG W X α) :
    WalkLocal.RetainedBaseFieldBounds (S := S) hG W X β := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : (0 : ℝ) < S.L := zero_lt_one.trans_le hL1
  have hL2 : (S.L : ℝ) ^ 2 * α ≤ β :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hα).trans hβ
  have hαβ : α ≤ β := (le_mul_of_one_le_left hα (one_le_pow₀ hL1)).trans hβ
  intro j hj
  by_cases hjn : j ≤ n
  · have e : (oldSeq S n).toDomSeq.Ω j = S.toDomSeq.Ω j := by
      change S.ef ⁻¹' (oldSeq S n).Ω j = S.ef ⁻¹' S.Ω j
      rw [oldSeq_Ω_le S hjn]
    have hO := hX j hj
    rw [e] at hO
    refine ⟨fun μ ν x hP => (hO.1 μ ν x hP).trans (mul_le_mul_of_nonneg_right hαβ (sq_nonneg _)),
      fun μ x hx hx' h6 => (hO.2 μ x hx hx' h6).trans ?_⟩
    exact div_le_div_of_nonneg_right hαβ (pow_nonneg (Lattices.sp_pos S.Lpos j).le _)
  · by_cases hj1 : j = n + 1
    · subst hj1
      have e : (oldSeq S n).toDomSeq.Ω n = S.toDomSeq.Ω n := by
        change S.ef ⁻¹' (oldSeq S n).Ω n = S.ef ⁻¹' S.Ω n
        rw [oldSeq_Ω_le S le_rfl]
      have hO := hX n (show n ≤ S.k by omega)
      rw [e] at hO
      have hsub : W ∩ S.toDomSeq.Ω (n + 1) ⊆ W ∩ S.toDomSeq.Ω n :=
        Set.inter_subset_inter_right _ (Set.preimage_mono (S.Ω_anti (Nat.le_succ n)))
      have hsp : sp S.L S.k (n + 1) = S.L * sp S.L S.k n := SeqDom.sp_succ S.L S.k n
      have hsp0 : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
      refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' h6 => ?_⟩
      · refine (hO.1 μ ν x ⟨hsub hP.1, hsub hP.2.1, hsub hP.2.2.1, hsub hP.2.2.2⟩).trans ?_
        change α * (a0 S / sp S.L S.k n) ^ 2 ≤ _
        rw [hsp]
        have e1 : α * (a0 S / sp S.L S.k n) ^ 2 = ((S.L : ℝ) ^ 2 * α) * (a0 S / (S.L * sp S.L S.k n)) ^ 2 := by
          field_simp
        rw [e1]
        exact mul_le_mul_of_nonneg_right hL2 (sq_nonneg _)
      · refine (hO.2 μ x (hsub hx) (hsub hx') h6).trans ?_
        change α / sp S.L S.k n ^ 3 ≤ _
        rw [hsp]
        have e1 : α / sp S.L S.k n ^ 3 = ((S.L : ℝ) ^ 3 * α) / (S.L * sp S.L S.k n) ^ 3 := by
          field_simp
        rw [e1]
        exact div_le_div_of_nonneg_right hβ (by positivity)
    · have hj2 : n + 2 ≤ j := by omega
      have hsub : S.Ω j ⊆ S.Ω (n + 2) := S.Ω_anti hj2
      rw [hΩ2] at hsub
      exact ⟨fun μ ν x hP => (hsub hP.1.2).elim, fun μ x hx _ _ => (hsub hx.2).elim⟩

end

end RetainedUnit
end CoreLean
