module

public import CoreLean.ULPF

@[expose] public section

/-!
# `lem:unit-localised-positivity`: the inverse and the norms of images

* `pair_le_sqrt`: `|Σ_{c ∈ R}tr(μ(c)^*ν(c))| ≤ ‖μ‖₂‖ν‖₂` (the inequality of Cauchy and Schwarz for the Hilbert–Schmidt
  pairing);
* `ulp_inverse`: the last sentence of `lem:unit-localised-positivity`. An operator `𝒜` on a space of functions on `R`
  with `re⟨μ, 𝒜μ⟩_h ≥ a‖μ‖₂²`, `a > 0`, is injective, hence invertible, the space being of finite dimension, and
  `a²‖μ‖₂² ≤ ‖𝒜μ‖₂²`, that is, `‖𝒜⁻¹‖₂ ≤ a⁻¹`;
* `kernel_image_le`: `Σ_{c ∈ R'}|Σ_{c' ∈ R}e[c, c']μ(c')|² ≤ N K² Σ_{c' ∈ R}|μ(c')|²` if `‖e[c, c']Z‖ ≤ k(c, c')‖Z‖`
  and the row sums (over `R`, for `c ∈ R'`) and the column sums (over `R'`, for `c' ∈ R`) of `k` are at most `K`
  (the norm `‖·‖₂` of an operator from its entries, the test of Schur with `‖X‖ ≤ √N|X|`).
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal Finset

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- `hs2 X = 0` only for `X = 0`. -/
lemma eq_zero_of_hs2_eq_zero {X : Mat} (h : hs2 X = 0) : X = 0 := by
  have h1 : hs X = 0 := by unfold hs; rw [h, Real.sqrt_zero]
  have h2 := opNorm_le_sqrt_mul_hs X
  rw [h1, mul_zero] at h2
  exact norm_le_zero_iff.1 h2

omit [NeZero N] in
/-- **The inequality of Cauchy and Schwarz** for the Hilbert–Schmidt pairing over a finite set of bonds. -/
lemma pair_le_sqrt (R : Finset (LBond S)) (μ ν : LBond S → Mat) :
    ‖∑ c ∈ R, ntr ((μ c)ᴴ * ν c)‖ ≤ Real.sqrt (∑ c ∈ R, hs2 (μ c)) * Real.sqrt (∑ c ∈ R, hs2 (ν c)) := by
  have h1 : ‖∑ c ∈ R, ntr ((μ c)ᴴ * ν c)‖ ≤ ∑ c ∈ R, hs (μ c) * hs (ν c) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    have h := norm_ntr_mul_le (μ c)ᴴ (ν c)
    rwa [CoreLean.hs_conjTranspose] at h
  have h2 : (∑ c ∈ R, hs (μ c) * hs (ν c)) ^ 2 ≤ (∑ c ∈ R, hs (μ c) ^ 2) * ∑ c ∈ R, hs (ν c) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq R _ _
  simp only [hs_sq] at h2
  have h0 : 0 ≤ ∑ c ∈ R, hs (μ c) * hs (ν c) := Finset.sum_nonneg fun c _ => mul_nonneg (hs_nonneg _) (hs_nonneg _)
  refine h1.trans ?_
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun c _ => hs2_nonneg _)]
  exact Real.le_sqrt_of_sq_le h2

/-- **The inverse** (the last sentence of `lem:unit-localised-positivity`): on a space `V` of functions supported on
`R`, an operator `𝒜` with `a‖μ‖₂² ≤ re⟨μ, 𝒜μ⟩_h` and `a > 0` is bijective, with `a²‖μ‖₂² ≤ ‖𝒜μ‖₂²`. -/
theorem ulp_inverse (R : Finset (LBond S)) (V : Submodule ℂ (LBond S → Mat)) (hV : ∀ μ ∈ V, ∀ c ∉ R, μ c = 0)
    (A : V →ₗ[ℂ] V) {a : ℝ} (ha : 0 < a)
    (hpos : ∀ μ : V, a * ∑ c ∈ R, hs2 ((μ : LBond S → Mat) c) ≤
      (∑ c ∈ R, ntr (((μ : LBond S → Mat) c)ᴴ * ((A μ : V) : LBond S → Mat) c)).re) :
    Function.Bijective A ∧ ∀ μ : V, a ^ 2 * ∑ c ∈ R, hs2 ((μ : LBond S → Mat) c) ≤
      ∑ c ∈ R, hs2 (((A μ : V) : LBond S → Mat) c) := by
  have hbound : ∀ μ : V, a ^ 2 * ∑ c ∈ R, hs2 ((μ : LBond S → Mat) c) ≤
      ∑ c ∈ R, hs2 (((A μ : V) : LBond S → Mat) c) := fun μ => by
    set m := ∑ c ∈ R, hs2 ((μ : LBond S → Mat) c) with hm
    set x := ∑ c ∈ R, hs2 (((A μ : V) : LBond S → Mat) c) with hx
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun c _ => hs2_nonneg _
    have hx0 : 0 ≤ x := Finset.sum_nonneg fun c _ => hs2_nonneg _
    have hCS := (Complex.re_le_norm _).trans (pair_le_sqrt R (μ : LBond S → Mat) ((A μ : V) : LBond S → Mat))
    have h1 : a * m ≤ Real.sqrt m * Real.sqrt x := (hpos μ).trans hCS
    -- squaring
    have h2 : (a * m) ^ 2 ≤ m * x := by
      have h0 : 0 ≤ a * m := mul_nonneg ha.le hm0
      calc (a * m) ^ 2 ≤ (Real.sqrt m * Real.sqrt x) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = m * x := by rw [mul_pow, Real.sq_sqrt hm0, Real.sq_sqrt hx0]
    rcases hm0.eq_or_lt with h | h
    · rw [← h, mul_zero]; exact hx0
    · have h3 : m * (a ^ 2 * m) ≤ m * x := by nlinarith only [h2]
      exact le_of_mul_le_mul_left h3 h
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro μ hμ
    have h := hbound μ
    rw [hμ] at h
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at h
    have hz : hs2 (0 : Mat) = 0 := by simp [hs2, ntr]
    simp only [hz, Finset.sum_const_zero] at h
    have hsum : ∑ c ∈ R, hs2 ((μ : LBond S → Mat) c) = 0 :=
      le_antisymm (by nlinarith only [h, pow_pos ha 2]) (Finset.sum_nonneg fun c _ => hs2_nonneg _)
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hs2_nonneg _).1 hsum
    refine Subtype.ext (funext fun c => ?_)
    by_cases hcR : c ∈ R
    · exact eq_zero_of_hs2_eq_zero (hc c hcR)
    · exact hV μ μ.2 c hcR
  exact ⟨⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩, hbound⟩

/-- **The norm `‖·‖₂` of an operator from its entries**: if `‖e[c, c']Z‖ ≤ k(c, c')‖Z‖`, the sums of `k` over
`c' ∈ R` for `c ∈ R'` and over `c ∈ R'` for `c' ∈ R` are at most `K`, then
`Σ_{c ∈ R'}|Σ_{c' ∈ R}e[c, c']μ(c')|² ≤ N K² Σ_{c' ∈ R}|μ(c')|²`. -/
theorem kernel_image_le (R' R : Finset (LBond S)) (e : LBond S → LBond S → Mat → Mat) (k : LBond S → LBond S → ℝ)
    (hk0 : ∀ c c', 0 ≤ k c c') (he : ∀ c ∈ R', ∀ c' ∈ R, ∀ Z, ‖e c c' Z‖ ≤ k c c' * ‖Z‖) {K : ℝ}
    (hrow : ∀ c ∈ R', ∑ c' ∈ R, k c c' ≤ K) (hcol : ∀ c' ∈ R, ∑ c ∈ R', k c c' ≤ K) (μ : LBond S → Mat) :
    ∑ c ∈ R', hs2 (∑ c' ∈ R, e c c' (μ c')) ≤ N * K ^ 2 * ∑ c' ∈ R, hs2 (μ c') := by
  set a : LBond S → ℝ := fun c => hs (μ c) with ha
  have ha0 : ∀ c, 0 ≤ a c := fun c => hs_nonneg _
  have hK0 : ∀ c ∈ R', 0 ≤ K := fun c hc => (Finset.sum_nonneg fun c' _ => hk0 c c').trans (hrow c hc)
  -- each image
  have himg : ∀ c ∈ R', hs (∑ c' ∈ R, e c c' (μ c')) ≤ Real.sqrt N * ∑ c' ∈ R, k c c' * a c' := fun c hc => by
    refine (RegularAverages.hs_sum_le R _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' hc' => ?_
    calc hs (e c c' (μ c')) ≤ ‖e c c' (μ c')‖ := hs_le_opNorm (NeZero.pos N) _
      _ ≤ k c c' * ‖μ c'‖ := he c hc c' hc' _
      _ ≤ k c c' * (Real.sqrt N * a c') := mul_le_mul_of_nonneg_left (opNorm_le_sqrt_mul_hs _) (hk0 c c')
      _ = Real.sqrt N * (k c c' * a c') := by ring
  -- the test of Schur
  have hrowsq : ∀ c ∈ R', (∑ c' ∈ R, k c c' * a c') ^ 2 ≤ K * ∑ c' ∈ R, k c c' * a c' ^ 2 := fun c hc => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq R (fun c' => Real.sqrt (k c c')) (fun c' => Real.sqrt (k c c') * a c')
    have e1 : ∀ c', Real.sqrt (k c c') * (Real.sqrt (k c c') * a c') = k c c' * a c' := fun c' => by
      rw [← mul_assoc, Real.mul_self_sqrt (hk0 c c')]
    have e2 : ∀ c', Real.sqrt (k c c') ^ 2 = k c c' := fun c' => Real.sq_sqrt (hk0 c c')
    have e3 : ∀ c', (Real.sqrt (k c c') * a c') ^ 2 = k c c' * a c' ^ 2 := fun c' => by rw [mul_pow, e2]
    simp only [e1, e2, e3] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hrow c hc)
      (Finset.sum_nonneg fun c' _ => mul_nonneg (hk0 c c') (sq_nonneg _)))
  have hsq : ∀ c ∈ R', hs2 (∑ c' ∈ R, e c c' (μ c')) ≤ N * (K * ∑ c' ∈ R, k c c' * a c' ^ 2) := fun c hc => by
    rw [← hs_sq]
    have h0 : 0 ≤ hs (∑ c' ∈ R, e c c' (μ c')) := hs_nonneg _
    calc hs (∑ c' ∈ R, e c c' (μ c')) ^ 2 ≤ (Real.sqrt N * ∑ c' ∈ R, k c c' * a c') ^ 2 :=
          pow_le_pow_left₀ h0 (himg c hc) 2
      _ = N * (∑ c' ∈ R, k c c' * a c') ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      _ ≤ N * (K * ∑ c' ∈ R, k c c' * a c' ^ 2) :=
          mul_le_mul_of_nonneg_left (hrowsq c hc) (Nat.cast_nonneg N)
  have hcolsum : ∑ c ∈ R', K * ∑ c' ∈ R, k c c' * a c' ^ 2 ≤ K * (K * ∑ c' ∈ R, a c' ^ 2) := by
    rcases R'.eq_empty_or_nonempty with hR' | ⟨c0, hc0⟩
    · subst hR'
      simp only [Finset.sum_empty]
      by_cases hR : R = ∅
      · subst hR; simp
      · obtain ⟨c', hc'⟩ := Finset.nonempty_iff_ne_empty.2 hR
        have hK := hcol c' hc'
        simp only [Finset.sum_empty] at hK
        exact mul_nonneg hK (mul_nonneg hK (Finset.sum_nonneg fun c _ => sq_nonneg _))
    · have hK := hK0 c0 hc0
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hK
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun c' hc' => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hcol c' hc') (sq_nonneg _)
  calc ∑ c ∈ R', hs2 (∑ c' ∈ R, e c c' (μ c')) ≤ ∑ c ∈ R', N * (K * ∑ c' ∈ R, k c c' * a c' ^ 2) :=
        Finset.sum_le_sum hsq
    _ = N * ∑ c ∈ R', K * ∑ c' ∈ R, k c c' * a c' ^ 2 := by rw [Finset.mul_sum]
    _ ≤ N * (K * (K * ∑ c' ∈ R, a c' ^ 2)) := mul_le_mul_of_nonneg_left hcolsum (Nat.cast_nonneg N)
    _ = N * K ^ 2 * ∑ c' ∈ R, hs2 (μ c') := by
        rw [show ∑ c' ∈ R, a c' ^ 2 = ∑ c' ∈ R, hs2 (μ c') from Finset.sum_congr rfl fun c _ => hs_sq _]; ring

end WalkFamilies
end CoreLean

end
