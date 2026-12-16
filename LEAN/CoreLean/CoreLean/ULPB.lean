import CoreLean.ULPA
import CoreLean.ParametrixIII

/-!
# `lem:unit-localised-positivity`: the localisation of the lower bound

* `family_clm_summable_sub`: the terms of a family of walk terms from data to data whose walks lie in sets on which a
  quadruple is admissible form a summable family (as `family_clm_summable`, on the terms of a set of indices);
* `hs2_smul_real`: `|rX|² = r²|X|²`;
* `ulp_glue`: if `Re⟨h̄_□μ, 𝒮h̄_□μ⟩ ≥ a‖h̄_□μ‖²` for every `□` and the double commutators have
  `|Σ_{c,c'}½Σ_□(h̄_□(c) - h̄_□(c'))²⟨μ(c), 𝒮[c, c']μ(c')⟩| ≤ b‖μ‖²`, then `Re⟨μ, 𝒮μ⟩ ≥ (a - b)‖μ‖²` (the step
  "By `eq:ims-localisation`" of the proof of `lem:unit-localised-positivity`(i), with `Σ_□‖h̄_□μ‖² = ‖μ‖²`).
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity Finset

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- **The terms of a set of indices whose walks lie where the quadruple is admissible are summable.** -/
lemma family_clm_summable_sub {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hRM : S.L ≤ S.R * S.L ^ S.mM) {B : ℝ} {p : ℤ} {δ : ℝ} (hδ : 0 ≤ δ) {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → Dat}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (Φ : Quad S N) (J : Set I)
    (hΦ : ∀ ι ∈ J, Admissible hD RW 𝔔 (ω ι).X Φ) : Summable fun ι : J => K ι.1 Φ := by
  have hκ := dataKind_isBlockNorm (N := N) S hRM
  obtain ⟨C, hC⟩ := hκ.dominates Φ.U
  obtain ⟨M, hM0, hMdef⟩ : ∃ M : ℝ, 0 ≤ M ∧ M = max C 0 * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) *
      (Fintype.card (Bp S) : ℝ) :=
    ⟨_, mul_nonneg (mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun y _ =>
      zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)) (Nat.cast_nonneg _), rfl⟩
  have hb : Summable b := summable_of_sum_le hK.b_nonneg fun u => sum_b_le hK u
  refine Summable.of_norm_bounded ((hb.subtype (fun ι => ι ∈ J)).mul_left M) fun ι => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 (hK.b_nonneg ι.1)) fun f => ?_
  have h1 := term_norm_le hK hκ hκ hδ Φ ι.1 (hΦ ι.1 ι.2) f hC
  have h2 : ∀ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤ ‖f‖ := fun y' =>
    dataKind_blk_le S Φ.U f y' (fun c _ => norm_le_pi_norm f c) (norm_nonneg _)
  have h3 : ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤ (Fintype.card (Bp S) : ℝ) * ‖f‖ := by
    calc _ ≤ ∑ _y' : Bp S, ‖f‖ := Finset.sum_le_sum fun y' _ => h2 y'
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine h1.trans ?_
  rw [hMdef]
  have h4 : ∑ y : Bp S, vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤
      (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ((Fintype.card (Bp S) : ℝ) * ‖f‖) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left h3
      (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)
  calc max C 0 * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y') *
        b ι.1
      ≤ max C 0 * ((∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ((Fintype.card (Bp S) : ℝ) * ‖f‖)) * b ι.1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (le_max_right _ _)) (hK.b_nonneg ι.1)
    _ = _ := by simp only [Function.comp_apply]; ring

omit [NeZero N] in
lemma hs2_smul_real (r : ℝ) (X : Mat) : hs2 ((r : ℂ) • X) = r ^ 2 * hs2 X := by
  unfold hs2 ntr
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Complex.star_def, Complex.conj_ofReal]
  simp only [smul_eq_mul]
  rw [show ((N : ℂ)⁻¹ * ((r : ℂ) * ((r : ℂ) * (Xᴴ * X).trace))) = ((r ^ 2 : ℝ) : ℂ) * ((N : ℂ)⁻¹ * (Xᴴ * X).trace)
    by push_cast; ring, Complex.re_ofReal_mul]

omit [NeZero N] in
/-- **The localisation of the lower bound** (`eq:ims-localisation`, with `Σ_□‖h̄_□μ‖² = ‖μ‖²`). -/
theorem ulp_glue {κ : Type*} (R : Finset (LBond S)) (Q : Finset κ) (h : κ → LBond S → ℝ)
    (hsum : ∀ c ∈ R, ∑ q ∈ Q, h q c ^ 2 = 1) (e : LBond S → LBond S → Mat →L[ℂ] Mat) (μ : LBond S → Mat)
    {a b : ℝ}
    (hq : ∀ q ∈ Q, a * ∑ c ∈ R, hs2 ((h q c : ℂ) • μ c) ≤
      (∑ c ∈ R, ∑ c' ∈ R, ntr (((h q c : ℂ) • μ c)ᴴ * e c c' ((h q c' : ℂ) • μ c'))).re)
    (hdc : ‖∑ c ∈ R, ∑ c' ∈ R, ((1 / 2 * ∑ q ∈ Q, (h q c - h q c') ^ 2 : ℝ) : ℂ) * ntr ((μ c)ᴴ * e c c' (μ c'))‖ ≤
      b * ∑ c ∈ R, hs2 (μ c)) :
    (a - b) * ∑ c ∈ R, hs2 (μ c) ≤ (∑ c ∈ R, ∑ c' ∈ R, ntr ((μ c)ᴴ * e c c' (μ c'))).re := by
  rw [ims_pair R Q h hsum e μ, Complex.add_re, Complex.re_sum]
  have hnorm : ∑ q ∈ Q, ∑ c ∈ R, hs2 ((h q c : ℂ) • μ c) = ∑ c ∈ R, hs2 (μ c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [hs2_smul_real]
    rw [← Finset.sum_mul, hsum c hc, one_mul]
  have h1 : a * ∑ c ∈ R, hs2 (μ c) ≤
      ∑ q ∈ Q, (∑ c ∈ R, ∑ c' ∈ R, ntr (((h q c : ℂ) • μ c)ᴴ * e c c' ((h q c' : ℂ) • μ c'))).re := by
    rw [← hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum hq
  have h2 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hdc)
  linarith

end WalkFamilies
end CoreLean
