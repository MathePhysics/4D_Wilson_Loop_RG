module

public import CoreLean.AA1
public import CoreLean.SA2g
public import CoreLean.P3B8

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA4e: the remainder `p''` with a local bound of the move

`norm_p''_le` (SA2g) with the bound of the move read only on the four bonds which enter the differences
`(D^*_U − D^*_𝐔)K` and `(D_U − D_𝐔)ψ` at the bond `(x, μ)`: the bond itself and the bonds `(x − e_ν, ν)`, `ν ≠ μ`.
The bound of the move in the step is local to the cube (`ε = Ln'/L^j`), so a global bound is not available.
* `aj_le_L_unit_near`, `norm_p''_le_loc`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `a_j ≤ La(x)` at the sites within `(R_W + 12)M_wa_j` of a walk cube of `𝒟_j`. -/
theorem aj_le_L_unit_near {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
    (hd : dist ((walkSeq S n mw hmw hC).ef x) (cubeC hM hR (q := q)) ≤
      ((RW : ℝ) + 12) * sM (walkSeq S n mw hmw hC) q.1) :
    sp S.L S.k q.1 ≤ (S.L : ℝ) * vectorBlockSpacing S x := by
  have hsc : (q.1 : ℕ) ≤ S.toDomSeq.sc x + 1 := sc_ge_near_walk hD hsz hq hd
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  unfold vectorBlockSpacing
  have e : sp S.L S.k q.1 = SequenceAverages.a0 S * (S.L : ℝ) ^ (q.1 : ℕ) := by
    simp only [Lattices.sp, SequenceAverages.a0]; ring
  rw [e]
  have h1 : (S.L : ℝ) ^ (q.1 : ℕ) ≤ (S.L : ℝ) ^ (S.toDomSeq.sc x + 1) := pow_le_pow_right₀ hL hsc
  rw [pow_succ] at h1
  have ha0 := SequenceAverages.a0_pos S
  nlinarith

/-- **The remainder `p''` at a bond, with the bound of the move on the four bonds used.** -/
theorem norm_p''_le_loc (G : GaugeGroup N) {S : SeqDom} {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.carrier) (B : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : ε ≤ 1 / 32)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hY1 : ‖Yb U B ⟨x, μ, true⟩‖ ≤ ε) (hYν : ∀ ν, ν ≠ μ → ‖Yb U B ⟨x, ν, false⟩‖ ≤ ε) {cK cψ : ℝ}
    (hcK : 0 ≤ cK) (hK : ∀ ν, ν ≠ μ → ‖K ν μ (x - unit _ ν)‖ ≤ cK) (hψ : ‖ψ (x + unit _ μ)‖ ≤ cψ) (a : ℂ) :
    ‖p μ x + (Ds2 a U K μ x - Ds2 a (moveC U B) K μ x) + (D0 a U ψ μ x - D0 a (moveC U B) ψ μ x)‖ ≤
      ‖p μ x‖ + 4 * (‖a‖⁻¹ * (6 * ε * cK)) + ‖a‖⁻¹ * (6 * ε * cψ) := by
  have hε0 : 0 ≤ ‖a‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  have hε' : 0 ≤ ε := (norm_nonneg _).trans hY1
  have h1 : ‖Ds2 a U K μ x - Ds2 a (moveC U B) K μ x‖ ≤ 4 * (‖a‖⁻¹ * (6 * ε * cK)) := by
    simp only [Ds2]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ν ∈ (Finset.univ : Finset (Fin 4)),
        ‖(if ν ≠ μ then Dbw a U ν (K ν μ) x else 0) - (if ν ≠ μ then Dbw a (moveC U B) ν (K ν μ) x else 0)‖ ≤
          ‖a‖⁻¹ * (6 * ε * cK) := by
      intro ν _
      by_cases hν : ν ≠ μ
      · rw [if_pos hν, if_pos hν]
        refine (norm_Dbw_move_sub G a hU B ν (K ν μ) x (hYν ν hν) hε).trans ?_
        gcongr
        exact hK ν hν
      · rw [if_neg hν, if_neg hν, sub_zero, norm_zero]
        positivity
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    simp
  have h2 : ‖D0 a U ψ μ x - D0 a (moveC U B) ψ μ x‖ ≤ ‖a‖⁻¹ * (6 * ε * cψ) := by
    simp only [D0]
    refine (norm_Dfw_move_sub G a hU B μ ψ x hY1 hε).trans ?_
    gcongr
  calc ‖p μ x + (Ds2 a U K μ x - Ds2 a (moveC U B) K μ x) + (D0 a U ψ μ x - D0 a (moveC U B) ψ μ x)‖ ≤
      ‖p μ x‖ + ‖Ds2 a U K μ x - Ds2 a (moveC U B) K μ x‖ + ‖D0 a U ψ μ x - D0 a (moveC U B) ψ μ x‖ :=
        (norm_add_le _ _).trans (by linarith [norm_add_le (p μ x) (Ds2 a U K μ x - Ds2 a (moveC U B) K μ x)])
    _ ≤ _ := by linarith

end WalkFamilies
end CoreLean

end
