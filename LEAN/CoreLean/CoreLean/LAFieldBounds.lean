module

public import CoreLean.NearDerivDecay
public import CoreLean.FieldBoundsCongr
public import CoreLean.SF4

@[expose] public section

/-! # The bounds of a field on a domain from its pointwise bounds

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "by Lemma `lem:step-field`(ii),
with `i = l − 1` and `S = □^{∼4}`, the field `𝓗` satisfies `eq:cube-field` for the cubes at scale `l − 1`".

`lem:step-field`(ii) (`step_field_ii`) bounds `a_i|𝓗(x)|`, `a_i²|∇_U𝓗(x)|` at the sites of a set and the Hölder
quotients of `∇_U𝓗` along the shortest paths inside it. `FieldBounds.of_pointwise` reads these as the bounds
`FieldBounds` on a domain `X` (`eq:direct-field`, `eq:cube-field`): the supremum over the bonds of `X` and over the
plaquettes of `X` of a component is at most that of the site, and the paths of the pairs whose box lies in `X` run in
`X` (`shortest_pairBox`, for `4|x − x'|₁ < N₀`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete

variable {N : ℕ} [NeZero N]

/-- **`FieldBounds` on `X` from the pointwise bounds** (see the module documentation). -/
theorem FieldBounds.of_pointwise {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {U : Config N (SequenceAverages.N0 S)} {β h : ℝ} {H : Form1 N (SequenceAverages.N0 S)} (hh : 0 ≤ h)
    (hN : 4 * S.L ^ j < SequenceAverages.N0 S)
    (hsite : ∀ x ∈ fineSet S X, sp S.L S.k j * ‖fun μ => H μ x‖ ≤ h)
    (hgrad : ∀ x ∈ fineSet S X, sp S.L S.k j ^ 2 *
      ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U ι.1 (H ι.2) x‖ ≤ h)
    (hhol : ∀ (ι : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S))),
      x ∈ fineSet S X → x' ∈ fineSet S X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ j → Transports.IsShortest x x' γ →
      (∀ b ∈ γ, b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X) →
      sp S.L S.k j ^ 2 * ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U ι.1 (H ι.2) x') -
        Dfw (PairConcrete.aC S) U ι.1 (H ι.2) x‖ ≤ h * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β) :
    FieldBounds S X j U β h H := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsp2 : 0 < sp S.L S.k j ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [← le_div_iff₀' hsp]
    refine (supOn_le_iff (div_nonneg hh hsp.le)).2 fun q hq => ?_
    rw [le_div_iff₀' hsp]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ => H μ q.2) q.1) hsp.le).trans (hsite q.2 hq.1)
  · rw [← le_div_iff₀' hsp2]
    refine (supOn_le_iff (div_nonneg hh hsp2.le)).2 fun q hq => ?_
    rw [le_div_iff₀' hsp2]
    have hx : q.2.2 ∈ fineSet S X := hq.1
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun ι : Fin 4 × Fin 4 =>
      Dfw (PairConcrete.aC S) U ι.1 (H ι.2) q.2.2) (q.1, q.2.1)) hsp2.le).trans (hgrad q.2.2 hx)
  · rw [← le_div_iff₀' hsp2]
    refine (holderNormOn_le_iff (div_nonneg hh hsp2.le)).2 fun ι x x' γ hP hne hd hγ => ?_
    have hdpos : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := by
      have : 0 < Blocks.d1 x x' := by
        by_contra h0
        push Not at h0
        exact hne (Transports.eq_of_d1_eq_zero (by omega))
      have hL : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
      exact div_pos (by exact_mod_cast this) hL
    have hN' : 4 * Blocks.d1 x x' < SequenceAverages.N0 S := by
      have := Nat.mul_le_mul_left 4 hd; omega
    have hpath := shortest_pairBox S (squareOffsets_nonempty ι.1 ι.2) (by simp [squareOffsets]) hγ hN'
    have hx : x ∈ fineSet S X := hP (left_mem_pairBox S _ (by simp [squareOffsets]) x x')
    have hx' : x' ∈ fineSet S X := hP (right_mem_pairBox S _ (by simp [squareOffsets]) x x')
    have hb := hhol ι x x' γ hx hx' hne hd hγ fun b hbγ => ⟨hP (hpath b hbγ).1, hP (hpath b hbγ).2⟩
    have hrp : 0 < ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) := Real.rpow_pos_of_pos hdpos _
    rw [le_div_iff₀' hsp2]
    calc sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
          ‖Ad (U.hol γ) (Transports.gradU (aC S) U H ι x') - Transports.gradU (aC S) U H ι x‖)
        = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * (sp S.L S.k j ^ 2 *
          ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U ι.1 (H ι.2) x') - Dfw (PairConcrete.aC S) U ι.1 (H ι.2) x‖) := by
          simp only [Transports.gradU]; ring
      _ ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * (h * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β) :=
          mul_le_mul_of_nonneg_left hb hrp.le
      _ = h := by
          rw [mul_comm h, ← mul_assoc, ← Real.rpow_add hdpos, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **`FieldBounds` on `X` from the `y`-norms of the blocks of its sites** (`lem:step-field`(ii) and
`FieldBounds.of_pointwise`): the sites of `X` have scales at least `i`, and the parallel transports along the shortest
paths of length at most `L^i` in `X` are bounded by `2`. -/
theorem FieldBounds.of_yNorm {S : SeqDom} (hL9 : 9 ≤ S.L) {X : Set (Tor (ellT S.L S.mT))} {i : ℕ}
    {U : Config N (SequenceAverages.N0 S)} {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η) {A : Form1 N (SequenceAverages.N0 S)}
    (hN : 4 * S.L ^ i < SequenceAverages.N0 S)
    (hj : ∀ x ∈ fineSet S X, i ≤ S.toDomSeq.sc x ∧ 1 ≤ S.toDomSeq.sc x)
    (hK : ∀ x ∈ fineSet S X, sp S.L S.k i / WalkLocal.vectorBlockSpacing S x *
      WalkFamilies.yNorm U β A (WalkFamilies.blkPt x) ≤ η / 5)
    (hAd : ∀ γ' : List (Bond (SequenceAverages.N0 S)), (∀ b ∈ γ', b.site ∈ fineSet S X ∧ b.plus ∈ fineSet S X) →
      γ'.length ≤ S.L ^ i → ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (U.hol γ') Z‖ ≤ 2 * ‖Z‖) :
    FieldBounds S X i U β η A := by
  obtain ⟨h1, h2⟩ := WalkFamilies.step_field_ii hL9 U hβ A i (fineSet S X) hj hK hAd
  refine FieldBounds.of_pointwise hη hN (fun x hx => ((h1 x hx).1).trans (by linarith))
    (fun x hx => ((h1 x hx).2).trans (by linarith)) fun ι x x' γ hx hx' hne hd hγ hγX => h2 ι x x' γ hx hx' hne hd hγ hγX

end RetainedSmallField
end CoreLean
