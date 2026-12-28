module

public import CoreLean.AA4a
public import CoreLean.SmallPlaquettes
public import CoreLean.P3B8

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA4b: one Hölder quotient of a family on the lattice

`holder_quotient_aj` in the notation of the lattice: `a_j = sp_j = a₀L^j`, `a(x) = a₀L^{sc(x)}`, and the difference
`‖Ad_{U(γ)}f(x') − f(x)‖ ≤ ‖f(x')‖ + ‖f(x)‖` (`U` with values in `G`, `Ad_{U(γ)}` an isometry).
* `family_holder_aj`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **One Hölder quotient of a family in the unit `a_j`** (see the module documentation). -/
theorem family_holder_aj (G : GaugeGroup N) {S : SeqDom} (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.carrier) {ι : Type*} (f : ι → Site (SequenceAverages.N0 S) → Mat) {j : ℕ}
    {β βd γ₀ : ℝ} (hβ0 : 0 ≤ β) (hββ : β ≤ βd) (hβd1 : βd ≤ 1) (hγ₀ : 0 ≤ γ₀) (i : ι)
    {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))} (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ S.L ^ j) (hsj : j ≤ S.toDomSeq.sc x + 1)
    (hx : sp S.L S.k j ^ 2 * ‖f i x‖ ≤ (S.L : ℝ) ^ 2 * γ₀)
    (hx' : sp S.L S.k j ^ 2 * ‖f i x'‖ ≤ (S.L : ℝ) ^ 2 * γ₀)
    (hhol : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc x →
      vectorBlockSpacing S x ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc x) ^ (-βd) *
        ‖Ad (U.hol γ) (f i x') - f i x‖) ≤ γ₀) :
    sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol γ) (f i x') - f i x‖) ≤
      2 * (S.L : ℝ) ^ 3 * γ₀ := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hsp : sp S.L S.k j = SequenceAverages.a0 S * (S.L : ℝ) ^ j := by
    simp only [Lattices.sp, SequenceAverages.a0]; ring
  have hvb : vectorBlockSpacing S x = SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x := rfl
  have hd0 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
  have hdj : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd
  have hW : U.hol γ ∈ G.carrier := hol_mem_G G fun t _ => by
    unfold Config.val
    split_ifs
    · exact hU _ _
    · exact G.carrier.inv_mem (hU _ _)
  have hDle : ‖Ad (U.hol γ) (f i x') - f i x‖ ≤ ‖f i x‖ + ‖f i x'‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [SmallPlaquettes.norm_Ad_unitary G hW]
    linarith
  rw [hsp] at hx hx' ⊢
  refine holder_quotient_aj hL1 ha0 hd0 hdj hsj hβ0 hββ hβd1 hγ₀ (norm_nonneg _) hDle hx hx' fun hdL => ?_
  have h := hhol (by exact_mod_cast hdL)
  rwa [hvb] at h

end WalkFamilies
end CoreLean

end
