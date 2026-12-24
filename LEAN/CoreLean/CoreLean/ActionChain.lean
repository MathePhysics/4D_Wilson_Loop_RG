module

public import CoreLean.ActionKerTensor
public import CoreLean.PolarisationChart

@[expose] public section

/-! # The chain of tori of the sides `L^mℓ_𝕋`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(iii): "For `m ⩾ 0` let `𝕋_m` be the torus of
Definition `def:lattices` with `m_𝕋 + m` in the place of `m_𝕋` and the same `k`; everything above applies to it with
the same numbers".

`wideSeq S m` is the sequence of the torus with `m_𝕋 + m` in the place of `m_𝕋`, the same `L`, `k`, `m_M`, `R`, and
`Ω_i = 𝕋` for `i ⩽ k`; the setting `wideQ` has the same numbers. The minimal sequences of the order `j` of these tori,
on which the polarisation of the action lives, depend on the sequence only through `L`, `k`, `m_𝕋`, and the side of
`T^{(j)}` in the unit `a_j` is `L^mK₀` (`wideKj`).
* `wideSeq`, `wideQ`, `wideKj`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The sequence of the torus with `m_𝕋 + m` in the place of `m_𝕋`. -/
def wideSeq (S : SeqDom) (m : ℕ) : SeqDom where
  L := S.L
  L_odd := S.L_odd
  three_le_L := S.three_le_L
  k := S.k
  mT := S.mT + m
  one_le_mT := S.one_le_mT.trans (Nat.le_add_right _ _)
  mM := S.mM
  mM_le := S.mM_le.trans (Nat.le_add_right _ _)
  R := S.R
  one_le_R := S.one_le_R
  Ω := fun i => if i ≤ S.k then univ else ∅
  Ω_zero := by simp
  Ω_succ := by
    intro i
    by_cases h : i + 1 ≤ S.k
    · simp [h, (by omega : i ≤ S.k)]
    · simp [h]
  Ω_top := by
    intro i hi
    show (if i ≤ S.k then univ else ∅) = ∅
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  cubes := by
    intro i _ _
    by_cases h : i ≤ S.k
    · simp only [h, ↓reduceIte]
      refine ⟨Lat (ellT S.L (S.mT + m)) ((S.L ^ S.mM : ℕ) * sp S.L S.k i), subset_rfl, ?_⟩
      refine (eq_univ_of_forall fun z => ?_).symm
      have hs : 0 < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i := by
        have := Lattices.sp_pos (k := S.k) S.Lpos i
        have : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
        positivity
      obtain ⟨c, hc, hz⟩ := cells_cover hs z
      exact mem_iUnion₂.2 ⟨c, hc, hz⟩
    · simp only [h, ↓reduceIte]
      exact ⟨∅, empty_subset _, by simp⟩
  sep := by
    intro i _ _ hc hne
    by_cases h : i ≤ S.k
    · simp [h] at hc
    · have h' : ¬ i + 1 ≤ S.k := by omega
      exact absurd hne (by
        show ¬ (if i + 1 ≤ S.k then (univ : Set (Tor (ellT S.L (S.mT + m)))) else ∅).Nonempty
        simp only [h', ↓reduceIte]
        exact Set.not_nonempty_empty)

variable {hG : G.LieInput}

/-- The setting of the wider torus, with the same numbers. -/
def wideQ (S : SeqDom) (Q : PairSetting hG S) (m : ℕ) : PairSetting hG (wideSeq S m) :=
  { Q with mc_le := Q.mc_le.trans (Nat.le_add_right _ _) }

/-- **The side of `T^{(j)}` of the wider torus is `L^mK₀`.** -/
lemma wideKj (S : SeqDom) (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k) (m : ℕ) :
    Kj (zoneT (wideSeq S m) (wideQ S Q m) univ j hj) j = Kc (hS S) (Kj (zoneT S Q univ j hj) j) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show 2 * S.L ^ (S.mT + (m + 1) + S.k - j) = (2 * hS S + 1) * Kc (hS S) (Kj (zoneT S Q univ j hj) j) m
    rw [← ih, ← L_eq S]
    show 2 * S.L ^ (S.mT + (m + 1) + S.k - j) = S.L * (2 * S.L ^ (S.mT + m + S.k - j))
    have e : S.mT + (m + 1) + S.k - j = (S.mT + m + S.k - j) + 1 := by omega
    rw [e, pow_succ]; ring

end RetainedSmallField
end CoreLean

end
