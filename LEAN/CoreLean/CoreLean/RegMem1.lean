module

public import CoreLean.DomainPair6

@[expose] public section

/-! # `lem:regular-membership`: the units of `univSeq`

BALABAN_CORE.tex (`959793639893`), proof of `lem:regular-membership`, the condition (iv): "all the points of `Z` lie in
the last layer of the sequence `{Ω_i}_{i ⩽ m}`, whose unit is `a_m`".

For the sequence `univSeq S n` every point lies in the layer `n + 1` (`sc x = n + 1`: `Ω_{n+1}` is the torus and
`Ω_{n+2}` is empty), so the unit `a(x) = a₀L^{sc(x)}` of every point, and with it the units `plaqUnit` and `bondUnit` of
the plaquettes and the bonds, is `a_{n+1}`.
* `univSeq_sc`, `vectorBlockSpacing_univSeq`, `plaqUnit_univSeq`, `bondUnit_univSeq`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- Every point of `univSeq S n` lies in the layer `n + 1`. -/
theorem univSeq_sc (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k) (x : Site (SequenceAverages.N0 (univSeq S n hn))) :
    (univSeq S n hn).toDomSeq.sc x = n + 1 := by
  have h1 : x ∈ (univSeq S n hn).toDomSeq.Ω (n + 1) := by
    show (univSeq S n hn).ef x ∈ (if n + 1 ≤ n + 1 then univ else ∅)
    rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]; exact mem_univ _
  have h2 : x ∉ (univSeq S n hn).toDomSeq.Ω (n + 2) := by
    show (univSeq S n hn).ef x ∉ (if n + 2 ≤ n + 1 then univ else ∅)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact fun h => h
  have e1 : n + 1 ≤ (univSeq S n hn).toDomSeq.sc x := ((univSeq S n hn).toDomSeq.mem_iff x (n + 1)).1 h1
  have e2 : ¬ (n + 2 ≤ (univSeq S n hn).toDomSeq.sc x) := fun h =>
    h2 (((univSeq S n hn).toDomSeq.mem_iff x (n + 2)).2 h)
  omega

omit [NeZero N] in
theorem vectorBlockSpacing_univSeq (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k)
    (x : Site (SequenceAverages.N0 (univSeq S n hn))) : vectorBlockSpacing (univSeq S n hn) x = sp S.L S.k (n + 1) := by
  unfold vectorBlockSpacing
  rw [univSeq_sc S n hn x]
  show eta S.L S.k * (S.L : ℝ) ^ (n + 1) = (S.L : ℝ) ^ (n + 1) * eta S.L S.k
  ring

omit [NeZero N] in
theorem plaqUnit_univSeq (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k) (μ ν : Fin 4)
    (x : Site (SequenceAverages.N0 (univSeq S n hn))) : plaqUnit (univSeq S n hn) μ ν x = sp S.L S.k (n + 1) := by
  unfold plaqUnit
  simp only [vectorBlockSpacing_univSeq, min_self]

omit [NeZero N] in
theorem bondUnit_univSeq (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (univSeq S n hn))) : bondUnit (univSeq S n hn) μ x = sp S.L S.k (n + 1) := by
  unfold bondUnit
  simp only [vectorBlockSpacing_univSeq, min_self]

end RetainedSmallField
end CoreLean

end
