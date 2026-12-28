module

public import CoreLean.LocalUnitsProof
public import CoreLean.WalkProductSetup
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:background-admissible`, BGA2: the sites near a point of a layer

The sites within `2a₀` of a point `x` with `j(x) ≥ 2`, `j(x)` the largest index with `x ∈ Ω_j`, lie in `Ω_{j(x)-1}`, since
`dist(Ω_{j-1}^c, Ω_j) > RMa_{j-1} ≥ 2a₀` (`eq:separation`).
* `vectorBlockSpacing_eq_sp`, `near_mem_prev`, `dist_ef_add_two`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal LatticePaths PairConcrete RetainedUnit RetainedGauge

/-- `a(x) = a_{j(x)}`. -/
lemma vectorBlockSpacing_eq_sp (S : SeqDom) (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x = sp S.L S.k (S.toDomSeq.sc x) := by
  unfold vectorBlockSpacing sp
  rw [mul_comm]

/-- **The points near `x` lie in `Ω_{j(x)-1}`** (`eq:separation`). -/
lemma near_mem_prev (S : SeqDom) (hR2 : 2 ≤ S.R * S.L ^ S.mM) (x y : Site (SequenceAverages.N0 S))
    (h2 : 2 ≤ S.toDomSeq.sc x) (hy : dist (S.ef y) (S.ef x) ≤ 2 * SequenceAverages.a0 S) :
    S.ef y ∈ S.Ω (S.toDomSeq.sc x - 1) := by
  set j := S.toDomSeq.sc x with hj
  have hxj : S.ef x ∈ S.Ω j := S.toDomSeq.mem_sc x
  have hjk : j ≤ S.k := S.toDomSeq.sc_le x
  by_contra hyn
  have hj1 : j - 1 + 1 = j := by omega
  have hs := S.sep (j - 1) (by omega) (by omega) ⟨S.ef y, hyn⟩ ⟨S.ef x, by rw [hj1]; exact hxj⟩
  have hd := setDist_le (A := (S.Ω (j - 1))ᶜ) (B := S.Ω (j - 1 + 1)) hyn (by rw [hj1]; exact hxj)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsp : SequenceAverages.a0 S ≤ sp S.L S.k (j - 1) := by
    show eta S.L S.k ≤ (S.L : ℝ) ^ (j - 1) * eta S.L S.k
    have he : 0 < eta S.L S.k := by unfold eta; positivity
    nlinarith [one_le_pow₀ (n := j - 1) hL1]
  have hRM : (2 : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hR2
  have ha0 : 0 < SequenceAverages.a0 S := SequenceAverages.a0_pos S
  have : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) ≥ 2 * SequenceAverages.a0 S := by nlinarith
  linarith

/-- `‖e_{x + a₀e_μ + a₀e_ν} - e_x‖ ≤ 2a₀`. -/
lemma dist_ef_add_two (S : SeqDom) (x : Site (SequenceAverages.N0 S)) (μ ν : Fin 4) :
    dist (S.ef (x + unit _ μ + unit _ ν)) (S.ef x) ≤ 2 * SequenceAverages.a0 S := by
  have h1 := dist_ef_add_unit (x + unit _ μ) ν
  have h2 := dist_ef_add_unit x μ
  linarith [dist_triangle (S.ef (x + unit _ μ + unit _ ν)) (S.ef (x + unit _ μ)) (S.ef x)]

end WalkFamilies
end CoreLean
