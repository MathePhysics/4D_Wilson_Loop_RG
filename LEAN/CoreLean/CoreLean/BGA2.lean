module

public import CoreLean.BGA1

@[expose] public section

/-! # `lem:background-admissible`, BGA2: a regular field satisfies `eq:argument-regular`

The first step of the proof of `lem:background-admissible`: a field which is regular with the constant `α` for a sequence
(`RegularField`, the bounds `eq:plaquette-regular` at the plaquettes and the bonds of `Ω_j` in the unit `a_j`)
satisfies, at every plaquette and every bond, the bounds of `eq:argument-regular` in the units `a(x) = a_{j(x)}`,
`j(x)` the largest index with `x ∈ Ω_j`, with the constant `L³α`. A plaquette or a bond at `x` has its corners within
`2a₀` of `x`, which lies in `Ω_{j(x)}`; for `j(x) ≥ 2` they lie in `Ω_{j(x)-1}`, since
`dist(Ω_{j-1}^c, Ω_j) > RMa_{j-1} ≥ 2a₀` (`eq:separation`), and `a_{j-1} = a_j/L`; for `j(x) ≤ 1` they lie in `Ω_0 = 𝕋`.
* `vectorBlockSpacing_eq_sp`, `near_mem_prev`, `regular_argument`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal LatticePaths PairConcrete RetainedUnit RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- `a(x) = a_{j(x)}`. -/
lemma vectorBlockSpacing_eq_sp (S : SeqDom) (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x = sp S.L S.k (S.toDomSeq.sc x) := by
  unfold vectorBlockSpacing sp
  rw [mul_comm]

omit [NeZero N] in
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

omit [NeZero N] in
/-- `‖e_{x + a₀e_μ + a₀e_ν} - e_x‖ ≤ 2a₀`. -/
lemma dist_ef_add_two (S : SeqDom) (x : Site (SequenceAverages.N0 S)) (μ ν : Fin 4) :
    dist (S.ef (x + unit _ μ + unit _ ν)) (S.ef x) ≤ 2 * SequenceAverages.a0 S := by
  have h1 := dist_ef_add_unit (x + unit _ μ) ν
  have h2 := dist_ef_add_unit x μ
  linarith [dist_triangle (S.ef (x + unit _ μ + unit _ ν)) (S.ef (x + unit _ μ)) (S.ef x)]

omit [NeZero N] in
/-- **A regular field satisfies `eq:argument-regular`** with the constant `L³α` (see the module documentation). -/
theorem regular_argument {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (hR2 : 2 ≤ S.R * S.L ^ S.mM)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α) (hreg : RegularField S hG U α) :
    (∀ μ ν x, μ ≠ ν →
      hs ((plaq U μ ν x : Mat) - 1) ≤ (S.L : ℝ) ^ 3 * α * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2) ∧
    (∀ μ x, vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ (S.L : ℝ) ^ 3 * α) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  have ha0 : 0 < SequenceAverages.a0 S := SequenceAverages.a0_pos S
  -- the index `j'` at which the corners near `x` lie, and `a_{j(x)} ≤ L a_{j'}`
  have hidx : ∀ x : Site (SequenceAverages.N0 S), ∃ j' ≤ S.k,
      (∀ y : Site (SequenceAverages.N0 S), dist (S.ef y) (S.ef x) ≤ 2 * SequenceAverages.a0 S → S.ef y ∈ S.Ω j') ∧
      vectorBlockSpacing S x ≤ S.L * sp S.L S.k j' := fun x => by
    rw [vectorBlockSpacing_eq_sp]
    by_cases h2 : 2 ≤ S.toDomSeq.sc x
    · refine ⟨S.toDomSeq.sc x - 1, (Nat.sub_le _ 1).trans (S.toDomSeq.sc_le x),
        fun y hy => near_mem_prev S hR2 x y h2 hy, ?_⟩
      have e : sp S.L S.k (S.toDomSeq.sc x) = S.L * sp S.L S.k (S.toDomSeq.sc x - 1) := by
        rw [← sp_succ]; congr 1; omega
      rw [e]
    · refine ⟨0, Nat.zero_le _, fun y _ => by rw [S.Ω_zero]; trivial, ?_⟩
      have hle : S.toDomSeq.sc x ≤ 1 := by omega
      unfold sp
      have he : 0 < eta S.L S.k := by unfold eta; positivity
      have : (S.L : ℝ) ^ S.toDomSeq.sc x ≤ (S.L : ℝ) ^ 1 := pow_le_pow_right₀ hL1 hle
      rw [pow_zero, one_mul]
      nlinarith
  have hspj : ∀ j, 0 < sp S.L S.k j := fun j => Lattices.sp_pos S.Lpos j
  refine ⟨fun μ ν x hμν => ?_, fun μ x => ?_⟩
  · obtain ⟨j', hj'k, hnear, hax⟩ := hidx x
    have hP : PlaqIn (S.ef ⁻¹' S.Ω j') μ ν x := by
      refine ⟨hnear x (by simp [ha0.le]), hnear _ ?_, hnear _ ?_, hnear _ (dist_ef_add_two S x μ ν)⟩
      · linarith [dist_ef_add_unit x μ]
      · linarith [dist_ef_add_unit x ν]
    have hb := (hreg.2 j' hj'k).1 μ ν x hμν hP
    refine hb.trans ?_
    have hax0 := vectorBlockSpacing_pos S x
    -- `(a₀/a_{j'})² ≤ L²(a₀/a(x))² ≤ L³(a₀/a(x))²`
    have h1 : (SequenceAverages.a0 S / sp S.L S.k j') ^ 2 ≤
        (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2 := by
      rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos (hspj j') 2) (pow_pos hax0 2)]
      have : vectorBlockSpacing S x ^ 2 ≤ ((S.L : ℝ) * sp S.L S.k j') ^ 2 :=
        pow_le_pow_left₀ hax0.le hax 2
      nlinarith [sq_nonneg (SequenceAverages.a0 S)]
    have h2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    have h3 : 0 ≤ (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2 := sq_nonneg _
    calc α * (SequenceAverages.a0 S / sp S.L S.k j') ^ 2
        ≤ α * ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hα
      _ ≤ α * ((S.L : ℝ) ^ 3 * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) hα
      _ = (S.L : ℝ) ^ 3 * α * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2 := by ring
  · obtain ⟨j', hj'k, hnear, hax⟩ := hidx x
    have hb := (hreg.2 j' hj'k).2 μ x (hnear x (by simp [ha0.le]))
      (hnear _ (by linarith [dist_ef_add_unit x μ]))
    have hax0 := vectorBlockSpacing_pos S x
    have hsp := hspj j'
    have hc : vectorBlockSpacing S x ^ 3 ≤ (S.L : ℝ) ^ 3 * sp S.L S.k j' ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hax0.le hax 3
    calc vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖
        ≤ (S.L : ℝ) ^ 3 * sp S.L S.k j' ^ 3 * (α / sp S.L S.k j' ^ 3) :=
          mul_le_mul hc hb (norm_nonneg _) (by positivity)
      _ = (S.L : ℝ) ^ 3 * α := by field_simp

end WalkFamilies
end CoreLean
