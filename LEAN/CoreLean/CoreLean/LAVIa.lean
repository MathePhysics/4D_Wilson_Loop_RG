module

public import CoreLean.BGA2
public import CoreLean.AA2a
public import CoreLean.CubeBall

@[expose] public section

/-! # `prop:localised-action`(vi), the hypothesis (a) in the units at a point

BALABAN_CORE.tex, `prop:localised-action`(vi)(a): the gauge field `U` satisfies `eq:argument-regular` with the number `t`
for the plaquettes of `Y^∼` and for its bonds all of whose plaquettes are plaquettes of `Y^∼`, with the unit of the
lowest layer which contains a corner of the plaquette or an end of the bond. In Lean this is
`RetainedBaseFieldBounds hG Z U t` on the sites `Z` of `Y^∼`: a plaquette whose corners lie in `Ω_j`, the lowest layer
containing a corner being `Ω_j ∖ Ω_{j+1}` for the largest such `j`, is bounded with the unit `a_j`.

`baseBounds_argument_regular`: then `eq:argument-regular` holds with the unit `a(x)` of the base point `x` and the number
`L³t`, the form in which `lem:argument-admissible` is formalised (`ArgumentAdmissibleIIStatementT`): the corners of a
plaquette or the ends of a bond at `x` lie within `2a₀` of `x`, hence in `Ω_{j(x)−1}` for `j(x) ⩾ 2`
(`near_mem_prev`, `eq:separation`) and in `Ω_0 = 𝕋` otherwise, and `a(x) ⩽ La_{j'}` for that index `j'`; the plaquettes
gain the factor `L² ⩽ L³`, the current the factor `L³`. The bonds all of whose plaquettes are plaquettes of `Y^∼` are
the interior bonds (`IsInteriorBond`).
* `baseBounds_argument_regular`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal LatticePaths PairConcrete RetainedUnit RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The hypothesis (a) of `prop:localised-action`(vi) gives `eq:argument-regular` at the base points** with the number
`L³t` (see the module documentation). -/
theorem baseBounds_argument_regular {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (hR2 : 2 ≤ S.R * S.L ^ S.mM)
    {Z : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {t : ℝ} (ht : 0 ≤ t)
    (hB : RetainedBaseFieldBounds (S := S) hG Z U t) :
    (∀ μ ν x, μ ≠ ν → PlaqIn Z μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ (S.L : ℝ) ^ 3 * t * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2) ∧
    (∀ μ x, RetainedSmallField.IsInteriorBond S Z μ x →
      vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ (S.L : ℝ) ^ 3 * t) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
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
      have hpow : (S.L : ℝ) ^ S.toDomSeq.sc x ≤ (S.L : ℝ) ^ 1 := pow_le_pow_right₀ hL1 hle
      have he : 0 < eta S.L S.k := by unfold eta; positivity
      unfold sp
      rw [pow_zero, one_mul, pow_one] at *
      exact mul_le_mul_of_nonneg_right hpow he.le
  have hspj : ∀ j, 0 < sp S.L S.k j := fun j => Lattices.sp_pos S.Lpos j
  refine ⟨fun μ ν x hμν hPZ => ?_, fun μ x hI => ?_⟩
  · obtain ⟨j', hj'k, hnear, hax⟩ := hidx x
    have hP : PlaqIn (Z ∩ S.toDomSeq.Ω j') μ ν x := by
      refine ⟨⟨hPZ.1, hnear x (by simp [ha0.le])⟩, ⟨hPZ.2.1, hnear _ ?_⟩, ⟨hPZ.2.2.1, hnear _ ?_⟩,
        ⟨hPZ.2.2.2, hnear _ (dist_ef_add_two S x μ ν)⟩⟩
      · linarith [dist_ef_add_unit x μ]
      · linarith [dist_ef_add_unit x ν]
    have hb := (hB j' hj'k).1 μ ν x hP
    refine hb.trans ?_
    have hax0 := vectorBlockSpacing_pos S x
    -- `(a₀/a_{j'})² ≤ L²(a₀/a(x))² ≤ L³(a₀/a(x))²`
    have hsq : vectorBlockSpacing S x ^ 2 ≤ (S.L : ℝ) ^ 2 * sp S.L S.k j' ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hax0.le hax 2
    have h1 : (SequenceAverages.a0 S / sp S.L S.k j') ^ 2 ≤
        (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2 := by
      rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos (hspj j') 2) (pow_pos hax0 2)]
      calc SequenceAverages.a0 S ^ 2 * vectorBlockSpacing S x ^ 2
          ≤ SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ 2 * sp S.L S.k j' ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (S.L : ℝ) ^ 2 * SequenceAverages.a0 S ^ 2 * sp S.L S.k j' ^ 2 := by ring
    have h2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    have h3 : 0 ≤ (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2 := sq_nonneg _
    calc t * (SequenceAverages.a0 S / sp S.L S.k j') ^ 2
        ≤ t * ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 ht
      _ ≤ t * ((S.L : ℝ) ^ 3 * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) ht
      _ = (S.L : ℝ) ^ 3 * t * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2 := by ring
  · obtain ⟨j', hj'k, hnear, hax⟩ := hidx x
    have hSix : SupportCont.Six (PlaqIn Z) μ x := fun ν hν =>
      ⟨RetainedSmallField.plaqIn_swap (hI.2 ν hν).1, RetainedSmallField.plaqIn_swap (hI.2 ν hν).2⟩
    have hb := (hB j' hj'k).2 μ x ⟨hI.1.1, hnear x (by simp [ha0.le])⟩
      ⟨hI.1.2, hnear _ (by linarith [dist_ef_add_unit x μ])⟩ hSix
    have hax0 := vectorBlockSpacing_pos S x
    have hsp := hspj j'
    have hc : vectorBlockSpacing S x ^ 3 ≤ (S.L : ℝ) ^ 3 * sp S.L S.k j' ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hax0.le hax 3
    calc vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖
        ≤ (S.L : ℝ) ^ 3 * sp S.L S.k j' ^ 3 * (t / sp S.L S.k j' ^ 3) :=
          mul_le_mul hc hb (norm_nonneg _) (by positivity)
      _ = (S.L : ℝ) ^ 3 * t := by field_simp

end WalkFamilies
end CoreLean

end
