module

public import CoreLean.ParamFinalA
public import CoreLean.WilsonLoop.Core.DivergenceForm
import CoreLean.WilsonLoop.Core.BlockGradAtGaugeField
import CoreLean.WilsonLoop.Core.SingleLayerHolder

/-!
# The Hölder quotient of the gradient on a full layer

## Main statement

* `holderBoundOn_Dfw_of_yNorm_le` bounds the transported differences of the gradient
  on the whole torus by twice the uniform block bound, in the units of the layer.
  The input for the chart increment is the block bound of Core `lem:step-field`(i)
  from `LocalisationChart.yNorm_increment_le`.

## Implementation notes

When the sites are less than one layer spacing apart in each direction, their
quotient occurs in the modulus of a common enlarged block. At the remaining
pairs the distance ratio is one, so unitarity and the two pointwise bounds
suffice. The exponent can be any real number. At scale zero only the second
case occurs.

Core `lem:step-field`(ii), `WalkFamilies.step_field_ii`, treats sets meeting
several layers and allows transports of norm up to two. On a full layer
its hypotheses include `9 ≤ L`, `0 ≤ β` and `1 ≤ n`, and its quotient bound
is `5 B / a_n²`. For a gauge field on a single layer the argument here
gives `2 B / a_n²` for every admissible `L` and real `β`, including at `n = 0`.

## References

* [WL] `eq:localised-h-bound`, `eq:localised-h-size`.
* Core `eq:scaled-norms`, `def:local-divergence-form`, `eq:shift-domain`,
  `lem:step-field`(i)–(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Finset Lattices SeqDom SequenceAverages WalkFamilies WalkLocal Transports LatticePaths

variable {N : ℕ} {S : SeqDom} {n : ℕ} {V : Config N (SequenceAverages.N0 S)}
  {A : Form1 N (SequenceAverages.N0 S)} {β B : ℝ}

/-- If the separation in each direction is strictly less than one layer
spacing, the quotient in Core `lem:step-field`(ii) is bounded by the block
estimate alone, even for a nonunitary configuration. -/
private theorem norm_Ad_hol_Dfw_sub_le_of_dinf_lt (hsc : ∀ x, S.toDomSeq.sc x = n)
    (hA : ∀ y, yNorm V β A y ≤ B) (i : Fin 4 × Fin 4)
    {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))}
    (hγ : IsShortest x x' γ) (h₀ : 0 < Blocks.d1 x x') (hd : Blocks.d1 x x' ≤ S.L ^ n)
    (hnear : Blocks.dinf x x' < S.L ^ n) :
    ‖Ad (V.hol γ) (Dfw (PairConcrete.aC S) V i.1 (A i.2) x') -
      Dfw (PairConcrete.aC S) V i.1 (A i.2) x‖ ≤
      B / sp S.L S.k n ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β := by
  obtain ⟨y, hx, hx'⟩ := exists_detB_dinf_lt hsc hnear
  have hcentre : blkPt y.1 = y := Subtype.ext (SFBounds.bc_of_detB S y.2)
  have hy := (sq_mul_yMod_le_yNorm V β A y.1).trans (hA _)
  rw [hcentre, vectorBlockSpacing_eq_sp, hsc] at hy
  have hne : x ≠ x' := by
    rintro rfl
    simp [d1_self] at h₀
  have hr : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n :=
    div_pos (by exact_mod_cast h₀) (pow_pos (by exact_mod_cast S.Lpos) n)
  rw [← mul_inv_le_iff₀ (Real.rpow_pos_of_pos hr β), ← Real.rpow_neg hr.le, mul_comm]
  have ha := Lattices.sp_pos (k := S.k) S.Lpos n
  refine le_trans ?_ ((le_div_iff₀' (pow_pos ha 2)).2 hy)
  rw [← hsc y.1] at hx hx' hd ⊢
  exact le_csSup (yMod_bdd V β A y) ⟨i, x, x', γ, hx, hx', hne, hd, hγ, rfl⟩

/-- The gradient quotient of [WL] `eq:localised-h-bound`, `eq:localised-h-size`
on the full torus with a single layer. Given a uniform bound `B` in the block
norm of Core `eq:scaled-norms`, the third quantity in `eq:shift-domain` is at
most `2 B` for a gauge field. -/
theorem holderBoundOn_Dfw_of_yNorm_le (hsc : ∀ x, S.toDomSeq.sc x = n)
    (hV : V.IsGaugeField) (hA : ∀ y, yNorm V β A y ≤ B) :
    HolderBoundOn V univ univ (S.L ^ n) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ Dfw (PairConcrete.aC S) V i.1 (A i.2))
      (2 * B / sp S.L S.k n ^ 2) β := by
  intro i x x' γ _ _ hγ h₀ hd _
  rcases lt_or_ge (Blocks.dinf x x') (S.L ^ n) with hnear | hfar
  · rw [Nat.cast_pow]
    refine (norm_Ad_hol_Dfw_sub_le_of_dinf_lt hsc hA i hγ h₀ hd hnear).trans ?_
    have hB := (yNorm_nonneg V β A (blkPt x)).trans (hA _)
    gcongr
    exact le_mul_of_one_le_left hB one_le_two
  · have heq := hd.antisymm (hfar.trans (Blocks.dinf_le_d1 x x'))
    have hs : (0 : ℝ) < ↑(S.L ^ n) := by exact_mod_cast pow_pos S.Lpos n
    rw [heq, div_self hs.ne', Real.one_rpow, mul_one]
    have hsite (z : Site (SequenceAverages.N0 S)) :
        ‖Dfw (PairConcrete.aC S) V i.1 (A i.2) z‖ ≤ B / sp S.L S.k n ^ 2 := by
      have hz := (site_le_yNorm V β A z).2.trans (hA _)
      rw [vectorBlockSpacing_eq_sp, hsc] at hz
      exact (norm_le_pi_norm _ i).trans
        ((le_div_iff₀' (pow_pos (Lattices.sp_pos S.Lpos n) 2)).2 hz)
    refine (norm_sub_le _ _).trans ?_
    rw [SupportCont.opNorm_Ad_unitary (hol_isU hV _), mul_div_assoc, two_mul]
    exact add_le_add (hsite x') (hsite x)

end CoreLean.WilsonLoop
