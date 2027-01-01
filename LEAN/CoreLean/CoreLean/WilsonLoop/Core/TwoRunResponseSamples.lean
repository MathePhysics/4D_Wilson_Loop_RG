module

public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.WilsonLoop.Core.TwoRunCurlHolder
import CoreLean.WilsonLoop.Core.WeightedNormSums
import CoreLean.WilsonLoop.Lattice.PathIncrement

/-!
# Field and gradient bounds at the common spacing of two runs

## Main statements

* `TwoRunStep.sample_le_normB` and `TwoRunStep.sample_le_normA` bound the sum
  `a_n‖X_i(x)‖ + a_n²‖D_j X_i(y)‖` by one response norm. The sites are independent.
* `TwoRunStep.gradU_transport_le_normB` bounds the increment of a component of the gradient
  along every shortest path of physical length at most `a_n`.

## Implementation notes

Both sequences have a single layer. Its index is `n` in run A and `n + 1` in run B.
The field norm bounds the first sample and the local Hölder norm of the gradient bounds
the second, as in Core `eq:divergence-source-norm` and `eq:local-holder-norm`.
For the increment we use the weighted response bound with rate zero about the block
of the initial site. The estimates hold for arbitrary forms on the respective lattices.

## References

Supplement `def:two-run-step`, `prop:two-run-gradients`, `eq:two-run-gradients`,
`lem:artefact-increment` and `prop:two-run-remainder`(ii).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkLocal PairConcrete LatticePaths Transports

variable {N : ℕ} [NeZero N]

/-- On a single layer, the sum of the two samples in Supplement `lem:artefact-increment`
is bounded by the response norm, even when the samples are taken at different sites. -/
private theorem sample_le_responseNorm {S : SeqDom} {n : ℕ} (h : S.IsFull n)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (X : Form1 N (SequenceAverages.N0 S))
    (i j : Fin 4) (x y : Site (SequenceAverages.N0 S)) :
    sp S.L S.k n * ‖X i x‖ + sp S.L S.k n ^ 2 * ‖Dfw (aC S) U j (X i) y‖ ≤
      retainedTripleResponseNorm U (fun _ ↦ 1) β X := by
  have hfield := vectorBlockSpacing_mul_norm_le_landauFieldNorm U X i x
  have hgrad := value_le_landauLocalHolderNorm (S := S) U (w := fun _ ↦ 1)
    (fun _ ↦ one_pos) β (gradU (aC S) U X) (j, i) y
  have hw : landauSiteWeight (S := S) (fun _ ↦ 1) y = 1 := rfl
  rw [hw, one_mul] at hgrad
  rw [WalkFamilies.vectorBlockSpacing_eq_sp, h.sc_eq] at hfield hgrad
  exact add_le_add hfield hgrad

namespace TwoRunStep

variable {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers} (T : TwoRunStep hG ν)

/-- On run B, `a_n‖X_i(x)‖ + a_n²‖D_j X_i(y)‖ ≤ ‖X‖^B_{1,β₀}` at any two sites,
for Supplement `eq:two-run-gradients` and `lem:artefact-increment`. -/
theorem sample_le_normB (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (i j : Fin 4) (x y : Site (SequenceAverages.N0 T.shift.fine)) :
    T.spacing * ‖X i x‖ + T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U j (X i) y‖ ≤
      T.normB X := by
  have h := sample_le_responseNorm T.isFullB T.quadB.U ν.β₀ X i j x y
  have hsp : sp T.shift.fine.L T.shift.fine.k (T.n + 1) = T.spacing := T.A.sp_shift T.n
  rwa [hsp] at h

/-- On run A, `a_n‖Y_i(x)‖ + a_n²‖D_j Y_i(y)‖ ≤ ‖Y‖_{1,β}` at any two sites,
as used for the averaged field in Supplement `lem:artefact-increment` and
`prop:two-run-remainder`(ii). -/
theorem sample_le_normA (Y : Form1 N (SequenceAverages.N0 T.A))
    (i j : Fin 4) (x y : Site (SequenceAverages.N0 T.A)) :
    T.spacing * ‖Y i x‖ + T.spacing ^ 2 * ‖Dfw (aC T.A) T.quadA.U j (Y i) y‖ ≤
      T.normA Y := by
  exact sample_le_responseNorm T.isFullA T.quadA.U ν.β Y i j x y

/-- The transported gradient increment on run B with exponent `β₀`, for Supplement
`eq:two-run-gradients` and the application of `lem:artefact-increment` in
`prop:two-run-remainder`(ii). The distance in the Hölder quotient is in physical units. -/
theorem gradU_transport_le_normB (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (i : Fin 4 × Fin 4) (x y : Site (SequenceAverages.N0 T.shift.fine))
    (γ : List (Bond (SequenceAverages.N0 T.shift.fine))) (hγ : IsShortest x y γ)
    (hd : a0 T.shift.fine * Blocks.d1 x y ≤ T.spacing) :
    T.spacing ^ 2 * ‖Ad (T.quadB.U.hol γ) (gradU (aC T.shift.fine) T.quadB.U X i y) -
      gradU (aC T.shift.fine) T.quadB.U X i x‖ ≤
      6 * (ν.L : ℝ) ^ 2 * T.normB X * (a0 T.shift.fine * Blocks.d1 x y / T.spacing) ^ ν.β₀ := by
  have hβ := ν.β_pos.trans ν.β_lt_β₀
  rcases eq_or_ne x y with rfl | hne
  · obtain rfl : γ = [] := List.eq_nil_of_length_eq_zero (hγ.2.2.trans (d1_self x))
    simp [d1_self, Ad_one, Real.zero_rpow hβ.ne']
  -- Convert both the cutoff and the Hölder quotient to lattice units.
  have ha := a0_pos T.shift.fine
  have hd' : Blocks.d1 x y ≤ T.shift.fine.L ^ T.shift.fine.toDomSeq.sc x := by
    rw [T.isFullB.sc_eq]
    rw [← T.a0_fine_mul_pow, mul_le_mul_iff_right₀ ha] at hd
    exact_mod_cast hd
  have hq : a0 T.shift.fine * Blocks.d1 x y / T.spacing =
      (Blocks.d1 x y : ℝ) / (T.shift.fine.L : ℝ) ^ (T.n + 1) := by
    rw [← T.a0_fine_mul_pow, mul_div_mul_left _ _ ha.ne']
  -- The separation required by the weighted estimate follows from the run B family.
  have hRM : 10 * (T.shift.fine.L : ℝ) ≤
      ((T.shift.fine.R * T.shift.fine.L ^ T.shift.fine.mM : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right T.shift.fine.L (show 10 ≤ 12 by norm_num)).trans
      (T.famB.hR.trans (Nat.le_mul_of_pos_right _ (pow_pos T.shift.fine.Lpos _)))
  have hβ₁ : ν.β₀ ≤ 1 := by
    unfold TwoRunNumbers.β₀
    linarith only [ν.β_lt_one]
  have hhol : T.quadB.U.hol γ ∈ G.carrier :=
    hol_mem_of_forall_bond fun _ _ ↦ T.gauge _ _
  have hAd (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (T.quadB.U.hol γ) Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad hhol, two_mul]
    exact le_add_of_nonneg_right (norm_nonneg Z)
  have hw (z) : WalkFamilies.pfWeight T.shift.fine 0 z = fun _ ↦ 1 := by
    funext
    simp [WalkFamilies.pfWeight]
  have h := (bounds_of_responseNorm_le (S := T.shift.fine) (r := 0) (M := T.normB X)
    hRM le_rfl hβ.le hβ₁ T.quadB.U X x (by rw [hw]; exact le_rfl)).2.2
      i.1 i.2 y γ hne hd' hγ hAd
  rw [T.vectorBlockSpacing_B, T.isFullB.sc_eq, zero_mul, Real.exp_zero, mul_one,
    ← hq, T.numB.L_eq, mul_right_comm] at h
  exact h

end TwoRunStep
end CoreLean.WilsonLoop
