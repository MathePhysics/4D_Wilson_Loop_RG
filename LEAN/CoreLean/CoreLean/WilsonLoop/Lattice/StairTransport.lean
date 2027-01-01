module

public import CoreLean.SF5a
import CoreLean.LAGridExtend

/-!
# Transport of a scalar along a staircase in a box

## Main statement

`BlockHolonomies.norm_Ad_hol_stair_sub_le` bounds the change in a matrix-valued zero-form
under transport back to the centre of a box, in any order of the four coordinates.

## Implementation notes

Both ends of each bond lie in the box. Summing covariant increments along the staircase
therefore costs at most the increment bound times the length, which is at most `4 * R`.

## References

Supplement, `lem:regular-averages` (ii) for the sum of covariant differences and
`prop:two-run-gradients` for the scalar pairing.
-/

@[expose] public section

namespace CoreLean

open LatticePaths Blocks RegularAverages Transports
open scoped Matrix.Norms.L2Operator

/-- If the covariant increments of `f` on positive bonds based within radius `R` of `y`
are bounded by `δ`, transport from any offset in the box along a coordinate staircase
changes the value relative to `f y` by at most `4 * R * δ`. This is the path estimate for
the transported gradients in Supplement `lem:regular-averages` (ii). -/
theorem BlockHolonomies.norm_Ad_hol_stair_sub_le {N n R : ℕ} [NeZero n]
    {U : Config N n} (hU : U.IsGaugeField)
    (f : Form0 N n) {y : Site n} {v : Fin 4 → ℤ} (hv : AxialReference.InM R v)
    {l : List (Fin 4)} (hl : l.Perm [0, 1, 2, 3]) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i z, dinf z y ≤ R → ‖Ad (U i z) (f (z + unit n i)) - f z‖ ≤ δ) :
    ‖Ad (U.hol (stair y v l 0)) (f (ofs y v)) - f y‖ ≤ 4 * R * δ := by
  obtain ⟨hp, he⟩ := chain_endpt_stair y v l 0
  rw [ofs_zero] at hp
  rw [ofs_zero, zero_add, offs_perm _ hl, SFBounds.endpt_eq_pend] at he
  rw [← he]
  refine (path_cov_sum hU f (X := {z | dinf z y ≤ R}) (fun i z hz _ ↦ hd i z hz)
    (RetainedSmallField.chain_isPath' hp) ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast BlockHolonomies.length_stair_le y hv hl) hδ)
  intro b hb
  obtain ⟨u, w, hu, hw, h₁, h₂⟩ := stair_ends y y 0 v (ofs_zero y).symm hv l
    (hl.nodup_iff.mpr (by decide)) b hb
  rw [h₁, h₂, zero_add, zero_add]
  exact ⟨GridMaps.dinf_ofs_self_le y fun i ↦ abs_le.mpr (hu i),
    GridMaps.dinf_ofs_self_le y fun i ↦ abs_le.mpr (hw i)⟩

end CoreLean
