module

public import CoreLean.CubicNorms

/-!
# The scales of near sites in a sequence of domains — `def:sequence`

In a sequence of domains (Core, `def:sequence`, on the fine lattice: `CoreLean.Blocks.DomSeq`) the
domains whose indices differ by two are separated by `R M a_j`, so that the scales of two near sites
differ by at most one.  Upstream's `Blocks.DomSeq.far` is the separation in the form "two sites
whose scales differ by at least two are farther apart than `R M a_{j(x')-1}`".  This file states its
contrapositive once (`Blocks.DomSeq.sc_le_succ_of_dinf_le_mul_pow_pred`) and the forms in which it
is used.

## Main statements

* `Blocks.DomSeq.sc_le_succ_of_dinf_le_mul_pow_pred`: a site `y` within `R M a_{j(y)-1}` of `x`
  has `j(y) ≤ j(x) + 1`.
* `Blocks.DomSeq.sc_le_succ_of_dinf_le`: so does a site within `R M a_{j(x)}` of `x`, if `RM ≥ 0`.
* `Blocks.DomSeq.sc_le_succ_of_dinf_le_pow`: so does a site `y` within `a_{j(y)}` of `x`, if
  `RM ≥ L`.

Upstream's `Lattices.SeqDom.sc_le_succ_of_near` (`SFGeometry.lean`) is `sc_le_succ_of_dinf_le` for
the sequences `SeqDom`, through `SeqDom.toDomSeq`, and upstream's `Blocks.DomSeq.near`
(`CubicNorms.lean`) the case of the distance `3`, for `RM ≥ 1`.

## References

* Core, `def:sequence`, `eq:separation`.
-/

@[expose] public section

namespace CoreLean

namespace Blocks.DomSeq

variable {M : ℕ} [NeZero M] (S : DomSeq M)

/-- **The scale of a site near `x` is at most `j(x) + 1`** (Core, `def:sequence`, the contrapositive
of `far`): if `y` lies within `R M a_{j(y)-1}` of `x`, then `j(y) ≤ j(x) + 1`. -/
theorem sc_le_succ_of_dinf_le_mul_pow_pred {x y : Pt M}
    (h : (dinf x y : ℝ) ≤ S.RM * (S.L : ℝ) ^ (S.sc y - 1)) : S.sc y ≤ S.sc x + 1 := by
  by_contra hc
  exact (S.far (x := x) (x' := y) (by omega)).not_ge h

/-- **The scale of a site within `R M a_{j(x)}` of `x` is at most `j(x) + 1`**, if `RM ≥ 0`. -/
theorem sc_le_succ_of_dinf_le (hRM : 0 ≤ S.RM) {x y : Pt M}
    (h : (dinf x y : ℝ) ≤ S.RM * (S.L : ℝ) ^ S.sc x) : S.sc y ≤ S.sc x + 1 := by
  by_contra hc
  refine hc (S.sc_le_succ_of_dinf_le_mul_pow_pred (h.trans ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ S.one_le_L (by omega)) hRM

/-- **The scale of a site `y` within `a_{j(y)}` of `x` is at most `j(x) + 1`**, if `RM ≥ L`: then
`a_{j(y)} = L a_{j(y)-1} ≤ R M a_{j(y)-1}`. -/
theorem sc_le_succ_of_dinf_le_pow (hRM : (S.L : ℝ) ≤ S.RM) {x y : Pt M}
    (h : dinf x y ≤ S.L ^ S.sc y) : S.sc y ≤ S.sc x + 1 := by
  by_contra hc
  refine hc (S.sc_le_succ_of_dinf_le_mul_pow_pred ?_)
  have hpow : (S.L : ℝ) ^ S.sc y = S.L * (S.L : ℝ) ^ (S.sc y - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h' : (dinf x y : ℝ) ≤ (S.L : ℝ) ^ S.sc y := by exact_mod_cast h
  rw [hpow] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right hRM (by positivity))

end Blocks.DomSeq

end CoreLean
