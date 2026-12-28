module

public import CoreLean.WalkProductDist
public import CoreLean.NearGraphCoord

@[expose] public section

/-! # The distances of the points of the graph

FINDINGS F589 (the repair of the proof of `lem:near-function`): the distance of the points of an edge from a set is at
most a fixed multiple of the distance on the torus in the units of `a_j`.

For a point `p` of the torus within `(7/2)Ra_j` of `y_□` and every point `w`, `|npt(w) − npt(p)| ⩽ 7|w − p|/a_j`
(`dist_npt_le`): if `w` is within `7Ra_j` of `y_□`, both points are their coordinates, whose differences are the
differences on the torus (`ncoord_sub_abs`), and the Euclidean distance is at most twice the largest coordinate
difference (`dist_le_two_mul`); otherwise `npt(w) = p_∞` is within `23R` of `npt(p)` and `|w − p| > (7/2)Ra_j`.
* `dist_le_two_mul`, `ncoord_sub_abs`, `dist_npt_le`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom StepCubes RetainedNear

/-- The Euclidean distance is at most twice the largest coordinate difference. -/
lemma dist_le_two_mul {p p' : P} {m : ℝ} (h : ∀ ν, |p ν - p' ν| ≤ m) : dist p p' ≤ 2 * m := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.dist_eq]
  rw [show 2 * m = Real.sqrt ((2 * m) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ ν, dist (p ν) (p' ν) ^ 2 ≤ ∑ _ν : Fin 4, m ^ 2 := Finset.sum_le_sum fun ν _ => by
        rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (h ν) 2
    _ = (2 * m) ^ 2 := by simp; ring

variable {S : SeqDom} {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}

/-- **Near `y_□` the differences of the coordinates are those of the torus.** -/
lemma ncoord_sub_abs (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) {w p : Tor (ellT S.L S.mT)}
    (hw : ‖w - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j)
    (hp : ‖p - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j) (ν : Fin 4) :
    |ncoord S n k j w ν - ncoord S n k j p ν| * sp S.L S.k j = ‖(w - p) ν‖ := by
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  have hℓ0 : (0 : ℝ) < ellT S.L S.mT := Fact.out
  have hw' := abs_ncoord k hℓ hw ν
  have hp' := abs_ncoord k hℓ hp ν
  have hwν : ‖(w - cornerPt S n k) ν‖ ≤ 7 * ngR S n j * sp S.L S.k j := (norm_le_pi_norm _ ν).trans hw
  have hpν : ‖(p - cornerPt S n k) ν‖ ≤ 7 * ngR S n j * sp S.L S.k j := (norm_le_pi_norm _ ν).trans hp
  -- the class of the difference of the representatives
  have hc : (w - p) ν = ((sp S.L S.k j * (ncoord S n k j w ν - ncoord S n k j p ν) : ℝ) :
      AddCircle (ellT S.L S.mT)) := by
    rw [Pi.sub_apply, coe_ncoord n k j w ν, coe_ncoord n k j p ν, mul_sub, AddCircle.coe_sub]
    abel
  have hbd : |sp S.L S.k j * (ncoord S n k j w ν - ncoord S n k j p ν)| ≤ |ellT S.L S.mT| / 2 := by
    rw [abs_mul, abs_of_pos ha, abs_of_pos hℓ0]
    have : |ncoord S n k j w ν - ncoord S n k j p ν| ≤
        |ncoord S n k j w ν - 1 / 2| + |ncoord S n k j p ν - 1 / 2| := by
      have := abs_sub_le (ncoord S n k j w ν) (1 / 2) (ncoord S n k j p ν)
      rwa [abs_sub_comm (1 / 2 : ℝ)] at this
    have h1 : |ncoord S n k j w ν - 1 / 2| * sp S.L S.k j ≤ 7 * ngR S n j * sp S.L S.k j := by rw [hw']; exact hwν
    have h2 : |ncoord S n k j p ν - 1 / 2| * sp S.L S.k j ≤ 7 * ngR S n j * sp S.L S.k j := by rw [hp']; exact hpν
    nlinarith
  rw [hc, (AddCircle.norm_coe_eq_abs_iff (p := ellT S.L S.mT) hℓ0.ne').2 hbd, abs_mul, abs_of_pos ha, mul_comm]

/-- **`|npt(w) − npt(p)| ⩽ 7|w − p|/a_j`** for `p` within `(7/2)Ra_j` of `y_□`. -/
lemma dist_npt_le (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) {w p : Tor (ellT S.L S.mT)}
    (hp : ‖p - cornerPt S n k‖ ≤ 7 / 2 * ngR S n j * sp S.L S.k j) :
    dist (npt S n k j w) (npt S n k j p) ≤ 7 * (dist w p / sp S.L S.k j) := by
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  have hp7 : ‖p - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j := hp.trans (by nlinarith)
  have hnp : npt S n k j p = WithLp.toLp 2 (ncoord S n k j p) := by unfold npt; rw [ite_eq_left_of_eq_true _ _ (eq_true hp7)]
  by_cases hw : ‖w - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j
  · have hnw : npt S n k j w = WithLp.toLp 2 (ncoord S n k j w) := by unfold npt; rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
    rw [hnw, hnp]
    refine (dist_le_two_mul (m := dist w p / sp S.L S.k j) fun ν => ?_).trans (by
      have : 0 ≤ dist w p / sp S.L S.k j := by positivity
      linarith)
    show |ncoord S n k j w ν - ncoord S n k j p ν| ≤ dist w p / sp S.L S.k j
    rw [le_div_iff₀ ha, ncoord_sub_abs k hℓ hw hp7 ν, dist_eq_norm]
    exact norm_le_pi_norm _ ν
  · have hnw : npt S n k j w = npinf S n j := by unfold npt; rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
    push Not at hw
    rw [hnw, hnp]
    -- the far point is within `23R` of the point of `p`
    have h1 : dist (npinf S n j) (WithLp.toLp 2 (ncoord S n k j p)) ≤ 2 * (23 / 2 * ngR S n j) := by
      refine dist_le_two_mul fun ν => ?_
      have e := abs_ncoord k hℓ hp7 ν
      have hpν : ‖(p - cornerPt S n k) ν‖ ≤ 7 / 2 * ngR S n j * sp S.L S.k j := (norm_le_pi_norm _ ν).trans hp
      have hc : |ncoord S n k j p ν - 1 / 2| ≤ 7 / 2 * ngR S n j := by
        have : |ncoord S n k j p ν - 1 / 2| * sp S.L S.k j ≤ 7 / 2 * ngR S n j * sp S.L S.k j := by
          rw [e]; exact hpν
        exact le_of_mul_le_mul_right this ha
      show |(if ν = 0 then 1 / 2 + 8 * ngR S n j else 1 / 2) - ncoord S n k j p ν| ≤ 23 / 2 * ngR S n j
      have := abs_sub_le ((if ν = 0 then 1 / 2 + 8 * ngR S n j else 1 / 2)) (1 / 2) (ncoord S n k j p ν)
      have h8 : |(if ν = 0 then 1 / 2 + 8 * ngR S n j else 1 / 2) - 1 / 2| ≤ 8 * ngR S n j := by
        split_ifs
        · rw [add_sub_cancel_left, abs_of_nonneg (by linarith)]
        · simp; linarith
      rw [abs_sub_comm (1 / 2 : ℝ)] at this
      linarith
    -- and `w` is far from `p`
    have h2 : 7 / 2 * ngR S n j * sp S.L S.k j ≤ dist w p := by
      rw [dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub w p (cornerPt S n k)
      nlinarith
    have h3 : 7 / 2 * ngR S n j ≤ dist w p / sp S.L S.k j := by rw [le_div_iff₀ ha]; linarith
    linarith

end RetainedSmallField
end CoreLean

end
