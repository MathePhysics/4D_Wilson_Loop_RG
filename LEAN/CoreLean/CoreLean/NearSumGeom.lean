module

public import CoreLean.NearFunctionBnd
public import CoreLean.DomainSum

@[expose] public section

/-! # The geometry of the sums `eq:near-cancellation-sum` for the near function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`(b): "a domain `X` has … `diam X ⩽ M(2d_j(X) + 4)`, by
`eq:cube-count` … the sum over the cubes `□'` of `π_j`, of the side `M`"; with the points of the graph of FINDINGS F589.

For a point `x` of `Q`, the nearest integer point `y` is within `1` (`round_near`). The distance of `x` from a set is at
least its distance from one point of the set minus the diameter (`infDist_ge_sub_diam`). The points of a domain
`X ∈ 𝐃_j` in `□^{∼2}` have the diameter at most `7M(d_j(X) + 2)` (`diam_npt_domain`). For a site `p` of `T^{(j)}` near
`y_□` (within `7Ra_j`), the sum over the sites `z` of `T^{(j)}` within `7Ra_j` of `y_□` of `e^{−c|npt(p) − npt(z)|}` is at most `(2/(1 − e^{−c/4}))⁴`
(`npt_lattice_sum`, from `lattice_exp_sum`, since the Euclidean distance of the points is at least the distance on the
torus in the units of `a_j`).
* `round_near`, `infDist_ge_sub_diam`, `diam_npt_le`, `diam_npt_domain`, `npt_lattice_sum`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational PairConcrete StepCubes RetainedNear
  RetainedGauge MultiscaleAverages BlockFormDirichlet.LayerBump

variable {S : SeqDom} {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}

/-- **The nearest integer point.** -/
lemma round_near {x : P} {R : ℝ} (hx : x ∈ RetainedNear.cube nq (4 * R)) :
    ∃ y : Fin 4 → ℤ, dist x (lpt y) ≤ 1 ∧ ∀ ν, |(y ν : ℝ) - 1 / 2| ≤ 4 * R + 1 / 2 := by
  refine ⟨fun ν => round (x ν), ?_, fun ν => ?_⟩
  · refine (dist_le_two_mul (m := 1 / 2) fun ν => ?_).trans (by norm_num)
    rw [lpt_apply]
    exact abs_sub_round (x ν)
  · have h1 := abs_sub_round (x ν)
    have h2 : |x ν - 1 / 2| ≤ 4 * R := by simpa [nq_apply] using hx ν
    have := abs_sub_le ((round (x ν) : ℤ) : ℝ) (x ν) (1 / 2)
    rw [abs_sub_comm] at h1
    linarith

/-- The distance from a set is at least the distance from a point of it minus the diameter. -/
lemma infDist_ge_sub_diam {a z : P} {A : Set P} (hz : z ∈ A) (hA : Bornology.IsBounded A) :
    dist a z - diam A ≤ infDist a A :=
  (le_infDist ⟨z, hz⟩).2 fun w hw => by
    have h1 := dist_triangle a w z
    have h2 := dist_le_diam_of_mem hA hw hz
    linarith

/-- A coordinate difference is at most the Euclidean distance. -/
lemma abs_coord_le_dist (a b : P) (ν : Fin 4) : |a ν - b ν| ≤ dist a b := by
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun i => dist (a i) (b i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ ν)
  simpa [Real.dist_eq, sq_abs] using this

/-- The cubes are bounded. -/
lemma cube_bounded (r : ℝ) : Bornology.IsBounded (RetainedNear.cube nq r) := by
  refine (Metric.isBounded_closedBall (x := nq) (r := 2 * |r|)).subset fun p hp => ?_
  rw [Metric.mem_closedBall]
  exact dist_le_two_mul fun ν => (hp ν).trans (le_abs_self r)

/-- **The diameter of the points of a set near `y_□`.** -/
lemma diam_npt_le (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) {X : Set (Tor (ellT S.L S.mT))}
    (hX : ∀ p ∈ X, ‖p - cornerPt S n k‖ ≤ 7 / 2 * ngR S n j * sp S.L S.k j) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ w ∈ X, ∀ w' ∈ X, dist w w' ≤ D) : diam (npt S n k j '' X) ≤ 7 * (D / sp S.L S.k j) := by
  have ha := sp_pos' (S := S) j
  refine diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
  refine (dist_npt_le k hℓ (hX w' hw')).trans ?_
  gcongr
  exact hD w hw w' hw'

/-- **The diameter of the points of a domain in `□^{∼2}` is at most `7M(d_j(X) + 2)`.** -/
lemma diam_npt_domain (hn : n ≤ S.k) (hjn : j ≤ n) (hj : j ≤ S.k)
    (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) {X : Set (Tor (ellT S.L S.mT))}
    (hXl : IsLocDomain S j X) (hX2 : X ⊆ cube2 S n k) :
    diam (npt S n k j '' X) ≤ 7 * ((S.L : ℝ) ^ S.mM * (linearSize S j X + 2)) := by
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  have hc2 : cube2 S n k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hn k 2
  have hX : ∀ p ∈ X, ‖p - cornerPt S n k‖ ≤ 7 / 2 * ngR S n j * sp S.L S.k j := fun p hp => by
    have h := hX2 hp
    rw [hc2, mem_cell] at h
    push_cast at h
    rw [stepSide_eq_ngR S hjn] at h
    nlinarith
  have hd0 : 0 ≤ linearSize S j X := by
    rw [linearSize_eq_size S hj]; exact size_nonneg (gridSide_pos S S.mM j) _
  have hg : gridSide S (S.L ^ S.mM) j = (S.L : ℝ) ^ S.mM * sp S.L S.k j := by unfold gridSide; push_cast; ring
  refine (diam_npt_le k hℓ hX (D := gridSide S (S.L ^ S.mM) j * (linearSize S j X + 2)) (by rw [hg]; positivity)
    fun w hw w' hw' => dist_le_linearSize S hj hXl hw hw').trans (le_of_eq ?_)
  rw [hg]; field_simp

/-- The distance on the torus is at most `a_j` times the distance of the points within `7Ra_j` of `y_□`. -/
lemma norm_sub_le_npt (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) {p z : Tor (ellT S.L S.mT)}
    (hp7 : ‖p - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j)
    (hz7 : ‖z - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j) :
    ‖z - p‖ ≤ sp S.L S.k j * dist (npt S n k j p) (npt S n k j z) := by
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  have hnp : npt S n k j p = WithLp.toLp 2 (ncoord S n k j p) := by
    unfold npt; rw [ite_eq_left_of_eq_true _ _ (eq_true hp7)]
  have hnz : npt S n k j z = WithLp.toLp 2 (ncoord S n k j z) := by
    unfold npt; rw [ite_eq_left_of_eq_true _ _ (eq_true hz7)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
  rw [← ncoord_sub_abs k hℓ hz7 hp7 ν, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  have := abs_coord_le_dist (npt S n k j p) (npt S n k j z) ν
  rw [abs_sub_comm]
  rw [hnp, hnz] at this ⊢
  exact this

/-- **The sum over the sites near `y_□` of `e^{−c|npt(p) − npt(z)|}`.** -/
lemma npt_lattice_sum (hj : j ≤ S.k) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    {p : Tor (ellT S.L S.mT)} (hpT : p ∈ S.TL j) (hp : ‖p - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j)
    (F : Finset (Tor (ellT S.L S.mT))) (hFT : ∀ z ∈ F, z ∈ S.TL j)
    (hF : ∀ z ∈ F, ‖z - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j) {c : ℝ} (hc : 0 < c) :
    ∑ z ∈ F, Real.exp (-(c * dist (npt S n k j p) (npt S n k j z))) ≤ (2 / (1 - Real.exp (-(c / 4)))) ^ 4 := by
  classical
  have ha := sp_pos' (S := S) j
  -- each term is at most the term of the lattice sum
  have hterm : ∀ z ∈ F, Real.exp (-(c * dist (npt S n k j p) (npt S n k j z))) ≤
      Real.exp (-(c * (dist (levelPoint S j (crd S j z)) p / sp S.L S.k j))) := fun z hz => by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc.le))
    rw [levelPoint_crd S hj (hFT z hz), dist_eq_norm, div_le_iff₀ ha, mul_comm]
    exact norm_sub_le_npt k hℓ hp (hF z hz)
  refine (Finset.sum_le_sum hterm).trans ?_
  have hinj : Set.InjOn (crd S j) (F : Set (Tor (ellT S.L S.mT))) := fun z hz z' hz' h => by
    have := congrArg (levelPoint S j) h
    rwa [levelPoint_crd S hj (hFT z hz), levelPoint_crd S hj (hFT z' hz')] at this
  rw [← Finset.sum_image (f := fun y => Real.exp (-(c * (dist (levelPoint S j y) p / sp S.L S.k j)))) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le).trans ?_
  exact lattice_exp_sum S hj hpT hc

end RetainedSmallField
end CoreLean

end
