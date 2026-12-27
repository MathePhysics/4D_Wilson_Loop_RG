module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.Integral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CubicLattice

/-!
# The distance of a momentum to the lattice `2π ℤ^d` of the periods

The symbols of the one-loop analysis of the Balaban supplement are `2π`-periodic functions of the
momenta `q ∈ ℝ^d`, singular on the lattice `2π ℤ^d`, and their singularities are measured by the
distance `d(q)` from `q` to `2π ℤ^d`: a singular factor of degree `s` has norm at most
`C d(q)^{-s}`.

## Main definitions

* `CoreLean.WilsonLoop.momentumDist q`: the distance `d(q)` from `q` to the lattice
  `2π ℤ^ι = EuclideanSpace.cubicLattice ι π`, in the Euclidean norm.

## Main statements

* `CoreLean.WilsonLoop.momentumDist_of_mem_cube`: `d(q) = |q|` on the Brillouin zone
  `[-π, π]^ι = EuclideanSpace.cube ι π`, and every momentum has a translate there
  (`CoreLean.WilsonLoop.exists_add_mem_cube_momentumDist_eq`).
* `CoreLean.WilsonLoop.momentumDist_add_of_mem`, `CoreLean.WilsonLoop.momentumDist_neg`,
  `CoreLean.WilsonLoop.momentumDist_add_le`: `d` is periodic, even and subadditive;
  `CoreLean.WilsonLoop.lipschitzWith_momentumDist`: it is `1`-Lipschitz,
  `CoreLean.WilsonLoop.momentumDist_sub_norm_le`: `d(q) - |p| ≤ d(q + p)`.
* `CoreLean.WilsonLoop.momentumDist_pos_iff`: `d(q) > 0` iff `q ∉ 2π ℤ^ι`, that is, iff
  `q ≢ 0` modulo `2π` componentwise (`CoreLean.WilsonLoop.momentumDist_toLp_pos_iff`);
  `CoreLean.WilsonLoop.momentumDist_le`: `d(q) ≤ π √d`, so that
  `d(q)^{-b} ≤ (π √d)^{s - b} d(q)^{-s}` for `b ≤ s`
  (`CoreLean.WilsonLoop.rpow_neg_momentumDist_le_mul_rpow_neg`).
* `CoreLean.WilsonLoop.two_mul_pi_div_le_momentumDist`: a momentum `q ∈ (2π/N) ℤ^ι` of the torus
  of side `N` with `d(q) > 0` has `d(q) ≥ 2π/N`;
  `CoreLean.WilsonLoop.rpow_neg_momentumDist_le_of_sub_mem_cubeIco`: so that
  `d(q)^{-s} ≤ (1 + √d)^s d(x)^{-s}` on the cell `q + [-π/N, π/N)^ι` of `q`.
* `CoreLean.WilsonLoop.locallyIntegrable_rpow_neg_momentumDist`,
  `CoreLean.WilsonLoop.locallyIntegrable_rpow_neg_momentumDist_add`: `d(q)^{-s}` and
  `d(q + p)^{-s}` are locally integrable for `s < d`, as `|q|^{-s}` is
  (`MeasureTheory.locallyIntegrable_rpow_neg_norm`), and so are the sums
  `Σ_k d(q + a_k)^{-s}` (`CoreLean.WilsonLoop.locallyIntegrable_sum_rpow_neg_momentumDist_add`).
* `CoreLean.WilsonLoop.setIntegral_cube_comp_momentumDist_add`: for every function `φ`,
  `∫_{[-π, π]^ι} φ(d(q + p)) dq = ∫_{[-π, π]^ι} φ(|q|) dq`, with the corresponding statements for
  the integrability (`integrableOn_cube_comp_momentumDist_add_iff`) and for the points with
  `d(q + p) > 0` (`ae_restrict_cube_momentumDist_add_pos`, and `ae_momentumDist_add_pos` on the
  whole space); `CoreLean.WilsonLoop.ae_momentumDist_add_zsmul_pos`: almost every `q` is off the
  points `-kp`, `k ∈ K`, and `CoreLean.WilsonLoop.eventually_forall_momentumDist_pos`: the points
  off finitely many continuously moving singular points form an open set.

## References

* Balaban supplement, "Bloch norms" before `lem:second-order-vanishing`: "`d(q)` is the distance
  from `q` to `2π ℤ⁴`"; proof of `lem:one-loop-lipschitz`: "on `[-π, π]⁴`, `d(q) = |q|`", and
  "by periodicity the integral of `d(q + p)^{-s}` over a set on which `d(q + p) < ϱ` is at most
  the same".
-/

@[expose] public section

open Set Metric MeasureTheory EuclideanSpace
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι]

/-- **The distance `d(q)` from the momentum `q` to the lattice `2π ℤ^ι`** of the periods, in the
Euclidean norm (Balaban supplement, "Bloch norms" before `lem:second-order-vanishing`). -/
def momentumDist (q : EuclideanSpace ℝ ι) : ℝ :=
  infDist q (cubicLattice ι π : Set (EuclideanSpace ℝ ι))

theorem momentumDist_nonneg (q : EuclideanSpace ℝ ι) : 0 ≤ momentumDist q := infDist_nonneg

/-- `d` is periodic under the lattice `2π ℤ^ι`. -/
theorem momentumDist_add_of_mem {g : EuclideanSpace ℝ ι} (hg : g ∈ cubicLattice ι π)
    (q : EuclideanSpace ℝ ι) : momentumDist (g + q) = momentumDist q :=
  (cubicLattice ι π).infDist_add_left_of_mem hg q

/-- **On the Brillouin zone `[-π, π]^ι` the distance to the lattice is the norm**, `d(q) = |q|`
(Balaban supplement, proof of `lem:one-loop-lipschitz`). -/
theorem momentumDist_of_mem_cube {q : EuclideanSpace ℝ ι} (hq : q ∈ cube ι π) :
    momentumDist q = ‖q‖ :=
  infDist_cubicLattice_of_mem_cube hq

/-- **Every momentum has a translate in the Brillouin zone at which `d` is the norm**: there is
`g ∈ 2π ℤ^ι` with `g + q ∈ [-π, π]^ι`, and then `d(q) = |g + q|`. -/
theorem exists_add_mem_cube_momentumDist_eq (q : EuclideanSpace ℝ ι) :
    ∃ g ∈ cubicLattice ι π, g + q ∈ cube ι π ∧ momentumDist q = ‖g + q‖ := by
  obtain ⟨g, hg, hgq⟩ := exists_add_mem_cubeIco Real.pi_pos q
  exact ⟨g, hg, cubeIco_subset_cube hgq, by
    rw [← momentumDist_add_of_mem hg, momentumDist_of_mem_cube (cubeIco_subset_cube hgq)]⟩

/-- `d(q) ≤ |q|`, since `0` is a point of the lattice. -/
theorem momentumDist_le_norm (q : EuclideanSpace ℝ ι) : momentumDist q ≤ ‖q‖ := by
  simpa [momentumDist] using infDist_le_dist_of_mem (x := q) (zero_mem (cubicLattice ι π))

@[simp]
theorem momentumDist_zero : momentumDist (0 : EuclideanSpace ℝ ι) = 0 :=
  le_antisymm ((momentumDist_le_norm 0).trans_eq norm_zero) (momentumDist_nonneg 0)

/-- **An isometry which preserves the lattice `2π ℤ^ι` preserves the distance `d` to it**:
`d(e x) = d(x)` if `e x ∈ 2π ℤ^ι ↔ x ∈ 2π ℤ^ι` for all `x`. -/
theorem momentumDist_map_of_mem_cubicLattice_iff
    (e : EuclideanSpace ℝ ι ≃ᵢ EuclideanSpace ℝ ι)
    (he : ∀ x, e x ∈ cubicLattice ι π ↔ x ∈ cubicLattice ι π) (x : EuclideanSpace ℝ ι) :
    momentumDist (e x) = momentumDist x := by
  have himage : e '' (cubicLattice ι π : Set (EuclideanSpace ℝ ι)) = cubicLattice ι π := by
    ext y
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ (he z).2 hz, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    exact (he _).1 (by simpa using hy)
  rw [momentumDist, momentumDist]
  conv_lhs => rw [← himage]
  exact infDist_image e.isometry

/-- `d` is even: `d(-q) = d(q)`. -/
@[simp]
theorem momentumDist_neg (q : EuclideanSpace ℝ ι) : momentumDist (-q) = momentumDist q :=
  momentumDist_map_of_mem_cubicLattice_iff (IsometryEquiv.neg (EuclideanSpace ℝ ι))
    (fun _ ↦ neg_mem_iff) q

/-- `d` is subadditive: `d(q + p) ≤ d(q) + d(p)`. -/
theorem momentumDist_add_le (q p : EuclideanSpace ℝ ι) :
    momentumDist (q + p) ≤ momentumDist q + momentumDist p :=
  (cubicLattice ι π).infDist_add_le q p

/-- `d(q) > 0` iff `q` is not a point of the lattice `2π ℤ^ι`. -/
theorem momentumDist_pos_iff {q : EuclideanSpace ℝ ι} :
    0 < momentumDist q ↔ q ∉ cubicLattice ι π :=
  (isClosed_cubicLattice.notMem_iff_infDist_pos ⟨0, zero_mem _⟩).symm

/-- **`d(p) > 0` iff `p ≢ 0` modulo `2π`**, for a momentum given by its coordinates, read
componentwise as angles. -/
theorem momentumDist_toLp_pos_iff {p : ι → ℝ} :
    0 < momentumDist (WithLp.toLp 2 p) ↔ (fun i ↦ (p i : Real.Angle)) ≠ 0 := by
  rw [momentumDist_pos_iff, not_iff_not, mem_cubicLattice, funext_iff]
  simp only [Pi.zero_apply, Real.Angle.coe_eq_zero_iff, zsmul_eq_mul]

/-- `d(q) ≤ π √d`: every momentum lies within `π √d` of the lattice `2π ℤ^ι`. -/
theorem momentumDist_le (q : EuclideanSpace ℝ ι) :
    momentumDist q ≤ π * √(Fintype.card ι) :=
  infDist_cubicLattice_le Real.pi_pos q

/-- **Raising the degree of a singularity**: `d(q)^{-b} ≤ (π √d)^{s - b} d(q)^{-s}` for `b ≤ s`,
as `d(q) ≤ π √d`. -/
theorem rpow_neg_momentumDist_le_mul_rpow_neg {q : EuclideanSpace ℝ ι} (hq : 0 < momentumDist q)
    {b s : ℝ} (hbs : b ≤ s) :
    momentumDist q ^ (-b) ≤ (π * √(Fintype.card ι)) ^ (s - b) * momentumDist q ^ (-s) := by
  rw [show -b = (s - b) + -s by ring, Real.rpow_add hq]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (momentumDist_nonneg _)
    (momentumDist_le _) (sub_nonneg.2 hbs)) (Real.rpow_nonneg hq.le _)

/-- **`d` is `1`-Lipschitz.** -/
theorem lipschitzWith_momentumDist : LipschitzWith 1 (momentumDist (ι := ι)) :=
  lipschitz_infDist_pt _

/-- `d(q) - |p| ≤ d(q + p)`, as `d` is `1`-Lipschitz. -/
theorem momentumDist_sub_norm_le (q p : EuclideanSpace ℝ ι) :
    momentumDist q - ‖p‖ ≤ momentumDist (q + p) := by
  have h := lipschitzWith_momentumDist.dist_le_mul q (q + p)
  rw [NNReal.coe_one, one_mul, dist_self_add_right, Real.dist_eq] at h
  linarith [le_abs_self (momentumDist q - momentumDist (q + p))]

theorem continuous_momentumDist : Continuous (momentumDist (ι := ι)) :=
  lipschitzWith_momentumDist.continuous

/-- **Integrals over the Brillouin zone of functions of `d(q + p)`**: for every function `φ`,
`∫_{[-π, π]^ι} φ(d(q + p)) dq = ∫_{[-π, π]^ι} φ(|q|) dq`, by the periodicity of `d` and
`d(q) = |q|` on the Brillouin zone (Balaban supplement, proof of `lem:one-loop-lipschitz`). -/
theorem setIntegral_cube_comp_momentumDist_add {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : ℝ → F) (p : EuclideanSpace ℝ ι) :
    ∫ q in cube ι π, φ (momentumDist (q + p)) = ∫ q in cube ι π, φ ‖q‖ := by
  rw [setIntegral_cube_comp_add Real.pi_pos (f := fun q ↦ φ (momentumDist q))
    (fun g hg q ↦ by rw [momentumDist_add_of_mem hg]) p]
  exact setIntegral_congr_fun measurableSet_cube fun q hq ↦ by
    rw [momentumDist_of_mem_cube hq]

/-- `q ↦ φ(d(q + p))` is integrable on the Brillouin zone iff `q ↦ φ(|q|)` is. -/
theorem integrableOn_cube_comp_momentumDist_add_iff {F : Type*} [NormedAddCommGroup F]
    (φ : ℝ → F) (p : EuclideanSpace ℝ ι) :
    IntegrableOn (fun q ↦ φ (momentumDist (q + p))) (cube ι π) ↔
      IntegrableOn (fun q : EuclideanSpace ℝ ι ↦ φ ‖q‖) (cube ι π) := by
  rw [integrableOn_cube_comp_add_iff Real.pi_pos (f := fun q ↦ φ (momentumDist q))
    (fun g hg q ↦ by rw [momentumDist_add_of_mem hg]) p]
  exact integrableOn_congr_fun (fun q hq ↦ by rw [momentumDist_of_mem_cube hq])
    measurableSet_cube

/-- A momentum with `d(p) > 0` exists only in positive dimension. -/
theorem nonempty_of_momentumDist_pos {p : EuclideanSpace ℝ ι} (hp : 0 < momentumDist p) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [Subsingleton.elim p 0, momentumDist_zero] at hp
  exact lt_irrefl _ hp

/-- For almost every `q`, `q + p` is not a point of the lattice: `d(q + p) > 0`. -/
theorem ae_momentumDist_add_pos [Nonempty ι] (p : EuclideanSpace ℝ ι) :
    ∀ᵐ q, 0 < momentumDist (q + p) := by
  have hc : ((· - p) '' (cubicLattice ι π : Set (EuclideanSpace ℝ ι))).Countable :=
    (countable_coe_iff.1 (countable_cubicLattice (ι := ι) (a := π))).image _
  rw [ae_iff]
  refine measure_mono_null (fun q hq ↦ ?_) (hc.measure_zero volume)
  exact ⟨q + p, not_not.1 fun h ↦ hq (momentumDist_pos_iff.2 h), add_sub_cancel_right q p⟩

/-- For almost every `q` of the Brillouin zone, `q + p` is not a point of the lattice:
`d(q + p) > 0`. -/
theorem ae_restrict_cube_momentumDist_add_pos [Nonempty ι] (p : EuclideanSpace ℝ ι) :
    ∀ᵐ q ∂volume.restrict (cube ι π), 0 < momentumDist (q + p) :=
  ae_restrict_of_ae (ae_momentumDist_add_pos p)

/-- For almost every `q`, `q` is off the points `-kp`, `k ∈ K`, modulo `2π`. -/
theorem ae_momentumDist_add_zsmul_pos [Nonempty ι] (K : Finset ℤ) (p : EuclideanSpace ℝ ι) :
    ∀ᵐ q, ∀ k ∈ K, 0 < momentumDist (q + k • p) :=
  (Filter.eventually_all_finset K).2 fun k _ ↦ ae_momentumDist_add_pos (k • p)

/-- The points at which `d(f_k(x)) > 0` for all `k ∈ K`, with `f_k` continuous at `x₀`, form a
neighbourhood of `x₀` if `x₀` is one of them. -/
theorem eventually_forall_momentumDist_pos {X : Type*} [TopologicalSpace X] {κ : Type*}
    (K : Finset κ) {f : κ → X → EuclideanSpace ℝ ι} {x₀ : X}
    (hf : ∀ k ∈ K, ContinuousAt (f k) x₀) (hx₀ : ∀ k ∈ K, 0 < momentumDist (f k x₀)) :
    ∀ᶠ x in nhds x₀, ∀ k ∈ K, 0 < momentumDist (f k x) :=
  (Filter.eventually_all_finset K).2 fun k hk ↦
    (continuous_momentumDist.continuousAt.comp (hf k hk)).eventually (lt_mem_nhds (hx₀ k hk))

/-- **A momentum of the torus of side `N` off the lattice `2π ℤ^ι` is at distance at least `2π/N`
from it**: `d(q) ≥ 2π/N` for `q ∈ (2π/N) ℤ^ι` with `d(q) > 0`. -/
theorem two_mul_pi_div_le_momentumDist {N : ℕ} {q : EuclideanSpace ℝ ι}
    (hq : q ∈ cubicLattice ι (π / N)) (hq₀ : 0 < momentumDist q) : 2 * π / N ≤ momentumDist q := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using hq₀.le
  have : NeZero N := ⟨hN⟩
  have h := two_mul_abs_le_infDist_of_mem_cubicLattice (cubicLattice_le_cubicLattice_div_natCast N)
    hq (momentumDist_pos_iff.1 hq₀)
  rwa [abs_of_nonneg (by positivity), ← mul_div_assoc] at h

/-- **`q ↦ d(q + p)^{-s}` is locally integrable** for `s < d`: it is periodic, and on the
Brillouin zone it is integrable as `|q|^{-s}` is. -/
theorem locallyIntegrable_rpow_neg_momentumDist_add {s : ℝ} (hs : s < Fintype.card ι)
    (p : EuclideanSpace ℝ ι) : LocallyIntegrable fun q ↦ momentumDist (q + p) ^ (-s) :=
  locallyIntegrable_of_periodic Real.pi_pos
    (fun g hg q ↦ by rw [add_assoc, momentumDist_add_of_mem hg])
    ((integrableOn_cube_comp_momentumDist_add_iff (fun r : ℝ ↦ r ^ (-s)) p).2
      ((locallyIntegrable_rpow_neg_norm (by simpa using hs)).integrableOn_isCompact
        isCompact_cube))

/-- **`q ↦ d(q)^{-s}` is locally integrable** for `s < d`. -/
theorem locallyIntegrable_rpow_neg_momentumDist {s : ℝ} (hs : s < Fintype.card ι) :
    LocallyIntegrable fun q : EuclideanSpace ℝ ι ↦ momentumDist q ^ (-s) := by
  simpa using locallyIntegrable_rpow_neg_momentumDist_add hs 0

/-- **Singularities of degree `s < d` at finitely many points**:
`q ↦ Σ_{k ∈ K} d(q + a_k)^{-s}` is locally integrable, the dominating function of the one-loop
integrands. -/
theorem locallyIntegrable_sum_rpow_neg_momentumDist_add {s : ℝ} (hs : s < Fintype.card ι)
    {κ : Type*} (K : Finset κ) (a : κ → EuclideanSpace ℝ ι) :
    LocallyIntegrable fun q ↦ ∑ k ∈ K, momentumDist (q + a k) ^ (-s) :=
  locallyIntegrable_finsetSum K fun k _ ↦ locallyIntegrable_rpow_neg_momentumDist_add hs (a k)

/-- **A bound on `d^{-s}` at a point of the lattice `(2π/N) ℤ^ι` by `d^{-s}` in its cell**: if
`g ∈ (2π/N) ℤ^ι` has `d(g) > 0` and `x - g ∈ [-π/N, π/N)^ι`, then
`d(g)^{-s} ≤ (1 + √d)^s d(x)^{-s}` for `s ≥ 0`, as `d(x) ≤ d(g) + (π/N) √d` and
`d(g) ≥ 2π/N`. -/
theorem rpow_neg_momentumDist_le_of_sub_mem_cubeIco {N : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {x g : EuclideanSpace ℝ ι} (hg : g ∈ cubicLattice ι (π / N)) (hg₀ : 0 < momentumDist g)
    (hx₀ : 0 < momentumDist x) (hx : x - g ∈ cubeIco ι (π / N)) :
    momentumDist g ^ (-s) ≤ (1 + √(Fintype.card ι)) ^ s * momentumDist x ^ (-s) := by
  set K := 1 + √(Fintype.card ι : ℝ)
  have hK : 0 < K := by positivity
  have h₁ : 2 * (π / N) ≤ momentumDist g := by
    rw [← mul_div_assoc]; exact two_mul_pi_div_le_momentumDist hg hg₀
  have h₂ : ‖x - g‖ ≤ π / N * √(Fintype.card ι) :=
    mem_closedBall_zero_iff.1 (cube_subset_closedBall (cubeIco_subset_cube hx))
  have h₃ : momentumDist x ≤ momentumDist g + ‖x - g‖ := by
    have := momentumDist_sub_norm_le x (g - x)
    rw [add_sub_cancel, norm_sub_rev] at this
    linarith
  have h₄ : momentumDist x ≤ K * momentumDist g := by
    have := mul_le_mul_of_nonneg_right (by linarith : π / N ≤ momentumDist g)
      (Real.sqrt_nonneg (Fintype.card ι : ℝ))
    nlinarith
  calc momentumDist g ^ (-s) = K ^ s * (K * momentumDist g) ^ (-s) := by
        rw [Real.mul_rpow hK.le hg₀.le, Real.rpow_neg hK.le, ← mul_assoc,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hK s).ne', one_mul]
    _ ≤ K ^ s * momentumDist x ^ (-s) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx₀ h₄ (neg_nonpos.2 hs))
          (Real.rpow_nonneg hK.le s)

end CoreLean.WilsonLoop
