module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Round
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Order.Ring.Cone

/-!
# The cubic lattice `2a ℤ^ι` of a Euclidean space — its cube, the distance to it

For `a : ℝ` the cubic lattice `2a ℤ^ι` of `EuclideanSpace ℝ ι` has the centred cube
`[-a, a]^ι` as a fundamental domain.  With `a = π` these are the lattice `2π ℤ^d` of the periods
of the momenta of a lattice theory and its Brillouin zone `[-π, π]^d`, and
`d(q) = Metric.infDist q (2π ℤ^d)` is the distance of the Balaban supplement which measures the
singularities of the symbols.

## Main definitions

* `EuclideanSpace.cubicLattice ι a`: the lattice `2a ℤ^ι`, an additive subgroup.
* `EuclideanSpace.cubicLatticeBasis ι ha`: the basis `(2a e_i)_i` for `a ≠ 0`, whose `ℤ`-span is
  the lattice (`EuclideanSpace.cubicLattice_eq_span`), which connects it to Mathlib's `ZSpan`
  and `IsZLattice`.
* `EuclideanSpace.cube ι a`: the closed cube `[-a, a]^ι`; `EuclideanSpace.cubeIco ι a`: the
  half-open cube `[-a, a)^ι`.

## Main statements

* `AddSubgroup.infDist_add_left_of_mem`, `AddSubgroup.infDist_add_le`: the distance to a subgroup
  is invariant under its translations and subadditive.
* `EuclideanSpace.discreteTopology_cubicLattice`, `EuclideanSpace.isClosed_cubicLattice`: the
  lattice is discrete and closed.
* `EuclideanSpace.infDist_cubicLattice_of_mem_cube`: on the cube the distance to the lattice is
  the norm, `d(q) = |q|`; `EuclideanSpace.infDist_cubicLattice_le`: it is at most `a √(#ι)`
  everywhere.
* `EuclideanSpace.cube_subset_closedBall`, `EuclideanSpace.closedBall_subset_cube`: the cube lies
  between the balls of radii `a` and `a √(#ι)`; `EuclideanSpace.lt_norm_of_notMem_cube`: a point
  outside it has norm `> a`;
  `EuclideanSpace.isCompact_cube`, `EuclideanSpace.volume_cube`: it is compact, of volume
  `(2a)^#ι`; `EuclideanSpace.interior_cube`, `EuclideanSpace.volume_frontier_cube`: its interior
  is the open cube and its boundary is a null set.
* `EuclideanSpace.eq_zero_of_mem_cube_of_mem_cubicLattice`: for `a > 0` the only point of the
  lattice in the cube is `0`.
* `EuclideanSpace.two_mul_abs_le_norm_of_mem_cubicLattice`,
  `EuclideanSpace.two_mul_abs_le_infDist_of_mem_cubicLattice`: the nonzero points of the lattice
  have norm at least `2|a|`, and a point of the lattice off a subgroup `L` of it is at distance at
  least `2|a|` from `L`; `EuclideanSpace.cubicLattice_natCast_mul_le`: `2na ℤ^ι ⊆ 2a ℤ^ι`, and
  `EuclideanSpace.cubicLattice_le_cubicLattice_div_natCast`: `2a ℤ^ι ⊆ (2a/n) ℤ^ι`;
  `EuclideanSpace.dense_iUnion_cubicLattice_div`: the union of the lattices `(2a/n) ℤ^ι` is dense.
* `EuclideanSpace.isAddFundamentalDomain_cubeIco`: the half-open cube is a fundamental domain
  of the lattice, a translate of Mathlib's `ZSpan.fundamentalDomain`
  (`EuclideanSpace.cubeIco_eq_vadd_fundamentalDomain`), and `EuclideanSpace.cubeIco_ae_eq_cube`:
  it is the closed cube up to a null set; `EuclideanSpace.existsUnique_add_mem_cubeIco`: every
  point has a unique translate by the lattice in it, so its translates by the points of the
  lattice cover the space (`EuclideanSpace.exists_add_mem_cubeIco`) and are disjoint
  (`EuclideanSpace.eq_of_sub_mem_cubeIco`); `EuclideanSpace.volume_preimage_sub_cubeIco`: they
  have volume `(2a)^#ι`.
* `EuclideanSpace.setIntegral_cube_comp_add`,
  `EuclideanSpace.integrableOn_cube_comp_add_iff`, `EuclideanSpace.ae_restrict_cube_comp_add_iff`:
  for a function `f` periodic under the lattice, `x ↦ f (x + p)` has the same integral over the
  cube as `f`, is integrable on it iff `f` is, and a periodic property holds for almost every
  `x + p`, `x` in the cube, iff it holds almost everywhere on the cube;
  `EuclideanSpace.locallyIntegrable_of_periodic`: a periodic function integrable on the cube is
  locally integrable.

## References

* Balaban supplement, "Bloch norms" before `lem:second-order-vanishing` (`d(q)` is the distance
  from `q` to `2π ℤ⁴`) and the proof of `lem:one-loop-lipschitz` ("on `[-π, π]⁴`, `d(q) = |q|`";
  "by periodicity ...").
-/

@[expose] public section

open Set Metric MeasureTheory Module
open scoped Pointwise

/-- The distance to an additive subgroup is invariant under the translations of the
subgroup. -/
theorem AddSubgroup.infDist_add_left_of_mem {E : Type*} [SeminormedAddCommGroup E]
    (S : AddSubgroup E) {g : E} (hg : g ∈ S) (x : E) :
    infDist (g + x) (S : Set E) = infDist x S := by
  have himage : (g + ·) '' (S : Set E) = S := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨-g + z, S.add_mem (S.neg_mem hg) hz, by simp⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact S.add_mem hg hy
  have h := infDist_image (isometry_add_left g) (x := x) (t := (S : Set E))
  rwa [himage] at h

/-- The distance to an additive subgroup is subadditive: it is the norm of the quotient
`E ⧸ S` (`QuotientAddGroup.norm_mk`). -/
theorem AddSubgroup.infDist_add_le {E : Type*} [SeminormedAddCommGroup E] (S : AddSubgroup E)
    (x y : E) : infDist (x + y) (S : Set E) ≤ infDist x S + infDist y S := by
  simpa only [← QuotientAddGroup.mk_add, QuotientAddGroup.norm_mk] using
    norm_add_le (x : E ⧸ S) (y : E ⧸ S)

namespace EuclideanSpace

variable {ι : Type*} {a : ℝ}

/-- The **cubic lattice** `2a ℤ^ι` of the Euclidean space `ℝ^ι`.  With `a = π` this is the
lattice `2π ℤ^d` of the periods of the momenta. -/
def cubicLattice (ι : Type*) (a : ℝ) : AddSubgroup (EuclideanSpace ℝ ι) where
  carrier := {x | ∀ i, x i ∈ AddSubgroup.zmultiples (2 * a)}
  zero_mem' _ := zero_mem _
  add_mem' hx hy i := add_mem (hx i) (hy i)
  neg_mem' hx i := neg_mem (hx i)

theorem mem_cubicLattice {x : EuclideanSpace ℝ ι} :
    x ∈ cubicLattice ι a ↔ ∀ i, ∃ n : ℤ, n * (2 * a) = x i := by
  simp [cubicLattice, AddSubgroup.mem_zmultiples_iff]

/-- The lattice `2na ℤ^ι` is a sublattice of `2a ℤ^ι`: with `a = π / N`, the periods `2π ℤ^ι` are
momenta of the torus of side `N`. -/
theorem cubicLattice_natCast_mul_le (n : ℕ) : cubicLattice ι (n * a) ≤ cubicLattice ι a :=
  fun x hx ↦ mem_cubicLattice.2 fun i ↦ by
    obtain ⟨m, hm⟩ := mem_cubicLattice.1 hx i
    exact ⟨m * n, by rw [← hm]; push_cast; ring⟩

/-- `2a ℤ^ι ⊆ (2a/n) ℤ^ι` for `n ≠ 0`. -/
theorem cubicLattice_le_cubicLattice_div_natCast (n : ℕ) [NeZero n] :
    cubicLattice ι a ≤ cubicLattice ι (a / n) := by
  simpa [mul_div_cancel₀ a (Nat.cast_ne_zero.2 (NeZero.ne n))] using
    cubicLattice_natCast_mul_le (ι := ι) (a := a / n) n

/-- The closed **cube** `[-a, a]^ι`, centred at the origin.  With `a = π` this is the Brillouin
zone `[-π, π]^d`. -/
def cube (ι : Type*) (a : ℝ) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, |x i| ≤ a}

theorem mem_cube {x : EuclideanSpace ℝ ι} : x ∈ cube ι a ↔ ∀ i, |x i| ≤ a := Iff.rfl

/-- A momentum `p : ι → ℝ` with `|p i| ≤ a` for all `i` is in the cube: the bridge to the momenta
`Fin 4 → ℝ` of upstream. -/
@[simp]
theorem toLp_mem_cube {p : ι → ℝ} : WithLp.toLp 2 p ∈ cube ι a ↔ ∀ i, |p i| ≤ a := Iff.rfl

/-- The cube is the box `∏_i [-a, a]` of `ι → ℝ`, through `WithLp.ofLp`. -/
theorem cube_eq_preimage_pi :
    cube ι a = WithLp.ofLp ⁻¹' univ.pi fun _ : ι ↦ Icc (-a) a := by
  ext x
  simp only [mem_cube, abs_le, mem_preimage, mem_pi, mem_univ, mem_Icc, forall_const]

/-- The half-open cube `[-a, a)^ι`, a fundamental domain of the lattice `2a ℤ^ι`. -/
def cubeIco (ι : Type*) (a : ℝ) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ∈ Ico (-a) a}

theorem mem_cubeIco {x : EuclideanSpace ℝ ι} : x ∈ cubeIco ι a ↔ ∀ i, x i ∈ Ico (-a) a :=
  Iff.rfl

theorem cubeIco_subset_cube : cubeIco ι a ⊆ cube ι a := fun _ hx i ↦
  abs_le.2 ⟨(hx i).1, (hx i).2.le⟩

/-- **The only point of the lattice `2a ℤ^ι` in the cube `[-a, a]^ι` is `0`**: a coordinate
`2na` with `|2na| ≤ a` has `n = 0` if `a > 0`, and the cube is `{0}` or empty if `a ≤ 0`. -/
theorem eq_zero_of_mem_cube_of_mem_cubicLattice {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cube ι a) (hx' : x ∈ cubicLattice ι a) : x = 0 := by
  ext i
  obtain ha | ha := le_or_gt a 0
  · simpa using le_antisymm ((hx i).trans ha) (abs_nonneg _)
  obtain ⟨n, hn⟩ := mem_cubicLattice.1 hx' i
  have hi := hx i
  rw [← hn, abs_mul, abs_of_pos (by positivity : 0 < 2 * a)] at hi
  have hn₁ : |(n : ℝ)| < 1 := by
    by_contra! h
    nlinarith
  have hn₀ : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hn₁)
  simp [← hn, hn₀]

/-- A point of the cube `[-a, a]^ι` other than `0` is off the lattice `2a ℤ^ι`
(`eq_zero_of_mem_cube_of_mem_cubicLattice`). -/
theorem notMem_cubicLattice_of_mem_cube {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cube ι a) (h0 : x ≠ 0) : x ∉ cubicLattice ι a :=
  fun h ↦ h0 (eq_zero_of_mem_cube_of_mem_cubicLattice hx h)

/-- The lattice `2a ℤ^ι` is countable. -/
instance countable_cubicLattice [Finite ι] : Countable (cubicLattice ι a) := by
  have hsurj : Function.Surjective fun n : ι → ℤ ↦
      (⟨WithLp.toLp 2 fun i ↦ n i * (2 * a), mem_cubicLattice.2 fun i ↦ ⟨n i, rfl⟩⟩ :
        cubicLattice ι a) := by
    rintro ⟨x, hx⟩
    choose n hn using mem_cubicLattice.1 hx
    exact ⟨n, Subtype.ext (by ext i; exact hn i)⟩
  exact hsurj.countable

section ZSpan

variable (ι) in
/-- The basis `(2a e_i)_i` of `ℝ^ι`, for `a ≠ 0`: its `ℤ`-span is the lattice `2a ℤ^ι`
(`cubicLattice_eq_span`). -/
noncomputable def cubicLatticeBasis [Fintype ι] (ha : a ≠ 0) : Basis ι ℝ (EuclideanSpace ℝ ι) :=
  (EuclideanSpace.basisFun ι ℝ).toBasis.isUnitSMul fun _ ↦ (mul_ne_zero two_ne_zero ha).isUnit

theorem cubicLatticeBasis_apply [Fintype ι] (ha : a ≠ 0) (i : ι) :
    cubicLatticeBasis ι ha i = (2 * a) • EuclideanSpace.basisFun ι ℝ i :=
  Basis.isUnitSMul_apply _ i

@[simp]
theorem cubicLatticeBasis_repr [Fintype ι] (ha : a ≠ 0) (x : EuclideanSpace ℝ ι) (i : ι) :
    (cubicLatticeBasis ι ha).repr x i = x i / (2 * a) := by
  simp [cubicLatticeBasis, Basis.repr_isUnitSMul, Units.smul_def, div_eq_inv_mul]

end ZSpan

/-- The half-open cube is measurable. -/
theorem measurableSet_cubeIco [Countable ι] : MeasurableSet (cubeIco ι a) := by
  have h : cubeIco ι a = ⋂ i, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' Ico (-a) a := by
    ext x
    simp [mem_cubeIco]
  rw [h]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

/-- The closed cube is measurable. -/
theorem measurableSet_cube [Countable ι] : MeasurableSet (cube ι a) := by
  rw [cube_eq_preimage_pi]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage (WithLp.measurable_ofLp _ _)

variable [Fintype ι]

/-- A point of the cube `[-a, a]^ι` is a representative of least norm of its class modulo the
lattice `2a ℤ^ι`. -/
theorem norm_le_norm_sub_of_mem_cube {x g : EuclideanSpace ℝ ι} (hx : x ∈ cube ι a)
    (hg : g ∈ cubicLattice ι a) : ‖x‖ ≤ ‖x - g‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  obtain ⟨n, hn⟩ := mem_cubicLattice.1 hg i
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_abs, PiLp.sub_apply, ← hn,
    mul_comm]
  exact abs_le_abs_sub_mul_of_abs_le_half (by linarith [hx i]) n

/-- **A nonzero point of the lattice `2a ℤ^ι` has norm at least `2|a|`.** -/
theorem two_mul_abs_le_norm_of_mem_cubicLattice {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cubicLattice ι a) (hx₀ : x ≠ 0) : 2 * |a| ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx₀ (by ext i; simp [h i])
  obtain ⟨n, hn⟩ := mem_cubicLattice.1 hx i
  have hn₀ : n ≠ 0 := by
    rintro rfl
    exact hi (by simp [← hn])
  have h₁ : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn₀
  calc 2 * |a| = 1 * |2 * a| := by rw [one_mul, abs_mul, abs_two]
    _ ≤ |(n : ℝ)| * |2 * a| := by gcongr
    _ = ‖x i‖ := by rw [← abs_mul, hn, Real.norm_eq_abs]
    _ ≤ ‖x‖ := PiLp.norm_apply_le x i

/-- **The points of a coarser lattice are at distance at least `2|a|` from the points of
`2a ℤ^ι` outside it**: if the subgroup `L` lies in `2a ℤ^ι` and `x ∈ 2a ℤ^ι` is not in `L`,
then `infDist x L ≥ 2|a|`.  With `a = π / N` and `L = 2π ℤ^ι`: a momentum of the torus of side
`N` with `d(x) > 0` has `d(x) ≥ 2π / N`. -/
theorem two_mul_abs_le_infDist_of_mem_cubicLattice {L : AddSubgroup (EuclideanSpace ℝ ι)}
    (hL : L ≤ cubicLattice ι a) {x : EuclideanSpace ℝ ι} (hx : x ∈ cubicLattice ι a)
    (hxL : x ∉ L) : 2 * |a| ≤ infDist x (L : Set (EuclideanSpace ℝ ι)) := by
  refine (le_infDist ⟨0, L.zero_mem⟩).2 fun g hg ↦ ?_
  rw [dist_eq_norm]
  exact two_mul_abs_le_norm_of_mem_cubicLattice (sub_mem hx (hL hg))
    (sub_ne_zero.2 fun h ↦ hxL (h ▸ hg))

/-- **On the cube the distance to the lattice is the norm**: `d(q) = |q|` for `q ∈ [-a, a]^ι`
(Balaban supplement, proof of `lem:one-loop-lipschitz`). -/
theorem infDist_cubicLattice_of_mem_cube {x : EuclideanSpace ℝ ι} (hx : x ∈ cube ι a) :
    infDist x (cubicLattice ι a : Set (EuclideanSpace ℝ ι)) = ‖x‖ := by
  refine le_antisymm ?_ ((le_infDist ⟨0, zero_mem _⟩).2 fun g hg ↦ ?_)
  · simpa using infDist_le_dist_of_mem (x := x) (zero_mem (cubicLattice ι a))
  · rw [dist_eq_norm]
    exact norm_le_norm_sub_of_mem_cube hx hg

/-- The cube `[-a, a]^ι` lies in the ball of radius `a √(#ι)`. -/
theorem cube_subset_closedBall : cube ι a ⊆ closedBall 0 (a * √(Fintype.card ι)) := by
  intro x hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  constructor
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simp
    · exact mul_nonneg ((abs_nonneg _).trans (hx i)) (Real.sqrt_nonneg _)
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm, ← nsmul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ (a ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs, sq_abs]
    exact sq_le_sq' (abs_le.1 (hx i)).1 (abs_le.1 (hx i)).2

/-- A point of norm `≤ a` lies in the cube `[-a, a]^ι`. -/
theorem mem_cube_of_norm_le {x : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ a) : x ∈ cube ι a :=
  fun i ↦ (PiLp.norm_apply_le x i).trans hx

/-- The ball of radius `a` lies in the cube `[-a, a]^ι`. -/
theorem closedBall_subset_cube : closedBall 0 a ⊆ cube ι a := fun _ hx ↦
  mem_cube_of_norm_le (mem_closedBall_zero_iff.1 hx)

/-- A point outside the cube `[-a, a]^ι` has norm `> a`: one of its coordinates has. -/
theorem lt_norm_of_notMem_cube {x : EuclideanSpace ℝ ι} (hx : x ∉ cube ι a) : a < ‖x‖ :=
  not_le.1 fun h ↦ hx (mem_cube_of_norm_le h)

/-- A point outside the cube `[-a, a]^ι`, `a ≥ 0`, has positive norm. -/
theorem norm_pos_of_notMem_cube (ha : 0 ≤ a) {x : EuclideanSpace ℝ ι} (hx : x ∉ cube ι a) :
    0 < ‖x‖ :=
  ha.trans_lt (lt_norm_of_notMem_cube hx)

omit [Fintype ι] in
/-- The cube `[-a, a]^ι`, `a ≥ 0`, contains `0`. -/
theorem zero_mem_cube (ha : 0 ≤ a) : (0 : EuclideanSpace ℝ ι) ∈ cube ι a := fun _ ↦ by
  simpa using ha

omit [Fintype ι] in
/-- A point outside the cube `[-a, a]^ι`, `a ≥ 0`, is not `0`. -/
theorem ne_zero_of_notMem_cube (ha : 0 ≤ a) {x : EuclideanSpace ℝ ι} (hx : x ∉ cube ι a) :
    x ≠ 0 := by
  rintro rfl
  exact hx (zero_mem_cube ha)

/-- The half-open cube is the closed cube up to a null set. -/
theorem cubeIco_ae_eq_cube : cubeIco ι a =ᵐ[volume] cube ι a := by
  have h := (PiLp.volume_preserving_ofLp ι).quasiMeasurePreserving.preimage_ae_eq
    (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : ι ↦ (volume : Measure ℝ))
      (f := fun _ ↦ -a) (g := fun _ ↦ a))
  convert h using 1
  · ext x
    simp [mem_cubeIco]
  · ext x
    simp [mem_cube, abs_le, Pi.le_def, forall_and]

/-- The measure of the closed cube is the measure of the half-open cube. -/
theorem restrict_cubeIco :
    (volume : Measure (EuclideanSpace ℝ ι)).restrict (cubeIco ι a) = volume.restrict (cube ι a) :=
  Measure.restrict_congr_set cubeIco_ae_eq_cube

omit [Fintype ι] in
/-- The cube is compact. -/
theorem isCompact_cube [Finite ι] : IsCompact (cube ι a) := by
  have := Fintype.ofFinite ι
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (isBounded_closedBall.subset cube_subset_closedBall)
  rw [cube_eq_preimage_pi]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (PiLp.continuous_ofLp 2 _)

/-- The volume of the cube `[-a, a]^ι` is `(2a)^#ι`. -/
theorem volume_cube : volume (cube ι a) = ENNReal.ofReal (2 * a) ^ Fintype.card ι := by
  rw [cube_eq_preimage_pi, (PiLp.volume_preserving_ofLp ι).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, pi_univ_Icc,
    Real.volume_Icc_pi]
  simp [two_mul]

omit [Fintype ι] in
/-- The interior of the cube `[-a, a]^ι` is the open cube `(-a, a)^ι`. -/
theorem interior_cube [Finite ι] : interior (cube ι a) = {x | ∀ i, |x i| < a} := by
  have := Fintype.ofFinite ι
  have h := (EuclideanSpace.equiv ι ℝ).toHomeomorph.preimage_interior
    (univ.pi fun _ : ι ↦ Icc (-a) a)
  rw [interior_pi_set finite_univ] at h
  rw [cube_eq_preimage_pi]
  refine h.symm.trans ?_
  ext x
  simp [abs_lt]

omit [Fintype ι] in
/-- The cube is convex. -/
theorem convex_cube : Convex ℝ (cube ι a) := by
  rw [cube_eq_preimage_pi]
  exact (convex_pi fun _ _ ↦ convex_Icc _ _).linear_preimage
    (EuclideanSpace.equiv ι ℝ).toLinearMap

/-- The boundary of the cube is a null set. -/
theorem volume_frontier_cube : volume (frontier (cube ι a)) = 0 :=
  Convex.addHaar_frontier volume convex_cube

/-- **The lattice `2a ℤ^ι` is the `ℤ`-span of the basis `(2a e_i)_i`**, for `a ≠ 0`: the bridge
to Mathlib's `ZSpan` and `IsZLattice`. -/
theorem cubicLattice_eq_span (ha : a ≠ 0) :
    cubicLattice ι a = (Submodule.span ℤ (range (cubicLatticeBasis ι ha))).toAddSubgroup := by
  ext x
  rw [Submodule.mem_toAddSubgroup, Basis.mem_span_iff_repr_mem, mem_cubicLattice]
  refine forall_congr' fun i ↦ exists_congr fun n ↦ ?_
  rw [cubicLatticeBasis_repr, eq_div_iff (mul_ne_zero two_ne_zero ha), algebraMap_int_eq,
    eq_intCast]

omit [Fintype ι] in
/-- The lattice `2a ℤ^ι` is discrete. -/
instance discreteTopology_cubicLattice [Finite ι] : DiscreteTopology (cubicLattice ι a) := by
  have := Fintype.ofFinite ι
  rcases eq_or_ne a 0 with rfl | ha
  · have : Subsingleton (cubicLattice ι 0) := ⟨fun x y ↦ Subtype.ext <| by
      ext i
      obtain ⟨m, hm⟩ := mem_cubicLattice.1 x.2 i
      obtain ⟨n, hn⟩ := mem_cubicLattice.1 y.2 i
      rw [← hm, ← hn]
      simp⟩
    infer_instance
  · rw [cubicLattice_eq_span ha]
    infer_instance

omit [Fintype ι] in
/-- The lattice `2a ℤ^ι` is closed. -/
theorem isClosed_cubicLattice [Finite ι] :
    IsClosed (cubicLattice ι a : Set (EuclideanSpace ℝ ι)) := by
  have := Fintype.ofFinite ι
  exact AddSubgroup.isClosed_of_discreteTopology

omit [Fintype ι] in
/-- **Every point has exactly one translate by the lattice `2a ℤ^ι` in the half-open cube
`[-a, a)^ι`**, coordinatewise by Mathlib's `existsUnique_add_zsmul_mem_Ico`. -/
theorem existsUnique_add_mem_cubeIco (ha : 0 < a) (x : EuclideanSpace ℝ ι) :
    ∃! g, g ∈ cubicLattice ι a ∧ g + x ∈ cubeIco ι a := by
  have h2a : (0 : ℝ) < 2 * a := by positivity
  have hIco (m : ℤ) (i : ι) : x i + m • (2 * a) ∈ Ico (-a) (-a + 2 * a) ↔
      m * (2 * a) + x i ∈ Ico (-a) a := by
    rw [show -a + 2 * a = a by ring, zsmul_eq_mul, add_comm]
  choose m hm using fun i ↦ (existsUnique_add_zsmul_mem_Ico h2a (x i) (-a)).exists
  refine ⟨WithLp.toLp 2 fun i ↦ m i * (2 * a),
    ⟨mem_cubicLattice.2 fun i ↦ ⟨m i, rfl⟩, fun i ↦ (hIco _ i).1 (hm i)⟩,
    fun g ⟨hg, hgx⟩ ↦ ?_⟩
  ext i
  obtain ⟨m', hm'⟩ := mem_cubicLattice.1 hg i
  have hgx' := hgx i
  rw [PiLp.add_apply, ← hm'] at hgx'
  rw [← hm', (existsUnique_add_zsmul_mem_Ico h2a (x i) (-a)).unique ((hIco m' i).2 hgx') (hm i)]

omit [Fintype ι] in
/-- Every point has a translate by the lattice `2a ℤ^ι` in the half-open cube `[-a, a)^ι`. -/
theorem exists_add_mem_cubeIco (ha : 0 < a) (x : EuclideanSpace ℝ ι) :
    ∃ g ∈ cubicLattice ι a, g + x ∈ cubeIco ι a :=
  (existsUnique_add_mem_cubeIco ha x).exists

omit [Fintype ι] in
/-- **The translates of the half-open cube by the points of the lattice are disjoint**: a point
lies in `g + [-a, a)^ι` for at most one `g ∈ 2a ℤ^ι`. -/
theorem eq_of_sub_mem_cubeIco (ha : 0 < a) {g g' x : EuclideanSpace ℝ ι}
    (hg : g ∈ cubicLattice ι a) (hg' : g' ∈ cubicLattice ι a) (hx : x - g ∈ cubeIco ι a)
    (hx' : x - g' ∈ cubeIco ι a) : g = g' :=
  neg_injective <| (existsUnique_add_mem_cubeIco ha x).unique
    ⟨neg_mem hg, by rwa [neg_add_eq_sub]⟩ ⟨neg_mem hg', by rwa [neg_add_eq_sub]⟩

omit [Fintype ι] in
/-- The translate `g + [-a, a)^ι` of the half-open cube, the cell of the point `g` of the
lattice, is measurable. -/
theorem measurableSet_preimage_sub_cubeIco [Finite ι] (g : EuclideanSpace ℝ ι) :
    MeasurableSet ((· - g) ⁻¹' cubeIco ι a) :=
  have := Fintype.ofFinite ι
  measurable_id.sub_const g measurableSet_cubeIco

/-- The translate `g + [-a, a)^ι` of the half-open cube has volume `(2a)^#ι`. -/
theorem volume_preimage_sub_cubeIco (g : EuclideanSpace ℝ ι) :
    volume ((· - g) ⁻¹' cubeIco ι a) = ENNReal.ofReal (2 * a) ^ Fintype.card ι := by
  rw [(measurePreserving_sub_right volume g).measure_preimage
    measurableSet_cubeIco.nullMeasurableSet, measure_congr cubeIco_ae_eq_cube, volume_cube]

/-- The distance to the lattice `2a ℤ^ι` is at most `a √(#ι)`, the radius of the cube. -/
theorem infDist_cubicLattice_le (ha : 0 < a) (x : EuclideanSpace ℝ ι) :
    infDist x (cubicLattice ι a : Set (EuclideanSpace ℝ ι)) ≤ a * √(Fintype.card ι) := by
  obtain ⟨g, hg, hgx⟩ := exists_add_mem_cubeIco ha x
  rw [← (cubicLattice ι a).infDist_add_left_of_mem hg,
    infDist_cubicLattice_of_mem_cube (cubeIco_subset_cube hgx)]
  exact mem_closedBall_zero_iff.1 (cube_subset_closedBall (cubeIco_subset_cube hgx))

omit [Fintype ι] in
/-- **The lattices `(2a/n) ℤ^ι`, `n ≥ 1`, together are dense**, as every point lies within
`(a/n) √#ι` of `(2a/n) ℤ^ι`. -/
theorem dense_iUnion_cubicLattice_div [Finite ι] (ha : 0 < a) :
    Dense (⋃ n : ℕ+, (cubicLattice ι (a / n) : Set (EuclideanSpace ℝ ι))) := by
  have := Fintype.ofFinite ι
  refine Metric.dense_iff.2 fun x ε hε ↦ ?_
  obtain ⟨n, hn⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat a).comp
    tendsto_PNat_val_atTop_atTop).mul_const (√(Fintype.card ι : ℝ))).eventually
      (gt_mem_nhds (by simpa using hε))).exists
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff ⟨0, zero_mem _⟩).1
    ((infDist_cubicLattice_le (div_pos ha (Nat.cast_pos.2 n.pos)) x).trans_lt hn)
  exact ⟨y, mem_ball.2 (by rwa [dist_comm]), mem_iUnion.2 ⟨n, hy⟩⟩

/-- The half-open cube `[-a, a)^ι` is the translate by `(-a, …, -a)` of Mathlib's fundamental
domain `[0, 1)^ι` of the basis `(2a e_i)_i`, for `a > 0`. -/
theorem cubeIco_eq_vadd_fundamentalDomain (ha : 0 < a) :
    cubeIco ι a =
      WithLp.toLp 2 (fun _ : ι ↦ -a) +ᵥ ZSpan.fundamentalDomain (cubicLatticeBasis ι ha.ne') := by
  have h2a : (0 : ℝ) < 2 * a := by positivity
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem, ZSpan.mem_fundamentalDomain, mem_cubeIco]
  refine forall_congr' fun i ↦ ?_
  rw [cubicLatticeBasis_repr, vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, mem_Ico, mem_Ico,
    le_div_iff₀ h2a, div_lt_one h2a]
  simp only [neg_neg, zero_mul]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **The half-open cube `[-a, a)^ι` is a fundamental domain of the lattice `2a ℤ^ι`**: a
translate of Mathlib's `ZSpan.fundamentalDomain`. -/
theorem isAddFundamentalDomain_cubeIco (ha : 0 < a) :
    IsAddFundamentalDomain (cubicLattice ι a) (cubeIco ι a) volume := by
  rw [cubicLattice_eq_span ha.ne', cubeIco_eq_vadd_fundamentalDomain ha]
  exact (ZSpan.isAddFundamentalDomain' _ volume).vadd_of_comm _

section Periodic

variable {F : Type*} [NormedAddCommGroup F]

/-- **The integral over the cube of a translate of a periodic function**: if `f` is periodic
under the lattice `2a ℤ^ι`, then `∫_{[-a, a]^ι} f (x + p) dx = ∫_{[-a, a]^ι} f x dx`. -/
theorem setIntegral_cube_comp_add [NormedSpace ℝ F] (ha : 0 < a) {f : EuclideanSpace ℝ ι → F}
    (hf : ∀ g ∈ cubicLattice ι a, ∀ x, f (g + x) = f x) (p : EuclideanSpace ℝ ι) :
    ∫ x in cube ι a, f (x + p) = ∫ x in cube ι a, f x := by
  simpa only [restrict_cubeIco] using
    (isAddFundamentalDomain_cubeIco ha).setIntegral_comp_add_right hf p

/-- A translate of a function periodic under the lattice `2a ℤ^ι` is integrable on the cube iff
the function is. -/
theorem integrableOn_cube_comp_add_iff (ha : 0 < a) {f : EuclideanSpace ℝ ι → F}
    (hf : ∀ g ∈ cubicLattice ι a, ∀ x, f (g + x) = f x) (p : EuclideanSpace ℝ ι) :
    IntegrableOn (fun x ↦ f (x + p)) (cube ι a) ↔ IntegrableOn f (cube ι a) := by
  simpa only [IntegrableOn, restrict_cubeIco] using
    (isAddFundamentalDomain_cubeIco ha).integrableOn_comp_add_right_iff hf p

/-- A measurable property periodic under the lattice `2a ℤ^ι` holds for `x + p` for almost every
`x` of the cube iff it holds almost everywhere on the cube. -/
theorem ae_restrict_cube_comp_add_iff (ha : 0 < a) {P : EuclideanSpace ℝ ι → Prop}
    (hP₀ : MeasurableSet {x | P x}) (hP : ∀ g ∈ cubicLattice ι a, ∀ x, P (g + x) ↔ P x)
    (p : EuclideanSpace ℝ ι) :
    (∀ᵐ x ∂volume.restrict (cube ι a), P (x + p)) ↔ ∀ᵐ x ∂volume.restrict (cube ι a), P x := by
  simpa only [restrict_cubeIco] using
    (isAddFundamentalDomain_cubeIco ha).ae_restrict_comp_add_right_iff hP₀ hP p

/-- **A function periodic under the lattice `2a ℤ^ι` and integrable on the cube is locally
integrable**: every compact set is covered by finitely many translates of the cube by the
lattice. -/
theorem locallyIntegrable_of_periodic (ha : 0 < a) {f : EuclideanSpace ℝ ι → F}
    (hf : ∀ g ∈ cubicLattice ι a, ∀ x, f (g + x) = f x) (hint : IntegrableOn f (cube ι a)) :
    LocallyIntegrable f := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set S := closedBall (0 : EuclideanSpace ℝ ι) (R + a * √(Fintype.card ι)) ∩
    (cubicLattice ι a : Set (EuclideanSpace ℝ ι))
  have hS : S.Finite := by
    simp only [S, cubicLattice_eq_span ha.ne', Submodule.coe_toAddSubgroup]
    exact ZSpan.setFinite_inter _ isBounded_closedBall
  refine ((integrableOn_finite_biUnion hS (t := fun g ↦ (g + ·) ⁻¹' cube ι a)).2
    fun g hg ↦ ?_).mono_set fun x hx ↦ ?_
  · have hfg : f ∘ (g + ·) = f := funext fun x ↦ hf g hg.2 x
    rw [← hfg]
    exact ((measurePreserving_add_left volume g).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft g).measurableEmbedding).2 hint
  · obtain ⟨g, hg, hgx⟩ := exists_add_mem_cubeIco ha x
    refine mem_iUnion₂.2 ⟨g, ⟨mem_closedBall_zero_iff.2 ?_, hg⟩, cubeIco_subset_cube hgx⟩
    have h₁ := mem_closedBall_zero_iff.1 (cube_subset_closedBall (cubeIco_subset_cube hgx))
    have h₂ := mem_closedBall_zero_iff.1 (hR hx)
    calc ‖g‖ = ‖(g + x) - x‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖g + x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ R + a * √(Fintype.card ι) := by linarith

end Periodic

end EuclideanSpace
