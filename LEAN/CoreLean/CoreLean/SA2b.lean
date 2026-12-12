import CoreLean.SA2a

/-! # `lem:space-admissible`, SA2b: the closed `a₀`-cube about a site of `Z⁻` lies in `Z`

`Z` is a union of closed cubes of a grid with finitely many cubes, so it is closed; a site `x` of `Z⁻` (the points of
`Z` at a distance of at least `a₀` from its complement) has the open ball of radius `a₀` about it in `Z`, hence also
the closed one. So the neighbours `x ± a₀e_ν` of `x` lie in `Z`, and a bond of `Z⁻` is an interior bond of `Z`.
* `latC_finite`, `lat_finite`, `isClosed_of_cubeUnion`, `closedBall_sub_of_far`, `mem_of_Zm`, `add_unit_of_Zm`,
  `sub_unit_of_Zm`, `interior_of_Zm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages RetainedGauge RetainedSmallField LatticePaths SequenceOperators Set

/-- The lattice of a circle of period `Ma` is finite. -/
lemma latC_finite {p a : ℝ} {M : ℕ} (hM : 0 < M) (hp : p = M * a) : (Lattices.LatC p a).Finite := by
  refine (Set.finite_range (fun r : Fin M => (((((r : ℕ) : ℤ) : ℝ) * a : ℝ) : AddCircle p))).subset ?_
  rintro t ⟨r, rfl⟩
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 := Int.emod_nonneg r hM0
  have h2 := Int.emod_lt_of_pos r (by exact_mod_cast hM : (0 : ℤ) < M)
  refine ⟨⟨(r % (M : ℤ)).toNat, by omega⟩, ?_⟩
  have e : (((r % (M : ℤ)).toNat : ℕ) : ℤ) = r % M := Int.toNat_of_nonneg h1
  show ((((((r % (M : ℤ)).toNat : ℕ) : ℤ) : ℝ) * a : ℝ) : AddCircle p) = _
  rw [e]
  have h3 := Int.mul_ediv_add_emod r M
  have h3' : (r : ℝ) = (M : ℝ) * ((r / (M : ℤ) : ℤ) : ℝ) + ((r % (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast h3.symm
  have e2 : (r : ℝ) * a = ((r % (M : ℤ) : ℤ) : ℝ) * a + ((r / (M : ℤ) : ℤ) : ℝ) * p := by
    rw [hp, h3']; ring
  rw [e2, AddCircle.coe_add, coe_int_mul_period, add_zero]

/-- The lattice of the torus of period `Ma` is finite. -/
lemma lat_finite {p a : ℝ} {M : ℕ} (hM : 0 < M) (hp : p = M * a) : (Lattices.Lat p a).Finite := by
  have e : Lattices.Lat p a = Set.pi Set.univ (fun _ : Fin 4 => LatC p a) := by
    ext z; simp [Lattices.Lat]
  rw [e]
  exact Set.Finite.pi fun _ => latC_finite hM hp

/-- **A union of cubes of a grid is closed.** -/
lemma isClosed_of_cubeUnion (S : SeqDom) {s : ℝ} {M : ℕ} (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {Z : Set (Tor (ellT S.L S.mT))} (hZ : IsCubeUnion S s Z) : IsClosed Z := by
  obtain ⟨C, hC, rfl⟩ := hZ
  exact ((lat_finite hM hp).subset hC).isClosed_biUnion fun c _ => Metric.isClosed_closedBall

/-- **The closed ball about a point at a distance of at least `r` from the complement of a closed set lies in it.** -/
lemma closedBall_sub_of_far {p : ℝ} {Z : Set (Tor p)} (hZ : IsClosed Z) {P : Tor p} {r : ℝ} (hr : 0 < r)
    (h : ∀ y, y ∉ Z → r ≤ dist P y) {y : Tor p} (hy : dist P y ≤ r) : y ∈ Z := by
  by_contra hyZ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl y hyZ
  have hrep : ∀ ν, ∃ w : ℝ, ((w : AddCircle p) = y ν - P ν) ∧ |w| = ‖y ν - P ν‖ := by
    intro ν
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (y ν - P ν)
    refine ⟨u - round (p⁻¹ * u) * p, ?_, ?_⟩
    · rw [AddCircle.coe_sub, coe_int_mul_period, sub_zero]
      exact hu
    · rw [← hu]
      exact (AddCircle.norm_eq p).symm
  choose w hw1 hw2 using hrep
  have hw : ∀ ν, |w ν| ≤ r := fun ν => by
    rw [hw2]
    refine (norm_le_pi_norm (y - P) ν).trans ?_
    rw [← dist_eq_norm, dist_comm]
    exact hy
  set δ : ℝ := min (1 / 2) (ε / (2 * r)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδr : δ * r ≤ ε / 2 := by
    have := min_le_right (1 / 2 : ℝ) (ε / (2 * r))
    rw [← hδ] at this
    calc δ * r ≤ ε / (2 * r) * r := mul_le_mul_of_nonneg_right this hr.le
      _ = ε / 2 := by field_simp
  set y' : Tor p := fun ν => P ν + (((1 - δ) * w ν : ℝ) : AddCircle p) with hy'
  have h1 : dist P y' < r := by
    rw [dist_comm, dist_eq_norm]
    refine (pi_norm_lt_iff hr).2 fun ν => ?_
    show ‖(P ν + (((1 - δ) * w ν : ℝ) : AddCircle p)) - P ν‖ < r
    rw [add_sub_cancel_left]
    refine (norm_coe_le_abs _ _).trans_lt ?_
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - δ)]
    nlinarith [hw ν, abs_nonneg (w ν)]
  have h2 : dist y' y < ε := by
    rw [dist_eq_norm]
    refine (pi_norm_lt_iff hε).2 fun ν => ?_
    have ey : y ν = P ν + (w ν : AddCircle p) := by rw [hw1]; abel
    show ‖(P ν + (((1 - δ) * w ν : ℝ) : AddCircle p)) - y ν‖ < ε
    rw [ey, add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
    refine (norm_coe_le_abs _ _).trans_lt ?_
    have e : (1 - δ) * w ν - w ν = -(δ * w ν) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos hδ0]
    nlinarith [hw ν, abs_nonneg (w ν)]
  exact hball h2 (by_contra fun hy'Z => absurd (h y' hy'Z) (not_le.2 h1))

variable {S : SeqDom} {n : ℕ} {Z : Set (Tor (ellT S.L S.mT))}

/-- **The closed `a₀`-cube about a site of `Z⁻` lies in `Z`.** -/
lemma mem_of_Zm (hn : n + 1 ≤ S.k) (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z)
    {x : Site (SequenceAverages.N0 S)} (hx : ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y)
    {y : Tor (ellT S.L S.mT)} (hy : dist (S.ef x) y ≤ SequenceAverages.a0 S) : y ∈ Z := by
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + (n + 1))) := by have := S.Lpos; positivity
  exact closedBall_sub_of_far (isClosed_of_cubeUnion S hM (ellT_eq_grid S hn) hZ) (a0_pos S) hx hy

lemma dist_ef_add_unit' (x : Site (SequenceAverages.N0 S)) (ν : Fin 4) :
    dist (S.ef x) (S.ef (x + unit _ ν)) ≤ SequenceAverages.a0 S := by
  rw [dist_comm]; exact dist_ef_add_unit x ν

lemma dist_ef_sub_unit (x : Site (SequenceAverages.N0 S)) (ν : Fin 4) :
    dist (S.ef x) (S.ef (x - unit _ ν)) ≤ SequenceAverages.a0 S := by
  have h := dist_ef_add_unit (S := S) (x - unit _ ν) ν
  rw [sub_add_cancel] at h
  exact h

/-- **A bond of `Z⁻` is an interior bond of `Z`.** -/
lemma interior_of_Zm (hn : n + 1 ≤ S.k) (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z)
    {x : Site (SequenceAverages.N0 S)} (μ : Fin 4)
    (hx : S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y)
    (hx' : S.ef (x + unit _ μ) ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef (x + unit _ μ)) y) :
    IsInteriorBond S (fineSet S Z) μ x := by
  have h1 : ∀ ν, x + unit _ ν ∈ fineSet S Z := fun ν => mem_of_Zm hn hZ hx.2 (dist_ef_add_unit' x ν)
  have h2 : ∀ ν, x - unit _ ν ∈ fineSet S Z := fun ν => mem_of_Zm hn hZ hx.2 (dist_ef_sub_unit x ν)
  have h3 : ∀ ν, x + unit _ μ + unit _ ν ∈ fineSet S Z := fun ν => mem_of_Zm hn hZ hx'.2 (dist_ef_add_unit' _ ν)
  have h4 : ∀ ν, x + unit _ μ - unit _ ν ∈ fineSet S Z := fun ν => mem_of_Zm hn hZ hx'.2 (dist_ef_sub_unit _ ν)
  have hx0 : x ∈ fineSet S Z := hx.1
  have hx1 : x + unit _ μ ∈ fineSet S Z := hx'.1
  refine ⟨⟨hx0, hx1⟩, fun ν _ => ⟨⟨hx0, hx1, h1 ν, h3 ν⟩, ⟨h2 ν, ?_, ?_, ?_⟩⟩⟩
  · have e : x - unit _ ν + unit _ μ = x + unit _ μ - unit _ ν := by abel
    rw [e]; exact h4 ν
  · rw [sub_add_cancel]; exact hx0
  · have e : x - unit _ ν + unit _ μ + unit _ ν = x + unit _ μ := by abel
    rw [e]; exact hx1

end WalkFamilies
end CoreLean

end
