module

public import CoreLean.WilsonLoop.Proof.HistoryVolume
public import CoreLean.WilsonLoop.Proof.YoungTestCost
import CoreLean.WilsonLoop.Core.EnlargeCount

/-!
# Counting the tests along a young history

The soft tests of [WL] `thm:lf-comparison` occur on the large-field blocks and their
neighbours, and those of `prop:stopping-shells` at the stopping order. Each test is a marked
position. It carries the order `u + 1` of the large-field region which supports it, or no
order if it belongs to the stopping step, and a cube of `π_{u+1}` within `r` layers of that
region. We bound the number of marks by the history volume `P` of [WL] `eq:history-quantities`
and then their total geometric cost by the rate of Supplement `eq:comparison-scales`.

## Main statements

* `RegionHistory.IsYoung.empty_before_birth`: the regions of a history which is young at `b`
  are empty before the order `b`.
* `RegionHistory.card_marks_le`: if each of the cubes supports at most `c M⁴` marks, the total
  number of marks is at most `N + c (2r + 1)⁴ P`, with `N` the number of stopping marks.
* `ComparisonScales.eventually_sum_marked_test_cost_le`: the sum of the geometric parts of
  [WL] `eq:tested-quantities` over the marks is at most `(1 + P) w`.

## Implementation notes

The counts use a general `RegionHistory`. For the history by descent, which continues through
the relics, they therefore also charge the tests on a relic that the last label has lost. Only
the union of the cubes of `π_j` is known for the regions of a general history, so the marks are
counted on this grid and not on the coarser grid of side `M R_j`.

The order at which a test is read may precede the order `u + 1` of its region by one step.
This is why the cost is estimated from the order `n - m - 1` on, for the depth `m` of [WL]
`eq:young-old`. The tag of a mark matters only at the order of its own region.

## References

[WL] `eq:history-quantities`, `eq:young-old`, `lem:soft-shells`, `cor:tested-quantities`,
`thm:lf-comparison`, `prop:stopping-shells`. Supplement `eq:comparison-scales`,
`def:matched-terms`(iii).
-/

public section

open Filter Finset

namespace CoreLean.WilsonLoop

/-- The inner cubes of `π_j` enlarged by `r` layers, each weighted by its `M⁴` points of
`T^{(j)}`, cost at most `(2r + 1)⁴` times the point count of [WL] `eq:history-quantities`. The
grid `𝗋_j` is treated in `CubeSystem.card_enlargeIter_inner_mul_le_pointCount`. -/
theorem CubeSystem.card_enlargeIter_inner_pi_mul_le_pointCount {C : CubeSystem} {j : ℕ}
    (hj : j ≤ C.k) (Y : Finset (Site C.size)) (r : ℕ) :
    #(Cubes.enlargeIter r ((C.pi j hj).inner Y)) * C.M ^ 4 ≤
      (2 * r + 1) ^ 4 * C.pointCount j Y := by
  refine (Nat.mul_le_mul_right _ (Cubes.card_enlargeIter_le_two_mul_add_one r _)).trans ?_
  have h := CubeGrid.card_inner_mul_le_card_pointsIn (C.cells_side_dvd_pi hj) Y
  rw [C.pi_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos j)] at h
  rw [mul_assoc, Scales.pointCount_of_le hj]
  exact Nat.mul_le_mul_left _ h

namespace RegionHistory

variable {C : CubeSystem} {n : ℕ} {R : RegionHistory C n}

/-- A history young at the threshold `b` of [WL] `eq:young-old` has no large fields at the
orders before `b`: each site of an earlier region lies in a component of the last one, which
would be born too early. -/
theorem IsYoung.empty_before_birth {b i : ℕ} (hy : R.IsYoung b) (hi : i < b) (hin : i ≤ n) :
    R.Z i = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨X, hX, hxX⟩ := Cubes.exists_mem_touchComponents
    (CubeGrid.mem_inner.2 (R.isUnion_Z n le_rfl x (R.Z_mono hin hx)))
  have hb := birthScale_le ⟨x, mem_inter.2 ⟨hx, CubeGrid.mem_unionSites.2 hxX⟩⟩
  exact hi.not_ge ((hy X hX).trans hb)

/-- A mark on a cube within `r` layers of the region of order `j` of a young history has
`b ≤ j` ([WL] `thm:lf-comparison`, where the tests have order at least `N - m - 1`). -/
theorem IsYoung.le_of_mem_enlargeIter_inner {b j r : ℕ} (hy : R.IsYoung b) (hj : j ≤ n)
    {z : (C.pi j (hj.trans R.ord_le)).Idx}
    (hz : z ∈ Cubes.enlargeIter r ((C.pi j (hj.trans R.ord_le)).inner (R.Z j))) : b ≤ j := by
  by_contra! h
  obtain ⟨c, hc, -⟩ := Cubes.mem_enlargeIter.1 hz
  rw [hy.empty_before_birth h hj, CubeGrid.isUnion_empty.inner_eq_empty_iff.2 rfl] at hc
  exact notMem_empty c hc

/-- **The number of marked positions along a history** ([WL] `thm:lf-comparison`, the count of
the soft tests). A mark `i` with `src i = some u` is charged to the cube `tag i` of `π_{u+1}`
within `r` layers of `Z_{u+1}`, and each cube receives at most `c M⁴` marks. With at most `N`
marks of the stopping order, `src i = none`, there are at most `N + c (2r + 1)⁴ P` marks, for
the total history volume `P` of [WL] `eq:history-quantities`. The assignment of the tests to
the cubes and its multiplicity are assumed here (expected from [WL] `thm:lf-comparison`). -/
theorem card_marks_le (R : RegionHistory C n) {c : ℝ} (hc : 0 ≤ c) (r : ℕ) {N : ℕ}
    {ι : Type*} (s : Finset ι) (src : ι → Option (Fin n))
    (hstop : #(s.filter fun i ↦ src i = none) ≤ N)
    (htag : ∀ u : Fin n,
      ∃ tag : ι → (C.pi (u + 1) ((Nat.succ_le_of_lt u.isLt).trans R.ord_le)).Idx,
      (∀ i ∈ s, src i = some u → tag i ∈ Cubes.enlargeIter r
        ((C.pi (u + 1) ((Nat.succ_le_of_lt u.isLt).trans R.ord_le)).inner (R.Z (u + 1)))) ∧
      ∀ z ∈ Cubes.enlargeIter r
        ((C.pi (u + 1) ((Nat.succ_le_of_lt u.isLt).trans R.ord_le)).inner (R.Z (u + 1))),
        (#(s.filter fun i ↦ src i = some u ∧ tag i = z) : ℝ) ≤ c * (C.M : ℝ) ^ 4) :
    (#s : ℝ) ≤ N + c * (2 * r + 1) ^ 4 * R.historyVolume univ := by
  have hfibre (u : Fin n) : (#(s.filter fun i ↦ src i = some u) : ℝ) ≤
      c * (2 * r + 1) ^ 4 * (C.L ^ 4 * C.pointCount (u + 1) (R.Z (u + 1)) : ℕ) := by
    obtain ⟨tag, hmem, hmult⟩ := htag u
    have hcubes := C.card_enlargeIter_inner_pi_mul_le_pointCount
      ((Nat.succ_le_of_lt u.isLt).trans R.ord_le) (R.Z (u + 1)) r
    have hL := Nat.le_mul_of_pos_left (C.pointCount (u + 1) (R.Z (u + 1))) (pow_pos C.L_pos 4)
    rw [card_eq_sum_card_fiberwise (f := tag) fun i hi ↦
      hmem i (mem_filter.1 hi).1 (mem_filter.1 hi).2, Nat.cast_sum]
    simp only [filter_filter]
    refine (sum_le_card_nsmul _ _ _ hmult).trans ?_
    rw [nsmul_eq_mul, mul_left_comm, mul_assoc c]
    refine mul_le_mul_of_nonneg_left ?_ hc
    exact_mod_cast hcubes.trans (Nat.mul_le_mul_left _ hL)
  rw [card_eq_sum_card_fiberwise (f := src) (t := univ) fun _ _ ↦ mem_coe.2 (mem_univ _),
    Fintype.sum_option, Nat.cast_add, Nat.cast_sum, historyVolume_eq_sum_fin_succ,
    Nat.cast_sum, mul_sum]
  simp only [inter_univ]
  exact add_le_add (Nat.cast_le.2 hstop) (sum_le_sum fun u _ ↦ hfibre u)

end RegionHistory

/-- **The geometric part of the test costs along a young history** ([WL] `thm:lf-comparison`,
`prop:stopping-shells`), at the rate of Supplement `eq:comparison-scales`. For a history of the
order `n = K - j`, young at the threshold of [WL] `eq:young-old`, and for `q = L^(-κ)`, the sum
of `a_i (log ĝ⁻²)^p q^(ord i)` over the marks is at most `(1 + P) w`, with `P` the total
history volume.

A mark with `src i = some u` lies on a cube of `π_{u+1}` within `r` layers of `Z_{u+1}` and is
read at an order at least `u`. A mark with `src i = none` is a stopping test, read at an order
at least `n`. There are at most `M⁴` of these, with `M = N_q` in the application, and at most
`A K^d D.M⁴` marks of each order on each cube, for the side `D.M` of the cubes of `π`. These
two counts, the assignment of the actual tests to the marks and the bound `B K^v` on the
coefficients are assumed here (expected from `thm:lf-comparison`, `prop:stopping-shells` and
`lem:soft-shells`). The threshold in `K` depends on neither the tube, the history nor the
marks. -/
theorem ComparisonScales.eventually_sum_marked_test_cost_le
    (S : ComparisonScales) {b p q A B : ℝ}
    (hb : 0 < b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (d v : ℝ) (j M r : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ {L : ℕ} {C : ParameterConstants L} (T : C.TubeSetting),
      T.K = K → T.tube.t ≤ K → C.bUpp ≤ b →
      ∀ {D : CubeSystem} {n : ℕ} (R : RegionHistory D n), n + j = K →
      R.IsYoung (n - S.youngDepth K) →
      ∀ {ι : Type*} (s : Finset ι) (src : ι → Option (Fin n)) (ord : ι → ℕ) (a : ι → ℝ),
        (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ B * (K : ℝ) ^ v) →
        (∀ i ∈ s, (src i).elim n Fin.val ≤ ord i) →
        #(s.filter fun i ↦ src i = none) ≤ M ^ 4 →
        (∀ u : Fin n,
          ∃ tag : ι → (D.pi (u + 1) ((Nat.succ_le_of_lt u.isLt).trans R.ord_le)).Idx,
          (∀ i ∈ s, src i = some u → tag i ∈ Cubes.enlargeIter r
            ((D.pi (u + 1) ((Nat.succ_le_of_lt u.isLt).trans R.ord_le)).inner (R.Z (u + 1)))) ∧
          ∀ z ∈ Cubes.enlargeIter r
            ((D.pi (u + 1) ((Nat.succ_le_of_lt u.isLt).trans R.ord_le)).inner (R.Z (u + 1))),
            (#(s.filter fun i ↦ src i = some u ∧ tag i = z) : ℝ) ≤
              A * (K : ℝ) ^ d * (D.M : ℝ) ^ 4) →
        (∑ i ∈ s, a i * Real.log (T.ref (ord i) ^ (-2 : ℤ)) ^ p * q ^ ord i) ≤
          S.comparisonRate K * (1 + (R.historyVolume univ : ℝ)) := by
  let A' : ℝ := A * (2 * r + 1) ^ 4
  have hA' : 0 ≤ A' := by unfold A'; positivity
  filter_upwards [eventually_ge_atTop 1, S.eventually_sum_test_cost_le hb hp hq hq'
    (B * (M ^ 4 + A')) (max d 0 + v) j] with K hK hcost L C T hTK ht hb' D n R hn hy ι s src ord a
      ha hord hstop htag
  have hK₁ : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
  refine hcost T hTK ht hb' s ord a _ (Nat.cast_nonneg _) (fun i hi ↦ (ha i hi).1) ?_ ?_
  · -- A mark below the order `n - m - 1` would lie on an empty region.
    intro i hi
    have hi' := hord i hi
    cases hsrc : src i with
    | none =>
      rw [hsrc, Option.elim_none] at hi'
      omega
    | some u =>
      obtain ⟨tag, hmem, -⟩ := htag u
      have hu := hy.le_of_mem_enlargeIter_inner (Nat.succ_le_of_lt u.isLt) (hmem i hi hsrc)
      rw [hsrc, Option.elim_some] at hi'
      omega
  · -- The number of marks times the largest coefficient.
    have hcard := R.card_marks_le (by positivity) r s src hstop htag
    have hE₁ : 1 ≤ (K : ℝ) ^ max d 0 := Real.one_le_rpow hK₁ (le_max_right _ _)
    have hEd : (K : ℝ) ^ d ≤ (K : ℝ) ^ max d 0 :=
      Real.rpow_le_rpow_of_exponent_le hK₁ (le_max_left _ _)
    set P : ℝ := (R.historyVolume univ : ℝ)
    have hP : 0 ≤ P := Nat.cast_nonneg _
    have hmarks : (#s : ℝ) ≤ (M ^ 4 + A') * (K : ℝ) ^ max d 0 * (1 + P) := by
      calc
        (#s : ℝ) ≤ M ^ 4 * 1 * 1 + A' * (K : ℝ) ^ d * P :=
          hcard.trans_eq (by unfold A'; push_cast; ring)
        _ ≤ M ^ 4 * (K : ℝ) ^ max d 0 * (1 + P) + A' * (K : ℝ) ^ max d 0 * (1 + P) := by
          gcongr <;> linarith
        _ = _ := by ring
    calc
      ∑ i ∈ s, a i ≤ #s * (B * (K : ℝ) ^ v) := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun i hi ↦ (ha i hi).2
      _ ≤ (M ^ 4 + A') * (K : ℝ) ^ max d 0 * (1 + P) * (B * (K : ℝ) ^ v) := by gcongr
      _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hK₁)]; ring

end CoreLean.WilsonLoop
