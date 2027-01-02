module

public import CoreLean.WilsonLoop.Proof.BranchRadius
public import CoreLean.WilsonLoop.Proof.TwistedBonds

/-!
# Changing the real boundary argument at a paired reading

At a paired reading of a term at real arguments, let `h` be its boundary fields in run A, `k` those
in run B and `g`, `g'` the rotations to the coordinates of the integration variables. If `a` takes
the physical variables of run B to those of run A, the boundary fields of run B are read in run A
as `h' = Ad_{g a} Ad_{g'⁻¹} k`. Replacing `h` by `h'` in the term, with the pair and the rotations
of run A fixed, changes its value by at most `8 M D` (Supplement, `eq:boundary-radius`), where `M`
bounds the term on the product of its balls and the aligned discrepancies
`‖Ad_{g⁻¹} h - Ad_a Ad_{g'⁻¹} k‖` are at most `2 D d i`, with `d i` at most twice the radii.

## Main statements

* `norm_sub_le_of_aligned_boundary`: `eq:boundary-radius`, from the aligned discrepancies in the
  coordinates of the integration variables.
* `norm_sub_le_of_aligned_boundary_rotations`: the same, from the discrepancies `‖h - Ad_s k‖` of
  the boundary fields and `‖s g' - g a‖` of the rotations.
* `norm_sub_le_of_aligned_boundary_bonds`: the same, from the discrepancies of the bond variables
  `e^{-ih} P` and of the averages `P`.

## Implementation notes

The boundary fields lie in arbitrary complex normed spaces with linear isometries into the
matrices, for instance subspaces of matrices with their inclusions, so the term need not extend to
all matrices. The source takes for `D` the maximum of the aligned discrepancies divided by `d i`,
which satisfies the hypothesis of the first theorem when `d i ≥ 0`. The other two theorems test
upper bounds of these discrepancies, which is sufficient but not necessary.

The bound of the term on its balls, the bound of `h` by a third of the radii and the smallness of
the discrepancies are assumed here (expected from the proof of `eq:boundary-radius`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `eq:frame-axial`, `eq:frame-error`, `eq:boundary-radius`.
* Core (`BALABAN_CORE.tex`), `def:other-terms`, `eq:boundary-transport`, `eq:read-boundary-field`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Changing the boundary argument at a real paired reading** (Supplement,
`eq:boundary-radius`): let `T` be holomorphic and bounded by `M` on the product of the balls of
radii `r i ≥ d i / 2`, and let `‖h i‖ ≤ r i / 3`. Let `h' i` be the field `k i` of the other run
read through the rotations `g`, `g'` and the transformation `a`. If the discrepancies
`‖Ad_{g⁻¹} h - Ad_a Ad_{g'⁻¹} k‖` in the coordinates of the integration variables are at most
`2 D d i`, with `D ≤ 1 / 24`, then `‖T h' - T h‖ ≤ 8 M D`. The bounds on `T`, on `h` and on the
discrepancies are assumed here (expected from the proof of `eq:boundary-radius`). -/
theorem norm_sub_le_of_aligned_boundary
    {ι F : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : ∀ i, E i →ₗᵢ[ℂ] Mat)
    {T : (∀ i, E i) → F} {r d : ι → ℝ} {M D : ℝ}
    (hr : ∀ i, 0 < r i) (hdr : ∀ i, d i ≤ 2 * r i) (hD : 0 ≤ D) (hD' : D ≤ 1 / 24)
    (hT : DifferentiableOn ℂ T (Set.univ.pi fun i ↦ Metric.ball 0 (r i)))
    (hM : ∀ x ∈ Set.univ.pi fun i ↦ Metric.ball (0 : E i) (r i), ‖T x‖ ≤ M)
    (h h' : ∀ i, E i) (k : ι → Mat) (g g' a : ι → GLN)
    (hg : ∀ i, IsU (g i)) (hh : ∀ i, ‖h i‖ ≤ r i / 3)
    (halign : ∀ i, e i (h' i) = Ad (g i * a i) (Ad (g' i)⁻¹ (k i)))
    (hδ : ∀ i, ‖Ad (g i)⁻¹ (e i (h i)) - Ad (a i) (Ad (g' i)⁻¹ (k i))‖ ≤ 2 * D * d i) :
    ‖T h' - T h‖ ≤ 8 * M * D := by
  refine Complex.norm_sub_le_eight_mul hr hD hD' hT hM hh fun i ↦ ?_
  -- in the coordinates of the integration variables the rotation of run A cancels
  have hrot : Ad (g i)⁻¹ (e i (h i) - e i (h' i)) =
      Ad (g i)⁻¹ (e i (h i)) - Ad (a i) (Ad (g' i)⁻¹ (k i)) := by
    rw [Ad_sub, halign, Ad_mul, Ad_inv_Ad]
  calc ‖h' i - h i‖ = ‖Ad (g i)⁻¹ (e i (h i) - e i (h' i))‖ := by
        rw [SupportCont.opNorm_Ad_unitary (hg i).inv, ← map_sub, LinearIsometry.norm_map,
          norm_sub_rev]
    _ ≤ 2 * D * d i := by rw [hrot]; exact hδ i
    _ ≤ 2 * D * (2 * r i) := by gcongr; exact hdr i
    _ = 4 * D * r i := by ring

/-- **The same change from the discrepancies of the fields and of the rotations** (Supplement,
before `eq:boundary-radius`): in `norm_sub_le_of_aligned_boundary` the aligned discrepancy may be
replaced by its upper bound `‖h - Ad_s k‖ + 2 ‖s g' - g a‖ ‖k‖`, for any unitary `s`. -/
theorem norm_sub_le_of_aligned_boundary_rotations
    {ι F : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : ∀ i, E i →ₗᵢ[ℂ] Mat)
    {T : (∀ i, E i) → F} {r d : ι → ℝ} {M D : ℝ}
    (hr : ∀ i, 0 < r i) (hdr : ∀ i, d i ≤ 2 * r i) (hD : 0 ≤ D) (hD' : D ≤ 1 / 24)
    (hT : DifferentiableOn ℂ T (Set.univ.pi fun i ↦ Metric.ball 0 (r i)))
    (hM : ∀ x ∈ Set.univ.pi fun i ↦ Metric.ball (0 : E i) (r i), ‖T x‖ ≤ M)
    (h h' : ∀ i, E i) (k : ι → Mat) (g g' s a : ι → GLN)
    (hg : ∀ i, IsU (g i)) (hg' : ∀ i, IsU (g' i))
    (hs : ∀ i, IsU (s i)) (ha : ∀ i, IsU (a i))
    (hh : ∀ i, ‖h i‖ ≤ r i / 3)
    (halign : ∀ i, e i (h' i) = Ad (g i * a i) (Ad (g' i)⁻¹ (k i)))
    (hδ : ∀ i, ‖e i (h i) - Ad (s i) (k i)‖ +
      2 * ‖((s i * g' i : GLN) : Mat) - (g i * a i : GLN)‖ * ‖k i‖ ≤ 2 * D * d i) :
    ‖T h' - T h‖ ≤ 8 * M * D :=
  norm_sub_le_of_aligned_boundary e hr hdr hD hD' hT hM h h' k g g' a hg hh halign fun i ↦
    (norm_Ad_inv_sub_Ad_mul_inv_le (hg i) (hg' i) (hs i) (ha i) _ _).trans (hδ i)

/-- **The same change from the bond variables** (Supplement, `eq:frame-axial` and
`eq:boundary-radius`): for self-adjoint fields of norm at most `1 / 2`, the discrepancy
`‖h i - Ad_{s i} k i‖` in `norm_sub_le_of_aligned_boundary_rotations` may be replaced by twelve
times the sum of the discrepancies of the bond variables `e^{-ih} P`, `e^{-ik} Q` and of the
averages `P`, `Q`, aligned by `s` at the initial and by `t` at the terminal vertex of each bond.
The bounds on `T`, on `h`, `k` and on the discrepancies are assumed here (expected from the proof of
`eq:boundary-radius`). The bound `‖h i‖ ≤ 1 / 2` follows from `‖h i‖ ≤ r i / 3` when the radii are
at most `1`. -/
theorem norm_sub_le_of_aligned_boundary_bonds
    {ι F : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : ∀ i, E i →ₗᵢ[ℂ] Mat)
    {T : (∀ i, E i) → F} {r d : ι → ℝ} {M D : ℝ}
    (hr : ∀ i, 0 < r i) (hdr : ∀ i, d i ≤ 2 * r i) (hD : 0 ≤ D) (hD' : D ≤ 1 / 24)
    (hT : DifferentiableOn ℂ T (Set.univ.pi fun i ↦ Metric.ball 0 (r i)))
    (hM : ∀ x ∈ Set.univ.pi fun i ↦ Metric.ball (0 : E i) (r i), ‖T x‖ ≤ M)
    (h h' : ∀ i, E i) (k : ι → Mat) (g g' s a : ι → GLN)
    (hg : ∀ i, IsU (g i)) (hg' : ∀ i, IsU (g' i))
    (hs : ∀ i, IsU (s i)) (ha : ∀ i, IsU (a i))
    (hh : ∀ i, ‖h i‖ ≤ r i / 3)
    (halign : ∀ i, e i (h' i) = Ad (g i * a i) (Ad (g' i)⁻¹ (k i)))
    (P Q t : ι → GLN)
    (hP : ∀ i, IsU (P i)) (hQ : ∀ i, IsU (Q i)) (ht : ∀ i, IsU (t i))
    (hsa : ∀ i, IsSelfAdjoint (e i (h i))) (hsk : ∀ i, IsSelfAdjoint (k i))
    (hh₀ : ∀ i, ‖h i‖ ≤ 1 / 2) (hk : ∀ i, ‖k i‖ ≤ 1 / 2)
    (hδ : ∀ i, 12 * (‖(boundaryBond (e i (h i)) (P i) : Mat) -
        (s i * boundaryBond (k i) (Q i) * (t i)⁻¹ : GLN)‖ +
      ‖(P i : Mat) - (s i * Q i * (t i)⁻¹ : GLN)‖) +
      2 * ‖((s i * g' i : GLN) : Mat) - (g i * a i : GLN)‖ * ‖k i‖ ≤ 2 * D * d i) :
    ‖T h' - T h‖ ≤ 8 * M * D :=
  norm_sub_le_of_aligned_boundary_rotations e hr hdr hD hD' hT hM h h' k g g' s a hg hg' hs ha hh
    halign fun i ↦ (add_le_add_left (norm_sub_Ad_le_of_boundaryBond (hP i) (hQ i) (hs i) (ht i)
      (hsa i) (hsk i) (((e i).norm_map _).trans_le (hh₀ i)) (hk i)) _).trans (hδ i)

end CoreLean.WilsonLoop
