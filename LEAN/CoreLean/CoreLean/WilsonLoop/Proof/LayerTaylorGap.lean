module

import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Proof.YoungLayerMesh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Taylor terms in the gap between two minima

## Main definitions

`DomainSeq.layerMeshSum` is the weighted layer count of Supplement `eq:two-minima`
for a sequence of domains.

## Main statements

* `DomainSeq.sum_site_mesh_eq` converts a sum over fine sites into this weighted count.
  `Label.sum_site_mesh_eq` specialises the identity to the sequence of a label.
* `DomainSeq.abs_sum_le_mul_layerMeshSum` sums pointwise bounds with the same weights.
* `Label.abs_re_action_sub_le_of_taylor` sums the quadratic term and the integral
  remainder in the first bound of `eq:two-minima`, assuming the Taylor identity
  after stationarity and the two pointwise estimates.

## Implementation notes

In Supplement `prop:two-minima`, both configurations live on the lattice of run A.
The second is the gauge-aligned average of the minimiser of run B. The first bound
uses `b = 2(β₀ - β)` and gives the gap hypothesis of
`StoppingTerms.ComponentHistory.abs_action_sub_le_of_young` for `prop:two-run-stopping`.

Each site contributes once to the sum. The fourth power of the spacing ratio
cancels the number of fine sites in a cell. The estimate of the remainder applies
to the entire site sum at each point of the segment, so the sum stays inside the
integral and no integrability assumption is needed.

## References

Core `eq:layers`, `def:minimal`. Supplement `eq:core-minimiser-distance`,
`prop:two-minima`, `eq:two-minima`, `prop:two-run-stopping`.
-/

@[expose] public section

open Finset MeasureTheory

namespace CoreLean.WilsonLoop

namespace DomainSeq

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT}

/-- The weighted layer count of Supplement `eq:two-minima` for a domain sequence.
The right side of `norm_action_sub_le_of_blockBracket_le` in Core is
`6 * B * D.layerMeshSum β` by `rfl`. -/
noncomputable def layerMeshSum (D : DomainSeq S e he R) (b : ℝ) : ℝ :=
  ∑ j : Fin (S.k + 1), (#(D.layer j (Nat.le_of_lt_succ j.isLt)) : ℝ) *
    (S.spacing 0 / S.spacing j) ^ b

/-- The site count at the start of the proof of Supplement `prop:two-minima`,
as an equality for any real exponent. Each point of the layer `Γ_j` of Core
`eq:layers` accounts for `(L^j)^4` sites of the fine lattice. -/
theorem sum_site_mesh_eq (D : DomainSeq S e he R) (b : ℝ) :
    (∑ y : Site S.size, (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ (4 + b)) =
      D.layerMeshSum b := by
  let j : Site S.size → Fin (S.k + 1) := fun x ↦
    ⟨_, Nat.lt_succ_of_le (D.toDomSeq.sc_le x)⟩
  unfold layerMeshSum
  refine (sum_fiberwise' univ j (fun i ↦
    (S.spacing 0 / S.spacing i) ^ (4 + b))).symm.trans ?_
  refine sum_congr rfl fun i _ ↦ ?_
  have hi := Nat.le_of_lt_succ i.isLt
  -- The fibre consists of all fine sites in the cells of Γᵢ.
  have hset : univ.filter (fun x ↦ j x = i) =
      (S.cells i hi).unionSites (D.layer i hi) := by
    ext x
    rw [D.unionSites_layer, D.mem_sdiff_iff_eq_sc,
      mem_filter, and_iff_right (mem_univ _), Fin.ext_iff, eq_comm]
  -- The fourth power of this identity cancels the cell volume.
  have hdiv : (S.L : ℝ) ^ i.val * (S.spacing 0 / S.spacing i) = 1 := by
    rw [← mul_div_assoc, ← S.spacing_eq_pow_mul, div_self (S.spacing_pos i).ne']
  have hpos := div_pos (S.spacing_pos 0) (S.spacing_pos i)
  rw [sum_const, nsmul_eq_mul, hset, CubeGrid.card_unionSites, S.cells_side,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, add_comm (4 : ℝ),
    ← Nat.cast_ofNat (R := ℝ) (n := 4), Real.rpow_add_natCast hpos.ne',
    mul_mul_mul_comm, ← mul_pow, hdiv, one_pow, mul_one]

/-- The summation bound at the start of Supplement `prop:two-minima`. The fourth
power of the mesh ratio accounts for the number of sites in each cell. -/
theorem abs_sum_le_mul_layerMeshSum (D : DomainSeq S e he R) {b A : ℝ}
    {f : Site S.size → ℝ}
    (hf : ∀ y, |f y| ≤ A * (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ (4 + b)) :
    |∑ y, f y| ≤ A * D.layerMeshSum b := by
  refine (abs_sum_le_sum_abs f univ).trans ?_
  rw [← D.sum_site_mesh_eq, mul_sum]
  exact sum_le_sum fun y _ ↦ hf y

end DomainSeq

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- The layer count of a label in Supplement `eq:two-minima` is that of its domain sequence. -/
theorem layerMeshSum_eq_toDomainSeq (d : Label C n) (b : ℝ) :
    d.layerMeshSum b = d.toDomainSeq.layerMeshSum b := rfl

/-- The site count of Supplement `prop:two-minima` for the sequence of a label. -/
theorem sum_site_mesh_eq (d : Label C n) (b : ℝ) :
    (∑ y : Site C.size,
      (C.spacing 0 / C.spacing (d.toDomainSeq.toDomSeq.sc y)) ^ (4 + b)) =
      d.layerMeshSum b :=
  d.toDomainSeq.sum_site_mesh_eq b

/-- Summation for the first bound of Supplement `eq:two-minima`. The identity
`ht` is assumed here (expected from the Taylor expansion in `prop:two-minima`
after the linear term vanishes by Core `def:minimal`(i)). The bounds `hq` and
`hr` are also assumed here (expected from `eq:core-minimiser-distance` and the
operator estimates in `prop:two-minima`). In that application `Q` includes the
half-Hessian correction and `R` is the signed pairing at each site after
covariant summation by parts. -/
theorem abs_re_action_sub_le_of_taylor (d : Label C n) {N : ℕ} [NeZero N]
    (U V : Config N C.size) (Q : Site C.size → ℝ) (R : ℝ → Site C.size → ℝ)
    {b B E : ℝ}
    (ht : (action V).re - (action U).re =
      (∑ y, Q y) + ∫ t in (0 : ℝ)..1, ∑ y, R t y)
    (hq : ∀ y, |Q y| ≤ B *
      (C.spacing 0 / C.spacing (d.toDomainSeq.toDomSeq.sc y)) ^ (4 + b))
    (hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, |R t y| ≤ E *
      (C.spacing 0 / C.spacing (d.toDomainSeq.toDomSeq.sc y)) ^ (4 + b)) :
    |(action V).re - (action U).re| ≤ (B + E) * d.layerMeshSum b := by
  rw [ht, layerMeshSum_eq_toDomainSeq, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (d.toDomainSeq.abs_sum_le_mul_layerMeshSum hq) ?_)
  have hR : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖∑ y, R t y‖ ≤ E * d.toDomainSeq.layerMeshSum b := by
    rw [Set.uIoc_of_le zero_le_one]
    intro t ht'
    rw [Real.norm_eq_abs]
    exact d.toDomainSeq.abs_sum_le_mul_layerMeshSum (hr t (Set.Ioc_subset_Icc_self ht'))
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hR

end Label

end CoreLean.WilsonLoop
