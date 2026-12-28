module

public import CoreLean.WilsonLoop.FixedVolumeGap.Magnetic
public import CoreLean.WilsonLoop.FixedVolumeGap.Slice
public import CoreLean.WilsonLoop.FixedVolumeGap.Sparse

/-!
# The magnetic projections nearly commute with the half-period operator

[FV] §4 (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:276–279): for the magnetic projection
`P_{m,K}` (multiplication by the indicator of the flux label `m` of the spatial field) and the
half-period operator `B_K = T_K^{R/(2h_K)} / √Z_K(C_R)`,

`‖[P_{m,K}, B_K]‖²_HS = 𝔼_{K,C_R} |𝟙{m(0) = m} - 𝟙{m(R/2) = m}|² = o(1)`.

The identity closes two half-periods into the four-dimensional cube `C_R`, whose slices at the
times `0` and `R/2` are the two arguments of the kernel of `B_K`
(`hilbertSchmidtNormSq_commutator_projection_halfPeriodTransfer`).  On the sparse event the labels
of all the slices agree (`FluxLabelling.apply_slice_eq_of_isSparse`, [FV] `lem:correction`), and
the sparse event has probability tending to one (`exists_tendsto_torusGibbs_not_isSparse`, [FV]
`lem:sparse`) for couplings growing at least linearly in `K`.

## Main statements

* `CoreLean.WilsonLoop.hilbertSchmidtNormSq_commutator_projection_halfPeriodTransfer` (`sorry`):
  the identity of fv:278.
* `CoreLean.WilsonLoop.magneticCommutatorsVanish_of_le`: the commutator estimate
  (`MagneticCommutatorsVanish`) for every coupling sequence `β_K ≥ a K - C`, `a > 0`, and `L ≥ 2`.

## Implementation notes

The four-dimensional cube `C_R` has the sides `(2 L^{m_T + K}, n_K)`, the time first, with the
spatial sides `n_K = spatialSides L mT K`, as in `traceNorm_transfer_pow`; the half period is
`L^{m_T + K}` steps.
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier] (L mT : ℕ) [NeZero L]

/-- The sides `(2 L^{m_T + K}, n_K)` of the four-dimensional cube `C_R` at the cutoff `K`, the time
first: the spatial cube `n_K = spatialSides L mT K` and the period `R / h_K = 2 L^{m_T + K}`. -/
abbrev cubeSides (K : ℕ) : Fin 4 → ℕ :=
  Fin.cons (2 * L ^ (mT + K)) (spatialSides L mT K)

omit [NeZero L] in
theorem cubeSides_apply (K : ℕ) (i : Fin 4) : cubeSides L mT K i = 2 * L ^ (mT + K) :=
  Fin.cases rfl (fun _ ↦ rfl) i

/-- **[FV] fv:278, closing two half-periods**: the square of the Hilbert–Schmidt norm of the
commutator of a magnetic projection `P_{m,K}` with the half-period operator `B_K` is the
probability, under the Gibbs measure of the four-dimensional cube `C_R`, that exactly one of the
slices at the times `0` and `R / 2` has the flux label `m`:
`‖[P_{m,K}, B_K]‖²_HS = 𝔼_{K,C_R} |𝟙{m(0) = m} - 𝟙{m(R/2) = m}|²`.

The commutator is the integral operator with the kernel `(𝟙_m(U) - 𝟙_m(V)) B_K(U, V)`, whose
Hilbert–Schmidt norm is its `L²` norm; `B_K(U, V)² = B_K(U, V) B_K(V, U)` (the kernel is real
and symmetric), and the integral of `B_K(U, V) B_K(V, U)` against a function of `(U, V)` is the
integral over the fields of `C_R` of that function of its slices at `0` and `R/2`, divided by
`Z_K(C_R)` (the kernel of `T_K^j` composes the temporal bonds of `j` steps; the case of the
constant function is `traceNorm_transfer_pow`).  Lattice and functional analysis: the
Hilbert–Schmidt norm of an integral operator (`hilbertSchmidtNormSq_eq_tsum_hilbertBasis`) and
the transfer-matrix identity; no estimate of the construction is needed. -/
theorem hilbertSchmidtNormSq_commutator_projection_halfPeriodTransfer (β : ℕ → ℝ) (K : ℕ)
    {c : G.UniversalCover} {δ : ℝ} {D : ℕ} (ℓ : FluxLabelling c δ D (spatialSides L mT K))
    (m : CoordinatePlane 3 → c.Γ) :
    (ℓ.projection m * halfPeriodTransfer G L mT β K -
        halfPeriodTransfer G L mT β K * ℓ.projection m).hilbertSchmidtNormSq =
      torusGibbs G (cubeSides L mT K) (β K)
        {U | ¬ (ℓ (U.slice 0) = m ↔ ℓ (U.slice (L ^ (mT + K) : ℕ)) = m)} := by
  -- the Hilbert–Schmidt norm read in a Hilbert basis, and the transfer-matrix identity, whose
  -- case of the constant function is the trace of a power of the transfer operator
  have _ := @ContinuousLinearMap.hilbertSchmidtNormSq_eq_tsum_hilbertBasis.{0, 0, 0, 0}
  have _ := @traceNorm_transfer_pow
  sorry

variable {G L mT}

/-- **The magnetic projections nearly commute with the half-period operator** ([FV] §4, fv:278:
`‖[P_{m,K}, B_K]‖_HS = o(1)`), for every coupling sequence growing at least linearly,
`β_K ≥ a K - C` with `a > 0` (the tuning of [W], fv:42), and every blocking factor `L ≥ 2`.

By fv:278 (`hilbertSchmidtNormSq_commutator_projection_halfPeriodTransfer`) the square of the
norm is the probability that the labels of the slices `0` and `R/2` of `C_R` differ; on the
sparse event they agree (`FluxLabelling.apply_slice_eq_of_isSparse`, [FV] `lem:correction`,
once the sides `2 L^{m_T + K}` exceed its radius), and the sparse event has probability tending to
one (`exists_tendsto_torusGibbs_not_isSparse`, [FV] `lem:sparse`). -/
theorem magneticCommutatorsVanish_of_le (hL : 2 ≤ L) {β : ℕ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hβ : ∀ K, a * K - C ≤ β K) : MagneticCommutatorsVanish G L mT β := by
  intro c
  obtain ⟨δ₀, hδ₀, hlabel⟩ := FluxLabelling.apply_slice_eq_of_isSparse (G := G) (c := c) (d := 3)
    (by norm_num)
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ ↦ ?_⟩
  obtain ⟨k, hk⟩ :=
    exists_tendsto_torusGibbs_not_isSparse (G := G) hδ L mT (cubeSides_apply L mT) ha hβ
  obtain ⟨D₀, hD₀⟩ := hlabel δ hδ hδδ₀ k
  refine ⟨D₀, fun D hD ℓ m ↦ ?_⟩
  obtain ⟨R, hR⟩ := hD₀ D hD
  simp_rw [hilbertSchmidtNormSq_commutator_projection_halfPeriodTransfer]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hk R)
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop R] with K hK
  have hRK : R < 2 * L ^ (mT + K) :=
    (Nat.lt_pow_self hL).trans_le <| (Nat.pow_le_pow_right (by omega) (by omega)).trans
      (Nat.le_mul_of_pos_left _ two_pos)
  refine measure_mono fun U hU ↦ ?_
  by_contra hsparse
  exact hU (Iff.of_eq (congrArg (· = m)
    (hR _ (spatialSides L mT K) hRK (fun _ ↦ hRK) (ℓ K) U (not_not.1 hsparse) _ _)))

end WilsonLoop

end CoreLean
