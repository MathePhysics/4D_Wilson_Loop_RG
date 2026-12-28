module

public import CoreLean.WilsonLoop.FixedVolumeGap.Magnetic
public import CoreLean.WilsonLoop.FixedVolumeGap.Slice
public import CoreLean.WilsonLoop.FixedVolumeGap.Sparse
public import CoreLean.WilsonLoop.FixedVolumeGap.TransferPower
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.KernelHilbertSchmidt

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

* `CoreLean.WilsonLoop.hilbertSchmidtNormSq_commutator_projection_halfPeriodTransfer`: the identity
  of fv:278, from the Hilbert–Schmidt norm of an integral operator and the transfer-matrix
  identity (`lintegral_transferKernelPow_mul`, `sorry`).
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

/-- The partition function of `C_R` is that of [WL] on the cube of side `2 L^{m_T + K}`, the
normalisation of `B_K`. -/
theorem torusPartitionFn_cubeSides (K : ℕ) (β : ℝ) :
    torusPartitionFn G (cubeSides L mT K) β = partitionFunction G (2 * L ^ (mT + K)) β := by
  rw [← torusPartitionFn_const]
  congr 1
  exact funext (cubeSides_apply L mT K)

/-- **[FV] fv:278, closing two half-periods**: the square of the Hilbert–Schmidt norm of the
commutator of a magnetic projection `P_{m,K}` with the half-period operator `B_K` is the
probability, under the Gibbs measure of the four-dimensional cube `C_R`, that exactly one of the
slices at the times `0` and `R / 2` has the flux label `m`:
`‖[P_{m,K}, B_K]‖²_HS = 𝔼_{K,C_R} |𝟙{m(0) = m} - 𝟙{m(R/2) = m}|²`.

The commutator is the integral operator with the kernel `(𝟙_m(U) - 𝟙_m(V)) B_K(U, V)`, whose
Hilbert–Schmidt norm is its `L²` norm (`hilbertSchmidtNormSq_indicatorL_mul_sub_mul_indicatorL`);
`B_K(U, V)² = B_K(U, V) B_K(V, U)`, the kernel being real and symmetric
(`transferKernelPow_swap`), and the transfer-matrix identity
(`lintegral_transferKernelPow_mul_eq_torusGibbs`) closes the two half-periods `j = L^{m_T + K}`
into `C_R`, whose partition function cancels the normalisation of `B_K`.  Rests on the
Hilbert–Schmidt norm in a Hilbert basis (`hilbertSchmidtNormSq_eq_tsum_hilbertBasis`) and the
transfer-matrix identity (`lintegral_transferKernelPow_mul`). -/
theorem hilbertSchmidtNormSq_commutator_projection_halfPeriodTransfer (β : ℕ → ℝ) (K : ℕ)
    {c : G.UniversalCover} {δ : ℝ} {D : ℕ} (ℓ : FluxLabelling c δ D (spatialSides L mT K))
    (m : CoordinatePlane 3 → c.Γ) :
    (ℓ.projection m * halfPeriodTransfer G L mT β K -
        halfPeriodTransfer G L mT β K * ℓ.projection m).hilbertSchmidtNormSq =
      torusGibbs G (cubeSides L mT K) (β K)
        {U | ¬ (ℓ (U.slice 0) = m ↔ ℓ (U.slice (L ^ (mT + K) : ℕ)) = m)} := by
  set j := L ^ (mT + K)
  have hj : j ≠ 0 := pow_ne_zero _ (NeZero.ne L)
  set n := spatialSides L mT K
  set Z := partitionFunction G (2 * j) (β K)
  have hZ : 0 < Z := by
    have h := torusPartitionFn_pos G (cubeSides L mT K) (β K)
    rwa [torusPartitionFn_cubeSides] at h
  set s := ℓ.toFun ⁻¹' {m}
  set E := {p : TorusField G n × TorusField G n | ¬ (p.1 ∈ s ↔ p.2 ∈ s)}
  have hE : MeasurableSet E :=
    (((ℓ.measurableSet_preimage m).preimage measurable_fst).iff
      ((ℓ.measurableSet_preimage m).preimage measurable_snd)).compl
  -- `B_K` is the integral operator of `Z^{-1/2} T^j(U, V)`
  have hB : halfPeriodTransfer G L mT β K = kernelOperator (torusHaar G n)
      (((Real.sqrt Z)⁻¹ : ℂ) • kernelPow (torusHaar G n) (transferKernel G n (β K)) j) := by
    rw [kernelOperator_smul, ← transfer_pow G n (β K) hj]
    rfl
  -- its kernel squared is `Z⁻¹ T^j(U, V) T^j(V, U)`
  have hk (p : TorusField G n × TorusField G n) :
      ‖(((Real.sqrt Z)⁻¹ : ℂ) • kernelPow (torusHaar G n) (transferKernel G n (β K)) j) p‖ₑ ^ 2 =
        ENNReal.ofReal Z⁻¹ * ENNReal.ofReal
          (transferKernelPow G n (β K) j p * transferKernelPow G n (β K) j p.swap) := by
    rw [ContinuousMap.smul_apply, smul_eq_mul, kernelPow_transferKernel, transferKernelPow_swap,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
        (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hZ.le, Real.norm_eq_abs, sq_abs, sq]
  have hev : MeasurableSet {U : TorusField G (cubeSides L mT K) |
      ¬ (ℓ (U.slice 0) = m ↔ ℓ (U.slice (j : ℕ)) = m)} :=
    hE.preimage ((TorusField.continuous_slice 0).measurable.prodMk
      (TorusField.continuous_slice _).measurable)
  rw [hB, FluxLabelling.projection, hilbertSchmidtNormSq_indicatorL_mul_sub_mul_indicatorL]
  calc ∫⁻ p, E.indicator (fun p ↦ ‖(((Real.sqrt Z)⁻¹ : ℂ) •
          kernelPow (torusHaar G n) (transferKernel G n (β K)) j) p‖ₑ ^ 2) p
          ∂(torusHaar G n).prod (torusHaar G n)
      = ENNReal.ofReal Z⁻¹ * ∫⁻ p, E.indicator 1 p * ENNReal.ofReal
          (transferKernelPow G n (β K) j p * transferKernelPow G n (β K) j p.swap)
          ∂(torusHaar G n).prod (torusHaar G n) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ E
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hk, Pi.one_apply, one_mul]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, zero_mul, mul_zero]
    _ = ENNReal.ofReal Z⁻¹ * (ENNReal.ofReal (torusPartitionFn G (cubeSides L mT K) (β K)) *
          ∫⁻ U, E.indicator 1 (U.slice 0, U.slice (j : ZMod (2 * j)))
            ∂torusGibbs G (cubeSides L mT K) (β K)) := by
        rw [lintegral_transferKernelPow_mul_eq_torusGibbs G n (β K) hj hj (two_mul j).symm
          (measurable_one.indicator hE)]
    _ = torusGibbs G (cubeSides L mT K) (β K)
          {U | ¬ (ℓ (U.slice 0) = m ↔ ℓ (U.slice (j : ℕ)) = m)} := by
        rw [torusPartitionFn_cubeSides, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le),
          inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one, one_mul, ← lintegral_indicator_one hev]
        rfl

variable {G L mT}

/-- **The magnetic projections nearly commute with the half-period operator** ([FV] §4, fv:278:
`‖[P_{m,K}, B_K]‖_HS = o(1)`), for every coupling sequence growing at least linearly,
`β_K ≥ a K - C` with `a > 0` (the tuning of [W], fv:42), and every blocking factor `L ≥ 2`.

By fv:278 (`hilbertSchmidtNormSq_commutator_projection_halfPeriodTransfer`) the square of the
norm is the probability that the labels of the slices `0` and `R/2` of `C_R` differ; on the
sparse event they agree (`FluxLabelling.apply_slice_eq_of_isSparse`, [FV] `lem:correction`,
once the sides `2 L^{m_T + K}` exceed its radius), and the sparse event has probability tending to
one (`exists_tendsto_torusGibbs_not_isSparse`, [FV] `lem:sparse`). -/
theorem magneticCommutatorsVanish_of_le [NeZero N] (hL : 2 ≤ L) {β : ℕ → ℝ} {a C : ℝ} (ha : 0 < a)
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
