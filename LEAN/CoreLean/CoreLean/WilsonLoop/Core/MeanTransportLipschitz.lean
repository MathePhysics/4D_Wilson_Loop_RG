module

public import CoreLean.RetainedChainTransport
public import CoreLean.RetainedCloseTransports
public import CoreLean.StepPartsReal
public import CoreLean.WilsonLoop.Core.AxialSmallnessBetweenOp
public import CoreLean.WilsonLoop.Core.MeanDomain
public import CoreLean.WilsonLoop.Core.StraightLiftPerturbation
public import CoreLean.WilsonLoop.Core.TranslatedTransports
public import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary

/-!
# The block transports are Lipschitz in the configuration, up to a change of gauge

Let `V`, `W` be configurations which, on the bonds of the block of `y` with half side `h`, are
unitary and within `δ` of each other in the operator norm. The paths of `𝐆(y, x)` have at most `4h`
bonds, so that the holonomies along them differ by at most `4hδ`. On the chart of the mean
transports (`MeanTransportChartAt`) the group mean is a Lipschitz function of the holonomies, with a
constant which does not depend on the number of paths, and the mean transports differ by at most
`388 h δ`.

If `V` is close to the gauge transform `W^s` instead, the covariance of the transports gives
`‖V_𝔱(y, x) s(x) - s(y) W_𝔱(y, x)‖ ≤ 388 h δ`. With `V = P(U_A)`, `W = P(U_B)` this is the bound of
`‖κ_A(x) s(x) - s̄(x) κ_B(x)‖` by the discrepancy of the averages on a block, used in the Supplement
before `eq:frame-error`.

## Main statements

* `RelativeAverage.norm_holG_sub_le`, `norm_quotG_sub_le`, `norm_expsG_sub_le`: the holonomies of
  the paths of `𝐆(y, x)`, their quotients and the relative exponents.
* `RelativeAverage.MeanTransportChartAt.isU_trans`: the mean transports are unitary on their chart.
* `RelativeAverage.norm_trans_sub_le`, `RetainedGauge.norm_blockTransport_sub_le`: the transports
  of two close configurations.
* `RelativeAverage.norm_trans_mul_sub_le`, `RetainedGauge.norm_blockTransport_mul_sub_le`: the same
  up to a change of gauge.

## Implementation notes

The estimates are at real arguments, where the configurations and the gauge transformations are
unitary. Unitarity is assumed on the bonds and at the sites of the block only; off the block the
configurations are replaced by `1` in the proofs (`RetainedCloseTransports.extend`). The chart is
assumed for both configurations, not derived from small plaquettes, and there is no condition on
`δ`. `WilsonLoop.exists_norm_mean_transport_sub_le` (Core, `eq:old-tests-transports`) is the
comparison of two fields of a scale with small plaquettes and a small distance, without a change of
gauge, with a constant depending on `L` and `G`.

In `388 = 4 · 12 · 8 + 4` the factors are the constants of the mean and of the logarithm and the
number `8h` of bonds of a quotient; the last term comes from the `4h` bonds of the first path.

## References

* Core (`BALABAN_CORE.tex`), `def:group-mean`, `def:transports`, `eq:argument-gauge`.
* Supplement (`BALABAN_SUPPLEMENT.tex`), `sec:composition-comparisons`, `eq:frame-error`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n] {V W : Config N n} {y : Site n} {h : ℕ} {δ : ℝ}

open LatticePaths BlockPaths AxialReference MeanTransports

namespace RelativeAverage

/-! ### The paths of a block -/

/-- A configuration which is unitary on the bonds of a block, set to `1` at the other bonds, is a
gauge field. -/
private theorem isGaugeField_extend
    (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z)) :
    (RetainedCloseTransports.extend {z | Bm y h z} V).IsGaugeField := fun μ z ↦ by
  unfold RetainedCloseTransports.extend
  split_ifs with hz
  · exact hV μ z hz.1 hz.2
  · exact Submonoid.one_mem _

private theorem extend_apply {z : Site n} {μ : Fin 4} (hz : Bm y h z)
    (hz' : Bm y h (z + unit n μ)) :
    V μ z = RetainedCloseTransports.extend {z | Bm y h z} V μ z :=
  (RetainedCloseTransports.extend_val (B := {z | Bm y h z}) V ⟨z, μ, true⟩ hz hz').symm

/-- The centre of a block lies in it. -/
private theorem bm_self (hn : 4 * h + 2 ≤ n) : Bm y h y := by
  simpa only [ofs_zero] using bm_ofs (y := y) hn (inM_zero h)

/-- A block of positive half side has a bond, so that a bound of norms on its bonds is
nonnegative. -/
private theorem nonneg_of_norm_le_block (hn : 4 * h + 2 ≤ n) (hh : h ≠ 0)
    (hd : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → ‖((V μ z : GLN) : Mat) - (W μ z : GLN)‖ ≤ δ) :
    0 ≤ δ := by
  have hM : InM h (Pi.single (0 : Fin 4) 1) := fun σ ↦ by
    by_cases hσ : σ = 0
    · subst hσ; simp only [Pi.single_eq_same]; omega
    · simp only [Pi.single_eq_of_ne hσ]; omega
  have hz := bm_ofs (y := y) hn hM
  rw [AverageHolo.ofs_single, one_smul] at hz
  exact (norm_nonneg _).trans (hd 0 y (bm_self hn) hz)

/-- The holonomies along the paths of `𝐆(y, x)` of a configuration which is unitary on the bonds of
the block are unitary. -/
theorem isU_holG (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z))
    (hn : 4 * h + 2 ≤ n) (x : Pts h) (Γ : Ords (offP h x)) : IsU (holG V y h x Γ) := by
  rw [holG_local hn (fun _ _ ↦ extend_apply) x Γ]
  exact hol_isU (isGaugeField_extend hV) _

/-- The holonomies of two configurations, unitary and close to each other on the bonds of the block,
along a path of `𝐆(y, x)`, which has at most `4h` bonds. -/
theorem norm_holG_sub_le (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z))
    (hW : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (W μ z)) (hn : 4 * h + 2 ≤ n)
    (hd : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → ‖((V μ z : GLN) : Mat) - (W μ z : GLN)‖ ≤ δ)
    (x : Pts h) (Γ : Ords (offP h x)) :
    ‖((holG V y h x Γ : GLN) : Mat) - (holG W y h x Γ : GLN)‖ ≤ 4 * h * δ := by
  have hlen : ((stair y (offP h x) (ordG h x Γ) 0).length : ℝ) ≤ 4 * h := by
    exact_mod_cast length_stairG h y x Γ
  have hδ : 0 ≤ 4 * h * δ ∧ (stair y (offP h x) (ordG h x Γ) 0).length * δ ≤ 4 * h * δ := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp_all
    · have := nonneg_of_norm_le_block hn hh hd
      exact ⟨by positivity, by gcongr⟩
  rcases eq_or_ne N 0 with rfl | hN
  · exact (norm_of_subsingleton _).trans_le hδ.1
  have : NeZero N := ⟨hN⟩
  have hnd : (ordG h x Γ).Nodup := (ordG_perm h x Γ).nodup_iff.2 (by decide)
  have hV' := isGaugeField_extend hV
  have hW' := isGaugeField_extend hW
  rw [holG_local hn (fun _ _ ↦ extend_apply) x Γ (V := V),
    holG_local hn (fun _ _ ↦ extend_apply) x Γ (V := W)]
  refine (Config.norm_hol_sub_hol_le (fun b _ ↦ (val_isU hW' b).norm_le_one)
    (fun b _ ↦ (val_isU hV' b).norm_le_one) fun b hb ↦ ?_).trans hδ.2
  obtain ⟨hb₀, hb₁⟩ := stair_in_block hn (offP_inM h x) _ hnd b hb
  refine Config.norm_val_sub_val_le hV' hW' (R := {z | Bm y h z}) (fun μ z hz hz' ↦ ?_) hb₀ hb₁
  rw [← extend_apply hz hz', ← extend_apply hz hz']
  exact hd μ z hz hz'

/-- The quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of two configurations, unitary and close to each other on the
bonds of the block. -/
theorem norm_quotG_sub_le (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z))
    (hW : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (W μ z)) (hn : 4 * h + 2 ≤ n)
    (hd : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → ‖((V μ z : GLN) : Mat) - (W μ z : GLN)‖ ≤ δ)
    (x : Pts h) (i : Fin (nG h x)) :
    ‖((quotG V y h x i : GLN) : Mat) - (quotG W y h x i : GLN)‖ ≤ 8 * h * δ := by
  have hhol := norm_holG_sub_le hV hW hn hd x
  refine (norm_mul_sub_mul_le_of_isU (isU_holG hV hn x _) (isU_holG hW hn x _).inv).trans ?_
  rw [WilsonLoop.norm_inv_sub_inv_of_isU (isU_holG hV hn x _) (isU_holG hW hn x _)]
  linarith [hhol (enumG h x i), hhol (firstG h x)]

/-! ### The chart of the mean transports -/

namespace MeanTransportChartAt

/-- The chart of the mean transports is invariant under unitary gauge transformations. -/
theorem gauge (hV : MeanTransportChartAt V y h) {s : Site n → GLN} (hs : IsU (s y)) :
    MeanTransportChartAt (V.gauge s) y h := by
  rw [meanTransportChartAt_iff_forall_meanDomainAt] at hV ⊢
  exact fun x ↦ (meanDomainAt_gauge_iff hs).2 (hV x)

/-- On the chart the quotients lie within `2^{-8}` of `1`. -/
theorem norm_quotG_sub_one_le (hV : MeanTransportChartAt V y h) (x : Pts h) (i : Fin (nG h x)) :
    ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ 1 / 256 :=
  ((meanTransportChartAt_iff_forall_meanDomainAt.1 hV x).norm_quotG_sub_one_le i).trans
    (by norm_num)

/-- The relative exponents of a configuration which is unitary on the bonds of the block are
self-adjoint on the chart. -/
theorem isSelfAdjoint_expsG (hV : MeanTransportChartAt V y h)
    (hU : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z)) (hn : 4 * h + 2 ≤ n) (x : Pts h)
    (i : Fin (nG h x)) : IsSelfAdjoint (expsG V y h x i) := by
  have e : expsG V y h x i = -(Complex.I • LogM ((quotG V y h x i : GLN) : Mat)) := by
    rw [expsG_apply, one_div, Complex.inv_I, neg_smul]
  have hL := (hV x i).2
  rw [e, norm_neg, CoreLean.norm_I_smul] at hL
  rw [e]
  exact conjTranspose_neg_I_smul_LogM ((isU_holG hU hn x _).mul (isU_holG hU hn x _).inv)
    (hV x i).1 (hL.trans_lt (by norm_num))

/-- The exponent of the mean transport of a configuration which is unitary on the bonds of the block
is self-adjoint on the chart. -/
theorem isSelfAdjoint_meanV_expsG (hV : MeanTransportChartAt V y h)
    (hU : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z)) (hn : 4 * h + 2 ≤ n)
    (x : Pts h) : IsSelfAdjoint (meanV (expsG V y h x)) :=
  RetainedUnit.meanV_herm (card_ords_pos _) (fun i ↦ (hV x i).2) (hV.isSelfAdjoint_expsG hU hn x)

/-- The mean transports of a configuration which is unitary on the bonds of the block are unitary on
the chart. `RetainedUnit.trans_unitary` is the case of a configuration with values in a gauge group
and the smaller chart `GoodAt`; `WilsonLoop.isU_trans_of_plaqBoundHS` assumes small plaquettes
instead of the chart. -/
theorem isU_trans (hV : MeanTransportChartAt V y h)
    (hU : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z)) (hn : 4 * h + 2 ≤ n) (x : Pts h) :
    IsU (trans V y h x) :=
  (isU_expU_I_smul (hV.isSelfAdjoint_meanV_expsG hU hn x)).mul (isU_holG hU hn x _)

end MeanTransportChartAt

/-! ### The mean transports of two close configurations -/

/-- The relative exponents of two configurations, unitary and close to each other on the bonds of
the block, on the chart of the mean transports. -/
theorem norm_expsG_sub_le (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z))
    (hW : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (W μ z)) (hn : 4 * h + 2 ≤ n)
    (hVc : MeanTransportChartAt V y h) (hWc : MeanTransportChartAt W y h)
    (hd : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → ‖((V μ z : GLN) : Mat) - (W μ z : GLN)‖ ≤ δ)
    (x : Pts h) (i : Fin (nG h x)) :
    ‖expsG V y h x i - expsG W y h x i‖ ≤ 96 * h * δ := by
  have hL := LogM_lip ((hVc.norm_quotG_sub_one_le x i).trans (by norm_num))
    ((hWc.norm_quotG_sub_one_le x i).trans (by norm_num))
  rw [expsG_apply, expsG_apply, ← smul_sub, norm_smul, one_div, norm_inv, Complex.norm_I,
    _root_.inv_one, one_mul]
  linarith [norm_quotG_sub_le hV hW hn hd x i]

/-- **The mean transports of two close configurations** (Supplement, before `eq:frame-error`; Core,
`def:transports`): if two configurations are unitary and within `δ` of each other on the bonds of
the block of `y`, and both lie in the chart of the mean transports there, their mean transports from
`y` to the points of the block are within `388 h δ` of each other, `h` the half side of the
block. -/
theorem norm_trans_sub_le (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z))
    (hW : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (W μ z)) (hn : 4 * h + 2 ≤ n)
    (hVc : MeanTransportChartAt V y h) (hWc : MeanTransportChartAt W y h)
    (hd : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → ‖((V μ z : GLN) : Mat) - (W μ z : GLN)‖ ≤ δ)
    (x : Pts h) :
    ‖((trans V y h x : GLN) : Mat) - (trans W y h x : GLN)‖ ≤ 388 * h * δ := by
  have hVs := hVc.isSelfAdjoint_meanV_expsG hV hn x
  have hWs := hWc.isSelfAdjoint_meanV_expsG hW hn x
  have hmean : ‖meanV (expsG V y h x) - meanV (expsG W y h x)‖ ≤ 4 * (96 * h * δ) :=
    meanV_lipschitz (card_ords_pos _) (fun i ↦ (hWc x i).2) (fun i ↦ (hVc x i).2)
      (norm_expsG_sub_le hV hW hn hVc hWc hd x)
  have hexp := (norm_expU_sub_expU_le hVs hWs).trans hmean
  have hhol := norm_holG_sub_le hV hW hn hd x (firstG h x)
  exact (norm_mul_sub_mul_le_of_isU (isU_expU_I_smul hVs) (isU_holG hW hn x _)).trans
    ((add_le_add hexp hhol).trans_eq (by ring))

end RelativeAverage

/-! ### The two transport rules -/

namespace RetainedGauge

open RelativeAverage

/-- The transport of a configuration which is unitary on the bonds of the block is unitary, for the
mean rule on its chart. -/
theorem isU_blockTransport (t : TransportRule)
    (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z)) (hn : 4 * h + 2 ≤ n)
    (hVc : t = .mean → MeanTransportChartAt V y h) (x : Pts h) :
    IsU (blockTransport t V y h x) := by
  cases t with
  | axial => exact isU_holG hV hn x _
  | mean => exact (hVc rfl).isU_trans hV hn x

/-- **The transports of two close configurations**, `norm_trans_sub_le` for both transport rules of
Core `def:transports`. The chart is needed for the mean rule only. -/
theorem norm_blockTransport_sub_le (t : TransportRule)
    (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z))
    (hW : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (W μ z))
    (hn : 4 * h + 2 ≤ n) (hVc : t = .mean → MeanTransportChartAt V y h)
    (hWc : t = .mean → MeanTransportChartAt W y h)
    (hd : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → ‖((V μ z : GLN) : Mat) - (W μ z : GLN)‖ ≤ δ)
    (x : Pts h) :
    ‖((blockTransport t V y h x : GLN) : Mat) - (blockTransport t W y h x : GLN)‖ ≤
      388 * h * δ := by
  cases t with
  | axial =>
    have hhol := norm_holG_sub_le hV hW hn hd x (suppOrd h x)
    have h₀ := (norm_nonneg _).trans hhol
    exact hhol.trans (by linarith)
  | mean => exact norm_trans_sub_le hV hW hn (hVc rfl) (hWc rfl) hd x

/-- **The transports of two configurations close up to a change of gauge** (Supplement, before
`eq:frame-error`; Core, `eq:argument-gauge`): if `V`, `W` are unitary on the bonds of the block of
`y` and `s` at its sites, and `V` is within `δ` of the gauge transform `W^s` on these bonds, then
`‖V_𝔱(y, x) s(x) - s(y) W_𝔱(y, x)‖ ≤ 388 h δ` at the points `x` of the block. The chart is needed
for the mean rule only, where it is assumed for `V` and `W`. -/
theorem norm_blockTransport_mul_sub_le (t : TransportRule) {s : Site n → GLN}
    (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z))
    (hW : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (W μ z)) (hs : ∀ z, Bm y h z → IsU (s z))
    (hn : 4 * h + 2 ≤ n)
    (hVc : t = .mean → MeanTransportChartAt V y h) (hWc : t = .mean → MeanTransportChartAt W y h)
    (hd : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) →
      ‖((V μ z : GLN) : Mat) - (W.gauge s μ z : GLN)‖ ≤ δ) (x : Pts h) :
    ‖((blockTransport t V y h x * s (ofs y (offP h x)) : GLN) : Mat) -
      (s y * blockTransport t W y h x : GLN)‖ ≤ 388 * h * δ := by
  have hy := hs y (bm_self hn)
  have hcov := RetainedChainTransport.blockTransport_unitary_covariant t W s y h x hy
    fun ht i ↦ (hWc ht x i).2
  rw [← inv_mul_cancel_right (s y * blockTransport t W y h x) (s (ofs y (offP h x))), ← hcov,
    Units.val_mul, Units.val_mul, ← sub_mul,
    CStarRing.norm_mul_mem_unitary _ (hs _ (bm_ofs hn (offP_inM h x)))]
  exact norm_blockTransport_sub_le t hV
    (fun μ z hz hz' ↦ ((hs z hz).mul (hW μ z hz hz')).mul (hs _ hz').inv) hn hVc
    (fun ht ↦ (hWc ht).gauge hy) hd x

end RetainedGauge

namespace RelativeAverage

/-- **The mean transports of two configurations close up to a change of gauge**,
`RetainedGauge.norm_blockTransport_mul_sub_le` for the mean rule: the term
`‖κ_A(x) s(x) - s̄(x) κ_B(x)‖` of the Supplement, before `eq:frame-error`. -/
theorem norm_trans_mul_sub_le {s : Site n → GLN}
    (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (V μ z))
    (hW : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → IsU (W μ z)) (hs : ∀ z, Bm y h z → IsU (s z))
    (hn : 4 * h + 2 ≤ n) (hVc : MeanTransportChartAt V y h)
    (hWc : MeanTransportChartAt W y h)
    (hd : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) →
      ‖((V μ z : GLN) : Mat) - (W.gauge s μ z : GLN)‖ ≤ δ) (x : Pts h) :
    ‖((trans V y h x * s (ofs y (offP h x)) : GLN) : Mat) - (s y * trans W y h x : GLN)‖ ≤
      388 * h * δ :=
  RetainedGauge.norm_blockTransport_mul_sub_le .mean hV hW hs hn (fun _ ↦ hVc) (fun _ ↦ hWc) hd x

end RelativeAverage

end CoreLean
