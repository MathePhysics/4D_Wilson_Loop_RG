module

public import CoreLean.WilsonLoop.Core.BlockMeanTransports
public import CoreLean.RetainedChainTransport
public import CoreLean.RetainedMeanTransportCovariance

@[expose] public section

/-!
# The domain of the mean — `def:group-mean`(i)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:group-mean`(i)) defines the mean
`m({𝐖_i})` of matrices `𝐖_i` for which there are `Y_i ∈ 𝔤^c` with `𝐖_i 𝐖_1⁻¹ = e^{iY_i}` and
`‖Y_i‖ ≤ 2ϱ_m`.  For the transports along the paths of `𝐆(y, x)` (`def:group-mean`(ii)) this file
states that domain, `RelativeAverage.MeanDomainAt`, on upstream's quotients
`𝐔(Γ_i) 𝐔(Γ_0)⁻¹` (`CoreLean.RelativeAverage.quotG`) and relative exponents
`Y_i = (1/i) log 𝐔(Γ_i) 𝐔(Γ_0)⁻¹` (`CoreLean.RelativeAverage.expsG`), and proves what the mean
transport rule of `Core/MeanTransport.lean` uses: the comparison with the quotients, gauge
invariance, closedness, the comparison with upstream's `GoodAt` and `MeanTransportChartAt`, and
the covariance and continuity of upstream's mean transports `CoreLean.RelativeAverage.trans` on
it.

## Main definitions

* `CoreLean.RelativeAverage.MeanDomainAt`: the domain of the mean of radius `ρ` of the transports
  along the paths of `𝐆(y, x)`: the quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` in the domain `‖· - 1‖ < 1` of
  the logarithm series and the relative exponents `‖Y_i‖ ≤ 2ρ`.

## Main statements

* `CoreLean.RelativeAverage.meanDomainAt_iff_exists_exp`: for `ρ ≤ 1/4` it is the Core's form,
  `𝐔(Γ_i) 𝐔(Γ_0)⁻¹ = e^{iY_i}` for some `Y_i` with `‖Y_i‖ ≤ 2ρ`.
* `CoreLean.RelativeAverage.meanDomainAt_of_norm_quotG_sub_one_le`: quotients within `ρ ≤ 1/2` of
  `1` lie in the domain (the hypothesis of the clause on `G` of `lem:group-mean`);
  `CoreLean.RelativeAverage.MeanDomainAt.norm_quotG_sub_one_le`: on it the quotients lie within
  `4ρ` of `1`; `CoreLean.RelativeAverage.meanDomainAt_iff_of_lt`: for `ρ < 1/4` it is cut out by
  these two closed conditions.
* `CoreLean.RelativeAverage.meanDomainAt_gauge_iff`: it is gauge invariant;
  `CoreLean.RelativeAverage.meanDomainAt_congr`: it reads the transports along the paths only;
  `CoreLean.RelativeAverage.isClosed_setOf_meanDomainAt`: it is closed for `ρ < 1/4`.
* `CoreLean.RelativeAverage.goodAt_of_forall_meanDomainAt`,
  `CoreLean.RelativeAverage.meanTransportChartAt_iff_forall_meanDomainAt`: upstream's `GoodAt`
  for `ρ < 2^{-11}`, and upstream's chart `MeanTransportChartAt` at `ρ = 2^{-10}`.
* `CoreLean.RelativeAverage.trans_gauge_of_meanDomainAt`: the covariance of the transports for
  gauge transformations unitary at the centre (`lem:group-mean`);
  `CoreLean.RelativeAverage.continuousOn_trans`: they are continuous on the domain
  (`CoreLean.MeanTransports.lipschitzOnWith_meanV`).

## Implementation notes

* **The reference path.**  The Core's condition is on `𝐖_i 𝐖_1⁻¹`; the quotients here are
  measured against the first path `firstG` of upstream's enumeration of `𝐆(y, x)`.  The mean does
  not depend on the order (`lem:group-mean`), but the domain does, through the choice of `𝐖_1`.
* **`Y_i ∈ 𝔤^c`.**  The Core's condition `Y_i ∈ 𝔤^c` is not asked, so the domain is the Core's
  for every group; for the fields with values in `G` it holds
  (`GaugeGroup.IsLogRadius.exps_mem_lie_of_norm_sub_one_le`).

## References

* Core, `def:group-mean`, `lem:group-mean`, `lem:moved-transports`(i).
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths BlockPaths BlockHolonomies RelativeAverage

/-! ### The domain of the mean -/

namespace RelativeAverage

variable {m : ℕ}

/-- **The domain of the mean of radius `ρ`** (Core, `def:group-mean`(i),(ii)): the quotients
`𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of the parallel transports along the paths of `𝐆(y, x)` lie in the domain
`‖· - 1‖ < 1` of the logarithm series, and their relative exponents
`Y_i = (1/i) log 𝐔(Γ_i) 𝐔(Γ_0)⁻¹` (`CoreLean.RelativeAverage.expsG`) have norms at most `2ρ`.
At the Core's radius `ρ = ϱ_m` this is the condition of `def:group-mean`(i) on the family
`𝐖_i = 𝐔(Γ_i)` with `𝐖_1 = 𝐔(Γ_0)`, the first path `firstG` of upstream's enumeration: a matrix
`Y` with `e^{iY} = 𝐖_i 𝐖_1⁻¹` and `‖Y‖ ≤ 2ρ` is the principal logarithm `Y_i`
(`RelativeAverage.meanDomainAt_iff_exists_exp`).  The Core's further condition `Y_i ∈ 𝔤^c` is not
asked; for the fields with values in `G` it holds
(`GaugeGroup.IsLogRadius.exps_mem_lie_of_norm_sub_one_le`, `GaugeGroup.IsLogRadius.mean_mem`). -/
def MeanDomainAt (V : Config N m) (y : Site m) (h : ℕ) (x : Pts h) (ρ : ℝ) : Prop :=
  ∀ i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1 ∧ ‖expsG V y h x i‖ ≤ 2 * ρ

namespace MeanDomainAt

variable {V : Config N m} {y : Site m} {h : ℕ} {x : Pts h} {ρ ρ' : ℝ}

/-- On the domain of the mean the quotients lie in the domain of the logarithm series. -/
theorem norm_quotG_sub_one_lt (hV : MeanDomainAt V y h x ρ) (i : Fin (nG h x)) :
    ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1 :=
  (hV i).1

/-- On the domain of the mean of radius `ρ` the relative exponents are at most `2ρ`. -/
theorem norm_expsG_le (hV : MeanDomainAt V y h x ρ) (i : Fin (nG h x)) :
    ‖expsG V y h x i‖ ≤ 2 * ρ :=
  (hV i).2

/-- The domain of the mean grows with the radius. -/
theorem mono (hV : MeanDomainAt V y h x ρ) (hρ : ρ ≤ ρ') : MeanDomainAt V y h x ρ' :=
  fun i ↦ ⟨hV.norm_quotG_sub_one_lt i, (hV.norm_expsG_le i).trans (by linarith)⟩

/-- **The quotients on the domain of the mean**: on the domain of radius `ρ` the quotients
`𝐔(Γ_i) 𝐔(Γ_0)⁻¹ = e^{iY_i}` lie within `4ρ` of `1`: within `e^{2ρ} - 1 ≤ 4ρ` for `ρ ≤ 1/4`
(`norm_quotG_sub_one_le_exp_norm_expsG_sub_one`), and within `1 < 4ρ` otherwise. -/
theorem norm_quotG_sub_one_le (hV : MeanDomainAt V y h x ρ) (i : Fin (nG h x)) :
    ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ 4 * ρ := by
  rcases le_or_gt ρ (1 / 4) with hρ | hρ
  · have hY := hV.norm_expsG_le i
    have hY₀ := norm_nonneg (expsG V y h x i)
    have h1 := norm_quotG_sub_one_le_exp_norm_expsG_sub_one (hV.norm_quotG_sub_one_lt i)
    have h2 := Real.abs_exp_sub_one_le (x := ‖expsG V y h x i‖)
      (by rw [abs_of_nonneg hY₀]; linarith)
    rw [abs_of_nonneg hY₀] at h2
    linarith [le_abs_self (Real.exp ‖expsG V y h x i‖ - 1)]
  · linarith [hV.norm_quotG_sub_one_lt i]

end MeanDomainAt

variable {V V' : Config N m} {y : Site m} {h : ℕ} {x : Pts h} {ρ : ℝ}

/-- **The domain of the mean in the Core's form** (Core, `def:group-mean`(i)): for `ρ ≤ 1/4`,
`𝐔(Γ_i) 𝐔(Γ_0)⁻¹ = e^{iY_i}` for some `Y_i` with `‖Y_i‖ ≤ 2ρ`: such a `Y_i`, of norm below
`log 2`, is the relative exponent (`CoreLean.LogM_exp`), and its exponential lies within
`e^{1/2} - 1 < 1` of `1`. -/
theorem meanDomainAt_iff_exists_exp (hρ : ρ ≤ 1 / 4) :
    MeanDomainAt V y h x ρ ↔ ∀ i, ∃ Y : Mat,
      NormedSpace.exp (Complex.I • Y) = ((quotG V y h x i : GLN) : Mat) ∧ ‖Y‖ ≤ 2 * ρ := by
  refine ⟨fun hV i ↦ ⟨_, (quotG_eq_exp_expsG (hV.norm_quotG_sub_one_lt i)).symm,
    hV.norm_expsG_le i⟩, fun hV i ↦ ?_⟩
  obtain ⟨Y, hY, hYρ⟩ := hV i
  have hlog : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hIY : ‖Complex.I • Y‖ < Real.log 2 := by rw [CoreLean.norm_I_smul]; linarith
  have hq : ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1 := by
    rw [← hY]
    refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans_lt ?_
    have := (Real.exp_lt_exp.2 hIY).trans_eq (Real.exp_log two_pos)
    linarith
  refine ⟨hq, ?_⟩
  rwa [expsG_apply, ← hY, LogM_exp hIY, smul_smul, one_div_mul_cancel Complex.I_ne_zero,
    one_smul]

/-- **Quotients near `1` lie in the domain of the mean** (Core, `lem:group-mean`, the clause on
`G`: "`‖𝐖_i𝐖_1⁻¹ - id‖ ≤ ϱ_m` ... then the condition holds"): if the quotients
`𝐔(Γ_i) 𝐔(Γ_0)⁻¹` lie within `ρ ≤ 1/2` of `1`, the relative exponents are at most `2ρ`
(`norm_expsG_apply_le`). -/
theorem meanDomainAt_of_norm_quotG_sub_one_le (hρ : ρ ≤ 1 / 2)
    (hq : ∀ i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ ρ) : MeanDomainAt V y h x ρ :=
  fun i ↦ ⟨(hq i).trans_lt (by linarith), (norm_expsG_apply_le ((hq i).trans hρ)).trans
    (by linarith [hq i])⟩

/-- **The domain of the mean of a small radius** in closed form: for `ρ < 1/4`, the quotients lie
within `4ρ` of `1` and the relative exponents are at most `2ρ`
(`MeanDomainAt.norm_quotG_sub_one_le`). -/
theorem meanDomainAt_iff_of_lt (hρ : ρ < 1 / 4) :
    MeanDomainAt V y h x ρ ↔
      ∀ i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ 4 * ρ ∧ ‖expsG V y h x i‖ ≤ 2 * ρ :=
  ⟨fun hV i ↦ ⟨hV.norm_quotG_sub_one_le i, hV.norm_expsG_le i⟩,
    fun hV i ↦ ⟨(hV i).1.trans_lt (by linarith), (hV i).2⟩⟩

/-- **The domain of the mean reads the transports along the paths only**: two configurations
with the same parallel transports along the paths of `𝐆(y, x)` have the same domain of the mean
at `x`. -/
theorem meanDomainAt_congr (hV : holG V y h x = holG V' y h x) :
    MeanDomainAt V y h x ρ ↔ MeanDomainAt V' y h x ρ := by
  simp only [MeanDomainAt, expsG_apply, quotG_eq_of_holG_eq hV]

/-- **The domain of the mean gives upstream's `GoodAt`** (Core, `def:group-mean`(i),
`lem:group-mean`): if every point `x` of the block lies in the domain of the mean of a radius
`ρ < 2^{-11}`, the transports from `y` are holomorphic and covariant in upstream's sense
(`CoreLean.RelativeAverage.GoodAt`: quotients in the domain of the logarithm, relative exponents
of norms smaller than `2^{-10}`).  `GoodAt` asks the exponents below `2^{-10}`, where the Core's
domain asks `‖Y_i‖ ≤ 2ϱ_m` (ledger #195): the radius `ρ < 2^{-11}` is optimal for the bound
`‖Y_i‖ ≤ 2ρ`. -/
theorem goodAt_of_forall_meanDomainAt (hρ : ρ < 1 / 2048) (hV : ∀ x, MeanDomainAt V y h x ρ) :
    GoodAt V y h :=
  ⟨fun x i ↦ (hV x).norm_quotG_sub_one_lt i, fun x ↦ (pi_norm_lt_iff (by norm_num)).2 fun i ↦
    ((hV x).norm_expsG_le i).trans_lt (by linarith)⟩

variable [NeZero m]

/-- **The domain of the mean is gauge invariant** (Core, the proof of `lem:group-mean`): the
quotients and the relative exponents of `𝐔^u` are those of `𝐔` conjugated by `u(y)`
(`CoreLean.RelativeAverage.quotG_gauge`, `CoreLean.RelativeAverage.expsG_gauge`), which preserves
the norms when `u(y)` is unitary. -/
theorem meanDomainAt_gauge_iff {u : Site m → GLN}
    (hu : ((u y : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    MeanDomainAt (V.gauge u) y h x ρ ↔ MeanDomainAt V y h x ρ := by
  simp only [MeanDomainAt, quotG_gauge, norm_Ad_sub_one hu, expsG_gauge,
    SupportCont.opNorm_Ad_unitary hu]

/-- **The domain of the mean is upstream's chart of the mean transports at the radius `2^{-10}`**
(`CoreLean.RelativeAverage.MeanTransportChartAt`, on which upstream proves the covariance
`CoreLean.RelativeAverage.trans_gauge_on_chart`). -/
theorem meanTransportChartAt_iff_forall_meanDomainAt :
    MeanTransportChartAt V y h ↔ ∀ x, MeanDomainAt V y h x (1 / 1024) := by
  unfold MeanTransportChartAt MeanDomainAt
  norm_num

end RelativeAverage

/-! ### The transports on the domain of the mean -/

namespace MeanTransports

/-- **The exponent of the mean is Lipschitz** on the families of exponents of norms at most
`2^{-9}`, with the constant `4`.  The constant is upstream's
(`CoreLean.MeanTransports.meanV_lipschitz`); the Core proves only that the mean is holomorphic
there (`lem:group-mean`), and its nearest bound is `lem:moved-transports`(i), with the constant
`16` on the exponents of norms at most `ϱ_G/2`. -/
theorem lipschitzOnWith_meanV {n : ℕ} (hn : 0 < n) :
    LipschitzOnWith 4 (meanV (N := N) (n := n)) (Metric.closedBall 0 (1 / 512)) := by
  refine LipschitzOnWith.of_dist_le_mul fun X hX X' hX' ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hX hX'
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  exact meanV_lipschitz hn hX' hX fun i ↦ norm_le_pi_norm (X - X') i

end MeanTransports

namespace RelativeAverage

variable {m : ℕ} [NeZero m]

/-- **The covariance of the mean transports** (Core, `lem:group-mean`, `def:transports`): on the
domain of the mean of a radius `ρ ≤ 2^{-10}`, `𝐔^u(y, x) = u(y) 𝐔(y, x) u(x)⁻¹` for every complex
gauge transformation `u` whose value at the centre `y` is unitary: the relative exponents, of norms
at most `2^{-9}`, are conjugated by `u(y)`
(upstream's `CoreLean.RetainedChainTransport.blockTransport_unitary_covariant`). -/
theorem trans_gauge_of_meanDomainAt {V : Config N m} {u : Site m → GLN} {y : Site m} {h : ℕ}
    {x : Pts h} {ρ : ℝ} (hu : ((u y : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hρ : ρ ≤ 1 / 1024) (hV : MeanDomainAt V y h x ρ) :
    trans (V.gauge u) y h x = u y * trans V y h x * (u (ofs y (offP h x)))⁻¹ :=
  RetainedChainTransport.blockTransport_unitary_covariant .mean V u y h x hu fun _ i ↦
    (hV.norm_expsG_le i).trans (by linarith)

/-- The quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` are continuous in the configuration. -/
theorem continuous_quotG (y : Site m) (h : ℕ) (x : Pts h) (i : Fin (nG h x)) :
    Continuous fun V : Config N m ↦ quotG V y h x i := by
  unfold quotG holG
  exact (RetainedUnit.continuous_hol _).mul (RetainedUnit.continuous_hol _).inv

/-- The relative exponents `Y_i = (1/i) log 𝐔(Γ_i) 𝐔(Γ_0)⁻¹` are continuous where the quotient
lies in the domain `‖· - 1‖ < 1` of the logarithm series (on which it is holomorphic). -/
theorem continuousOn_expsG_apply (y : Site m) (h : ℕ) (x : Pts h) (i : Fin (nG h x)) :
    ContinuousOn (fun V : Config N m ↦ expsG V y h x i)
      {V | ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1} :=
  ((analyticOnNhd_LogM (N := N)).continuousOn.comp
    (Units.continuous_val.comp (continuous_quotG y h x i)).continuousOn
      fun _ hV ↦ hV).const_smul (1 / Complex.I : ℂ)

/-- **The domain of the mean of a radius `ρ < 1/4` is closed**: there it is cut out by the closed
conditions `‖𝐔(Γ_i) 𝐔(Γ_0)⁻¹ - 1‖ ≤ 4ρ`, inside the domain of the logarithm series, and
`‖Y_i‖ ≤ 2ρ` (`RelativeAverage.meanDomainAt_iff_of_lt`). -/
theorem isClosed_setOf_meanDomainAt (y : Site m) (h : ℕ) (x : Pts h) {ρ : ℝ} (hρ : ρ < 1 / 4) :
    IsClosed {V : Config N m | MeanDomainAt V y h x ρ} := by
  simp only [meanDomainAt_iff_of_lt hρ, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun i ↦ ?_
  have hq : IsClosed {V : Config N m | ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ 4 * ρ} :=
    isClosed_le ((Units.continuous_val.comp (continuous_quotG y h x i)).sub
      continuous_const).norm continuous_const
  have hE : ContinuousOn (fun V : Config N m ↦ expsG V y h x i)
      {V | ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ 4 * ρ} :=
    (continuousOn_expsG_apply y h x i).mono fun _ hV ↦ Set.mem_ofPred.2 <|
      (Set.mem_ofPred.1 hV).trans_lt (by linarith)
  exact hE.preimage_isClosed_of_isClosed hq (isClosed_le continuous_norm continuous_const)

/-- **The mean transports are continuous on the domain of the mean** of a radius `ρ ≤ 2^{-10}`
(Core, `lem:group-mean`: the mean is holomorphic): there the relative exponents are continuous
(`continuousOn_expsG_apply`) and of norms at most `2^{-9}`, on which upstream's mean
`CoreLean.MeanTransports.meanV` is Lipschitz (`CoreLean.MeanTransports.lipschitzOnWith_meanV`). -/
theorem continuousOn_trans (y : Site m) (h : ℕ) (x : Pts h) {ρ : ℝ} (hρ : ρ ≤ 1 / 1024) :
    ContinuousOn (fun V : Config N m ↦ trans V y h x) {V | MeanDomainAt V y h x ρ} := by
  have hE : ContinuousOn (fun V : Config N m ↦ expsG V y h x) {V | MeanDomainAt V y h x ρ} :=
    continuousOn_pi.2 fun i ↦ (continuousOn_expsG_apply y h x i).mono fun _ hV ↦
      MeanDomainAt.norm_quotG_sub_one_lt hV i
  have hM := (MeanTransports.lipschitzOnWith_meanV (N := N) (card_ords_pos (offP h x))
    ).continuousOn.comp hE fun _ hV ↦ mem_closedBall_zero_iff.2 <|
      (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦
        (MeanDomainAt.norm_expsG_le hV i).trans (by linarith)
  simp only [trans, MeanTransports.mean]
  exact ((RetainedUnit.continuous_expU (N := N)).comp_continuousOn
    (hM.const_smul Complex.I)).mul (RetainedUnit.continuous_hol _).continuousOn

end RelativeAverage

end CoreLean
