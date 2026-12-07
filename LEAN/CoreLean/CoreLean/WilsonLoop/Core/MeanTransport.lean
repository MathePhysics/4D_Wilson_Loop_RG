import CoreLean.WilsonLoop.Core.AxialTransport
import CoreLean.WilsonLoop.Core.BlockMeanTransports
import CoreLean.AverageHoloLogRel
import CoreLean.ChartLog
import CoreLean.GroupMeanHolo
import CoreLean.RelativeAverageG
import CoreLean.RetainedAdmissibleTransformation
import CoreLean.RetainedChainTransport

/-!
# The mean transport rule — `def:transports`, the rule `m`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:group-mean`(ii), `def:transports`)
defines the mean transport `𝐔_m(y, x) = m({𝐔(Γ)}_{Γ ∈ 𝐆(y, x)})` of a field on `T^{(n)}` from the
centre `y` of a block of order one to a point `x` of the block: the group mean of
`def:group-mean`(i) of the parallel transports along the paths of `𝐆(y, x)`, one path for every
order of the coordinates, "whenever the mean is defined".  The step of the Core uses this rule
("Throughout this subsection the mean transports are used, 𝔱 = m", the start of the subsection
of `def:step-setting`).  This file makes it a `CoreLean.WilsonLoop.TransportRule`.

## Main definitions

* `CoreLean.GaugeGroup.IsMeanRadius`: a radius `ρ ∈ (0, 2^{-10})` of `G` for which the mean
  transports of a configuration with values in `G`, whose quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` lie within
  `ρ` of `1`, lie in `G` (`lem:group-mean`, the clause on the elements of `G`);
  `CoreLean.GaugeGroup.meanRadius`: one such radius for a compact group.
* `CoreLean.WilsonLoop.Scales.blockPt`: a point of `T^{(n)}` as a point of upstream's block
  `CoreLean.BlockPaths.Pts ((L - 1) / 2)` of the centre of its block of order one.
* `CoreLean.WilsonLoop.Scales.meanTrans`: the mean transport `𝐔(y, x)` of a configuration,
  upstream's `CoreLean.RelativeAverage.trans` at the centre `y` of the block of order one of `x`.
* `CoreLean.WilsonLoop.Scales.MeanDomain`: the domain of the mean, the configurations whose
  quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of the paths of `𝐆(y, x)` lie within `ρ` of `1`;
  `CoreLean.WilsonLoop.Scales.MeanDomainOnBlock`: the domain of the mean at every point of a block
  of order one.
* `CoreLean.WilsonLoop.TransportRule.meanOfRadius`: the mean transport rule on the domain of a
  radius `ρ`, extended off it by the axial rule; `CoreLean.WilsonLoop.TransportRule.mean`: the
  rule of the radius `meanRadius G` of a compact group.

## Main statements

* `CoreLean.RelativeAverage.trans_gauge_of_norm_quotG_sub_one_le`: the covariance
  `m({u 𝐖_i v}) = u m({𝐖_i}) v` of the transports for `u` unitary at the centre
  (`lem:group-mean`); `CoreLean.RelativeAverage.continuousOn_trans`: the transports are continuous
  on the domain of the mean;
  `CoreLean.RelativeAverage.meanTransportChartAt_of_norm_quotG_sub_one_le`: quotients within
  `2^{-10}` of `1` give upstream's `CoreLean.RelativeAverage.MeanTransportChartAt`.
* `CoreLean.WilsonLoop.Scales.meanDomain_gauge_iff`: the domain is gauge invariant;
  `CoreLean.WilsonLoop.Scales.isClosed_setOf_meanDomain`: it is closed;
  `CoreLean.WilsonLoop.Scales.meanDomain_congr`: it reads the field on the block only;
  `CoreLean.WilsonLoop.Scales.meanDomain_of_plaqBoundHS`: small plaquettes on the block give it.
* `CoreLean.WilsonLoop.Scales.norm_expsG_le_of_meanDomain`: on the domain of radius `ρ` the
  relative exponents are at most `2ρ`; `CoreLean.WilsonLoop.Scales.goodAt_of_meanDomainOnBlock`,
  `CoreLean.WilsonLoop.Scales.meanTransportChartAt_of_meanDomainOnBlock`: the domain of the mean
  on a whole block (`CoreLean.WilsonLoop.Scales.MeanDomainOnBlock`) gives upstream's
  `CoreLean.RelativeAverage.GoodAt` (radius `ρ < 2^{-11}`) and
  `CoreLean.RelativeAverage.MeanTransportChartAt` (radius `ρ ≤ 2^{-10}`).
* `CoreLean.WilsonLoop.Scales.meanTrans_eq_blockTransport`: the mean transport is upstream's
  `CoreLean.RetainedGauge.blockTransport .mean`.
* `CoreLean.WilsonLoop.TransportRule.mean_transport_of_meanDomain`: on the domain the rule is the
  Core's mean transport; `CoreLean.WilsonLoop.TransportRule.mean_transport_of_not_meanDomain`: off
  it, the axial transport; `CoreLean.WilsonLoop.TransportRule.meanOfRadius_transport_eq`: the
  rules of two radii agree where both domains hold.

## Implementation notes

* **The total extension.**  The Core's `m` is partial: the mean of `def:group-mean`(i) is defined
  only where the relative exponents `Y_i` are small, and `TransportRule` asks a total rule.  Off
  the domain, the rule here is the axial transport `ax`.  Since the domain is gauge invariant
  (the quotients of `𝐔^u` are those of `𝐔` conjugated by the unitary `u(y)`), the extension is
  covariant for every gauge transformation; the constant `1` would not be.  The fields the Core
  feeds to `m` in the step have small plaquettes, hence quotients near `1`
  (`CoreLean.RelativeAverage.norm_quotG_sub_one_le_of_plaqBoundHS`, the proof of
  `lem:axial-smallness`): they lie in the domain once the plaquette bound is small relative to
  `GaugeGroup.meanRadius G` (`Scales.meanDomain_of_plaqBoundHS`; smallness constants depending on
  `G` and `L`, as in the Core).
* **Analytic statements.**  `Scales.meanTrans` (upstream's `CoreLean.RelativeAverage.trans`) is the
  Core's `m` on the Core's whole domain and is holomorphic there; `TransportRule.mean` jumps at the
  edge of its domain.  Analytic or derivative statements downstream should use `Scales.meanTrans`
  or `trans`, not `TransportRule.mean`.
* **The radius.**  The domain asks `‖𝐔(Γ_i) 𝐔(Γ_0)⁻¹ - 1‖ ≤ ρ` with `ρ < 2^{-10}`, so that the
  relative exponents have norms at most `2ρ < 2^{-9}`, inside the ball on which upstream's mean
  `CoreLean.MeanTransports.meanV` is unique, covariant and holomorphic; and `ρ` small enough that
  the mean of elements of `G` lies in `G` (upstream's `CoreLean.RelativeAverage.G_radius`, whose
  radius depends on `G` only, like `ϱ_m`).  The Core's domain `‖Y_i‖ ≤ 2ϱ_m` can be larger.  Any
  such radius gives a rule (`TransportRule.meanOfRadius`), and the rules of two radii agree where
  both domains hold (`TransportRule.meanOfRadius_transport_eq`).
* **The values** lie in `G`, as `TransportRule` asks; the complex transports of the fields of
  `𝒢_c`, which the Core uses for analyticity, are not covered.
* **The points of a block.**  Upstream's transports index the points of a block by
  `CoreLean.BlockPaths.Pts h`, `h = (L - 1) / 2`, through their offsets `offP` from the centre;
  `Scales.blockPt` is the point of offsets `Scales.axialOffset`.

## References

* Core, `def:group-mean`, `lem:group-mean`, `def:transports`, `def:axial-gauge`,
  `def:block-paths`(i), the start of the subsection of `def:step-setting`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths LatticeKappa BlockPaths BlockHolonomies RelativeAverage

/-! ### The radius of the domain of the mean -/

namespace GaugeGroup

/-- A **radius of the domain of the mean transports** of `G` (Core, `def:group-mean`(i),
`lem:group-mean`): `0 < ρ < 2^{-10}`, and the mean transport `m({𝐔(Γ)}_{Γ ∈ 𝐆(y, x)})` of a
configuration with values in `G` whose quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` lie within `ρ` of `1` lies in
`G` (`lem:group-mean`: "If all `𝐖_i` lie in `G` and `‖𝐖_i𝐖_1⁻¹ - id‖ ≤ ϱ_m` ... the mean lies in
`G`").  The bound `2^{-10}` keeps the relative exponents in the ball `‖Y_i‖ < 2^{-9}` on which
the mean is unique, covariant and holomorphic. -/
structure IsMeanRadius (G : GaugeGroup N) (ρ : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < ρ
  /-- The radius is smaller than `2^{-10}`. -/
  lt_inv_1024 : ρ < 1 / 1024
  /-- The mean transports of a configuration with values in `G` whose quotients lie within `ρ` of
  `1` lie in `G`. -/
  trans_mem : ∀ {m : ℕ} [NeZero m] {V : Config N m} {y : Site m} {h : ℕ} {x : Pts h},
    IsGField G V → (∀ i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ ρ) →
      trans V y h x ∈ G.carrier

namespace IsMeanRadius

variable {G : GaugeGroup N} {ρ ρ' : ℝ}

/-- A smaller positive radius is a radius of the domain of the mean. -/
theorem mono (hρ : G.IsMeanRadius ρ) (h₀ : 0 < ρ') (h : ρ' ≤ ρ) : G.IsMeanRadius ρ' :=
  ⟨h₀, h.trans_lt hρ.lt_inv_1024, fun hV hq ↦ hρ.trans_mem hV fun i ↦ (hq i).trans h⟩

/-- A radius of the domain of the mean is at most `2^{-10}`. -/
theorem le_inv_1024 (hρ : G.IsMeanRadius ρ) : ρ ≤ 1 / 1024 := hρ.lt_inv_1024.le

end IsMeanRadius

/-- **The domain of the mean transports has a radius** for a closed group: upstream's
`CoreLean.RelativeAverage.G_radius` (`lem:group-mean` for elements of `G`). -/
theorem exists_isMeanRadius_of_isClosed {G : GaugeGroup N} (hG : IsClosed G.mats) :
    ∃ ρ, G.IsMeanRadius ρ := by
  obtain ⟨r, hr, htr, -⟩ := G_radius G hG
  exact ⟨min r (1 / 2048), lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun hV hq ↦ htr hV fun i ↦ (hq i).trans (min_le_left _ _)⟩

/-- The domain of the mean transports of a compact group has a radius. -/
theorem exists_isMeanRadius (G : GaugeGroup N) [CompactSpace G.carrier] :
    ∃ ρ, G.IsMeanRadius ρ :=
  exists_isMeanRadius_of_isClosed G.isClosed_mats

/-- **The radius of the domain of the mean transports** of a compact group: a radius as in
`GaugeGroup.IsMeanRadius`, which depends on `G` only, like the Core's `ϱ_m`. -/
def meanRadius (G : GaugeGroup N) [CompactSpace G.carrier] : ℝ :=
  G.exists_isMeanRadius.choose

/-- `GaugeGroup.meanRadius G` is a radius of the domain of the mean transports. -/
theorem isMeanRadius_meanRadius (G : GaugeGroup N) [CompactSpace G.carrier] :
    G.IsMeanRadius G.meanRadius :=
  G.exists_isMeanRadius.choose_spec

/-- The radius of the domain of the mean transports is positive. -/
theorem meanRadius_pos (G : GaugeGroup N) [CompactSpace G.carrier] : 0 < G.meanRadius :=
  G.isMeanRadius_meanRadius.pos

/-- The radius of the domain of the mean transports is smaller than `2^{-10}`. -/
theorem meanRadius_lt (G : GaugeGroup N) [CompactSpace G.carrier] : G.meanRadius < 1 / 1024 :=
  G.isMeanRadius_meanRadius.lt_inv_1024

end GaugeGroup

/-! ### The transports on the domain of the mean -/

namespace RelativeAverage

variable {m : ℕ} [NeZero m]

/-- **The covariance of the mean transports** (Core, `lem:group-mean`, `def:transports`): if the
quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of the paths of `𝐆(y, x)` lie within `2^{-10}` of `1`, then
`𝐔^u(y, x) = u(y) 𝐔(y, x) u(x)⁻¹` for every complex gauge transformation `u` whose value at the
centre `y` is unitary: the relative exponents, of norms at most `2^{-9}`, are conjugated by `u(y)`
(upstream's `CoreLean.RetainedChainTransport.blockTransport_unitary_covariant`). -/
theorem trans_gauge_of_norm_quotG_sub_one_le {V : Config N m} {u : Site m → GLN} {y : Site m}
    {h : ℕ} {x : Pts h} (hu : ((u y : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hq : ∀ i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ 1 / 1024) :
    trans (V.gauge u) y h x = u y * trans V y h x * (u (ofs y (offP h x)))⁻¹ :=
  RetainedChainTransport.blockTransport_unitary_covariant .mean V u y h x hu fun _ i ↦
    (norm_expsG_apply_le ((hq i).trans (by norm_num))).trans (by linarith [hq i])

/-- **Quotients near `1` give upstream's chart of the mean transports**
(`CoreLean.RelativeAverage.MeanTransportChartAt`, on which upstream proves the covariance
`CoreLean.RelativeAverage.trans_gauge_on_chart`): if the quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of the paths
of `𝐆(y, x)` lie within `ρ ≤ 2^{-10}` of `1` for every point `x` of the block, they lie in the
domain of the logarithm and the relative exponents have norms at most `2^{-9}`. -/
theorem meanTransportChartAt_of_norm_quotG_sub_one_le {V : Config N m} {y : Site m} {h : ℕ}
    {ρ : ℝ} (hρ : ρ ≤ 1 / 1024) (hq : ∀ x i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ ρ) :
    MeanTransportChartAt V y h := fun x i ↦
  ⟨(hq x i).trans_lt (by linarith), (norm_expsG_apply_le ((hq x i).trans (by linarith))).trans
    (by linarith [hq x i])⟩

/-- The quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` are continuous in the configuration. -/
theorem continuous_quotG (y : Site m) (h : ℕ) (x : Pts h) (i : Fin (nG h x)) :
    Continuous fun V : Config N m ↦ quotG V y h x i := by
  unfold quotG holG
  exact (RetainedUnit.continuous_hol _).mul (RetainedUnit.continuous_hol _).inv

/-- **The domain of the mean is closed**: the configurations whose quotients
`𝐔(Γ_i) 𝐔(Γ_0)⁻¹` lie within `ρ` of `1`. -/
theorem isClosed_setOf_norm_quotG_sub_one_le (y : Site m) (h : ℕ) (x : Pts h) (ρ : ℝ) :
    IsClosed {V : Config N m | ∀ i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ ρ} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le
    ((Units.continuous_val.comp (continuous_quotG y h x i)).sub continuous_const).norm
    continuous_const

/-- **The mean transports are continuous on the domain of the mean** (Core, `lem:group-mean`: the
mean is holomorphic): on the open set of the configurations whose quotients
`𝐔(Γ_i) 𝐔(Γ_0)⁻¹` lie within `2^{-10}` of `1`, the relative exponents are continuous (the
logarithm series is holomorphic on `‖W - 1‖ < 1`) and of norms smaller than `2^{-9}`, where
upstream's mean `CoreLean.MeanTransports.meanV` is holomorphic
(`CoreLean.MeanTransports.meanV_differentiableAt`). -/
theorem continuousOn_trans (y : Site m) (h : ℕ) (x : Pts h) :
    ContinuousOn (fun V : Config N m ↦ trans V y h x)
      {V | ∀ i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1 / 1024} := by
  set D := {V : Config N m | ∀ i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1 / 1024}
  have hE : ContinuousOn (fun V : Config N m ↦ expsG V y h x) D := by
    refine continuousOn_pi.2 fun i ↦ ?_
    have hq : ContinuousOn (fun V : Config N m ↦ LogM ((quotG V y h x i : GLN) : Mat)) D :=
      (analyticOnNhd_LogM (N := N)).continuousOn.comp
        (Units.continuous_val.comp (continuous_quotG y h x i)).continuousOn fun V hV ↦
          show ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1 from (hV i).trans (by norm_num)
    exact hq.const_smul (1 / Complex.I : ℂ)
  have hEb (V) (hV : V ∈ D) : ‖expsG V y h x‖ < 1 / 512 := by
    refine (pi_norm_lt_iff (by norm_num)).2 fun i ↦ ?_
    have hVi : ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1 / 1024 := hV i
    exact (norm_expsG_apply_le (hVi.le.trans (by norm_num))).trans_lt (by linarith)
  have hM : ContinuousOn (fun V : Config N m ↦ MeanTransports.meanV (expsG V y h x)) D :=
    fun V hV ↦ ContinuousAt.comp_continuousWithinAt
      (g := MeanTransports.meanV (N := N) (n := nG h x))
      (MeanTransports.meanV_differentiableAt (N := N) (n := nG h x) (card_ords_pos _)
        (hEb V hV)).continuousAt (hE V hV)
  simp only [trans, MeanTransports.mean]
  exact ((RetainedUnit.continuous_expU (N := N)).comp_continuousOn
    (hM.const_smul Complex.I)).mul (RetainedUnit.continuous_hol _).continuousOn

end RelativeAverage

namespace WilsonLoop

/-! ### The points of a block in upstream's coordinates -/

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- A point `x` of `T^{(n)}` as a point of upstream's block `CoreLean.BlockPaths.Pts h`,
`h = (L - 1) / 2`, of the centre of its block of order one: the point of offsets
`Scales.axialOffset` (`CoreLean.WilsonLoop.Scales.offP_blockPt`). -/
def blockPt (z : Site (S.cellNum n)) : Pts ((S.L - 1) / 2) :=
  fun μ ↦ ⟨(S.axialOffset hn z μ + ((S.L - 1) / 2 : ℕ)).toNat, by
    have := S.natAbs_axialOffset_le hn z μ
    omega⟩

/-- The offsets of `Scales.blockPt` are those of the point from the centre of its block. -/
@[simp]
theorem offP_blockPt (z : Site (S.cellNum n)) :
    offP _ (S.blockPt hn z) = S.axialOffset hn z := by
  funext μ
  have := S.natAbs_axialOffset_le hn z μ
  simp only [offP, blockPt]
  omega

/-- The centre of the block plus the offsets of `Scales.blockPt` is the point. -/
@[simp]
theorem ofs_offP_blockPt (z : Site (S.cellNum n)) :
    ofs (S.blockCentre n hn z) (offP _ (S.blockPt hn z)) = z := by
  rw [offP_blockPt, ofs_axialOffset]

/-- The centre of a block is the centre `ctr` of upstream's block. -/
theorem blockPt_of_blockCentre_eq {z : Site (S.cellNum n)} (h : S.blockCentre n hn z = z) :
    S.blockPt hn z = ctr _ := by
  refine offP_inj _ ?_
  rw [offP_blockPt, offP_ctr]
  funext μ
  simp [axialOffset, h]

/-- **The points of upstream's block are the points of the block of order one**: the point at the
offsets of `x : Pts h` from the centre of the block of order one of `z` is `x`. -/
@[simp]
theorem blockPt_ofs_blockCentre (z : Site (S.cellNum n)) (x : Pts ((S.L - 1) / 2)) :
    S.blockPt hn (ofs (S.blockCentre n hn z) (offP _ x)) = x := by
  refine offP_inj _ ?_
  rw [offP_blockPt, S.axialOffset_ofs_blockCentre hn fun μ ↦ ?_]
  have := offP_inM _ x μ
  omega

/-! ### The mean transport and the domain of the mean -/

/-- **The mean transport** `𝐔(y, x) = m({𝐔(Γ)}_{Γ ∈ 𝐆(y, x)})` of a configuration on `T^{(n)}`
from the centre `y` of the block of order one of a point `x` to `x` (Core, `def:group-mean`(ii)):
upstream's `CoreLean.RelativeAverage.trans`.  It is the Core's mean on the Core's whole domain
(relative exponents in the ball where upstream's `CoreLean.MeanTransports.meanV` is the unique
solution), in particular on every `Scales.MeanDomain` of radius `ρ < 2^{-10}`, and upstream's
choice off it. -/
def meanTrans (U : Config N (S.cellNum n)) (z : Site (S.cellNum n)) : GLN :=
  trans U (S.blockCentre n hn z) ((S.L - 1) / 2) (S.blockPt hn z)

/-- The mean transport is upstream's `CoreLean.RetainedGauge.blockTransport .mean` at the centre
of the block and the point `Scales.blockPt`. -/
theorem meanTrans_eq_blockTransport (U : Config N (S.cellNum n)) (z : Site (S.cellNum n)) :
    S.meanTrans hn U z =
      RetainedGauge.blockTransport .mean U (S.blockCentre n hn z) ((S.L - 1) / 2)
        (S.blockPt hn z) :=
  rfl

/-- **A domain of the mean, of radius `ρ`** (Core, `def:group-mean`(i),(ii): "whenever the mean is
defined"): the quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of the parallel transports along the paths of
`𝐆(y, x)`, from the centre `y` of the block of order one of `x` to `x`, lie within `ρ` of `1`.
The quotients are measured against the first path `Γ_0 = firstG` of upstream's enumeration, the
element `𝐖_1` of the Core.  For `ρ < 2^{-10}` this is a part of the Core's domain; the mean
transport `Scales.meanTrans` is the Core's `m` on the Core's whole domain. -/
def MeanDomain (ρ : ℝ) (U : Config N (S.cellNum n)) (z : Site (S.cellNum n)) : Prop :=
  ∀ i, ‖((quotG U (S.blockCentre n hn z) ((S.L - 1) / 2) (S.blockPt hn z) i : GLN) : Mat) - 1‖ ≤ ρ

variable {hn}

/-- The domain of the mean grows with the radius. -/
theorem MeanDomain.mono {ρ ρ' : ℝ} {U : Config N (S.cellNum n)} {z : Site (S.cellNum n)}
    (hU : S.MeanDomain hn ρ U z) (h : ρ ≤ ρ') : S.MeanDomain hn ρ' U z :=
  fun i ↦ (hU i).trans h

variable (hn)

/-- **The domain of the mean is gauge invariant** (Core, the proof of `lem:group-mean`): the
quotients of `𝐔^u` are those of `𝐔` conjugated by `u(y)`, which is unitary
(`CoreLean.RelativeAverage.quotG_gauge`). -/
theorem meanDomain_gauge_iff {ρ : ℝ} {U : Config N (S.cellNum n)} {u : Site (S.cellNum n) → GLN}
    {z : Site (S.cellNum n)}
    (hu : ((u (S.blockCentre n hn z) : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    S.MeanDomain hn ρ (U.gauge u) z ↔ S.MeanDomain hn ρ U z := by
  simp only [MeanDomain, quotG_gauge, norm_Ad_sub_one hu]

/-- **The domain of the mean is closed.** -/
theorem isClosed_setOf_meanDomain (ρ : ℝ) (z : Site (S.cellNum n)) :
    IsClosed {U : Config N (S.cellNum n) | S.MeanDomain hn ρ U z} :=
  isClosed_setOf_norm_quotG_sub_one_le _ _ _ ρ

/-- A centre lies in the domain of the mean of every radius `ρ ≥ 0`: its only path is empty. -/
theorem meanDomain_of_blockCentre_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (U : Config N (S.cellNum n))
    {z : Site (S.cellNum n)} (h : S.blockCentre n hn z = z) : S.MeanDomain hn ρ U z := by
  have e : offP ((S.L - 1) / 2) (S.blockPt hn z) = 0 := by
    rw [offP_blockPt]
    funext μ
    simp [axialOffset, h]
  have hhol (Γ) : holG U (S.blockCentre n hn z) ((S.L - 1) / 2) (S.blockPt hn z) Γ = 1 := by
    rw [holG, stair_zero_coords _ _ _ _ fun σ _ ↦ by rw [e, Pi.zero_apply]]
    rfl
  intro i
  simpa [quotG, hhol] using hρ

/-- **Small plaquettes on the block give the domain of the mean** (Core, the proof of
`lem:axial-smallness` and of `lem:moved-transports`(iii)): if the plaquettes of a gauge field with
corners in the block of the centre `y` are at most `α ≥ 0` in the Hilbert–Schmidt norm, the
quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` lie within `√N · 6h² α` of `1`, `h = (L - 1) / 2`
(`CoreLean.RelativeAverage.norm_quotG_sub_one_le_of_plaqBoundHS`); so the field lies in the
domain of the mean of every radius `ρ ≥ √N · 6h² α`. -/
theorem meanDomain_of_plaqBoundHS {ρ α : ℝ} {U : Config N (S.cellNum n)} (hU : U.IsGaugeField)
    {z : Site (S.cellNum n)}
    (hP : PlaqBoundHS U (RegB (S.blockCentre n hn z) ((S.L - 1) / 2)) α) (hα : 0 ≤ α)
    (hρ : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * α) ≤ ρ) :
    S.MeanDomain hn ρ U z :=
  fun i ↦ (norm_quotG_sub_one_le_of_plaqBoundHS hU hP hα _ i).trans hρ

/-! ### The domain of the mean and upstream's charts -/

/-- **The relative exponents on the domain of the mean** (Core, `def:group-mean`(i)): on the
domain of a radius `ρ ≤ 1/2`, the relative exponents `Y_i`, `𝐔(Γ_i) 𝐔(Γ_0)⁻¹ = e^{iY_i}`, have
norms at most `2ρ`. -/
theorem norm_expsG_le_of_meanDomain {ρ : ℝ} {U : Config N (S.cellNum n)} {z : Site (S.cellNum n)}
    (hU : S.MeanDomain hn ρ U z) (hρ : ρ ≤ 1 / 2) (i : Fin (nG _ (S.blockPt hn z))) :
    ‖expsG U (S.blockCentre n hn z) ((S.L - 1) / 2) (S.blockPt hn z) i‖ ≤ 2 * ρ :=
  (norm_expsG_apply_le ((hU i).trans hρ)).trans (by linarith [hU i])

/-- **The domain of the mean on a block**: every point of the block of order one of `z` lies in
the domain of the mean of the radius `ρ`. -/
def MeanDomainOnBlock (ρ : ℝ) (U : Config N (S.cellNum n)) (z : Site (S.cellNum n)) : Prop :=
  ∀ w, CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
    CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z → S.MeanDomain hn ρ U w

/-- **The domain of the mean on a whole block**: if every point of the block of order one of `z`
lies in the domain of the mean of radius `ρ`, the quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of the paths of
`𝐆(y, x)` lie within `ρ` of `1` for every point `x` of upstream's block of the centre `y`. -/
theorem norm_quotG_sub_one_le_of_meanDomainOnBlock {ρ : ℝ} {U : Config N (S.cellNum n)}
    {z : Site (S.cellNum n)} (hU : S.MeanDomainOnBlock hn ρ U z)
    (x : Pts ((S.L - 1) / 2)) (i : Fin (nG _ x)) :
    ‖((quotG U (S.blockCentre n hn z) ((S.L - 1) / 2) x i : GLN) : Mat) - 1‖ ≤ ρ := by
  have hx : ∀ μ, (offP _ x μ).natAbs ≤ (S.L - 1) / 2 := fun μ ↦ by
    have := offP_inM _ x μ
    omega
  have h : S.MeanDomain hn ρ U (ofs (S.blockCentre n hn z) (offP _ x)) :=
    hU _ (S.parent_ofs_blockCentre hn hx)
  unfold MeanDomain at h
  rw [S.blockCentre_ofs_blockCentre hn hx, blockPt_ofs_blockCentre] at h
  exact h i

/-- **The domain of the mean on a block gives upstream's `GoodAt`** (Core, `def:group-mean`(i),
`lem:group-mean`): if every point of the block of order one of `z` lies in the domain of the mean
of a radius `ρ < 2^{-11}`, the transports from the centre of the block are holomorphic and
covariant at `U` in upstream's sense (`CoreLean.RelativeAverage.GoodAt`: quotients in the domain of
the logarithm, relative exponents of norms smaller than `2^{-10}`). -/
theorem goodAt_of_meanDomainOnBlock {ρ : ℝ} (hρ : ρ < 1 / 2048) {U : Config N (S.cellNum n)}
    {z : Site (S.cellNum n)} (hU : S.MeanDomainOnBlock hn ρ U z) :
    GoodAt U (S.blockCentre n hn z) ((S.L - 1) / 2) :=
  goodAt_of_norm_quotG_sub_one_lt fun x i ↦
    (S.norm_quotG_sub_one_le_of_meanDomainOnBlock hn hU x i).trans_lt hρ

/-- **The domain of the mean on a block gives upstream's chart of the mean transports**
(`CoreLean.RelativeAverage.MeanTransportChartAt`, on which upstream proves the covariance
`CoreLean.RelativeAverage.trans_gauge_on_chart`): if every point of the block of order one of `z`
lies in the domain of the mean of a radius `ρ ≤ 2^{-10}`, for instance `GaugeGroup.meanRadius G`,
the quotients lie in the domain of the logarithm and the relative exponents have norms at most
`2^{-9}`. -/
theorem meanTransportChartAt_of_meanDomainOnBlock {ρ : ℝ} (hρ : ρ ≤ 1 / 1024)
    {U : Config N (S.cellNum n)} {z : Site (S.cellNum n)} (hU : S.MeanDomainOnBlock hn ρ U z) :
    MeanTransportChartAt U (S.blockCentre n hn z) ((S.L - 1) / 2) :=
  meanTransportChartAt_of_norm_quotG_sub_one_le hρ
    (S.norm_quotG_sub_one_le_of_meanDomainOnBlock hn hU)

/-- **The paths of `𝐆(y, x)` read the configuration in the block** (Core, `def:block-paths`(i)):
two configurations which agree on the block of order one of `z` (`Scales.EqOnBlock`) have the
same parallel transports along the paths of `𝐆(y, x)` from the centre `y` of the block to every
point `x` of upstream's block. -/
theorem holG_blockCentre_congr {U U' : Config N (S.cellNum n)} {z : Site (S.cellNum n)}
    (h : S.EqOnBlock hn z U U') (x : Pts ((S.L - 1) / 2)) :
    holG U (S.blockCentre n hn z) ((S.L - 1) / 2) x =
      holG U' (S.blockCentre n hn z) ((S.L - 1) / 2) x := by
  funext Γ
  refine S.hol_stair_congr hn h (fun μ ↦ ?_) ((ordG_perm _ x Γ).nodup_iff.2 (by decide))
  have := offP_inM _ x μ
  omega

/-- **The domain of the mean reads the configuration in the block**: it depends only on the
values on the block of order one of `z` (`Scales.EqOnBlock`). -/
theorem meanDomain_congr {ρ : ℝ} {U U' : Config N (S.cellNum n)} {z : Site (S.cellNum n)}
    (h : S.EqOnBlock hn z U U') :
    S.MeanDomain hn ρ U z ↔ S.MeanDomain hn ρ U' z := by
  simp only [MeanDomain, quotG_eq_of_holG_eq (S.holG_blockCentre_congr hn h _)]

/-- **The mean transport reads the configuration in the block**: it depends only on the values on
the block of order one of `z` (`Scales.EqOnBlock`). -/
theorem meanTrans_congr {U U' : Config N (S.cellNum n)} {z : Site (S.cellNum n)}
    (h : S.EqOnBlock hn z U U') :
    S.meanTrans hn U z = S.meanTrans hn U' z :=
  trans_eq_of_holG_eq (S.holG_blockCentre_congr hn h _)

/-- **The covariance of the mean transport** (Core, `lem:group-mean`, `def:transports`): on the
domain of the mean of a radius at most `2^{-10}`,
`𝐔^u(y, x) = u(y) 𝐔(y, x) u(x)⁻¹` for every complex gauge transformation `u` unitary at the
centre `y`. -/
theorem meanTrans_gauge {U : Config N (S.cellNum n)} {u : Site (S.cellNum n) → GLN}
    {z : Site (S.cellNum n)}
    (hu : ((u (S.blockCentre n hn z) : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hU : S.MeanDomain hn (1 / 1024) U z) :
    S.meanTrans hn (U.gauge u) z = u (S.blockCentre n hn z) * S.meanTrans hn U z * (u z)⁻¹ := by
  rw [meanTrans, trans_gauge_of_norm_quotG_sub_one_le hu hU, ofs_offP_blockPt]
  rfl

/-- The mean transport from a centre to itself is trivial (upstream's
`CoreLean.RetainedGauge.blockTransport_at_centre`). -/
theorem meanTrans_of_blockCentre_eq (U : Config N (S.cellNum n)) {z : Site (S.cellNum n)}
    (h : S.blockCentre n hn z = z) : S.meanTrans hn U z = 1 := by
  rw [meanTrans, blockPt_of_blockCentre_eq hn h]
  exact RetainedGauge.blockTransport_at_centre .mean U _ _

/-- The mean transport is continuous on the domain of the mean of a radius `ρ < 2^{-10}`. -/
theorem continuousOn_meanTrans {ρ : ℝ} (hρ : ρ < 1 / 1024) (z : Site (S.cellNum n)) :
    ContinuousOn (fun U : Config N (S.cellNum n) ↦ S.meanTrans hn U z)
      {U | S.MeanDomain hn ρ U z} :=
  (continuousOn_trans _ _ _).mono fun _ hU i ↦ (hU i).trans_lt hρ

/-- On the domain of the mean of a radius of `G`, the mean transport of a field with values in `G`
lies in `G` (`lem:group-mean`). -/
theorem meanTrans_mem {G : GaugeGroup N} {ρ : ℝ} (hρ : G.IsMeanRadius ρ)
    {V : WilsonLoop.GField G (S.cellNum n)} {z : Site (S.cellNum n)}
    (hV : S.MeanDomain hn ρ V.toConfig z) : S.meanTrans hn V.toConfig z ∈ G.carrier :=
  hρ.trans_mem V.isGField_toConfig hV

end Scales

/-! ### The mean transport rule -/

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales} {ρ : ℝ}

variable (S) in
open scoped Classical in
/-- The transport of `TransportRule.meanOfRadius`: the mean transport on the domain of the mean of
a radius `ρ` of `G`, the axial transport off it. -/
private def meanOfRadiusTransport (hρ : G.IsMeanRadius ρ) (n : ℕ) (hn : n + 1 ≤ S.k)
    (V : GField G (S.cellNum n)) (z : Site (S.cellNum n)) : G.carrier :=
  if hV : S.MeanDomain hn ρ V.toConfig z then
    ⟨S.meanTrans hn V.toConfig z, S.meanTrans_mem hn hρ hV⟩
  else (ax G S).transport n hn V z

section meanOfRadiusTransport

variable (hρ : G.IsMeanRadius ρ) {n : ℕ} (hn : n + 1 ≤ S.k) {V : GField G (S.cellNum n)}
  {z : Site (S.cellNum n)}

/-- On the domain of the mean, the transport of `meanOfRadius` is the mean transport. -/
private theorem coe_meanOfRadiusTransport_of_meanDomain (hV : S.MeanDomain hn ρ V.toConfig z) :
    (meanOfRadiusTransport S hρ n hn V z : GLN) = S.meanTrans hn V.toConfig z := by
  rw [meanOfRadiusTransport, dite_eq_left hV]

/-- Off the domain of the mean, the transport of `meanOfRadius` is the axial transport. -/
private theorem meanOfRadiusTransport_of_not_meanDomain (hV : ¬ S.MeanDomain hn ρ V.toConfig z) :
    meanOfRadiusTransport S hρ n hn V z = (ax G S).transport n hn V z := by
  rw [meanOfRadiusTransport, dite_eq_right hV]

end meanOfRadiusTransport

variable (S) in
/-- **The mean transport rule of a radius** (Core, `def:transports`, the rule `m`): the mean
transport `𝐔_m(y, x) = m({𝐔(Γ)}_{Γ ∈ 𝐆(y, x)})` of `def:group-mean`(ii) where the mean is
defined, that is on the domain `Scales.MeanDomain` of a radius `ρ` of `G`, and the axial transport
`TransportRule.ax` off it.  The domain is gauge invariant, so the rule is covariant for every
gauge transformation. -/
def meanOfRadius (hρ : G.IsMeanRadius ρ) : TransportRule G S where
  transport := meanOfRadiusTransport S hρ
  transport_gauge n hn V u z := by
    have hu := G.unitary _ (u (S.blockCentre n hn z)).2
    have hD : S.MeanDomain hn ρ (V.gauge u).toConfig z ↔ S.MeanDomain hn ρ V.toConfig z := by
      rw [GField.toConfig_gauge]
      exact S.meanDomain_gauge_iff hn (u := fun x ↦ (u x : GLN)) hu
    by_cases hV : S.MeanDomain hn ρ V.toConfig z
    · refine Subtype.ext ?_
      rw [coe_meanOfRadiusTransport_of_meanDomain hρ hn (hD.2 hV), Subgroup.coe_mul,
        Subgroup.coe_mul, coe_meanOfRadiusTransport_of_meanDomain hρ hn hV, Subgroup.coe_inv,
        GField.toConfig_gauge]
      exact S.meanTrans_gauge hn (u := fun x ↦ (u x : GLN)) hu (hV.mono hρ.le_inv_1024)
    · rw [meanOfRadiusTransport_of_not_meanDomain hρ hn (mt hD.1 hV),
        meanOfRadiusTransport_of_not_meanDomain hρ hn hV]
      exact (ax G S).transport_gauge n hn V u z
  transport_of_blockCentre_eq n hn V z h := by
    by_cases hV : S.MeanDomain hn ρ V.toConfig z
    · exact Subtype.ext ((coe_meanOfRadiusTransport_of_meanDomain hρ hn hV).trans
        (S.meanTrans_of_blockCentre_eq hn _ h))
    · rw [meanOfRadiusTransport_of_not_meanDomain hρ hn hV]
      exact (ax G S).transport_of_blockCentre_eq n hn V z h
  transport_congr n hn V V' z h := by
    have h' := (S.eqOnBlock_toConfig_iff hn).2 h
    by_cases hV : S.MeanDomain hn ρ V.toConfig z
    · refine Subtype.ext ?_
      rw [coe_meanOfRadiusTransport_of_meanDomain hρ hn hV,
        coe_meanOfRadiusTransport_of_meanDomain hρ hn ((S.meanDomain_congr hn h').1 hV)]
      exact S.meanTrans_congr hn h'
    · rw [meanOfRadiusTransport_of_not_meanDomain hρ hn hV,
        meanOfRadiusTransport_of_not_meanDomain hρ hn (mt (S.meanDomain_congr hn h').2 hV)]
      exact (ax G S).transport_congr n hn V V' z h
  measurable_transport n hn z := by
    classical
    set D := {V : GField G (S.cellNum n) | S.MeanDomain hn ρ V.toConfig z}
    have e : (fun V ↦ (meanOfRadiusTransport S hρ n hn V z : GLN)) =
        D.piecewise (fun V ↦ S.meanTrans hn V.toConfig z)
          (fun V ↦ ((ax G S).transport n hn V z : GLN)) := by
      funext V
      by_cases hV : V ∈ D
      · rw [Set.piecewise_eq_of_mem _ _ _ hV, coe_meanOfRadiusTransport_of_meanDomain hρ hn hV]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hV,
          meanOfRadiusTransport_of_not_meanDomain hρ hn hV]
    have hm : Measurable fun V ↦ (meanOfRadiusTransport S hρ n hn V z : GLN) := by
      rw [e]
      refine ContinuousOn.measurable_piecewise ?_ ?_ ?_
      · exact (S.continuousOn_meanTrans hn hρ.lt_inv_1024 z).comp
          GField.continuous_toConfig.continuousOn fun _ hV ↦ hV
      · exact (continuous_subtype_val.comp (GField.continuous_hol _)).continuousOn
      · exact ((S.isClosed_setOf_meanDomain hn ρ z).preimage
          GField.continuous_toConfig).measurableSet
    exact hm.subtype_mk

/-- On the domain of the mean, the rule `meanOfRadius` is the mean transport. -/
theorem meanOfRadius_transport_of_meanDomain (hρ : G.IsMeanRadius ρ) {n : ℕ} (hn : n + 1 ≤ S.k)
    {V : GField G (S.cellNum n)} {z : Site (S.cellNum n)} (hV : S.MeanDomain hn ρ V.toConfig z) :
    ((meanOfRadius S hρ).transport n hn V z : GLN) = S.meanTrans hn V.toConfig z :=
  coe_meanOfRadiusTransport_of_meanDomain hρ hn hV

/-- Off the domain of the mean, the rule `meanOfRadius` is the axial transport. -/
theorem meanOfRadius_transport_of_not_meanDomain (hρ : G.IsMeanRadius ρ) {n : ℕ}
    (hn : n + 1 ≤ S.k) {V : GField G (S.cellNum n)} {z : Site (S.cellNum n)}
    (hV : ¬ S.MeanDomain hn ρ V.toConfig z) :
    (meanOfRadius S hρ).transport n hn V z = (ax G S).transport n hn V z :=
  meanOfRadiusTransport_of_not_meanDomain hρ hn hV

/-- **The rules of two radii agree where both domains hold**: there both are the mean transport
of the Core, which does not depend on the radius. -/
theorem meanOfRadius_transport_eq {ρ' : ℝ} (hρ : G.IsMeanRadius ρ) (hρ' : G.IsMeanRadius ρ')
    {n : ℕ} (hn : n + 1 ≤ S.k) {V : GField G (S.cellNum n)} {z : Site (S.cellNum n)}
    (hV : S.MeanDomain hn ρ V.toConfig z) (hV' : S.MeanDomain hn ρ' V.toConfig z) :
    (meanOfRadius S hρ).transport n hn V z = (meanOfRadius S hρ').transport n hn V z :=
  Subtype.ext <| (meanOfRadius_transport_of_meanDomain hρ hn hV).trans
    (meanOfRadius_transport_of_meanDomain hρ' hn hV').symm

variable (G S) in
/-- **The mean transport rule** (Core, `def:transports`, the rule `m`; the rule of the step of the
Core, "Throughout this subsection the mean transports are used, 𝔱 = m"): the mean transport
`𝐔_m(y, x) = m({𝐔(Γ)}_{Γ ∈ 𝐆(y, x)})` of `def:group-mean`(ii) on the domain of the mean of the
radius `GaugeGroup.meanRadius G` (`mean_transport_of_meanDomain`), extended off it by the axial
transport (`mean_transport_of_not_meanDomain`). -/
def mean [CompactSpace G.carrier] : TransportRule G S :=
  meanOfRadius S G.isMeanRadius_meanRadius

/-- **On the domain of the mean, the rule `mean` is the Core's mean transport**
`m({𝐔(Γ)}_{Γ ∈ 𝐆(y, x)})`. -/
theorem mean_transport_of_meanDomain [CompactSpace G.carrier] {n : ℕ} (hn : n + 1 ≤ S.k)
    {V : GField G (S.cellNum n)} {z : Site (S.cellNum n)}
    (hV : S.MeanDomain hn G.meanRadius V.toConfig z) :
    ((mean G S).transport n hn V z : GLN) = S.meanTrans hn V.toConfig z :=
  meanOfRadius_transport_of_meanDomain _ hn hV

/-- Off the domain of the mean, the rule `mean` is the axial transport. -/
theorem mean_transport_of_not_meanDomain [CompactSpace G.carrier] {n : ℕ} (hn : n + 1 ≤ S.k)
    {V : GField G (S.cellNum n)} {z : Site (S.cellNum n)}
    (hV : ¬ S.MeanDomain hn G.meanRadius V.toConfig z) :
    (mean G S).transport n hn V z = (ax G S).transport n hn V z :=
  meanOfRadius_transport_of_not_meanDomain _ hn hV

end TransportRule

end WilsonLoop

end CoreLean
