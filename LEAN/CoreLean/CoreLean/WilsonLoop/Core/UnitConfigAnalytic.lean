module

public import CoreLean.WilsonLoop.Core.AvgLoopsLtIn
public import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
public import CoreLean.WilsonLoop.Core.RealUnitAverage
public import CoreLean.WilsonLoop.Core.StepUnitData
public import CoreLean.WilsonLoop.Lattice.ConfigAnalytic

/-!
# The averages `M^j` and the maps `L q_c` are holomorphic in the configuration

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) calls the iterated averages `M^j` holomorphic
in the configuration where every average of the cone takes the first branch of `eq:average`
(`lem:average-domain`(ii)), and the maps `L q_c` at `V^{(n)} = M^n(𝐔)` holomorphic in `𝐔`
(`lem:unit-average-bond`(i), read at the average `V^{(n)}` of `def:unit-form`).  This file proves
both along complex analytic families of configurations.  For `r ≤ 1`, where the loops of every
level lie strictly inside the ball of radius `r` at the base point, each level of the Core's `M^j`
(`Mpow` with `Average.InBall r` and `Average.logU`) is the block average of the level below
(`Mcfg_inBall`), which is analytic there (`Config.analyticAt_blockAverage_apply`); an induction on
the level gives the analyticity of `M^j`.  Upstream's counterpart, for its holomorphic `Mpow`
(the domain `True` and the series `LogM`) under its cone conditions, is
`SFAnalytic.Mpow_analyticAt_active`; near such a point the two averages agree
(`MultiscaleAverages.eventuallyEq_Mpow_LogM_inBall`, `Core/MultiscaleBridge.lean`).

## Main statements

* `CoreLean.MultiscaleAverages.MpowAvgLoopsLtIn`: the loops of the Core's averages below a level
  lie strictly inside the ball.
* `CoreLean.MultiscaleAverages.analyticAt_Mpow_inBall_apply`: **the Core's `M^j` is holomorphic**
  along analytic families, at a configuration whose loops of every level lie strictly inside the
  ball of radius `r ≤ 1` (Core `lem:average-domain`(ii), iterated).
* `CoreLean.WilsonLoop.analyticAt_unitConfig_apply_of_mpowAvgLoopsLtIn`,
  `CoreLean.WilsonLoop.analyticAt_smul_unitQc_unitConfig_of_mpowAvgLoopsLtIn`: along analytic
  families through a configuration whose loops of the averages lie in the ball,
  `V^{(n)} = M^n(𝐔)` and `L q_c` at `V^{(n)}` are holomorphic (Core `lem:unit-average-bond`(i));
  `analyticAt_unitConfig_apply`, `analyticAt_smul_unitQc_unitConfig`: the trivial configuration.
* `CoreLean.WilsonLoop.DomainSeq.analyticAt_smul_unitQc_config_stepData_of_mpowAvgLoopsLtIn`,
  `CoreLean.WilsonLoop.DomainSeq.analyticAt_smul_unitQc_config_stepData`: the same for the maps
  `L q_c` of the data of a step (`DomainSeq.stepData`), for every sequence of domains.
* `CoreLean.WilsonLoop.DomainSeq.analyticAt_unitQcLie_config_stepData_of_mpowAvgLoopsLtIn`,
  `CoreLean.WilsonLoop.DomainSeq.analyticAt_unitQcLie_config_stepData`: the real maps `L q_c` of
  `𝔤` (`unitQcLie`) of the data of a step are real analytic along real families through such a
  configuration, and through `1`.

## Implementation notes

The statements take the strict loop conditions at the base configuration as hypotheses
(`MpowAvgLoopsLtIn` below the level, `Config.AvgLoopsLtAt` at the bond); at the trivial
configuration they hold (`MultiscaleAverages.Mpow_inBall_one`, `Config.avgLoopsLtAt_one`), and at
a regular field they follow from the regularity
(`exists_avgLoopsLtInBelow_of_mem_regularFields`, `Core/FieldAverageAnalytic.lean`).

## References

* Core, `def:average`, `lem:average-domain`(ii), `def:unit-form`, `lem:unit-average-bond`(i).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace MultiscaleAverages

variable {h m k : ℕ} {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : E → Config N (nn h m k 0)} {p₀ : E}

/-- **The loops of the Core's averages below a level lie strictly inside the ball** (Core
`def:average`, `lem:average-domain`): at every level `i < j`, `i < k`, the loops of every bond of
the Core's `M^i U` (`Mpow` with `Average.InBall r` and `Average.logU`) lie in the open ball of
radius `r` about `1` (`Config.AvgLoopsLtIn`), so that `M^{i+1} U` takes the first branch of
`eq:average` at every bond and is holomorphic in the configuration there. -/
def MpowAvgLoopsLtIn (h m k : ℕ) (r : ℝ) (j : ℕ) (U : Config N (nn h m k 0)) : Prop :=
  ∀ i, i < j → ∀ hik : i < k, ((Mpow h m k (Average.InBall r) Average.logU U i).cast
    (nn_succ h m k i hik)).AvgLoopsLtIn r (2 * h + 1)

/-- The loops below a level lie in the ball below every lower level. -/
theorem MpowAvgLoopsLtIn.mono {j j' : ℕ} {V : Config N (nn h m k 0)}
    (hV : MpowAvgLoopsLtIn h m k r j V) (hj : j' ≤ j) : MpowAvgLoopsLtIn h m k r j' V :=
  fun i hi ↦ hV i (hi.trans_le hj)

/-- **The loops of the averages of the trivial configuration are trivial**: they lie in every open
ball about `1` (`Mpow_inBall_one`, `Config.avgLoopsLtIn_one`). -/
theorem mpowAvgLoopsLtIn_one (hr : 0 < r) (j : ℕ) :
    MpowAvgLoopsLtIn h m k r j (1 : Config N (nn h m k 0)) := fun i _ hik ↦ by
  rw [Mpow_inBall_one hik.le, Config.cast_one]
  exact Config.avgLoopsLtIn_one hr

/-- **The Core's iterated average `M^j` is holomorphic in the configuration** (Core,
`lem:average-domain`(ii) along the levels): for `r ≤ 1`, along a family of configurations with
values analytic at `p₀`, if at `p₀` the loops of every bond of the Core's `M^i`, `i < j`, lie in
the open ball of radius `r`, then the values of `M^j(U(p))` are analytic at `p₀`.  By induction on
the level: `M^{i+1}` is the block average of `M^i` (`Mcfg_inBall`), analytic where the loops lie
strictly inside the ball (`Config.analyticAt_blockAverage_apply`).  No cone condition on the
transports and no bound on the size of the lattices is needed; upstream's counterpart for its
holomorphic `Mpow`, under its cone conditions `SFCov.QGood1`, is
`SFAnalytic.Mpow_analyticAt_active`. -/
theorem analyticAt_Mpow_inBall_apply (hr : r ≤ 1)
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) :
    ∀ j, j ≤ k →
      MpowAvgLoopsLtIn h m k r j (U p₀) →
      ∀ (κ : Fin 4) (y : Site (nn h m k j)),
        AnalyticAt ℂ
          (fun p ↦ ((Mpow h m k (Average.InBall r) Average.logU (U p) j κ y : GLN) : Mat)) p₀
  | 0, _, _, κ, y => hU κ y
  | j + 1, hj, h₀, κ, y => by
    have ih := analyticAt_Mpow_inBall_apply hr hU j (by omega) (h₀.mono j.le_succ)
    have : NeZero ((2 * h + 1) * nn h m k (j + 1)) := ⟨by
      rw [← nn_succ h m k j (by omega)]; exact NeZero.ne _⟩
    have e : ∀ p, Mpow h m k (Average.InBall r) Average.logU (U p) (j + 1) κ y =
        ((Mpow h m k (Average.InBall r) Average.logU (U p) j).cast
          (nn_succ h m k j (by omega))).blockAverage r (2 * h + 1) κ y := fun p ↦ by
      rw [Mpow, Mcfg_inBall (by omega)]
    simp only [e]
    refine Config.analyticAt_blockAverage_apply (by simp) hr (fun σ w ↦ ?_)
      (h₀ j (by omega) (by omega) κ y)
    simp only [Config.cast_apply]
    exact ih σ _

end MultiscaleAverages

/-! ### The average `V^{(n)}` of a pair and the maps `L q_c` -/

namespace WilsonLoop

open Lattices MultiscaleAverages SequenceAverages

section UnitConfig

variable {S : SeqDom} {r : ℝ} {n : ℕ} {L m : ℕ} {e : nn (hS S) S.mT S.k n = L * m}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : E → Config N (SequenceAverages.N0 S)}
  {p₀ : E}

/-- The average `V^{(n)} = M^n(𝐔)` of the trivial configuration is trivial. -/
theorem unitConfig_one (hn : n ≤ S.k) : unitConfig S r 1 n e = (1 : Config N (L * m)) := by
  rw [unitConfig, Mpow_inBall_one hn, Config.cast_one]

/-- **The average `V^{(n)} = M^n(𝐔)` is holomorphic in `𝐔` where the loops of the averages lie in
the ball** (Core, `lem:average-domain`(ii) along the levels): along a family of configurations
with values analytic at `p₀`, if the loops of the averages of `𝐔(p₀)` below the level `n` lie in
the open ball of radius `r ≤ 1`, the values of `V^{(n)}(𝐔(p))` are analytic at `p₀`
(`analyticAt_Mpow_inBall_apply`). -/
theorem analyticAt_unitConfig_apply_of_mpowAvgLoopsLtIn [NeZero (L * m)] (hr₁ : r ≤ 1)
    (hn : n ≤ S.k) (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (h₀ : MpowAvgLoopsLtIn (hS S) S.mT S.k r n (U p₀)) (σ : Fin 4) (w : Site (L * m)) :
    AnalyticAt ℂ (fun p ↦ ((unitConfig S r (U p) n e σ w : GLN) : Mat)) p₀ := by
  simp only [unitConfig, Config.cast_apply]
  exact analyticAt_Mpow_inBall_apply hr₁ hU n hn h₀ σ _

/-- **The average `V^{(n)} = M^n(𝐔)` is holomorphic in `𝐔` near the trivial configuration** (Core,
`lem:average-domain`(ii) along the levels, at the trivial field): along a family of configurations
with values analytic at `p₀` and `𝐔(p₀) = 1`, for `0 < r ≤ 1`, the values of `V^{(n)}(𝐔(p))` are
analytic at `p₀` (`analyticAt_unitConfig_apply_of_mpowAvgLoopsLtIn`; the loops of the averages of
the trivial configuration are trivial, `mpowAvgLoopsLtIn_one`). -/
theorem analyticAt_unitConfig_apply [NeZero (L * m)] (hr : 0 < r) (hr₁ : r ≤ 1) (hn : n ≤ S.k)
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1) (σ : Fin 4)
    (w : Site (L * m)) :
    AnalyticAt ℂ (fun p ↦ ((unitConfig S r (U p) n e σ w : GLN) : Mat)) p₀ :=
  analyticAt_unitConfig_apply_of_mpowAvgLoopsLtIn hr₁ hn hU
    (by rw [h1]; exact mpowAvgLoopsLtIn_one hr n) σ w

/-- **`L q_c` at `V^{(n)} = M^n(𝐔)` is holomorphic in `𝐔` where the loops of the averages lie in
the ball** (Core, `lem:unit-average-bond`(i) at the average `V^{(n)}` of `def:unit-form`, at a
regular background): along a family of configurations with values analytic at `p₀`, for odd `L`
and `r ≤ 1`, if the loops of the averages of `𝐔(p₀)` below the level `n` and those of the bond `c`
at `V^{(n)}(𝐔(p₀))` lie in the open ball of radius `r`, then `p ↦ L q_c(V^{(n)}(𝐔(p)))` is
analytic at `p₀` (`analyticAt_unitConfig_apply_of_mpowAvgLoopsLtIn`,
`analyticAt_smul_unitQc_comp`). -/
theorem analyticAt_smul_unitQc_unitConfig_of_mpowAvgLoopsLtIn [NeZero (L * m)] (hL : Odd L)
    (hr₁ : r ≤ 1) (hn : n ≤ S.k) (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (h₀ : MpowAvgLoopsLtIn (hS S) S.mT S.k r n (U p₀)) {c : Fin 4 × Site m}
    (hc : (unitConfig S r (U p₀) n e).AvgLoopsLtAt r L c.1 c.2) :
    AnalyticAt ℂ (fun p ↦ (L : ℂ) • unitQc r L (unitConfig S r (U p) n e) c) p₀ :=
  analyticAt_smul_unitQc_comp hL hr₁ (analyticAt_unitConfig_apply_of_mpowAvgLoopsLtIn hr₁ hn hU h₀)
    hc

/-- **`L q_c` at `V^{(n)} = M^n(𝐔)` is holomorphic in `𝐔` near the trivial configuration** (Core,
`lem:unit-average-bond`(i) at the average `V^{(n)}` of `def:unit-form`): along a family of
configurations with values analytic at `p₀` and `𝐔(p₀) = 1`, for odd `L` and `0 < r ≤ 1`,
`p ↦ L q_c(V^{(n)}(𝐔(p)))` is analytic at `p₀`, at every bond `c` of the block lattice
(`analyticAt_unitConfig_apply`, `analyticAt_smul_unitQc_comp`; the loops of `V^{(n)}(1) = 1` are
trivial). -/
theorem analyticAt_smul_unitQc_unitConfig [NeZero (L * m)] (hL : Odd L) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hn : n ≤ S.k) (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (c : Fin 4 × Site m) :
    AnalyticAt ℂ (fun p ↦ (L : ℂ) • unitQc r L (unitConfig S r (U p) n e) c) p₀ :=
  analyticAt_smul_unitQc_unitConfig_of_mpowAvgLoopsLtIn hL hr₁ hn hU
    (by rw [h1]; exact mpowAvgLoopsLtIn_one hr n) <| by
      rw [h1, unitConfig_one hn]
      exact Config.avgLoopsLtAt_one hr

end UnitConfig

/-! ### The maps `L q_c` of the data of a step -/

namespace DomainSeq

open _root_.CoreLean.GaugeGroup

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]
  {r : ℝ} {n : ℕ} (hn : n + 1 ≤ S.k)

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : E → Config N S.size}
  {J : E → Form1 N S.size} {p₀ : E}

/-- **The maps `L q_c` of the data of a step are holomorphic in the configuration where the loops
of the averages lie in the ball** (Core, `lem:unit-average-bond`(i) at the average
`V^{(n)} = M^n(𝐔)` of `def:unit-form`, at a regular background): along a family of configurations
of the fine lattice with values analytic at `p₀`, at every family of currents, for `r ≤ 1`, if the
loops of the averages of `𝐔(p₀)` below the level `n` and those of the bond `c` at the average of
the data at `𝐔(p₀)` lie in the open ball of radius `r`, then `p ↦ L q_c` at the average of the data
of the step at `(𝐔(p), 𝐉(p))` is analytic at `p₀`
(`analyticAt_smul_unitQc_unitConfig_of_mpowAvgLoopsLtIn`). -/
theorem analyticAt_smul_unitQc_config_stepData_of_mpowAvgLoopsLtIn (hr₁ : r ≤ 1)
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (h₀ : MpowAvgLoopsLtIn S.blockRadius S.mT S.k r n ((U p₀).cast S.size_eq_nn))
    {c : Fin 4 × Site (S.cellNum (n + 1))}
    (hc : (D.stepData r n hn (U p₀) (J p₀)).config.AvgLoopsLtAt r S.L c.1 c.2) :
    AnalyticAt ℂ (fun p ↦ (S.L : ℂ) • unitQc r S.L (D.stepData r n hn (U p) (J p)).config c)
      p₀ := by
  have hn' : n ≤ (RetainedUnit.oldSeq D.toSeqDom n).k := by
    change n ≤ S.k
    omega
  simp only [config_stepData] at hc ⊢
  refine analyticAt_smul_unitQc_unitConfig_of_mpowAvgLoopsLtIn
    (U := fun p ↦ (U p).cast (D.size_eq_N0_oldSeq n)) (p₀ := p₀) S.odd_L hr₁ hn' (fun σ w ↦ ?_)
    h₀ hc
  simp only [Config.cast_apply]
  exact hU σ _

/-- **The maps `L q_c` of the data of a step are holomorphic in the configuration near `1`** (Core,
`lem:unit-average-bond`(i) at the average `V^{(n)} = M^n(𝐔)` of `def:unit-form`): along a family
of configurations of the fine lattice with values analytic at `p₀` and `𝐔(p₀) = 1`, at every
family of currents, for `0 < r ≤ 1`, `p ↦ L q_c` at the average of the data of the step at
`(𝐔(p), 𝐉(p))` is analytic at `p₀`, at every bond `c` of `T^{(n+1)}`
(`analyticAt_smul_unitQc_unitConfig`). -/
theorem analyticAt_smul_unitQc_config_stepData (hr : 0 < r) (hr₁ : r ≤ 1)
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (c : Fin 4 × Site (S.cellNum (n + 1))) :
    AnalyticAt ℂ (fun p ↦ (S.L : ℂ) • unitQc r S.L (D.stepData r n hn (U p) (J p)).config c)
      p₀ := by
  have hn' : n ≤ (RetainedUnit.oldSeq D.toSeqDom n).k := by
    change n ≤ S.k
    omega
  simp only [config_stepData]
  refine analyticAt_smul_unitQc_unitConfig S.odd_L hr hr₁ hn' (fun σ w ↦ ?_)
    (by rw [h1, Config.cast_one]) c
  simp only [Config.cast_apply]
  exact hU σ _

end Complex

/-- **The real maps `L q_c` of `𝔤` of the data of a step are real analytic along real families
where the loops of the averages lie in the ball** (Core, `lem:unit-average-bond`(i) at the average
`V^{(n)} = M^n(𝐔)` of `def:unit-form`, at a regular background): along a family of configurations
of the fine lattice, over a real normed space, with values real analytic at `p₀`, at every family
of currents, for `r ≤ 1`, if the loops of the averages of `𝐔(p₀)` below the level `n` and those of
the bond `c` at the average of the data at `𝐔(p₀)` lie in the open ball of radius `r`, the real
linear maps `L q_c` of `𝔤` (`unitQcLie`) at the average of the data of the step at `(𝐔(p), 𝐉(p))`,
applied to any `X ∈ 𝔤`, are real analytic at `p₀`.  The complex maps are holomorphic along complex
families through `𝐔(p₀)` (`analyticAt_smul_unitQc_config_stepData_of_mpowAvgLoopsLtIn`), hence
real analytic along real families (`Config.analyticAt_comp_of_forall_analyticAt`), and
`unitQcLie` is their compression to `𝔤`, a real linear function of them. -/
theorem analyticAt_unitQcLie_config_stepData_of_mpowAvgLoopsLtIn {G : GaugeGroup N}
    (hG : G.LieInput) (hr₁ : r ≤ 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N S.size} {J : E → Form1 N S.size} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (h₀ : MpowAvgLoopsLtIn S.blockRadius S.mT S.k r n ((U p₀).cast S.size_eq_nn))
    {c : Fin 4 × Site (S.cellNum (n + 1))}
    (hc : (D.stepData r n hn (U p₀) 0).config.AvgLoopsLtAt r S.L c.1 c.2) (X : LieSpace hG) :
    AnalyticAt ℝ (fun p ↦ unitQcLie hG r S.L (D.stepData r n hn (U p) (J p)).config c X) p₀ := by
  have hq : AnalyticAt ℝ (fun p ↦ ((S.L : ℂ) • unitQc r S.L (D.stepData r n hn (U p) 0).config c)
      (LieSpace.val X)) p₀ :=
    Config.analyticAt_comp_of_forall_analyticAt (U := U) (F := fun V ↦
      ((S.L : ℂ) • unitQc r S.L (D.stepData r n hn V 0).config c) (LieSpace.val X))
      (fun _ _ hV hV₀ ↦ (D.analyticAt_smul_unitQc_config_stepData_of_mpowAvgLoopsLtIn hn hr₁
        (J := fun _ ↦ 0) hV (by rwa [hV₀]) (by rwa [hV₀])).clm_apply analyticAt_const) hU
  exact ((LieSpace.proj hG).toContinuousLinearMap.analyticAt _).comp hq

/-- **The real maps `L q_c` of `𝔤` of the data of a step are real analytic along real families
through `1`** (Core, `lem:unit-average-bond`(i) at the average `V^{(n)} = M^n(𝐔)` of
`def:unit-form`, read on the gauge fields): along a family of configurations of the fine lattice,
over a real normed space, with values real analytic at `p₀` and `𝐔(p₀) = 1`, at every family of
currents, for `0 < r ≤ 1`, the real linear maps `L q_c` of `𝔤` (`unitQcLie`) at the average of the
data of the step at `(𝐔(p), 𝐉(p))`, applied to any `X ∈ 𝔤`, are real analytic at `p₀`, at every
bond `c` of `T^{(n+1)}`: the loops of the averages of `1` are trivial
(`analyticAt_unitQcLie_config_stepData_of_mpowAvgLoopsLtIn`). -/
theorem analyticAt_unitQcLie_config_stepData {G : GaugeGroup N} (hG : G.LieInput) (hr : 0 < r)
    (hr₁ : r ≤ 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → Config N S.size}
    {J : E → Form1 N S.size} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (c : Fin 4 × Site (S.cellNum (n + 1))) (X : LieSpace hG) :
    AnalyticAt ℝ (fun p ↦ unitQcLie hG r S.L (D.stepData r n hn (U p) (J p)).config c X) p₀ := by
  have hn' : n ≤ (RetainedUnit.oldSeq D.toSeqDom n).k := by
    change n ≤ S.k
    omega
  refine D.analyticAt_unitQcLie_config_stepData_of_mpowAvgLoopsLtIn hn hG hr₁ hU
    (by rw [h1, Config.cast_one]; exact mpowAvgLoopsLtIn_one hr n) ?_ X
  rw [h1, config_stepData, Config.cast_one]
  convert Config.avgLoopsLtAt_one hr
  exact unitConfig_one hn'

end DomainSeq

end WilsonLoop

end CoreLean
