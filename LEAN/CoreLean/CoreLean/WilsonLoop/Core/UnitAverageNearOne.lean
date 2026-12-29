module

public import CoreLean.WilsonLoop.Core.UnitAverageEstimates
public import CoreLean.WilsonLoop.Core.UnitConfigAnalytic

/-!
# The averages near `1`, and the maps `L q_c` there

Core `lem:unit-average-bond` is stated at a configuration which is, after a gauge transformation
with values in `G`, a small complex field `e^{iA}` on the two blocks of a bond.  At the
configurations whose values all lie near `1` the trivial gauge transformation does, and the
Core's bounds apply with `A = (1/i) log V`: the loops of every bond lie in the ball of the averages,
and `L q_c = L⁻³ (1 + E_c)` with `‖E_c‖ ≤ 1/4`.  Along an analytic family of configurations of the
fine lattice whose iterated averages `M^i`, `i ≤ n`, are near `1`, the maps `L q_c` at
`V^{(n)} = M^n(𝐔)` are therefore holomorphic and bounded by `(5/4) L⁻³`.

The averages of `e^{iX}` are near `1` at every level, uniformly in the level, when `L^j |X|` is
small: Core `prop:relative-average-order`(vi) at the trivial background, "the constants do not
depend on `n`" (`MultiscaleAverages.exists_norm_Mpow_inBall_moveC_one_sub_one_le`,
`Core/AverageOrderMoved.lean`).

## Main statements

* `WilsonLoop.isNearTrivialWith_one_of_norm_sub_one_le`: a configuration near `1` satisfies the
  hypothesis of `lem:unit-average-bond` with the trivial gauge transformation;
  `Config.avgLoopsLtAt_of_norm_sub_one_le`: its loops lie in the ball of the averages;
  `WilsonLoop.norm_smul_unitQc_le_of_norm_sub_one_le`: `‖L q_c‖ ≤ (5/4) L⁻³` there;
  `WilsonLoop.isRealUnitAverage_one`: the trivial configuration has a real invertible average.
* `WilsonLoop.analyticAt_smul_unitQc_unitConfig_and_norm_le`: along an analytic family of
  configurations whose averages are near `1` at every level, `L q_c` at `V^{(n)}` is holomorphic
  and bounded by `(5/4) L⁻³`.

## References

* Core `prop:relative-average-order`(i), (vi), `lem:unit-average-bond`(i), `def:unit-average`,
  `lem:average-domain`(ii), `lem:logarithm`.
-/

@[expose] public section

open Filter Metric
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The maps `L q_c` at configurations near `1` -/

namespace WilsonLoop

open AverageHolo MultiscaleAverages SequenceAverages Lattices

section NearOne

variable {G : GaugeGroup N} {L m : ℕ} {r ε : ℝ} {V : Config N (L * m)}

/-- **A configuration near `1` satisfies the hypothesis of `lem:unit-average-bond` with the trivial
gauge transformation**: if every value of `V` lies within `ε ≤ 1/2` of `1`, then at every bond `c`
of the block lattice `V = e^{iA}` with `A = (1/i) log V` of norm at most `2ε`
(`RegularAverages.norm_LogM_le`), and the gauge transformation `1`. -/
theorem isNearTrivialWith_one_of_norm_sub_one_le [NeZero (L * m)] (hε : ε ≤ 1 / 2)
    (hV : ∀ σ w, ‖((V σ w : GLN) : Mat) - 1‖ ≤ ε) (c : Fin 4 × Site m) :
    IsNearTrivialWith L G V c (2 * ε) 1
      fun σ w ↦ (1 / Complex.I) • LogM ((V σ w : GLN) : Mat) where
  mem _ _ := G.carrier.one_mem
  apply_minus := rfl
  blockNorm_le := by
    have hε₀ : 0 ≤ 2 * ε := by linarith [(norm_nonneg _).trans (hV 0 0)]
    refine (Form1.supNormOn_le_iff hε₀).2 fun b _ ↦ ?_
    rw [norm_smul, one_div, norm_inv, Complex.norm_I, inv_one, one_mul]
    exact (RegularAverages.norm_LogM_le ((hV _ _).trans hε)).trans (by linarith [hV b.1 b.2])
  gauge_eq σ w _ _ := by
    refine Units.ext ?_
    rw [expU_val, smul_smul, one_div, mul_inv_cancel₀ Complex.I_ne_zero, one_smul,
      exp_LogM ((hV σ w).trans_lt (by linarith))]
    simp [Config.gauge]

/-- **The loops of a configuration near `1` lie in the ball of the averages** (Core
`lem:average-domain`): if every value of `V` lies within `ε ≤ 1/2` of `1` with `2ε ≤ r_0`, the
loops of every bond lie strictly inside the ball of radius `r`, `r` a logarithm radius of some
gauge group (`IsNearTrivialWith.avgLoopsLtAt`). -/
theorem _root_.CoreLean.Config.avgLoopsLtAt_of_norm_sub_one_le [NeZero (L * m)]
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hε : ε ≤ 1 / 2)
    (hεr : 2 * ε ≤ unitRadius r L) (hV : ∀ σ w, ‖((V σ w : GLN) : Mat) - 1‖ ≤ ε) (μ : Fin 4)
    (y : Site m) : V.AvgLoopsLtAt r L μ y :=
  (isNearTrivialWith_one_of_norm_sub_one_le (G := G) hε hV (μ, y)).avgLoopsLtAt hr hL hm hεr

/-- **`‖L q_c‖ ≤ (5/4) L⁻³` at a configuration near `1`** (Core `lem:unit-average-bond`(i)): if
every value of `V` lies within `ε ≤ min(1/2, r_0²/(32L³))` of `1`, then
`L q_c = L⁻³ (1 + E_c)` with `‖E_c‖ ≤ 1/4` (`exists_unitQc_eq` at the trivial gauge
transformation). -/
theorem norm_smul_unitQc_le_of_norm_sub_one_le [NeZero (L * m)] (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (hε : ε ≤ 1 / 2) (hεr : ε ≤ unitNearRadius r L)
    (hV : ∀ σ w, ‖((V σ w : GLN) : Mat) - 1‖ ≤ ε) (c : Fin 4 × Site m) :
    ‖(L : ℂ) • unitQc r L V c‖ ≤ 5 / (4 * L ^ 3) := by
  obtain ⟨E, hE, hq⟩ := exists_unitQc_eq hr hL hm
    (isNearTrivialWith_one_of_norm_sub_one_le (G := G) hε hV c) (by linarith)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z ↦ ?_
  rw [smul_apply, hq, Pi.one_apply, Ad_one, smul_smul, norm_smul]
  have hZ : ‖Z + E Z‖ ≤ 5 / 4 * ‖Z‖ := by
    have := (E.le_opNorm Z).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg Z))
    linarith [norm_add_le Z (E Z)]
  have hc : ‖(L : ℂ) * ((L : ℂ) ^ 4)⁻¹‖ = 1 / L ^ 3 := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    field_simp
  rw [hc]
  calc 1 / (L : ℝ) ^ 3 * ‖Z + E Z‖ ≤ 1 / L ^ 3 * (5 / 4 * ‖Z‖) := by gcongr
    _ = 5 / (4 * L ^ 3) * ‖Z‖ := by ring

/-- **The trivial configuration has a real invertible average** on every set of bonds (Core, the
remark before `lem:unit-average-bond`: `q_c = L⁻⁴` at `V = 1`), for an odd `L`, a block lattice with
at least two points per side and a logarithm radius `r`: `V = 1` satisfies the hypothesis of
`lem:unit-average-bond` with the trivial gauge transformation and `A = 0`
(`isNearTrivialWith_one_of_norm_sub_one_le` at `ε = 0`), a form with values in `𝔤`. -/
theorem isRealUnitAverage_one [NeZero (L * m)] (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (cs : Finset (Fin 4 × Site m)) :
    IsRealUnitAverage G r L (1 : Config N (L * m)) cs := by
  have hV : ∀ σ w, ‖(((1 : Config N (L * m)) σ w : GLN) : Mat) - 1‖ ≤ 0 := by simp
  refine .of_isNearTrivialWith hG hr hL hm (ρ := 2 * 0)
    (by linarith [unitNearRadius_nonneg (r := r) (L := L)]) fun c _ ↦
      ⟨1, _, isNearTrivialWith_one_of_norm_sub_one_le (G := G) (by norm_num) hV c,
        fun σ w _ _ ↦ ?_⟩
  simpa [Config.val_one, LogM_one] using G.zero_mem_lie

end NearOne

/-- **`L q_c` at the averages of a family near `1` is holomorphic and bounded** (Core
`lem:unit-average-bond`(i) at the average `V^{(n)} = M^n(𝐔)` of `def:unit-form`,
`lem:average-domain`(ii)): along a family `𝐔(p)` of configurations of the fine lattice of a
sequence `S` with `L = 2h + 1`, with values complex analytic at `p₀`, if at `p₀` every value of
the averages `M^i(𝐔(p₀))`, `i ≤ n`, lies within `ε ≤ min(1/2, r_0²/(32L³))` of `1`, then at every
bond `c` of the block lattice `p ↦ L q_c(V^{(n)}(𝐔(p)))` is analytic at `p₀` and
`‖L q_c(V^{(n)}(𝐔(p₀)))‖ ≤ (5/4) L⁻³`.  The loops of every level lie in the ball of the averages
(`Config.avgLoopsLtAt_of_norm_sub_one_le`), so that `M^n` is analytic
(`analyticAt_Mpow_inBall_apply`) and so is `L q_c` (`analyticAt_smul_unitQc_comp`); the bound is
`norm_smul_unitQc_le_of_norm_sub_one_le`. -/
theorem analyticAt_smul_unitQc_unitConfig_and_norm_le {G : GaugeGroup N} {S : SeqDom} {r ε : ℝ}
    {n L m : ℕ} {e : nn (hS S) S.mT S.k n = L * m} [NeZero (L * m)] (hr : G.IsLogRadius r)
    (hSL : 2 * hS S + 1 = L) (hL : Odd L) (hm : 2 ≤ m) (hn : n ≤ S.k) (hε : ε ≤ 1 / 2)
    (hεr : ε ≤ unitNearRadius r L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (hU₀ : ∀ i ≤ n, ∀ σ w,
      ‖((Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU (U p₀) i σ w : GLN) : Mat) - 1‖ ≤
        ε)
    (c : Fin 4 × Site m) :
    AnalyticAt ℂ (fun p ↦ (L : ℂ) • unitQc r L (unitConfig S r (U p) n e) c) p₀ ∧
      ‖(L : ℂ) • unitQc r L (unitConfig S r (U p₀) n e) c‖ ≤ 5 / (4 * L ^ 3) := by
  have hεr' : 2 * ε ≤ unitRadius r L := by
    linarith [unitNearRadius_le_unitRadius_div_32 (r := r) hr.pos hL.pos,
      unitRadius_pos (r := r) hr.pos hL.pos]
  -- the values of `V^{(n)}` at `p₀` lie near `1`
  have hV₀ : ∀ σ w, ‖((unitConfig S r (U p₀) n e σ w : GLN) : Mat) - 1‖ ≤ ε := fun σ w ↦ by
    rw [unitConfig, Config.cast_apply_eq]
    exact hU₀ n le_rfl σ _
  refine ⟨analyticAt_smul_unitQc_comp hL hr.lt_one.le (fun σ w ↦ ?_)
      (Config.avgLoopsLtAt_of_norm_sub_one_le hr hL hm hε hεr' hV₀ c.1 c.2),
    norm_smul_unitQc_le_of_norm_sub_one_le hr hL hm hε hεr hV₀ c⟩
  -- `V^{(n)}` is analytic: the loops of the levels below lie in the ball
  simp only [unitConfig, Config.cast_apply_eq]
  refine analyticAt_Mpow_inBall_apply hr.lt_one.le hU n hn (fun i hi _ μ y ↦ ?_) σ _
  subst hSL
  have hm' : 2 ≤ nn (hS S) S.mT S.k (i + 1) := Nat.le_mul_of_pos_right 2 (by positivity)
  exact Config.avgLoopsLtAt_of_norm_sub_one_le hr hL hm' hε hεr'
    (fun σ w ↦ by rw [Config.cast_apply_eq]; exact hU₀ i hi.le σ _) μ y

end WilsonLoop

end CoreLean
