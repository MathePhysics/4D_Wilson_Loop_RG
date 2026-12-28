module

public import CoreLean.WilsonLoop.GaugeGroup.AdExp
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic
public import CoreLean.WilsonLoop.Proof.PlaquetteTestAnalytic
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The identity theorem on a connected gauge group — real-analytic functions, exponential chart

A function `f` on a connected gauge group `G` which is real-analytic along the exponential charts
`X ↦ f(e^{iX} k)`, `k ∈ G`, and constant near `1` is constant.  The set of the points near which
`f` has the constant value is open; it is closed since, at a point `k` of its closure, the
real-analytic function `X ↦ f(e^{iX} k)` on the connected space `𝔤` has the constant value on a
nonempty open set, hence everywhere, and the exponentials cover a neighbourhood of `1`
(`GaugeGroup.IsLogRadius`).

The application is the non-constancy of the distance `|h M - 1|` of `h M` from `1`, for `M ∈ G`, on
every neighbourhood of `h = 1`: it vanishes at `h = M⁻¹`.

## Main statements

* `GaugeGroup.LieSpace.map_expChart_nhds_zero`: the exponential chart maps the neighbourhoods of
  `0` in `𝔤` to the neighbourhoods of `1` in `G`.
* `GaugeGroup.LieSpace.eq_of_eventually_expChart_eq`: the identity theorem.
* `GaugeGroup.LieSpace.frequently_hs_expChart_mul_sub_one_ne`: for `M ∈ G` and `c ≠ 0`, there are
  `X` arbitrarily near `0` with `|e^{iX} M - 1| ≠ c`.

## References

* Core `def:group`, `lem:logarithm`; [WL] `sec:reference-gas` (`G` compact, connected).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {hG : G.LieInput} {r : ℝ}

/-- **The exponential chart is a local homeomorphism at `0`** (Core `lem:logarithm`(ii)): the
neighbourhoods of `1` in `G` are the images of the neighbourhoods of `0` in `𝔤`, the logarithm
being a continuous right inverse near `1` (`expChart_logChart`, `norm_val_logChart_le`). -/
theorem map_expChart_nhds_zero (hr : G.IsLogRadius r) :
    map (expChart (hG := hG)) (𝓝 0) = 𝓝 1 := by
  refine le_antisymm (continuous_expChart.tendsto' 0 1 expChart_zero) ?_
  have hn : Tendsto (fun W : G.carrier ↦ ‖((W : GLN) : Mat) - 1‖) (𝓝 1) (𝓝 0) := by
    have hc : Continuous fun W : G.carrier ↦ ‖((W : GLN) : Mat) - 1‖ :=
      ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).norm
    exact hc.tendsto' 1 0 (by simp)
  have hball : ∀ᶠ W : G.carrier in 𝓝 1, ‖((W : GLN) : Mat) - 1‖ ≤ r :=
    hn.eventually (Iic_mem_nhds hr.pos)
  have hlog : Tendsto (logChart hG) (𝓝 1) (𝓝 0) := by
    have hemb : Topology.IsInducing (val (hG := hG)) :=
      (LinearMap.isClosedEmbedding_of_injective
        (LinearMap.ker_eq_bot.2 val_injective)).isInducing
    rw [hemb.tendsto_nhds_iff, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (hball.mono fun W hW ↦ norm_val_logChart_le hG hr hW) ?_
    simpa using hn.const_mul (Real.pi / 2)
  calc 𝓝 1 = map (expChart ∘ logChart hG) (𝓝 1) := by
        conv_lhs => rw [← map_id (f := 𝓝 (1 : G.carrier))]
        exact map_congr (hball.mono fun W hW ↦ (expChart_logChart hG hr hW).symm)
    _ ≤ map expChart (𝓝 0) := by
        rw [← map_map]
        exact map_mono hlog

/-- **The neighbourhoods of a point `k` of `G`** are the images of the neighbourhoods of `0` in `𝔤`
under `X ↦ e^{iX} k` (`map_expChart_nhds_zero`). -/
theorem map_expChart_mul_nhds_zero (hr : G.IsLogRadius r) (k : G.carrier) :
    map (fun X : LieSpace hG ↦ expChart X * k) (𝓝 0) = 𝓝 k := by
  rw [← map_mul_right_nhds_one k, ← map_expChart_nhds_zero (hG := hG) hr, map_map]
  rfl

/-- **The identity theorem on a connected gauge group**: a function `f` on `G` which is
real-analytic along the charts `X ↦ f(e^{iX} k)`, `k ∈ G`, and has the value `y` near `1`, has the
value `y` everywhere. -/
theorem eq_of_eventually_expChart_eq [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G.carrier → F} {y : F}
    (hf : ∀ k, AnalyticOnNhd ℝ (fun X : LieSpace hG ↦ f (expChart X * k)) Set.univ)
    (h : ∀ᶠ X : LieSpace hG in 𝓝 0, f (expChart X) = y) (k : G.carrier) : f k = y := by
  have key : IsClopen {k | ∀ᶠ g in 𝓝 k, f g = y} := by
    refine ⟨isClosed_iff_nhds.2 fun k hk ↦ ?_, isOpen_setOfPred_eventually_nhds⟩
    obtain ⟨-, ⟨X, rfl⟩, hX⟩ := hk (Set.range fun X : LieSpace hG ↦ expChart X * k)
      (map_expChart_mul_nhds_zero hr k ▸ range_mem_map)
    have hc : ContinuousAt (fun X : LieSpace hG ↦ expChart X * k) X :=
      (continuous_expChart.mul continuous_const).continuousAt
    have he := (hf k).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := y))
      isPreconnected_univ (Set.mem_univ X) (hc.eventually hX)
    rw [Set.mem_ofPred_eq, ← map_expChart_mul_nhds_zero (hG := hG) hr k, eventually_map]
    exact .of_forall fun X' ↦ he (Set.mem_univ X')
  have h1 : (1 : G.carrier) ∈ {k | ∀ᶠ g in 𝓝 k, f g = y} := by
    rw [Set.mem_ofPred_eq, ← map_expChart_nhds_zero (hG := hG) hr]
    exact h
  have hk : k ∈ {k | ∀ᶠ g in 𝓝 k, f g = y} := key.eq_univ ⟨1, h1⟩ ▸ Set.mem_univ k
  exact hk.self_of_nhds

/-- **The distance `|h M - 1|` is not constant near `h = 1`** on a connected gauge group: for
`M ∈ G` and `c ≠ 0` there are `X ∈ 𝔤` arbitrarily near `0` with `|e^{iX} M - 1| ≠ c`.  The function
`h ↦ |h M - 1|²` is real-analytic; if it were `c²` near `1`, it would be `c²` on `G`
(`eq_of_eventually_expChart_eq`), but it vanishes at `h = M⁻¹`. -/
theorem frequently_hs_expChart_mul_sub_one_ne [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (M : G.carrier) {c : ℝ} (hc : c ≠ 0) :
    ∃ᶠ X : LieSpace hG in 𝓝 0, hs (((expChart X * M : G.carrier) : GLN) - 1 : Mat) ≠ c := by
  intro h
  simp only [not_not] at h
  have h0 := eq_of_eventually_expChart_eq (hG := hG) hr (y := c ^ 2)
    (f := fun g ↦ hs2 (((g * M : G.carrier) : GLN) - 1 : Mat)) (fun k X _ ↦ ?_)
    (h.mono fun X hX ↦ by rw [← hX, hs, Real.sq_sqrt (hs2_nonneg _)]) M⁻¹
  · refine hc (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [← h0]
    simp [hs2, ntr]
  · refine (analyticAt_hs2 _).comp (AnalyticAt.sub ?_ analyticAt_const)
    simp only [Subgroup.coe_mul, Units.val_mul]
    exact ((analyticAt_coe_expChart X).mul analyticAt_const).mul analyticAt_const

end CoreLean.GaugeGroup.LieSpace
