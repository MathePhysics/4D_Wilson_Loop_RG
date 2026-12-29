module

public import CoreLean.WilsonLoop.GaugeGroup.AdExp
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.LogChartContinuity
public import CoreLean.WilsonLoop.Proof.PlaquetteTestAnalytic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The identity theorem on a connected gauge group — real-analytic functions, exponential chart

A function `f` on a compact connected gauge group `G` that is real-analytic along the charts
`X ↦ f(e^{iX} k)`, `k ∈ G`, and constant near `1` is constant.  The set of the points near which
`f` has the constant value is open; it is closed since, at a point `k` of its closure, the
real-analytic function `X ↦ f(e^{iX} k)` on the connected space `𝔤` has the constant value on a
nonempty open set, hence everywhere, and the exponentials cover a neighbourhood of `1`
(`GaugeGroup.IsLogRadius`).

For `M ∈ G`, the distance `|h M - 1|` vanishes at `h = M⁻¹`. Hence it cannot have a constant
nonzero value on any neighbourhood of `h = 1`.

## Main statements

* `GaugeGroup.IsLogRadius.compactSpace` gives compactness from a logarithm radius and `LieInput`.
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

namespace CoreLean.GaugeGroup

open LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {hG : G.LieInput} {r : ℝ}

/-- **The exponential chart is a local homeomorphism at `0`** (Core `lem:logarithm`(ii)): the
neighbourhoods of `1` in `G` are the images of the neighbourhoods of `0` in `𝔤`, the logarithm
being a continuous right inverse near `1` (`expChart_logChart`, `continuousAt_logChart`). -/
theorem LieSpace.map_expChart_nhds_zero_of_isLogRadius (hr : G.IsLogRadius r) :
    map (expChart (hG := hG)) (𝓝 0) = 𝓝 1 := by
  refine le_antisymm (continuous_expChart.tendsto' 0 1 expChart_zero) ?_
  have hball : ∀ᶠ W : G.carrier in 𝓝 1, ‖((W : GLN) : Mat) - 1‖ < r :=
    ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).norm.continuousAt
      |>.eventually_lt continuousAt_const (by simpa using hr.pos)
  have hlog : Tendsto (logChart hG) (𝓝 1) (𝓝 0) := by
    simpa using (continuousAt_logChart hG (W := 1) (by simp)).tendsto
  calc 𝓝 1 = map (expChart ∘ logChart hG) (𝓝 1) := by
        conv_lhs => rw [← map_id (f := 𝓝 (1 : G.carrier))]
        exact map_congr (hball.mono fun W hW ↦ (expChart_logChart hG hr hW.le).symm)
    _ ≤ map expChart (𝓝 0) := by
        rw [← map_map]
        exact map_mono hlog

/-- **A logarithm radius implies compactness** given the Lie algebra of Core `def:group`.
By `lem:logarithm`(ii), exponentiating a compact neighbourhood of zero gives a compact
neighbourhood of the identity in `G`. Thus `G` is locally closed at the identity, hence closed
in the general linear group and compact as a subgroup of the unitary group. -/
theorem IsLogRadius.compactSpace (hr : G.IsLogRadius r) (hG : G.LieInput) :
    CompactSpace G.carrier := by
  obtain ⟨K, hK, h0⟩ := exists_compact_mem_nhds (0 : LieSpace hG)
  have h1 : expChart '' K ∈ 𝓝 (1 : G.carrier) := by
    rw [← map_expChart_nhds_zero_of_isLogRadius (hG := hG) hr]
    exact image_mem_map h0
  refine isCompact_iff_compactSpace.1
    ((Submonoid.units_isCompact Matrix.isCompact_unitaryGroup).of_isClosed_subset
      (G.carrier.isClosed_of_isLocallyClosedAt G.carrier.one_mem ?_) ?_)
  · obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (mem_nhds_subtype_iff_nhdsWithin.1 h1)
    refine ⟨U, hU, _, ((hK.image continuous_expChart).image continuous_subtype_val).isClosed,
      Set.Subset.antisymm (Set.subset_inter Set.inter_subset_left hsub) ?_⟩
    rintro _ ⟨hu, W, -, rfl⟩
    exact ⟨hu, W.2⟩
  · exact fun W hW ↦ ⟨G.unitary W hW, G.unitary _ (G.carrier.inv_mem hW)⟩

namespace LieSpace

variable [CompactSpace G.carrier]

/-- **The exponential chart maps neighbourhoods of zero onto neighbourhoods of the identity**
for a compact gauge group (Core, `lem:logarithm`(ii)). -/
theorem map_expChart_nhds_zero :
    map (expChart (hG := hG)) (𝓝 0) = 𝓝 1 :=
  map_expChart_nhds_zero_of_isLogRadius G.isLogRadius_logRadius

/-- **The neighbourhoods of a point `k` of `G`** are the images of the neighbourhoods of `0` in `𝔤`
under `X ↦ e^{iX} k` (Core, `lem:logarithm`(ii), `map_expChart_nhds_zero`). -/
theorem map_expChart_mul_nhds_zero (k : G.carrier) :
    map (fun X : LieSpace hG ↦ expChart X * k) (𝓝 0) = 𝓝 k := by
  rw [← map_mul_right_nhds_one k, ← map_expChart_nhds_zero (hG := hG), map_map]
  rfl

/-- **The identity theorem on a compact connected gauge group** (Core, `lem:logarithm`(ii)).
If `f` on `G` is real-analytic along the charts `X ↦ f(e^{iX} k)` for every `k ∈ G` and has
the value `y` near `1`, it has the value `y` everywhere. -/
theorem eq_of_eventually_expChart_eq [ConnectedSpace G.carrier]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G.carrier → F} {y : F}
    (hf : ∀ k, AnalyticOnNhd ℝ (fun X : LieSpace hG ↦ f (expChart X * k)) Set.univ)
    (h : ∀ᶠ X : LieSpace hG in 𝓝 0, f (expChart X) = y) (k : G.carrier) : f k = y := by
  have key : IsClopen {k | ∀ᶠ g in 𝓝 k, f g = y} := by
    refine ⟨isClosed_iff_nhds.2 fun k hk ↦ ?_, isOpen_setOfPred_eventually_nhds⟩
    obtain ⟨-, ⟨X, rfl⟩, hX⟩ := hk (Set.range fun X : LieSpace hG ↦ expChart X * k)
      (map_expChart_mul_nhds_zero (hG := hG) k ▸ range_mem_map)
    have hc : ContinuousAt (fun X : LieSpace hG ↦ expChart X * k) X :=
      (continuous_expChart.mul continuous_const).continuousAt
    have he := (hf k).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := y))
      isPreconnected_univ (Set.mem_univ X) (hc.eventually hX)
    rw [Set.mem_ofPred_eq, ← map_expChart_mul_nhds_zero (hG := hG) k, eventually_map]
    exact .of_forall fun X' ↦ he (Set.mem_univ X')
  have h1 : (1 : G.carrier) ∈ {k | ∀ᶠ g in 𝓝 k, f g = y} := by
    rw [Set.mem_ofPred_eq, ← map_expChart_nhds_zero (hG := hG)]
    exact h
  have hk : k ∈ {k | ∀ᶠ g in 𝓝 k, f g = y} := key.eq_univ ⟨1, h1⟩ ▸ Set.mem_univ k
  exact hk.self_of_nhds

/-- **The distance `|h M - 1|` cannot be a nonzero constant near `h = 1`** on a compact
connected gauge group (Core, `def:group`, `lem:logarithm`(ii)). For
`M ∈ G` and `c ≠ 0` there are `X ∈ 𝔤` arbitrarily near `0` with `|e^{iX} M - 1| ≠ c`.  The function
`h ↦ |h M - 1|²` is real-analytic; if it were `c²` near `1`, it would be `c²` on `G`
(`eq_of_eventually_expChart_eq`), but it vanishes at `h = M⁻¹`. -/
theorem frequently_hs_expChart_mul_sub_one_ne [ConnectedSpace G.carrier]
    (M : G.carrier) {c : ℝ} (hc : c ≠ 0) :
    ∃ᶠ X : LieSpace hG in 𝓝 0, hs (((expChart X * M : G.carrier) : GLN) - 1 : Mat) ≠ c := by
  intro h
  simp only [not_not] at h
  have h0 := eq_of_eventually_expChart_eq (hG := hG) (y := c ^ 2)
    (f := fun g ↦ hs2 (((g * M : G.carrier) : GLN) - 1 : Mat)) (fun k X _ ↦ ?_)
    (h.mono fun X hX ↦ by rw [← hX, hs, Real.sq_sqrt (hs2_nonneg _)]) M⁻¹
  · refine hc (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [← h0]
    simp [hs2, ntr]
  · refine (analyticAt_hs2 _).comp (AnalyticAt.sub ?_ analyticAt_const)
    simp only [Subgroup.coe_mul, Units.val_mul]
    exact ((analyticAt_coe_expChart X).mul analyticAt_const).mul analyticAt_const

end LieSpace

end CoreLean.GaugeGroup
