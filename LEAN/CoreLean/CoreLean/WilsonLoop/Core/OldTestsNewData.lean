module

public import CoreLean.WilsonLoop.Core.OldTestsSmallData
public import CoreLean.WilsonLoop.Core.NewDataConstantBounds
public import CoreLean.WilsonLoop.Core.MinimiserTests
public import CoreLean.WilsonLoop.Core.CubeTestPlaquettes
public import CoreLean.WilsonLoop.Core.LayerRegularData
public import CoreLean.WilsonLoop.Core.NewDataConstant
public import CoreLean.WilsonLoop.Core.OldTestsParts
public import CoreLean.WilsonLoop.Core.StepSeqLayers

/-!
# `lem:old-tests`(ii), first assertion: the data of the new sequence are regular

Core `lem:old-tests`(ii) (`Continuum Limit Drafts/BALABAN_CORE.tex`), first assertion: at a step
`n → n + 1` whose plaquette tests of `def:step-regions`(i) pass on the cubes of `Ω^{∼2}_{n+1}`,
if the data of the label with `V_n` are regular with the constant `ε' = 2 L² (1 + κ_s) ε̂` on a
support `W`, then so are the data of the new sequence: the data of the label on the layers below
`n`, `V_n` on the layer `n` and `V_{n+1} = M(V_n)` on the layer `n + 1` (`Data.afterStep`).

The Core's proof ("The data").  The layers below `n + 1` of the new sequence read the same data on
the same plaquettes as those of the old one (`Label.isRegularData_stepSeq_afterStep`).  A
plaquette of the data of the layer `n + 1` has a corner `z ∈ Ω_{n+1}`; the cube `□''` of `𝗌_{n+1}`
of `z` lies in `Ω_{n+1}` and is a tested cube, and the corners of the plaquette lie in `□''^∼`
(`CubeSystem.plaqCornerSites_subset_cubeSupport_cubeOf`).  The tests give
`f_{□''}(V_{n+1}) < (1 + κ_s) ε_{n+1}`, so that by `prop:regular-averages`(ii) at the minimiser
of `□''` the plaquette of `V_{n+1}` is at most `2 (1 + κ_s) ε_{n+1} ≤ 2 L² (1 + κ_s) ε_n ≤ ε'`
(`HistoryTests.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero`, upstream's
`OldTestsArith.new_data`).

## Main statements

* `CoreLean.WilsonLoop.Label.isRegularData_stepSeq_afterStep`: the data after a step are regular
  on the sequence of the step if the data of the label with `V_n` are regular on its sequence and
  the plaquettes of `M(V_n)` with a corner in `Ω_{n+1}` are small.
* `CoreLean.WilsonLoop.HistoryTests.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero`: at a
  cube whose plaquette test of the step does not vanish, the plaquettes of `V_{n+1}` with corners
  in `□^∼` are at most `2 (1 + κ_s) ε_{n+1}`;
  `HistoryTests.plaqDev_stepAverage_le_of_mem_layerPlaquettes`: so are the plaquettes of the data
  of the layer `n + 1` of the sequence of the step.
* `CoreLean.WilsonLoop.OldTestsConstants.newDataRegular_of_c₈_le`: the first assertion of (ii)
  (`OldTestsConstants.NewDataRegular`) at numbers with `(5/4) c₈ ≤ c₂ᵘ`.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_newDataRegular`: it holds at all small
  numbers, for every large block size `M_c`.

## Implementation notes

* **No minimiser theorem.**  The assertion uses neither `thm:minimiser` nor the identification of
  the tests with those of the Core: the plaquette test of a cube is the largest plaquette value
  over all the minimisers of its problem, and any minimiser gives the bound
  (`plaqDev_le_two_mul_of_cubeTest_le_of_small`). So `eventually_newDataRegular` takes numbers
  `K` of `thm:minimiser` for the numbers `M₁`, `a^v_0`, `a^v_1` of the tests, not the theorem.
* **The numbers.**  `prop:regular-averages`(ii) asks `(1 + κ_s) ε_{n+1} ≤ c₂ᵘ`; by
  `ε_{n+1} ≤ 2 ε_n ≤ c₈` and `κ_s ≤ ¼` this is `(5/4) c₈ ≤ c₂ᵘ`, one of the inequalities "which are
  used" for which the Core takes `c₈` small.  The block size `M_c ≥ M₁` places `□''^∼` in the top
  domain of the minimal sequence of `□''^{∼4}` (`cubeSupport_subset_cubeSeq_Ω`), with `M_c ≤ M₂`
  and `R_{n+1} ≥ 50` of the hypotheses of the lemma.
* **`c₂ᵘ` in place of `c₂`.**  Only `prop:regular-averages`(ii) is used, so the Core's threshold
  `c₂` is replaced by `c₂ᵘ = regAvgUniformConst G r`, which does not depend on `L` and is at least
  `c₂` (`regAvgSmallConst_le_regAvgUniformConst`): the smallness of `c₈` asked here is uniform in
  `L`.

## References

* Core, `lem:old-tests` and its proof of (ii), "The data", and the first paragraph of its proof of
  (i); `prop:regular-averages`(ii), `def:regular-data`, `def:step-regions`(i).
-/

@[expose] public section

open Filter (atTop eventually_ge_atTop)

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ}

/-! ### The data of the new sequence -/

namespace Label

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}

/-- **The data after a step are regular on the sequence of the step** (Core, the proof of
`lem:old-tests`(ii), "The data"): on a set `W`, if the data of the label with `V_n` are regular
with the constant `ε₁` on the sequence of the label, and the plaquettes of the data of the layer
`n + 1` of the sequence of the step are at most `ε₁` for the field `V_{n+1} = M(V_n)`, then the
data after the step (`Data.afterStep`) are regular with the constant `ε₁` on the sequence of the
step.  The case of one constant of `isLayerRegularData_stepSeq_afterStep`. -/
theorem isRegularData_stepSeq_afterStep (Ω : ℓ.newRegions hk) {W : Finset (Site C.size)}
    {V : Data G C.toScales} {Vn : GField G (C.cellNum n)} {ε₁ : ℝ}
    (hold : IsRegularData hr ℓ.toDomainSeq W (Function.update V n Vn) ε₁)
    (hnew : ∀ p ∈ (ℓ.stepSeq hLR Ω).layerPlaquettes (n + 1) hk,
      DomainSeq.plaqCornerSites (n + 1) hk p ⊆ W →
        (plaqDev (stepAverage C.toScales hr n hk Vn) p : ℝ) ≤ ε₁) :
    IsRegularData hr (ℓ.stepSeq hLR Ω) W (Data.afterStep hr n hk V Vn) ε₁ :=
  isLayerRegularData_stepSeq_afterStep (δ := fun _ ↦ ε₁) Ω hold hnew

end Label

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  (H : HistoryTests C G) {n : ℕ} {hk : n < C.k}

omit [CompactSpace G.carrier] [NeZero N] in
/-- The thresholds `(1 + κ_s) t` of the tests in `[0, ∞]` and in `ℝ`, for a finite `t`. -/
theorem ofReal_one_add_κs_mul (hκ : 0 ≤ H.κs) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ENNReal.ofReal ((1 + H.κs) * t.toReal) = (1 + ENNReal.ofReal H.κs) * t :=
  ofReal_softThreshold hκ ht

/-- **The plaquettes of `V_{n+1}` at a tested cube** (Core, the first paragraph of the proof of
`lem:old-tests`(i), `prop:regular-averages`(ii) with `i = 0` and `j = n + 1` for
`U'' = U_{n+1,□''}(V_{n+1})`): if the plaquette tests of a step on a set `X` do not vanish at
`V_n`, then for a cube `□''` of `𝗌_{n+1}` in `X` and a plaquette `p'` of `T^{(n+1)}` with its
corners in `□''^∼`, `|V_{n+1}(∂p') - 1| ≤ 2 (1 + κ_s) ε_{n+1}`, where `V_{n+1} = M(V_n)`. This is
`CubeTestParams.plaqDev_le_of_testProduct_ne_zero` with `(1 + κ_s) ε_{n+1} ≤ c₂ᵘ`. -/
theorem plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero
    (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc) (hM₂ : H.cubeTest.eMc ≤ C.eM₂)
    (hR : 20 ≤ C.R (n + 1)) (hκ : 0 < H.κs) (hε₀ : H.ε (n + 1) ≠ 0) (hε : H.ε (n + 1) ≠ ⊤)
    (hc : (1 + H.κs) * (H.ε (n + 1)).toReal ≤ regAvgUniformConst G H.cubeTest.r)
    {X : Finset (Site C.size)} {Vn : GField G (C.cellNum n)}
    (htest : H.plaquetteTestProduct n hk X Vn ≠ 0) {c : (C.s (n + 1) hk).Idx}
    (hcX : c ∈ (C.s (n + 1) hk).inner X) {p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4}
    (hp : DomainSeq.plaqCornerSites (n + 1) hk p ⊆ cubeSupport C (n + 1) hk c 1) :
    (plaqDev (stepAverage C.toScales H.cubeTest.hr n hk Vn) p : ℝ) ≤
      2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) :=
  CubeTestParams.plaqDev_le_of_testProduct_ne_zero hM₁ hM₂ (by omega) hκ hε₀ hε
    (.inl hc) htest hcX hp

/-- **The plaquettes of the data of the new layer of a step whose plaquette tests pass** (Core, the
proof of `lem:old-tests`(ii), "The data", and of `prop:history-regular`(i), "The top layer"): if the
plaquette tests of a step to the region `Ω_{n+1}` do not vanish at `V_n` on the cubes of
`Ω^{∼2}_{n+1}`, the plaquettes of `V_{n+1} = M(V_n)` of the data of the layer `n + 1` of the
sequence of the step are at most `2 (1 + κ_s) ε_{n+1}`.  Such a plaquette has a corner `z` in
`Ω_{n+1}`; the cube `□''` of `𝗌_{n+1}` of `z` is a tested cube, and the corners of the plaquette lie
in `□''^∼`.  `prop:regular-averages`(ii) is applied with the smallness of the threshold of the
tests or with that of the regularity constant `a^v_0` of the minimisers of the cubes
(`CubeTestParams.plaqDev_le_of_testProduct_ne_zero`). -/
theorem plaqDev_stepAverage_le_of_mem_layerPlaquettes
    (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc) (hM₂ : H.cubeTest.eMc ≤ C.eM₂)
    (hR : 7 ≤ C.R (n + 1)) (hκ : 0 < H.κs) (hε₀ : H.ε (n + 1) ≠ 0) (hε : H.ε (n + 1) ≠ ⊤)
    (hc : (1 + H.κs) * (H.ε (n + 1)).toReal ≤ regAvgUniformConst G H.cubeTest.r ∨
      0 ≤ H.cubeTest.a₀v ∧ H.cubeTest.a₀v ≤ regAvgUniformConst G H.cubeTest.r)
    {ℓ : Label C n} {hLR : 27 < 8 * C.L * C.R (n + 1)} (Ω : ℓ.newRegions hk)
    {Vn : GField G (C.cellNum n)}
    (htest : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω) Vn ≠ 0)
    {p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4}
    (hp : p ∈ (ℓ.stepSeq hLR Ω).layerPlaquettes (n + 1) hk) :
    (plaqDev (stepAverage C.toScales H.cubeTest.hr n hk Vn) p : ℝ) ≤
      2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) := by
  obtain ⟨hlt, ⟨z, hz, hzΩ⟩, -⟩ := (ℓ.stepSeq hLR Ω).mem_layerPlaquettes.1 hp
  rw [Label.stepSeq_Ω_succ] at hzΩ
  exact CubeTestParams.plaqDev_le_of_testProduct_ne_zero hM₁ hM₂ hR hκ hε₀ hε hc htest
    (cubeOf_mem_inner_unionSites (C.s_side_dvd_r hk)
      (Label.unionSites_region_subset_stepTestRegion ℓ Ω hzΩ))
    (C.plaqCornerSites_subset_cubeSupport_cubeOf hlt.ne hz)

end HistoryTests

namespace HistoryTests

variable {G : GaugeGroup N} {C : CubeSystem} {H : HistoryTests C G}

/-- **The threshold of the plaquette tests is small**: `(1 + κ_s) ε_{n+1} ≤ (5/4) c₈`, by
`ε_{n+1} ≤ 2 ε_n ≤ c₈` and `κ_s ≤ ¼`. -/
theorem OldTestsNumbers.one_add_κs_mul_ε_succ_le {O : OldTestsConstants} {n : ℕ}
    (h : H.OldTestsNumbers O n) : (1 + H.κs) * (H.ε (n + 1)).toReal ≤ 5 / 4 * O.c₈ := by
  have hεc := h.toReal_ε_succ_le.trans h.two_mul_toReal_ε_le
  nlinarith [h.κs_pos, h.κs_le, ENNReal.toReal_nonneg (a := H.ε (n + 1))]

end HistoryTests

/-! ### The first assertion of `lem:old-tests`(ii) -/

namespace OldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {O : OldTestsConstants}

/-- **`lem:old-tests`(ii), first assertion, at numbers with `(5/4) c₈ ≤ c₂ᵘ`** (Core, the proof of
(ii), "The data"): for tests whose numbers have `M₁ ≤ M_c`, and numbers `O` of the lemma with
`(5/4) c₈ ≤ c₂ᵘ` (`regAvgUniformConst`), the data of the new sequence of every step are regular
with the constant `ε'` on `W` (`OldTestsConstants.NewDataRegular`), wherever the data of the label
with `V_n` are and the plaquette tests of `def:step-regions`(i) on `Ω^{∼2}_{n+1}` do not vanish.

The layers up to `n` are those of the label (`Label.isRegularData_stepSeq_afterStep`).  A
plaquette of the data of the layer `n + 1` has a corner `z` in `Ω_{n+1}`, whose cube `□''` of
`𝗌_{n+1}` lies in `Ω_{n+1} ⊆ Ω^{∼2}_{n+1}` (`CubeGrid.cubeOf_mem_inner_unionSites`) and contains
the corners of the plaquette in `□''^∼` (`CubeSystem.plaqCornerSites_subset_cubeSupport_cubeOf`),
so that the plaquette is at most `2 (1 + κ_s) ε_{n+1}`
(`HistoryTests.plaqDev_stepAverage_le_of_plaquetteTestProduct_ne_zero`, with
`(1 + κ_s) ε_{n+1} ≤ (5/4) c₈ ≤ c₂ᵘ`), which is at most `ε'`
(`OldTestsParams.two_mul_ε_succ_le_newDataConstant`). -/
theorem newDataRegular_of_c₈_le (hM₁ : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc)
    (hc : 5 / 4 * O.c₈ ≤ regAvgUniformConst G H.cubeTest.r) (eM₁ R₂ : ℕ) :
    O.NewDataRegular H eM₁ R₂ := by
  refine ⟨fun n hk ℓ σ hLR Vn V heM₁ W ε hnum htest hreg ↦ ?_⟩
  have hold := hreg.isRegularData
  generalize W.sites = Ws at hold ⊢
  rw [Label.toDomainSeq_step]
  refine Label.isRegularData_stepSeq_afterStep σ.region hold fun p hp _ ↦ ?_
  exact (H.plaqDev_stepAverage_le_of_mem_layerPlaquettes hM₁ hnum.eMc_le_eM₂
    (by have := hnum.fifty_le_R; omega) hnum.κs_pos hnum.ε_succ_ne_zero hnum.ε_succ_ne_top
    (.inl (hnum.one_add_κs_mul_ε_succ_le.trans hc)) σ.region htest hp).trans
    (hreg.toOldTestsParams.two_mul_ε_succ_le_newDataConstant hnum)

end OldTestsConstants

/-! ### The numbers -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **`lem:old-tests`(ii), first assertion** (Core): for numbers `K` of `thm:minimiser`, for
every large block size `M_c = L^{eMc}`, at all small numbers `O` (a small `c₈`), for the tests of
every cube system with the numbers `K` and `M_c`, the data of the new sequence of a step are
regular with the constant `ε' = 2 L² (1 + κ_s) ε̂` on `W`, where the plaquette tests of the step do
not vanish and the data of the label are regular (`OldTestsConstants.NewDataRegular`).

The bound is `M_c ≥ M₁`, and the numbers are those with `(5/4) c₈ ≤ c₂ᵘ`
(`OldTestsConstants.newDataRegular_of_c₈_le`): the assertion reads neither `C₁₂` nor `δ₂`.  It
does not use `thm:minimiser` (`K.IsMinimalOrbit`): the numbers `K` enter through the tests only. -/
theorem eventually_newDataRegular (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        O.NewDataRegular H K.eM₁ K.R₂ := by
  have hc₂ := regAvgUniformConst_pos G hr.pos
  filter_upwards [eventually_ge_atTop K.eM₁] with eMc he
  filter_upwards [OldTestsConstants.eventually_mul_c₈_le (5 / 4) hc₂] with O hO C H hU
  refine OldTestsConstants.newDataRegular_of_c₈_le ?_ ?_ K.eM₁ K.R₂
  · exact hU.M₁_le he
  · rwa [hU.r_eq]

end MinimiserConstants

end WilsonLoop

end CoreLean
