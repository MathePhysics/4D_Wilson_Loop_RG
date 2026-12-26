module

public import CoreLean.WilsonLoop.Core.FreeData
public import CoreLean.WilsonLoop.Core.OldTestsPlaquettes
public import CoreLean.WilsonLoop.Core.StraightPlaquettes

/-!
# `lem:old-tests`(i): the two minimal configurations of a cube are regular

The paragraph "The cubes" of the proof of the first statement of Core `lem:old-tests`(i)
(`Continuum Limit Drafts/BALABAN_CORE.tex`).  Let `□` be a cube of `𝗌_n` in `Ω^∼_{n+1}`, and `□'`
the cube of `𝗌_{n+1}` which contains it.  The points of `□'^{∼4}` lie in tested cubes, so that the
plaquettes of `V_n` in `□'^{∼4} ⊇ □^{∼4}` are at most `α_d = α_t + (9 + K₀) ϑ_n`
(`eq:old-tests-data`), and those of `V_{n+1} = M(V_n)` at most `2 (1 + κ_s) ε_{n+1}`.  The data of
the two minimal configurations `U = U_{n,□}(V_n)` and `U' = U_{n+1,□'}(V_{n+1})` are averages of
straight extensions, whose plaquettes are trivial or plaquettes of `V_n` and of `V_{n+1}`; so they
are regular, and by `thm:minimiser`(i) (`eq:old-tests-regular`)
`U ∈ 𝔘_{□^{∼4}}(B₃ α_d)` and `U' ∈ 𝔘_{□'^{∼4}}(2 (1 + κ_s) B₃ ε_{n+1})`.

## Main statements

* `CoreLean.WilsonLoop.cubeSupport_four_subset_unionSites_enlarge`,
  `Label.cubeSupport_four_subset_stepTestRegion`: `□'^{∼4} ⊆ X^∼` for a cube `□'` in `X`, and
  `□'^{∼4} ⊆ Ω^{∼2}_{n+1}`.
* `CoreLean.WilsonLoop.HistoryTests.isRegularData_cubeData_of_plaqSmallOn`,
  `HistoryTests.MinimiserSetting.axialMinimiser_mem_regularFields_of_plaqSmallOn`: where the
  plaquettes of `V_j` in `□^{∼4}` are at most `ε`, the data of the cube are regular with the
  constant `ε`, and its minimal configuration in the axial gauge lies in `𝔘_{□^{∼4}}(B₃ ε)`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_eventually_plaqSmallOn`,
  `IsMinimalOrbit.eventually_plaqSmallOn_stepAverage`: the plaquettes of `V_n` and of `V_{n+1}` in
  `□'^{∼4}`.
* `MinimiserConstants.IsMinimalOrbit.eventually_axialMinimiser_stepAverage_mem_regularFields`:
  `eq:old-tests-regular` for `U'`.

## References

* Core, `lem:old-tests` and its proof of (i), `eq:old-tests-regular`; `thm:minimiser`(i),
  `def:cube-minimiser`(ii) and the remark after it, `def:regular-data`.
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

/-- **`□'^{∼4} ⊆ X^∼` for a cube `□'` of `𝗌_{n+1}` in a union `X` of cubes of `𝗋_{n+1}`** (Core,
the proof of `lem:old-tests`(i), "The cubes", and of (ii), "The sequence on a neighbourhood of a
cube"): `□'^{∼4}` lies in the cubes of `𝗋_{n+1}` touching the one which contains `□'`, by
`(L + 4) M₂ ≤ L² M₂ ≤ M`. -/
theorem cubeSupport_four_subset_unionSites_enlarge {C : CubeSystem} {n : ℕ} {hk : n < C.k}
    {X : Finset (C.r (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites X)) :
    cubeSupport C (n + 1) hk c 4 ⊆ (C.r (n + 1) hk).unionSites (enlarge X) := by
  rw [inner_unionSites_of_dvd (C.s_side_dvd_r hk), mem_refine] at hc
  exact (cubeSupport_subset_unionSites_enlarge C (n + 1) hk c
    (by have := C.three_le_L; nlinarith)).trans
      (unionSites_mono (enlarge_mono (singleton_subset_iff.2 hc)))

/-- **`□'^{∼4} ⊆ Ω^{∼2}_{n+1}` for a cube `□'` of `𝗌_{n+1}` in `Ω^∼_{n+1}`** (Core, the proof of
`lem:old-tests`(i), "The cubes"; `cubeSupport_four_subset_unionSites_enlarge`). -/
theorem Label.cubeSupport_four_subset_stepTestRegion {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {hk : n < C.k} {Ω : ℓ.newRegions hk} {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites (enlarge ↑Ω))) :
    cubeSupport C (n + 1) hk c 4 ⊆ ℓ.stepTestRegion Ω := by
  rw [Label.stepTestRegion, enlargeIter_succ, enlargeIter_one]
  exact cubeSupport_four_subset_unionSites_enlarge hc

/-- **The data of a cube are regular where the plaquettes of `V_j` are small** (Core, the proof of
`lem:old-tests`(i), "The cubes", by the remark after `def:cube-minimiser`): if the plaquettes of
`V_j` in `□^{∼4}` are at most `ε ≥ 0`, the data `V_□` are regular on `□^{∼4}` with the constant
`ε`. -/
theorem HistoryTests.isRegularData_cubeData_of_plaqSmallOn {G : GaugeGroup N}
    [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G) {j : ℕ} {hj : j ≤ C.k}
    {c : (C.s j hj).Idx} {V : GField G (C.cellNum j)} {ε : ℝ} (hε : 0 ≤ ε)
    (hV : C.PlaqSmallOn j hj (cubeSupport C j hj c 4) ε V) :
    IsRegularData H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c) (cubeSupport C j hj c 4)
      (cubeData C H.cubeTest.hr j hj V) ε :=
  hV.isRegularData_cubeData H.cubeTest.hr _ hε (isUnion_cubeSupport C j hj c 4)
    (cubeSeq_Ω_succ C _ _ _ j hj c)

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {H : HistoryTests C G} (hS : H.MinimiserSetting K hr hG eMc) {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {V : GField G (C.cellNum j)} {ε : ℝ}

include hS

/-- **The minimal configuration of a cube where the plaquettes of `V_j` are small** (Core, the proof
of `lem:old-tests`(i), `eq:old-tests-regular`, by `thm:minimiser`(i)): if the plaquettes of `V_j` in
`□^{∼4}` are at most `ε`, `0 ≤ ε ≤ a^v_1`, the minimal configuration `U_{j,□}(V_j)` in the axial
gauge lies in `𝔘_{□^{∼4}}(B₃ ε)`. -/
theorem axialMinimiser_mem_regularFields_of_plaqSmallOn (𝔱 : TransportRule G C.toScales)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ H.cubeTest.a₁v)
    (hV : C.PlaqSmallOn j hj (cubeSupport C j hj c 4) ε V) :
    axialMinimiser H.cubeTest.hr
        (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c) (cubeSupport C j hj c 4)
        H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v (cubeData C H.cubeTest.hr j hj V) ∈
      regularFields (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c)
        (cubeSupport C j hj c 4) H.cubeTest.hG (K.B₃ * ε) := by
  have hreg := H.isRegularData_cubeData_of_plaqSmallOn hε hV
  revert hreg hε₁
  rw [hS.cubeTest_eq]
  intro hε₁ hreg
  exact (hS.isMinimalOrbit.minimiserHyp_cubeSeq (heMc := hS.eMc_le_mT) hS.L_eq
    hS.R₂_mul_M₁_le hS.eMc_le_eM₂ c).axialMinimiser_mem_regularFields 𝔱 hε hε₁ hreg

end HistoryTests.MinimiserSetting

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The plaquettes of `V_n` near a cube of `Ω^∼_{n+1}`** (Core, the proof of
`lem:old-tests`(i), "The cubes"): there is a number `K₀ ≥ 3` such that for every large block size
`M_c = L^{eMc}`, at all small numbers `O`, for the tests of every cube system with the numbers `K`
and `M_c`, where the tests of the step pass, and for a cube `□'` of `𝗌_{n+1}` in `Ω^∼_{n+1}`, the
plaquettes of `V_n` in `□'^{∼4}` are at most `α_d = 2 (1 + κ_s) ε_{n+1} L⁻² + (9 + K₀) ϑ_n`.  The
cube of `𝗌_{n+1}` of a corner of such a plaquette is a tested cube `□''`
(`Label.cubeSupport_four_subset_stepTestRegion`), and the corners lie in `□''^∼`. -/
theorem IsMinimalOrbit.exists_eventually_plaqSmallOn (hK : K.IsMinimalOrbit hr hG) :
    ∃ K₀ ≥ (3 : ℝ), ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
          (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
          ∀ c ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)),
            C.PlaqSmallOn n hk.le (cubeSupport C (n + 1) hk c 4)
              (2 * (1 + H.κs) * (H.ε (n + 1)).toReal / (C.L : ℝ) ^ 2 +
                (9 + K₀) * (H.ϑ n).toReal) Vn := by
  obtain ⟨K₀, hK₀, h⟩ := hK.exists_eventually_plaqDev_le
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [h] with eMc h
  filter_upwards [h] with O h C H hU n hk ℓ σ Vn hnum hT c hc
  refine Scales.plaqSmallOn_iff.2 fun p hp hpc ↦ ?_
  have hz : (C.cells n hk.le).centre p.1 ∈ DomainSeq.plaqCornerSites n hk.le p :=
    mem_insert_self _ _
  exact h C H hU n hk ℓ σ Vn hnum hT _
    (cubeOf_mem_inner_unionSites (C.s_side_dvd_r hk)
      (Label.cubeSupport_four_subset_stepTestRegion hc (hpc hz))) hp.ne
    (C.plaqCornerSites_subset_cubeSupport_cubeOf_of_le n.le_succ hp.ne hz)

/-- **The plaquettes of `V_{n+1}` near a cube of `Ω^∼_{n+1}`** (Core, the proof of
`lem:old-tests`(i), "The cubes"): as in `IsMinimalOrbit.exists_eventually_plaqSmallOn`, the
plaquettes of `V_{n+1} = M(V_n)` in `□'^{∼4}` are at most `2 (1 + κ_s) ε_{n+1}`
(`HistoryTests.TestedCube.plaqDev_stepAverage_le` for the tested cubes which meet `□'^{∼4}`). -/
theorem IsMinimalOrbit.eventually_plaqSmallOn_stepAverage (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
          (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
          ∀ c ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)),
            C.PlaqSmallOn (n + 1) hk (cubeSupport C (n + 1) hk c 4)
              (2 * (1 + H.κs) * (H.ε (n + 1)).toReal)
              (stepAverage C.toScales H.cubeTest.hr n hk Vn) := by
  filter_upwards [hK.eventually_testedCube] with eMc h
  filter_upwards [h] with O h C H hU n hk ℓ σ Vn hnum hT c hc
  refine Scales.plaqSmallOn_iff.2 fun p hp hpc ↦ ?_
  have hz : (C.cells (n + 1) hk).centre p.1 ∈ DomainSeq.plaqCornerSites (n + 1) hk p :=
    mem_insert_self _ _
  exact (h C H hU n hk ℓ σ Vn hnum hT _
    (cubeOf_mem_inner_unionSites (C.s_side_dvd_r hk)
      (Label.cubeSupport_four_subset_stepTestRegion hc (hpc hz)))).plaqDev_stepAverage_le p
    (C.plaqCornerSites_subset_cubeSupport_cubeOf hp.ne hz)

/-- **The minimal configuration `U' = U_{n+1,□'}(V_{n+1})` is regular** (Core, the proof of
`lem:old-tests`(i), `eq:old-tests-regular`): for every large block size `M_c = L^{eMc}`, at all
small numbers `O`, for the tests of every cube system with the numbers `K` and `M_c`, where the
tests of the step pass, and for a cube `□'` of `𝗌_{n+1}` in `Ω^∼_{n+1}`,
`U' ∈ 𝔘_{□'^{∼4}}(2 (1 + κ_s) B₃ ε_{n+1})`, for the minimal configuration in the axial gauge of any
transport rule. -/
theorem IsMinimalOrbit.eventually_axialMinimiser_stepAverage_mem_regularFields
    (hK : K.IsMinimalOrbit hr hG) :
    ∀ᶠ eMc : ℕ in atTop, ∀ᶠ O in OldTestsConstants.atSmall,
      ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
        ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
          (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
          ∀ c ∈ (C.s (n + 1) hk).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)),
            ∀ 𝔱 : TransportRule G C.toScales,
              axialMinimiser H.cubeTest.hr
                  (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c)
                  (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v
                  (cubeData C H.cubeTest.hr (n + 1) hk
                    (stepAverage C.toScales H.cubeTest.hr n hk Vn)) ∈
                regularFields
                  (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c)
                  (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG
                  (K.B₃ * (2 * (1 + H.κs) * (H.ε (n + 1)).toReal)) := by
  filter_upwards [hK.eventually_plaqSmallOn_stepAverage, eventually_ge_atTop (K.eM₁ + K.R₂)]
    with eMc h he
  filter_upwards [h, OldTestsConstants.eventually_plaq_bounds_le (N := N) le_rfl K.a₁v_pos]
    with O h ha C H hU n hk ℓ σ Vn hnum hT c hc 𝔱
  have hS := hK.minimiserSetting he hU (hU.eMc_eq ▸ hnum.eMc_le_eM₂)
  refine hS.axialMinimiser_mem_regularFields_of_plaqSmallOn 𝔱 ?_ ?_
    (h C H hU n hk ℓ σ Vn hnum hT c hc)
  · have := hnum.κs_pos
    positivity
  · rw [hS.cubeTest_eq]
    exact (ha hnum).1

end MinimiserConstants

end WilsonLoop

end CoreLean
