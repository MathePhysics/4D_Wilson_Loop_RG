module

public import CoreLean.WilsonLoop.Core.FluctuationPlaquette
public import CoreLean.WilsonLoop.Core.RegularDataFrontier
public import CoreLean.WilsonLoop.Core.StepFieldAnalytic
public import CoreLean.WilsonLoop.Core.TrivialStepContinuity
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.ZeroSetMeasure

/-!
# The block fields off the frontier of `𝒲` at `Ω_{n+1} = 𝕋`

The step of a term without large fields (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:step-identity`, `lem:step-term`) carries the continuity of the term on the region
`HistoryTests.StepIdentitySetting.fibreReach`: the block fields off the closure of the set `𝒲` of
the step, or in its interior with almost every fluctuation landing in a given region.  This file
reads the frontier of `𝒲` off the plaquettes.  The set `𝒲` is that of the fields `W` for which the
data of the step are regular (`HistoryTests.stepRegularSet`), and only the layer `n + 1` of these
data moves with `W`: the layers below `n + 1` are those of the label and the field `V^{out}_n`, and
the layers above have no plaquettes.  So the frontier of `𝒲` lies in the level sets
`|V(∂p) - 1| = ε'` of the plaquettes of the layer `n + 1`
(`frontier_setOf_isRegularData_subset`), and at `Ω_{n+1} = 𝕋` in those of the plaquettes of the
block field itself.  A block field with no plaquette at the level `ε'` lies in `fibreReach` once
the fibres of the fields of `𝒲` land in the region almost surely.

The fibres meet such a level set in a null set (`ae_plaqDev_stepField_ne`): the deviation of a
plaquette of the field `V_n(A; W)` is real-analytic in the fluctuation on the convex domain of the
fluctuations (`Core/StepFieldAnalytic.lean`), so its level sets there are null unless it sits at the
level on the whole domain.  It does not, unless the domain is null
(`HistoryTests.StepIdentitySetting.exists_plaqDev_stepField_ne`): arbitrarily near `A = 0`, a move
of the fluctuation on one bond takes the plaquette off the level
(`Core/FluctuationPlaquette.lean`).

## Main statements

* `fluctDomain_mem_nhds_zero_of_volume_ne_zero`: a domain of fluctuations which is not a null set is
  a neighbourhood of `0`.
* `HistoryTests.frontier_stepRegularSet_subset`: the frontier of `𝒲` lies in the level sets of the
  plaquettes of the layer `n + 1`.
* `HistoryTests.StepIdentitySetting.restrict_notMem_frontier_regularSet_univ`: at `Ω_{n+1} = 𝕋`, a
  block field with no plaquette at the level `ε'` is off the frontier of `𝒲`.
* `HistoryTests.StepIdentitySetting.mem_fibreReach_of_plaqDev_ne`: such a block field lies in
  `fibreReach` once the fibres of the fields of `𝒲` land in the region almost surely.
* `HistoryTests.StepIdentitySetting.analyticOnNhd_sq_plaqDev_stepField`: the deviations of the
  plaquettes of `V_n(A; W)` are real-analytic on the domain of the fluctuations.
* `HistoryTests.StepIdentitySetting.exists_plaqDev_stepField_ne`: unless the domain is null, a
  plaquette of `V_n(A; W)` is not at a fixed level on the whole domain, for a connected group.
* `HistoryTests.StepIdentitySetting.ae_plaqDev_stepField_ne`: a level set of a plaquette
  of the field `V_n(A; W)` is a null set of fluctuations, for a connected group.

## References

* Core `thm:step-identity`, `lem:step-term`, `def:regular-data`, `thm:fluctuation-coordinates`;
  [WL] `sec:reference-gas`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open scoped Matrix.Norms.L2Operator in
/-- **A domain `g ‖A‖_∞ ≤ a` of the fluctuations which is not a null set is a neighbourhood of
`A = 0`**, for `g > 0`: for `a > 0` it always is (`fluctDomain_mem_nhds_zero`), and for `a ≤ 0` it
has at most the point `A = 0`, which is a null set unless the space of the fluctuations is a
point. -/
theorem fluctDomain_mem_nhds_zero_of_volume_ne_zero {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
    {β : Type*} [Fintype β] {g a : ℝ} (hg : 0 < g)
    (h : volume (fluctDomain hG (β := β) g a) ≠ 0) : fluctDomain hG (β := β) g a ∈ 𝓝 0 := by
  rcases lt_or_ge 0 a with ha | ha
  · exact fluctDomain_mem_nhds_zero g ha
  have hsub : fluctDomain hG (β := β) g a ⊆ {0} := fun A hA ↦ funext fun b ↦ by
    have hb := nonpos_of_mul_nonpos_right ((hA b).trans ha) hg
    exact GaugeGroup.LieSpace.val_injective ((norm_le_zero_iff.1 hb).trans (map_zero _).symm)
  rcases subsingleton_or_nontrivial (β → GaugeGroup.LieSpace hG) with hs | hs
  · rw [(nonempty_of_measure_ne_zero h).eq_univ]
    exact univ_mem
  · have : NullSingletonClass (volume : Measure (β → GaugeGroup.LieSpace hG)) :=
      Measure.IsAddHaarMeasure.nullSingletonClass _
    exact absurd (measure_mono_null hsub (measure_singleton _)) h

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace HistoryTests

variable {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk}

variable (H ℓ hLR Ω) in
/-- **The frontier of the set `𝒲` of a step lies in the level sets of the plaquettes of the new
layer** (Core, the proof of `thm:step-identity`, `def:regular-data`): a field `W` on `𝖼(Ω_{n+1})`
on the frontier of `𝒲` (`stepRegularSet`) has a plaquette of the data of the layer `n + 1`, with its
corners in the support `W_s`, whose deviation equals `ε' = 2 L² (1 + κ_s) ε̂` (`newDataConstant`).
The data on the plaquettes of the layer `n + 1` are continuous in `W`: they read `W` and the
averages of the fixed field `V^{out}_n`.  Those of the layers below do not depend on `W`, and the
layers above `n + 1` have no plaquettes (`Label.stepSeq_Ω_add_two`). -/
theorem frontier_stepRegularSet_subset (Ws : Finset (Site C.size)) (V : Data G C.toScales)
    (ε : ℝ) (Vo : GField G (C.cellNum n)) :
    frontier (H.stepRegularSet ℓ hLR Ω Ws V ε Vo) ⊆
      regularDataLevelSet H.cubeTest.hr (ℓ.stepSeq hLR Ω) Ws
        (fun w ↦ H.stepNewData ℓ hLR Ω V w Vo) {n + 1} (H.newDataConstant ε) := by
  refine frontier_setOf_isRegularData_subset ?_ ?_ _
  · rintro j rfl hj -
    refine continuous_pi fun μ ↦ continuous_pi fun y ↦ ?_
    simp only [dataPlaqField]
    split_ifs
    · exact (continuous_apply y).comp ((continuous_apply μ).comp
        ((continuous_apply (n + 1)).comp (continuous_stepNewData H ℓ hLR Ω V Vo)))
    · simp only [stepNewData, Data.withStep_self]
      exact continuous_const
  · rintro j hj hjk ⟨p, hp⟩ w w'
    rcases lt_or_gt_of_ne (show j ≠ n + 1 from hj) with hjn | hjn
    · funext μ y
      exact dataPlaqField_apply_congr (b := (μ, y)) hjk
        (fun i hi ↦ by simp only [stepNewData, Data.withStep_of_ne_succ (show i ≠ n + 1 by omega)])
        (by simp only [stepNewData, Data.withStep_of_ne_succ (show j ≠ n + 1 by omega)])
    · obtain ⟨x, -, hx⟩ := ((ℓ.stepSeq hLR Ω).mem_layerPlaquettes.1 hp).2.1
      exact absurd ((ℓ.stepSeq hLR Ω).Ω_anti hjn hx)
        (by rw [Label.stepSeq_Ω_add_two]; exact Finset.notMem_empty x)

end HistoryTests

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k}

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **`ε' > 0`** (Core, `lem:old-tests`: `ε̂ ≥ ε_n > 0`): the constant
`ε' = 2 L² (1 + κ_s) ε̂` of the regularity of the new data of a step is positive, given a region of
the step: the setting has the hypotheses of `lem:old-tests` at every choice of the step
(`oldTestsParams`), and the region gives one. -/
theorem newDataConstant_pos (Ω : ℓ.newRegions hk) : 0 < H.newDataConstant T.ε :=
  H.newDataConstant_pos (by linarith [T.hyp.numbers.κs_pos])
    ((T.oldTestsParams (.ofCascade Ω ∅ univ)).pos T.hyp.numbers)

/-- **At `Ω_{n+1} = 𝕋` a block field with no plaquette at the level `ε'` is off the frontier of
`𝒲`** (Core, the proof of `thm:step-identity`, `def:regular-data`): the plaquettes of the data of
the layer `n + 1` are those of the block field (`dataPlaqField_stepNewData_univ`), so that the
level sets of `frontier_stepRegularSet_subset` are those of the plaquettes of the block field. -/
theorem restrict_notMem_frontier_regularSet_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {V : GField G (C.cellNum (n + 1))}
    (hV : ∀ p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4, p.2.1 < p.2.2 →
      (plaqDev V p : ℝ) ≠ H.newDataConstant T.ε)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse V ∉ frontier (T.regularSet Ω Vout) := by
  intro h
  obtain ⟨j, hj, hjk, p, hp, -, heq⟩ := H.frontier_stepRegularSet_subset ℓ T.hLR Ω _ _ _ _ h
  obtain rfl : j = n + 1 := hj
  rw [dataPlaqField_stepNewData_univ hΩ] at heq
  exact hV p ((DomainSeq.mem_layerPlaquettes _).1 hp).1 heq

/-- **At `Ω_{n+1} = 𝕋` a block field with no plaquette at the level `ε'` lies in the region which
the fluctuations reach** (Core, `thm:step-identity`, `lem:step-term`; [WL] `sec:reference-gas`;
`fibreReach`), once the fibres of the fields of `𝒲` land in the region `U` for almost every
fluctuation: the block field is off the frontier of `𝒲`
(`restrict_notMem_frontier_regularSet_univ`), so either off its closure or in its interior. -/
theorem mem_fibreReach_of_plaqDev_ne {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {U : Set (GField G (C.cellNum n))}
    {V : GField G (C.cellNum (n + 1))}
    (hV : ∀ p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4, p.2.1 < p.2.2 →
      (plaqDev V p : ℝ) ≠ H.newDataConstant T.ε)
    (hU : ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier), ∀ w ∈ T.regularSet Ω Vout,
      ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
        H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) ∈ U) :
    V ∈ T.fibreReach Ω U := by
  refine (T.mem_fibreReach_univ_iff hΩ).2 fun Vout ↦ ?_
  by_cases hc : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse V ∈
    closure (T.regularSet Ω Vout)
  · have hi : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse V ∈
        interior (T.regularSet Ω Vout) := by
      by_contra hi
      exact T.restrict_notMem_frontier_regularSet_univ hΩ hV Vout ⟨hc, hi⟩
    exact .inr ⟨hi, hU Vout _ (interior_subset hi)⟩
  · exact .inl hc

/-- **The deviations of the plaquettes of the field `V_n(A; W)` are real-analytic on the domain
of the fluctuations** (Core, `thm:step-identity`, `thm:fluctuation-coordinates`): for `W ∈ 𝒲`,
`A ↦ |V_n(A; W)(∂p) - 1|²` is real-analytic at every fluctuation with
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, the fibre being in the coordinate setting at that radius
(`isStepCoordinatePoint_stepRadius`, `IsStepCoordinatePoint.analyticAt_sq_plaqDev_stepField`). -/
theorem analyticOnNhd_sq_plaqDev_stepField {Ω : ℓ.newRegions hk}
    (Vout : ℓ.stepOutBonds Ω → G.carrier) {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) (p : Site (C.cellNum n) × Fin 4 × Fin 4) :
    AnalyticOnNhd ℝ (fun A ↦
      (plaqDev (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) p : ℝ) ^ 2)
      (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) := fun _ hA ↦
  (T.isStepCoordinatePoint_stepRadius hw).analyticAt_sq_plaqDev_stepField
    (T.norm_lieForm_stepScaledFluct_le Ω hA) p

/-- **The plaquette of the field `V_n(A; W)` does not sit at a fixed level on the whole domain**
(Core, `thm:step-identity`, `thm:fluctuation-coordinates`; [WL] `sec:reference-gas`): at
`Ω_{n+1} = 𝕋`, for every field `V^{out}_n`, every field `W` of `𝒲`, every positive plaquette `p`
of `T^{(n)}` and every level `c > 0`, if the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of the fluctuations
is not a null set, some fluctuation of it has `|V_n(A; W)(∂p) - 1| ≠ c`.

This is the non-constancy which the analytic argument of `ae_plaqDev_stepField_ne` needs, in the
weakest form it uses; the sources do not state it (see `ae_plaqDev_stepField_ne`).  The fluctuation
is found arbitrarily near `A = 0`, a point with a neighbourhood in the domain
(`fluctDomain_mem_nhds_zero_of_volume_ne_zero`), by a move on one bond of `𝖻^*(𝕋)`
(`IsCoordinateSetting.frequently_plaqDev_glue_fluctCoord_ne`).  If `p` has no central bond, one of
its own bonds is moved.  If it has the central bond of a bond `c` of `T^{(n+1)}`, it has no other
one, and the bond which is moved is off `p`: it crosses from the one block of `c` to the other
beside the central bond, and among the bonds of `p` moves the central one only, by an open map near
`0`.  In both cases the value at one bond of `p` runs through a neighbourhood in `G`, the three
others are fixed, and `|h M - 1| = c` near one `h ∈ G` would give the same on the connected group
`G`, against the value `0` at `h = M⁻¹`; this includes the trivial group. -/
theorem exists_plaqDev_stepField_ne [ConnectedSpace G.carrier] {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2)
    (hD : volume (fluctDomain H.cubeTest.hG (β := ℓ.regionUnitBonds Ω) T.g (H.stepRadius O n)) ≠
      0) {c : ℝ} (hc : 0 < c) :
    ∃ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
      (plaqDev (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) p : ℝ) ≠
        c := by
  have e := C.L_mul_cellNum_succ (j := n) (by omega)
  have hg := T.hyp.g_pos
  obtain ⟨x, μ, ν⟩ := p
  have hfine (b : Fin 4 × Site (C.L * C.cellNum (n + 1))) :
      b ∈ (ℓ.stepCoordinateSets T.hLR Ω).fine := by
    obtain ⟨b, rfl⟩ := (C.unitBond n hk).surjective b
    refine (ℓ.unitBond_mem_fine_stepCoordinateSets_iff T.hLR Ω).2 (CubeSystem.mem_stepBonds.2 ?_)
    rw [hΩ, CubeGrid.unionSites_univ]
    exact .inl (mem_univ _)
  have hstar (b : ℓ.regionUnitBonds Ω) : b.1 ∈ (ℓ.stepCoordinateSets T.hLR Ω).starBonds :=
    (ℓ.starBonds_stepCoordinateSets T.hLR Ω).symm ▸ b.2
  -- the fluctuation `A = g⁻¹ B̃` of the variable `B̃` of the coordinates
  have hcont : Tendsto (fun (B : (ℓ.stepCoordinateSets T.hLR Ω).starBonds →
      GaugeGroup.LieSpace H.cubeTest.hG) (b : ℓ.regionUnitBonds Ω) ↦ T.g⁻¹ • B ⟨b.1, hstar b⟩)
      (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (funext fun _ ↦ smul_zero _)
  obtain ⟨B, hB, hBD⟩ := (((T.isStepCoordinatePoint_stepRadius
    hw).isCoordinateSetting.frequently_plaqDev_glue_fluctCoord_ne (hG := H.cubeTest.hG)
      H.cubeTest.hr C.odd_L C.three_le_L (C.three_le_cellNum_succ hk)
      ((T.outField Ω Vout).cast e.symm) hp.ne (x := x.cast e.symm) (fun _ ↦ hfine _)
      (fun _ _ _ _ _ ↦ hfine _) hc.ne').and_eventually (hcont.eventually
        (fluctDomain_mem_nhds_zero_of_volume_ne_zero hg hD))).exists
  refine ⟨_, hBD, ne_of_eq_of_ne ?_ hB⟩
  have hBe : H.stepScaledFluct ℓ T.hLR Ω T.g
      (fun b : ℓ.regionUnitBonds Ω ↦ T.g⁻¹ • B ⟨b.1, hstar b⟩) = B :=
    funext fun b ↦ smul_inv_smul₀ hg.ne' (B b)
  rw [stepField, hBe, ← plaqDev_cast_apply_cast e]
  simp

/-- **A level set of a plaquette of the field `V_n(A; W)` is a null set of fluctuations** (Core,
`thm:step-identity`, `thm:fluctuation-coordinates`; [WL] `sec:reference-gas`): at
`Ω_{n+1} = 𝕋`, for every field `V^{out}_n`, every field `W` of `𝒲`, every positive plaquette `p` of
`T^{(n)}` and every level `c > 0`, almost every fluctuation `A` of the domain
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` has `|V_n(A; W)(∂p) - 1| ≠ c`.

This is a requirement of the Lean form of the value at the trivial field, not a statement
of the sources: [WL] `sec:reference-gas` asserts that the trivial field lies "in the support of all
its test functions, so that the identities of Section `sec:inductive-class` hold there", and the
Lean carries the continuity of the term of the trivial term on the region of the block fields whose
fibres meet the frontiers of the sets `𝒲` of the earlier steps in null sets
(`ParameterConstants.TubeSetting.topReach`); this statement is what the source's assertion needs
there.

The proof is analytic.  `A ↦ |V_n(A; W)(∂p) - 1|²` is real-analytic at every point of the domain
(`analyticOnNhd_sq_plaqDev_stepField`: the fixed point `D̃_W` of the coordinates is analytic by
the analytic implicit function theorem), the domain is convex (`convex_fluctDomain`), and the
function does not take the value `c²` everywhere on it unless the domain is a null set
(`exists_plaqDev_stepField_ne`, which asks the group to be connected, as in the source: [WL] `G`
compact, connected and simple).  The level set is then a null set: the zero set of a real-analytic
function on a preconnected set which does not vanish identically there is null
(`AnalyticOnNhd.ae_restrict_ne`). -/
theorem ae_plaqDev_stepField_ne [ConnectedSpace G.carrier] {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
      (plaqDev (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) p : ℝ) ≠
        c := by
  by_cases hD :
      volume (fluctDomain H.cubeTest.hG (β := ℓ.regionUnitBonds Ω) T.g (H.stepRadius O n)) = 0
  · simp [Measure.restrict_eq_zero.2 hD]
  obtain ⟨A₀, hA₀, hc₀⟩ := T.exists_plaqDev_stepField_ne hΩ Vout hw hp hD hc
  have hsq {x : ℝ} (hx : 0 ≤ x) : x ^ 2 = c ^ 2 ↔ x = c :=
    pow_left_inj₀ hx hc.le two_ne_zero
  filter_upwards [(T.analyticOnNhd_sq_plaqDev_stepField Vout hw p).ae_restrict_ne
    (convex_fluctDomain T.hyp.g_pos.le _).isPreconnected hA₀
    (mt (hsq (NNReal.coe_nonneg _)).1 hc₀) (measurableSet_fluctDomain _ _).nullMeasurableSet]
    with A hA
  exact mt (hsq (NNReal.coe_nonneg _)).2 hA

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
