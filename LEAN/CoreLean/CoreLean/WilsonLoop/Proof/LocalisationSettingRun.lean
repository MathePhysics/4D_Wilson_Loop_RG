module

public import CoreLean.WilsonLoop.Core.NewDataConstant
import CoreLean.WilsonLoop.Core.StepLocalisationZero
public import CoreLean.WilsonLoop.Proof.BackgroundAverages
public import CoreLean.WilsonLoop.Proof.BackgroundHistory
public import CoreLean.WilsonLoop.Proof.CommonTopStep
import CoreLean.WilsonLoop.Proof.SmallFieldTermRun
import CoreLean.WilsonLoop.Proof.TermDataRuns
public import CoreLean.WilsonLoop.Proof.TestedOperationNumbers
public import CoreLean.WilsonLoop.Proof.WordProductionNumbers

/-!
# The localisation setting and the background at a step of the run

The expansion of the words of a step ([WL] `sec:localisation-expansion`, `lem:word-expansion`) is
stated for a step in the localisation setting (`BoundaryChangeStep.IsLocalisationSetting`), and its
production neighbourhoods for a step whose background is that of a field of the next density.  This
file proves both for the steps which a run makes from its terms without large-field regions.

## Main statements

* `HistoryTests.StepIdentitySetting.isLocalisationSetting_fibreStep`: the localisation setting at
  a fibre of Core `thm:step-identity` on the torus, for a small constant `ε'` of the new data.
* `HistoryTests.StepIdentitySetting.exists_isLocalisationField_fibreStep_zero`: at the order `0` the
  field of the localisation expansion exists at every fibre, for every region `Ω₁`.
* `PreCouplingConstants.eventually_isLocalisationSetting_fibreStep`: for small `γ` it holds at all
  such fibres of the tests of a run with `ε̂ ≤ max {ε_n, δ̄_n}`.
* `PreCouplingConstants.eventually_isLocalisationSetting_stepData`: in particular for the step data
  of the construction, at the order `0` for the region `Ω₁ = 𝕋`.
* `CoreTerm.background_fieldStep_eq`: the background of the step is that of the new label at the new
  data.
* `ParameterConstants.ChainRunSetting.exists_background_fieldStep_eq`: every field of the support of
  a term of `ϱ^h_{n+1}` which, with its term of origin, is without large-field regions has the
  background of a fibre of the step from the term of origin, with the same block field.
* `RunData.HasPreCouplingNumbers.forall_fibreStep`: a property of the steps in the localisation
  setting passes from the numbers chosen before `γ` to those of the run.
* `PreCouplingConstants.exists_eventually_mapsToProductionNbhds_stepData`: the production
  neighbourhoods at the steps of the run, where the setting and the background are those above.

## Implementation notes

At the order `0` the data `V₀` are regular on `Ω₁^∼` only (Core `lem:old-tests`(i)), while
`BoundaryChangeStep.IsLocalisationSetting` asks for data regular on the torus, so the setting is
stated for `Ω₁ = 𝕋`.  What [WL] uses at the order `0` is the field of the expansion itself ("The
step from order zero").  It needs the data on `Ω₁^∼` only, so
`StepIdentitySetting.exists_isLocalisationField_fibreStep_zero` gives it for every region `Ω₁`, at
any coupling.  The step to a term without large-field regions has the region `𝕋` at every order.

The constants `D` and `c` of the setting are numbers fixed before `γ`, and the numbers `K` of Core
`thm:minimiser` are free, since those of the run are only equal to the given ones as a pair with the
log radius (`RunData.HasPreCouplingNumbers`).

## References

* [WL] `sec:localisation-expansion`, `prop:step-identity`, `lem:word-expansion`, `eq:carried-step`,
  `app:constants`.
* Core `def:step-setting`, `thm:step-identity`, `lem:old-tests`, `lem:step-term`, `def:block-size`,
  `def:r-operation`.
-/

public section

open Finset Filter

open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-! ### The setting at a fibre -/

/-- **The support of a step from a label without large-field regions is the torus** (Core
`lem:step-term`): at the orders `n ≥ 1` it is `W⁺`, and at the order `0` it is `Ω₁^∼`, so that the
region `Ω₁` must be the torus. -/
theorem Label.stepSupport_eq_univ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    (hℓ : ℓ.NoLargeFields) (Ω : ℓ.newRegions hk)
    (hΩ : n = 0 → (Ω : Finset (C.r (n + 1) hk).Idx) = univ) : ℓ.stepSupport Ω = univ := by
  rcases Nat.eq_zero_or_pos n with h | h
  · refine univ_subset_iff.1 fun x _ ↦ ℓ.unionSites_enlarge_subset_stepSupport Ω ?_
    rw [hΩ h, univ_subset_iff.1 (Cubes.subset_enlarge univ), CubeGrid.unionSites_univ]
    exact mem_univ x
  · rw [ℓ.stepSupport_of_one_le h, hℓ.supportPlus_eq_univ]

/-- **The localisation setting at a fibre of a step** ([WL] `sec:localisation-expansion`; Core
`def:step-setting`, `thm:step-identity`): the label is without large-field regions, the support of
the step is the torus, and the block field lies in `𝒲`.  The block size is assumed at least
`M_*(κ₁)` (Core `def:block-size`), and the constant `ε' = 2L²(1 + κ_s)ε̂` of the new data small. -/
theorem HistoryTests.StepIdentitySetting.isLocalisationSetting_fibreStep {C : CubeSystem}
    {H : HistoryTests C G} {O : OldTestsConstants} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
    (hℓ : ℓ.NoLargeFields) {σ : ℓ.StepChoice hk} (hW : (T.W σ.region).sites = univ)
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier} (hw : w ∈ T.regularSet σ.region Vout)
    {D : RetainedSmallField.BlockSizeData} {c κ₁ : ℝ} (hκ₁ : 1 ≤ κ₁) (hD : D.IsBlockSize κ₁ C.M)
    (hM : (C.M : ℝ) * H.newDataConstant T.ε ≤ c)
    (hc : H.newDataConstant T.ε ≤ c * Real.exp (-(112 * κ₁))) :
    (T.fibreStep σ w Vout).IsLocalisationSetting K hr hG eMc D c κ₁ (H.newDataConstant T.ε) where
  minimiserSetting := T.minimiserSetting
  usesMeanTransports := T.usesMeanTransports
  κs_nonneg := T.hyp.numbers.κs_pos.le
  noLargeFields := hℓ
  isStepSetting := by
    have h0 := (T.oldTestsNewRegular_fibreField σ hw).isRegularData
    have hmo := (T.minimiserSetting.minimalOrbit_cubeTest (T.support σ)).1
    rw [support_sites, hW] at h0 hmo
    exact
      { twentySeven_le_R := le_rfl
        blockSize_le := Nat.pow_le_pow_right C.L_pos
          (by have := T.minimiserSetting.eMc_add_two_le; omega)
        Ω_eq_empty := (ℓ.step σ T.hLR).Ω_of_lt _ (by omega)
        minimalOrbit := hmo
        four_mul_le := by
          refine (T.isOldTestsConstants.isC₈Choice.four_mul_B₃_mul_newDataConstant_le
            T.minimiserSetting.L_eq T.hyp.numbers (T.oldTestsParams σ)).trans_eq ?_
          rw [T.minimiserSetting.cubeTest_eq]; rfl
        isRegularData := h0 }
  one_le_κ₁ := hκ₁
  isBlockSize := hD
  M_mul_le := hM
  le_mul_exp := hc

/-- **`ε' ≤ a^v_1` in the setting of Core `thm:step-identity`**
(`MinimiserConstants.IsC₈Choice.newDataConstant_le_a₁v`): the constant of the regularity of the new
data is at most the number `a^v_1` of the tests. -/
theorem HistoryTests.StepIdentitySetting.newDataConstant_le_a₁v {C : CubeSystem}
    {H : HistoryTests C G} {O : OldTestsConstants} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) :
    H.newDataConstant T.ε ≤ H.cubeTest.a₁v :=
  (T.isOldTestsConstants.isC₈Choice.newDataConstant_le_a₁v T.minimiserSetting.L_eq
    T.hyp.numbers (T.oldTestsParams default)).trans_eq T.minimiserSetting.a₁v_eq.symm

/-- **The field of the localisation expansion at a fibre of a step of order zero**, for every region
`Ω₁` of the step ([WL] `sec:localisation-expansion`, "The step from order zero"; Core
`lem:old-tests`(i)): the label is without large-field regions and the block field lies in `𝒲`, so
that `V₀` is regular on the support `Ω₁^∼` of the step.  The radii `ε > 0` and `εᵣ` are free, and
the constant `C_𝐇` is at least `2e^{κ₁}`. -/
theorem HistoryTests.StepIdentitySetting.exists_isLocalisationField_fibreStep_zero {C : CubeSystem}
    {H : HistoryTests C G} {O : OldTestsConstants} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {ℓ : Label C 0} {hk : 0 < C.k}
    (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) (hℓ : ℓ.NoLargeFields) {σ : ℓ.StepChoice hk}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier} (hw : w ∈ T.regularSet σ.region Vout)
    {κ₁ ε εᵣ CH : ℝ} (hκ₁ : 1 ≤ κ₁) (hε : 0 < ε) (hCH : 2 * Real.exp κ₁ ≤ CH) :
    ∃ F, (T.fibreStep σ w Vout).IsLocalisationField (Real.exp κ₁) ε εᵣ CH F :=
  BoundaryChangeStep.exists_isLocalisationField_zero_of_isRegularData T.minimiserSetting hℓ
    T.newDataConstant_le_a₁v (T.oldTestsNewRegular_fibreField σ hw).isRegularData hκ₁ hε hCH

/-! ### The setting for small `γ` -/

namespace PreCouplingConstants

/-- **The localisation setting holds at the steps of a run for small `γ`** ([WL]
`sec:localisation-expansion`, `app:constants`), uniformly in the tube, the order and the step.  The
rate `κ₁`, the block size `M = L^m` and the numbers `D`, `c` of the setting are fixed before `γ`;
the constant of the new data is at most `2L²(1 + κ_s) max {ε_n, δ̄_n}`, which tends to zero. -/
theorem eventually_isLocalisationSetting_fibreStep (C : PreCouplingConstants L)
    {D : RetainedSmallField.BlockSizeData} {c κ₁ : ℝ} (hc : 0 < c) (hκ₁ : 1 ≤ κ₁)
    (hD : D.IsBlockSize κ₁ (L ^ C.m)) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G, S.IsRunData 𝔇 →
      ∀ {r : ℝ} {K : MinimiserConstants G r S.cubeSystem.L} {hr : G.IsLogRadius r}
        {hG : G.LieInput} {O : OldTestsConstants} {eMc n : ℕ} {ℓ : Label S.cubeSystem n}
        {hk : n < S.cubeSystem.k}
        (T : 𝔇.c.historyTests.StepIdentitySetting O K hr hG eMc ℓ hk),
        T.ε ≤ max (𝔇.c.ε n).toReal (𝔇.δ n) → ℓ.NoLargeFields →
        ∀ {σ : ℓ.StepChoice hk}, (T.W σ.region).sites = univ →
        ∀ {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
          {Vout : ℓ.stepOutBonds σ.region → G.carrier}, w ∈ T.regularSet σ.region Vout →
        (T.fibreStep σ w Vout).IsLocalisationSetting K hr hG eMc D c κ₁
          (𝔇.c.historyTests.newDataConstant T.ε) := by
  have hL : (0 : ℝ) < (L : ℝ) ^ C.m := pow_pos (by exact_mod_cast C.odd_L.pos) _
  have hF : 0 ≤ 2 * (L : ℝ) ^ 2 * (1 + C.κs) := by
    have := C.κs_pos
    positivity
  have hη : 0 < min (c / (L : ℝ) ^ C.m) (c * Real.exp (-(112 * κ₁))) :=
    lt_min (by positivity) (by positivity)
  have hlim : ∀ᶠ x in 𝓝 (0 : ℝ), 2 * (L : ℝ) ^ 2 * (1 + C.κs) * x <
      min (c / (L : ℝ) ^ C.m) (c * Real.exp (-(112 * κ₁))) :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by simpa using hη))
  filter_upwards [(ParameterConstants.TubeSetting.eventually_couplingThreshold_ref C.A₀ C.p₀
    hlim).atConstants C, C.eventually_cascadeThreshold_ref hlim]
    with γ h1 h2 hγ S 𝔇 hR r K hr hG O eMc n ℓ hk T hε hℓ σ hW w Vout hw
  have hκ : 𝔇.c.historyTests.newDataConstant T.ε = 2 * (L : ℝ) ^ 2 * (1 + C.κs) * T.ε := by
    rw [HistoryTests.newDataConstant]
    change 2 * (L : ℝ) ^ 2 * (1 + 𝔇.c.κs) * T.ε = _
    rw [hR.κs_eq]
    rfl
  have hb : 𝔇.c.historyTests.newDataConstant T.ε <
      min (c / (L : ℝ) ^ C.m) (c * Real.exp (-(112 * κ₁))) := by
    rw [hκ]
    refine (mul_le_mul_of_nonneg_left hε hF).trans_lt ?_
    rcases max_choice (𝔇.c.ε n).toReal (𝔇.δ n) with h | h <;> rw [h]
    · rw [hR.ε_eq, ENNReal.toReal_ofReal
        (S.couplingThreshold_ref_pos (C.toParameterConstants γ hγ).A₀_pos _ n).le]
      exact h1 hγ S n
    · rw [hR.δ_eq]
      exact h2 hγ S n
  refine T.isLocalisationSetting_fibreStep hℓ hW hw hκ₁ hD ?_ (hb.le.trans (min_le_right _ _))
  have := hb.le.trans (min_le_left _ _)
  rw [le_div_iff₀ hL] at this
  rw [mul_comm]
  exact_mod_cast this

/-- **The localisation setting at the step data of the construction for small `γ`** ([WL]
`sec:localisation-expansion`, `prop:step-identity`, `def:construction`): at every fibre of the step
from a term without large-field regions at which the block field lies in `𝒲`.  At the order `0` the
region `Ω₁` must be the torus, since `V₀` is regular on `Ω₁^∼` only. -/
theorem eventually_isLocalisationSetting_stepData (C : PreCouplingConstants L)
    {D : RetainedSmallField.BlockSizeData} {c κ₁ : ℝ} (hc : 0 < c) (hκ₁ : 1 ≤ κ₁)
    (hD : D.IsBlockSize κ₁ (L ^ C.m)) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G, S.IsRunData 𝔇 →
      ∀ {n : ℕ} {ϱ : Density S.cubeSystem G n} {hk : n < S.cubeSystem.k} {σ : ϱ.StepData 𝔇.c hk}
        {form : ∀ i, (ϱ.term i).ComponentForm}, σ.IsConstruction 𝔇.δ form →
      ∀ i, (ϱ.term i).label.NoLargeFields → ∀ (φ : (σ.componentForm i).Fields)
        {τ : (ϱ.term i).label.StepChoice hk},
        (n = 0 → (τ.region : Finset (S.cubeSystem.r (n + 1) hk).Idx) = univ) →
      ∀ {w : ((ϱ.term i).label.stepCoordinateSets (σ.setting i).hLR τ.region).coarse → G.carrier}
        {Vout : (ϱ.term i).label.stepOutBonds τ.region → G.carrier},
        w ∈ ((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).regularSet τ.region Vout →
        (((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
          φ).fibreStep τ w Vout).IsLocalisationSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc D c κ₁
            (𝔇.c.historyTests.newDataConstant (σ.setting i).ε) := by
  filter_upwards [C.eventually_isLocalisationSetting_fibreStep (G := G) hc hκ₁ hD]
    with γ h hγ S 𝔇 hR n ϱ hk σ form hσ i hi φ τ hτ w Vout hw
  exact h hγ S 𝔇 hR ((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i) φ)
    (hσ.ε_eq i).le hi ((hσ.support_eq i _).trans (Label.stepSupport_eq_univ hi _ hτ)) hw

end PreCouplingConstants

/-! ### The background of the step -/

/-- **The background of a step is that of the new label at the new data** (Core `def:density`(i) at
the order `n + 1`, `lem:support`, `thm:step-identity`; [WL] `prop:step-identity`), where the block
field lies in `𝒲` and the support of the step contains the set `W⁺` of the new label: both minimise
the action for the same data.  This is `CoreTerm.backgroundField_stepTermData` reversed, with its
hypothesis `ε' ≤ a^v_1` proved from the constants of the tests. -/
theorem CoreTerm.background_fieldStep_eq {C : CubeSystem} {n : ℕ}
    {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {O : OldTestsConstants}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
    {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
    {Λ : Finset (C.r (n + 1) hk).Idx} (hT : T.HasReferenceFamilies)
    (hW : (stepLabel T Ω R Λ).supportPlus ⊆ (T.W Ω).sites) {y : t.stepTermField c f T Ω R Λ}
    (hy : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y)) :
    (fieldStep hT y).background =
      (stepLabel T Ω R Λ).backgroundField c.cubeTest c.historyTests.𝔱
        (t.stepTermData c f T Ω R Λ y) :=
  (backgroundField_stepTermData (hT := hT) hW T.newDataConstant_le_a₁v hy).symm

/-- **The fields of a flat fresh term at a block field of the support** (Core `def:r-operation`;
[WL] `eq:carried-step`): if the fresh term of a term of `𝐑 F T ϱ` is without large-field regions,
every field of the support of the term has the block field of a field of the support of the fresh
term, as the operation treats no component. -/
theorem RunData.HasFlatFreshTerm.exists_integrand_fresh_ne_zero {C : CubeSystem} {𝔇 : RunData C G}
    {n : ℕ} {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {a : ℝ} {p : (𝔇.next f hk 𝔥 a).Index} (hp : 𝔇.HasFlatFreshTerm p)
    {x : ((𝔇.next f hk 𝔥 a).term p).Field} (hx : ((𝔇.next f hk 𝔥 a).term p).integrand x ≠ 0) :
    ∃ y, ((𝔇.fresh f hk a).term p.1.1).toBlock y = ((𝔇.next f hk 𝔥 a).term p).toBlock x ∧
      ((𝔇.fresh f hk a).term p.1.1).integrand y ≠ 0 := by
  have hi := Label.noLargeFields_iff_eq_top.1 hp
  have hf : Nonempty ((𝔇.next f hk 𝔥 a).term p).ComponentForm := ⟨𝔇.nextForm f hk 𝔥 a p⟩
  have he := Density.integrand_rCoreMeanOn_blockEquiv_symm (𝔇.nextData f hk 𝔥 a)
    (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱
    (i := p.1) hi
    (Label.eq_empty_of_subset_smallOldComponents_of_eq_top (Density.markedOldComponents_subset _)
      hi)
    p.2.1 p.2.2 hf (((𝔇.next f hk 𝔥 a).term p).toBlock x)
  refine ⟨_, DensityTerm.toBlock_blockEquiv_symm (Label.Z_eq_empty_of_eq_top hi)
    ⟨𝔇.freshForm f hk a p.1.1⟩ _, left_ne_zero_of_mul (he.symm.trans_ne ?_)⟩
  exact (congrArg _ ((DensityTerm.blockEquiv_symm_eq_iff _ hf).2 rfl)).trans_ne hx

/-- **The fields of the support of a flat term of `F T ϱ` are fields of the step of `(𝕋, ∅, 𝕋)` with
the block field in `𝒲`** (Core `lem:step-term`, `def:step-regions`(vi)), for a term carried by its
history set. -/
theorem Density.exists_stepTermField_mem_regularSet {C : CubeSystem} {c : DensityConstants C G}
    {n : ℕ} {ϱ : Density C G n} {hk : n < C.k} {o : Option (ϱ.StepData c hk)} {σ : ϱ.StepData c hk}
    (hσ : σ ∈ o) {a : ℝ} {j : (ϱ.stepOpt o).Index}
    (hj : ((ϱ.stepOpt o).term j).label.NoLargeFields)
    (hs : (((ϱ.stepOpt o).mulFactor a).term j).HasHistorySupport c)
    {y : (((ϱ.stepOpt o).mulFactor a).term j).Field}
    (hy : (((ϱ.stepOpt o).mulFactor a).term j).integrand y ≠ 0) :
    ∃ y' : (ϱ.term (stepOptParent j)).stepTermField c (σ.componentForm _) (σ.setting _)
        (Label.univRegion (noLargeFields_stepOptParent j hj)) ∅ univ,
      (ϱ.term (stepOptParent j)).stepTermToBlock c _ _ _ _ _ y' =
        (((ϱ.stepOpt o).mulFactor a).term j).toBlock y ∧
      CoreTerm.stepTermW y' ∈ ((σ.setting _).componentFibre (σ.hasReferenceFamilies _)
        (σ.componentForm _) (CoreTerm.stepTermFibre y')).regularSet _
          (CoreTerm.stepTermVout y') := by
  obtain rfl : o = some σ := hσ
  obtain ⟨i, q⟩ := j
  have hi : (ϱ.term i).label.NoLargeFields :=
    noLargeFields_stepOptParent (σ := some σ) ⟨i, q⟩ hj
  obtain rfl := (Label.newΛ_eq_univ_iff hi).1
    ((label_term_step_eq_top_iff ϱ σ i q).1 (Label.noLargeFields_iff_eq_top.1 hj)).2
  exact ⟨y, rfl, CoreTerm.stepTermHistory_subset_stepTermRegular
    (hT := σ.hasReferenceFamilies i) (hs y hy).1⟩

/-- **The background of a field of a flat term is that of the step which makes it** ([WL]
`prop:step-identity`, `eq:carried-step`; Core `thm:step-identity`, `lem:step-term`).  Let a term of
`ϱ^h_{n+1}` and its term of origin in `ϱ^h_n` be without large-field regions.  Every field of the
support of the new term has the block field of a field `y` of the step of `(𝕋, ∅, 𝕋)` from the term
of origin, with the step data of the run.  The block field of `y` lies in `𝒲`, and the background
of the step at `y` is that of the new term. -/
theorem ParameterConstants.ChainRunSetting.exists_background_fieldStep_eq
    {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} (Z : PC.ChainRunSetting G P eMc O Hc) {n : ℕ}
    (hn : n + 1 ≤ Z.k) {p : (Z.density (n + 1) hn).Index}
    (hp : ((Z.density (n + 1) hn).term p).label.NoLargeFields)
    (hi : ((Z.density n (Nat.le_of_succ_le hn)).term (Z.parent hn p)).label.NoLargeFields)
    {x : ((Z.density (n + 1) hn).term p).Field}
    (hx : ((Z.density (n + 1) hn).term p).integrand x ≠ 0)
    {σ : (Z.density n (Nat.le_of_succ_le hn)).StepData Z.runData.c hn}
    (hσ : σ ∈ Z.runData.stepData
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn)) hn) :
    ∃ y : ((Z.density n (Nat.le_of_succ_le hn)).term (Z.parent hn p)).stepTermField Z.runData.c
        (σ.componentForm _) (σ.setting _) (Label.univRegion hi) ∅ univ,
      ((Z.density n (Nat.le_of_succ_le hn)).term (Z.parent hn p)).stepTermToBlock Z.runData.c
          _ _ _ _ _ y = ((Z.density (n + 1) hn).term p).toBlock x ∧
      CoreTerm.stepTermW y ∈ ((σ.setting _).componentFibre (σ.hasReferenceFamilies _)
        (σ.componentForm _) (CoreTerm.stepTermFibre y)).regularSet _ (CoreTerm.stepTermVout y) ∧
      (CoreTerm.fieldStep (σ.hasReferenceFamilies _) y).background =
        ((Z.density (n + 1) hn).term p).backgroundField x := by
  have hf : Z.HasFlatFreshTerm hn p := (Z.runData.hasFlatFreshTerm_iff p hp).2 hi
  obtain ⟨y₀, hy₀, hne⟩ := hf.exists_integrand_fresh_ne_zero hx
  obtain ⟨y, hy, hw⟩ := Density.exists_stepTermField_mem_regularSet hσ hf
    (Z.setting.hasHistorySupport_fresh_historyDensity Z.runData Z.run.β Z.run.x Z.isRunData
      Z.isOperationNumbers Z.isHistory hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_lt hn)) _) hne
  refine ⟨y, hy.trans hy₀, hw, ?_⟩
  have hℓ : (CoreTerm.stepLabel (σ.setting (Z.parent hn p)) (Label.univRegion hi) ∅
      univ).NoLargeFields := hi.step_univ (σ.setting (Z.parent hn p)).hLR
  refine (CoreTerm.background_fieldStep_eq (σ.hasReferenceFamilies _) ?_ hw).trans ?_
  · exact (subset_univ _).trans
      ((σ.setting (Z.parent hn p)).W_sites_eq_univ (Label.coe_univRegion hi)).superset
  let z : Z.TermField := ⟨n + 1, hn, n.succ_pos, p, x, hx⟩
  refine ((hℓ.backgroundField_eq hp _ _ _).trans (Label.backgroundField_congr_of_univ _ _
    (hp.eqOnLayers ?_))).trans z.backgroundField_eq.symm
  exact Data.withStep_succ.trans ((hy.trans hy₀).trans z.toTestedField.data_self.symm)

/-! ### The numbers of the run -/

/-- **A property of the steps in the localisation setting passes to the numbers of the run**: if the
run data have the numbers `K`, `M_c`, `O` chosen before `γ`, a property proved for the fibres of
Core `thm:step-identity` with these numbers holds for the fibres with the numbers of the run.  The
property may read the coupling of the setting and the step. -/
theorem RunData.HasPreCouplingNumbers.forall_fibreStep {C : CubeSystem} {𝔇 : RunData C G}
    {K : MinimiserConstants G r C.L} {eMc : ℕ} {O : OldTestsConstants}
    (h : 𝔇.HasPreCouplingNumbers K eMc O) {hr : G.IsLogRadius r} {hG : G.LieInput} {n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {D : RetainedSmallField.BlockSizeData} {c κ₁ ε₁ : ℝ}
    {Q : ∀ {e R : ℕ} {σ : ℓ.StepChoice hk}, ℝ → 𝔇.c.historyTests.BoundaryChangeStep e R σ → Prop}
    (hQ : ∀ (T : 𝔇.c.historyTests.StepIdentitySetting O K hr hG eMc ℓ hk) {σ : ℓ.StepChoice hk}
      {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
      {Vout : ℓ.stepOutBonds σ.region → G.carrier}, w ∈ T.regularSet σ.region Vout →
      (T.fibreStep σ w Vout).IsLocalisationSetting K hr hG eMc D c κ₁ ε₁ →
      Q T.g (T.fibreStep σ w Vout))
    {O' : OldTestsConstants} (hO : O' = 𝔇.O)
    (T : 𝔇.c.historyTests.StepIdentitySetting O' 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc ℓ hk)
    {σ : ℓ.StepChoice hk} {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier} (hw : w ∈ T.regularSet σ.region Vout)
    (hS : (T.fibreStep σ w Vout).IsLocalisationSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc D c κ₁
      ε₁) : Q T.g (T.fibreStep σ w Vout) := by
  subst hO
  exact h.transport (hr := hr) (p := fun _ hr K e O ↦
    ∀ (T : 𝔇.c.historyTests.StepIdentitySetting O K hr hG e ℓ hk) {σ : ℓ.StepChoice hk}
      {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
      {Vout : ℓ.stepOutBonds σ.region → G.carrier}, w ∈ T.regularSet σ.region Vout →
      (T.fibreStep σ w Vout).IsLocalisationSetting K hr hG e D c κ₁ ε₁ →
      Q T.g (T.fibreStep σ w Vout)) hQ T hw hS

/-! ### The production neighbourhoods at the steps of the run -/

/-- **The moved pairs at the steps of the run lie in the production neighbourhoods** ([WL]
`lem:word-expansion`, `eq:production-space`, `prop:step-identity`): this is
`exists_eventually_mapsToProductionNbhds_fibreStep` at the step data of the run, where its
hypotheses on the setting and on the background hold. Assume `L ≥ 49`, exponents of stage zero and
`M = L^m` with `m ≥ m₀`, where `m₀` depends on `L` and the group only. Fix localisation numbers
`LP` with the shift bounds, a rate `κ₁ ≥ 1` with the block size `M ≥ M_*(κ₁)`, and class constants
`c₀` with `β_d ≤ 1 / 2`. For small `g`, every field of the support of a term of `ϱ^h_{n+1}` which,
with its term of origin, is without large-field regions has a field `y` of the step from the term
of origin with the same background and the same block field, which lies in `𝒲`. One field `F` of
the localisation expansion at `y` has the moved pairs of every fluctuation in the domain of
integration in the production neighbourhoods of all members. -/
theorem PreCouplingConstants.exists_eventually_mapsToProductionNbhds_stepData.{v} [NeZero L]
    [ConnectedSpace G.carrier] (hL : 49 ≤ L) :
    ∃ m₀ : ℕ, ∀ (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λ : ℝ}
    (c₀ : DressedLoopConstants Λ) {hG : G.LieInput} (LP : LocalisationNumbers G P.r L) (κ₁ : ℝ),
    LP.HoldsWithShift P.isLogRadius hG → c₀.βd ≤ 1 / 2 →
    C.toConstructionExponents.IsStageZero → m₀ ≤ C.m → 1 ≤ κ₁ →
    (LP.data P.K eMc).IsBlockSize κ₁ (L ^ C.m) →
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc) {n : ℕ} (hn : n + 1 ≤ Z.k)
      {p : (Z.density (n + 1) hn).Index} (_ : ((Z.density (n + 1) hn).term p).label.NoLargeFields)
      (hi : ((Z.density n (Nat.le_of_succ_le hn)).term (Z.parent hn p)).label.NoLargeFields)
      {x : ((Z.density (n + 1) hn).term p).Field},
      ((Z.density (n + 1) hn).term p).integrand x ≠ 0 →
      ∀ {σ : (Z.density n (Nat.le_of_succ_le hn)).StepData Z.runData.c hn},
      σ ∈ Z.runData.stepData
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn)) hn →
      ∃ y : ((Z.density n (Nat.le_of_succ_le hn)).term (Z.parent hn p)).stepTermField Z.runData.c
          (σ.componentForm _) (σ.setting _) (Label.univRegion hi) ∅ univ,
        ((Z.density n (Nat.le_of_succ_le hn)).term (Z.parent hn p)).stepTermToBlock Z.runData.c
            _ _ _ _ _ y = ((Z.density (n + 1) hn).term p).toBlock x ∧
        CoreTerm.stepTermW y ∈ ((σ.setting _).componentFibre (σ.hasReferenceFamilies _)
          (σ.componentForm _) (CoreTerm.stepTermFibre y)).regularSet _ (CoreTerm.stepTermVout y) ∧
        (CoreTerm.fieldStep (σ.hasReferenceFamilies _) y).background =
          ((Z.density (n + 1) hn).term p).backgroundField x ∧
        ∃ F, (CoreTerm.fieldStep (σ.hasReferenceFamilies _) y).IsLocalisationField (Real.exp κ₁)
            (LP.fieldRadius κ₁) (LP.moveRadius P.K κ₁) (LP.fieldConst κ₁) F ∧
          ∀ (j : ℕ) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
            (c : DressedRunConstants Λ C.A₁ C.p₀), c.toDressedLoopConstants = c₀ →
          ∀ {κ : Type v} [DecidableEq κ] (γ : κ → List (Bond Z.scales.size))
            (𝔅 : Finset (TermGroup Z.setting.cubeSystem γ (Nat.le_of_succ_le hn))),
          ∀ A ∈ fluctDomain Z.runData.c.historyTests.cubeTest.hG (σ.setting (Z.parent hn p)).g
              (Z.runData.c.historyTests.stepRadius O n),
            F.MapsToProductionNbhds 𝔅 c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
              (Z.scales.spacing 0) hG ((L : ℂ) ^ n)⁻¹
              (((Z.density (n + 1) hn).term p).backgroundField x)
              ((CoreTerm.fieldStep (σ.hasReferenceFamilies _) y).moveField A) (Real.exp κ₁) := by
  obtain ⟨m₀, h⟩ := exists_eventually_mapsToProductionNbhds_fibreStep.{v} (G := G) hL
  refine ⟨m₀, fun C P eMc O Hc Λ c₀ hG LP κ₁ hLP hβ hC hm hκ₁ hD ↦ ?_⟩
  filter_upwards [h C P eMc O Hc c₀ LP κ₁ hLP hβ hC hm,
    C.eventually_isLocalisationSetting_stepData (G := G) (LP.threshold_pos P.K eMc) hκ₁ hD]
    with g h₁ h₂ hg Z n hn p hp hi x hx σ hσ
  obtain ⟨hO, -, hc⟩ := Z.runData.isConstruction_of_mem_stepData hσ
  obtain ⟨y, hy, hw, hU⟩ := Z.exists_background_fieldStep_eq hn hp hi hx hσ
  refine ⟨y, hy, hw, hU, ?_⟩
  have hS := h₂ hg Z.setting Z.runData Z.isRunData hc _ hi (CoreTerm.stepTermFibre y)
    (τ := .ofCascade (Label.univRegion hi) ∅ univ) (fun _ ↦ Label.coe_univRegion hi) hw
  let z : Z.TermField := ⟨n + 1, hn, n.succ_pos, p, x, hx⟩
  refine Z.hasPreCouplingNumbers.forall_fibreStep (hr := P.isLogRadius) (hG := hG)
    (Q := fun {_ _ _} t S ↦ S.background = z.term.backgroundField z.y →
      ∃ F, S.IsLocalisationField (Real.exp κ₁) (LP.fieldRadius κ₁) (LP.moveRadius P.K κ₁)
          (LP.fieldConst κ₁) F ∧
        ∀ (j : ℕ) (E : Ensemble (Z.setting.cubeSystem.cellNum j) G)
          (c : DressedRunConstants Λ C.A₁ C.p₀), c.toDressedLoopConstants = c₀ →
        ∀ {κ : Type v} [DecidableEq κ] (γ : κ → List (Bond Z.scales.size))
          (𝔅 : Finset (TermGroup Z.setting.cubeSystem γ (Nat.le_of_succ_le hn))),
        ∀ A ∈ fluctDomain Z.runData.c.historyTests.cubeTest.hG t
            (Z.runData.c.historyTests.stepRadius O n),
          F.MapsToProductionNbhds 𝔅 c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
            (Z.scales.spacing 0) hG ((L : ℂ) ^ n)⁻¹ (z.term.backgroundField z.y)
            (S.moveField A) (Real.exp κ₁)) (fun T _ _ _ hw hS hU ↦ ?_) hO
    ((σ.setting _).componentFibre (σ.hasReferenceFamilies _) (σ.componentForm _)
      (CoreTerm.stepTermFibre y)) hw hS hU
  obtain ⟨F, hF, hmaps⟩ := h₁ hg Z P.K eMc T hw hS
  exact ⟨F, hF, fun j E c hc κ _ γ 𝔅 A hA ↦ hU ▸ hmaps j E c hc z hp rfl hU γ 𝔅 A hA⟩

end CoreLean.WilsonLoop
