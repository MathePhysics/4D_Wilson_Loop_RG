module

public import CoreLean.WilsonLoop.Core.GaugeFixingContinuity
public import CoreLean.WilsonLoop.Core.StepTestsMeanDomain
public import CoreLean.WilsonLoop.Core.TrivialStepContinuity

/-!
# The factors of the integrand of the new term of `(𝕋, ∅, 𝕋)` are continuous in `W`

The integrand over the fluctuation `A` of the new term of `(𝕋, ∅, 𝕋)` of the step of a term
without large fields (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`,
`def:step-operation`) has, besides the tests of the fluctuation, the factors
`F(A; W) = ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)} (𝒥/𝒥|_{A=0}) Φ(V_n)`
(`HistoryTests.StepIdentitySetting.fluctFactor`) at the field `V_n = V_n(A; W)` of
`eq:step-field`.  The Core uses that they are "continuous functions of the data where they are
defined".  This file proves it at `Ω_{n+1} = 𝕋`, in the interior of `𝒲`, where `χ_{n+1}(𝕋)` and
the tests of `A` do not vanish.  The tests of the step then pass at `V_n(A; W)` for every `W` near
`W₀`, so that `χ_n(Ω_n) = 1` and `V_n(A; W)` lies in the domain of the mean there, on which the
transports of the gauge fixing are continuous.

## Main statements

* `HistoryTests.continuousOn_stepJacobianRatio_prod`: the factor `𝒥/𝒥|_{A=0}` is continuous jointly
  in `W ∈ 𝒲` and `A`.
* `HistoryTests.StepIdentitySetting.stepTestsPass_stepField_univ`: at `Ω_{n+1} = 𝕋` the tests of
  the step pass where `χ_{n+1}(𝕋)` and the tests of the fluctuation do not vanish.
* `HistoryTests.StepIdentitySetting.continuousAt_fluctFactor_univ`: at `Ω_{n+1} = 𝕋` the factors
  of the integrand over `A` are continuous in `W` where `χ_{n+1}(𝕋)` and the tests of `A` do not
  vanish.

## References

* Core `lem:step-term`, `def:step-operation`, `lem:old-tests`(i), `thm:step-identity`,
  `def:group-mean`, `lem:group-mean`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The Jacobian ratio is continuous in the field and the fluctuation -/

namespace HistoryTests

variable {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)}
  {V : Data G C.toScales}

/-- **The factor `𝒥 / 𝒥|_{A=0}` of `eq:step-identity` is continuous jointly in `W ∈ 𝒲` and the
fluctuation `A`** with `g ‖A‖_∞ ≤ a`, at a fixed field `V^{out}_n`, under the hypotheses of
`thm:fluctuation-coordinates` (`IsStepReferenceFamily` and the condition on `a_8 ≥ a`), for
`g ≥ 0`: the Jacobian is continuous on the domain of the coordinates (`continuousOn_fluctJacobian`),
into which `(W, A) ↦ (V^{ref}_W, g A)` maps (`IsReferenceFamily.mapsTo_fluctChartDomain`), and it
is positive there (`IsCoordinateSetting.fluctJacobian_pos`). -/
theorem continuousOn_stepJacobianRatio_prod {ε a a₈ : ℝ} {Vo : GField G (C.cellNum n)}
    (hfam : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo)
    (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤
      unitFixedRadius H.cubeTest.r C.L) {g : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (haa₈ : a ≤ a₈) :
    ContinuousOn (fun p : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
        (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) ↦
          H.stepJacobianRatio ℓ hLR Ω W V g p.2 p.1 Vo)
      (H.stepRegularSet ℓ hLR Ω W V ε Vo ×ˢ fluctDomain H.cubeTest.hG g a) := by
  have h3 := C.three_le_cellNum_succ hk
  have hJ := continuousOn_fluctJacobian (hG := H.cubeTest.hG) (S := ℓ.stepCoordinateSets hLR Ω)
    H.cubeTest.hr C.odd_L h3 ha₈
  have hR : ContinuousOn (fun p : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
      (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) ↦ H.stepReference ℓ hLR Ω W V p.1 Vo)
      (H.stepRegularSet ℓ hLR Ω W V ε Vo ×ˢ fluctDomain H.cubeTest.hG g a) :=
    hfam.continuousOn.comp continuousOn_fst fun p hp ↦ hp.1
  -- the Jacobian at `(V^{ref}_W, B(W, A))` for a continuous `B` with `‖B‖_∞ ≤ a_8`
  have key (B : ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ×
      (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) →
        (ℓ.stepCoordinateSets hLR Ω).starBonds → LieSpace H.cubeTest.hG)
      (hB : ContinuousOn B (H.stepRegularSet ℓ hLR Ω W V ε Vo ×ˢ fluctDomain H.cubeTest.hG g a))
      (hBa : ∀ p ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo ×ˢ fluctDomain H.cubeTest.hG g a,
        ‖lieForm H.cubeTest.hG (ℓ.stepCoordinateSets hLR Ω).starBonds (B p)‖ ≤ a₈) :
      ContinuousOn (fun p ↦ fluctJacobian H.cubeTest.hG H.cubeTest.r C.L
          (ℓ.stepCoordinateSets hLR Ω) (H.stepReference ℓ hLR Ω W V p.1 Vo).toConfig (B p))
        (H.stepRegularSet ℓ hLR Ω W V ε Vo ×ˢ fluctDomain H.cubeTest.hG g a) := by
    have hm : Set.MapsTo (fun p ↦ (H.stepReference ℓ hLR Ω W V p.1 Vo, B p))
        (H.stepRegularSet ℓ hLR Ω W V ε Vo ×ˢ fluctDomain H.cubeTest.hG g a)
        (fluctChartDomain H.cubeTest.hG H.cubeTest.r (ℓ.stepCoordinateSets hLR Ω) a₈) :=
      fun p hp ↦ (hfam.isCoordinateSetting p.1 hp.1).mk_mem_fluctChartDomain (hBa p hp)
    exact (hJ.comp (hR.prodMk hB) hm :)
  have h0 : ‖lieForm H.cubeTest.hG (ℓ.stepCoordinateSets hLR Ω).starBonds 0‖ ≤ a₈ := by
    rw [map_zero, norm_zero]
    exact ha.trans haa₈
  have hnum := key (fun p ↦ H.stepScaledFluct ℓ hLR Ω g p.2)
    ((H.continuous_stepScaledFluct ℓ hLR Ω g).comp continuous_snd).continuousOn
    fun p hp ↦ (H.norm_lieForm_stepScaledFluct_le ℓ hLR Ω hg ha hp.2).trans haa₈
  have hden := key (fun _ ↦ 0) continuousOn_const fun _ _ ↦ h0
  exact hnum.div hden fun p hp ↦
    ((hfam.isCoordinateSetting p.1 hp.1).fluctJacobian_pos H.cubeTest.hr C.odd_L h3 ha₈ h0).ne'

end HistoryTests

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k}

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **At `Ω_{n+1} = 𝕋` the tests of the step pass where `χ_{n+1}(𝕋)` and the tests of the
fluctuation do not vanish** (Core, the proof of `thm:step-identity`, "The grouping by the new
region"), at a field `W ∈ 𝒲` and a fluctuation `A` of the domain: the other factors of the
integrand over `A` of `(𝕋, ∅)` are positive (`stepFieldWeight_univ_pos`, `stepJacobianRatio_pos`),
and its tests are those of the fluctuation (`stepFluctWeight_univ_empty`), so that
`stepTestsPass_stepField` applies. -/
theorem stepTestsPass_stepField_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≠ 0)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hAϑ : fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.stepFluct (.ofCascade Ω ∅ univ) A))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ) ≠ 0) :
    H.StepTestsPass ℓ (.ofCascade Ω ∅ univ)
      (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) := by
  refine T.stepTestsPass_stepField (.ofCascade Ω ∅ univ) hw hA (Φ := fun _ ↦ (1 : ℝ)) hχ ?_
  have hm : univ ∈ ℓ.newRegions hk := hΩ ▸ Ω.2
  unfold StepIdentitySetting.fluctIntegrand stepFluctIntegrand stepFluctFactor
  refine smul_ne_zero ?_
    (smul_ne_zero (mul_ne_zero ?_ (T.stepJacobianRatio_pos Ω hw hA).ne') one_ne_zero)
  · change H.stepFluctWeight (Ω : Finset (C.r (n + 1) hk).Idx) (∅ ∩ C.innerCubes hk Ω)
      (fluctMagnitude T.g (ℓ.regionFluct Ω A)) _ ≠ 0
    rw [empty_inter, hΩ, stepFluctWeight_univ_empty]
    exact hAϑ
  · change H.stepFieldWeight ℓ (Ω : Finset (C.r (n + 1) hk).Idx) T.g _ _ ≠ 0
    rw [hΩ]
    exact (stepFieldWeight_univ_pos hm _ _ _).ne'

/-- **At `Ω_{n+1} = 𝕋` the factors of the integrand over `A` are continuous in `W`** (Core, the
proof of `lem:step-term`, "continuous functions of the data where they are defined";
`def:step-operation`, `lem:old-tests`(i)), at a field `W₀` in the interior of `𝒲` at which
`χ_{n+1}(𝕋) ≠ 0`, and a fluctuation `A` of the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` at which the
tests `χ^{(n)}(𝕋)` with the threshold `ϑ_n` do not vanish: for functions `Φ` and `Ψ` of the order
`n` which agree where `χ_n(Ω_n) = 1` (as the function `Φ` read by the step and the integrand of the
old term), if `Ψ` is continuous at the field `V_n(A; W₀)` of `eq:step-field`, then
`W ↦ F(A; W)` (`fluctFactor`) is continuous at `W₀`.

Near `W₀` the field `W` lies in `𝒲` and `χ_{n+1}(𝕋) ≠ 0` (`continuousOn_regionTest_univ`), and
`A` is fixed, so that the tests of the step pass at `V_n(A; W)` for **every** `W` near `W₀`
(`stepTestsPass_stepField_univ`).  So there `χ_n(Ω_n) = χ_n(∅) = 1` by `lem:old-tests`(i)
(`OldTestsConstants.Holds.labelTest_eq_regionTest_sdiff`), and
`F(A; W) = ζ(∅) e^{-g_n^{-2} 𝐆(V_n(A; W))} (𝒥/𝒥|_{A=0})(A; W) Ψ(V_n(A; W))` with `ζ(∅)` constant
(`stepFieldWeight_univ`, `stepZeta_univ_eq`).  The field `V_n(A; W)` and the Jacobian ratio are
continuous in `W` on `𝒲` (`HistoryTests.continuousOn_stepField`,
`continuousOn_stepJacobianRatio_prod`).  The gauge fixing reads the transports of the rule `m` at
`V_n(A; W)`, and `V_n(A; W)` lies in the domain of the mean at each `W` near `W₀`, again because
the tests of the step pass there (`StepIdentitySetting.meanDomain_of_stepTestsPass`, also at
`n = 0`); on that closed domain the mean transports are continuous
(`TransportRule.continuousAt_gaugeFixingFunction_mean`).  The membership is derived at each `W`,
not carried over from `W₀`: on the boundary of the domain the rule `m` jumps to the axial
transport. -/
theorem continuousAt_fluctFactor_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ Ψ : GField G (C.cellNum n) → E}
    (hΦΨ : ∀ V, H.labelTest ℓ V = 1 → Φ V = Ψ V) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w₀ : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw₀ : T.regularSet Ω Vout ∈ 𝓝 w₀)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w₀ (T.outField Ω Vout)) ≠ 0)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hAϑ : fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.stepFluct (.ofCascade Ω ∅ univ) A))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ) ≠ 0)
    (hΨ : ContinuousAt Ψ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w₀ (T.outField Ω Vout))) :
    ContinuousAt (fun w ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) w₀ := by
  have hm : univ ∈ ℓ.newRegions hk := hΩ ▸ Ω.2
  have hw₀' : w₀ ∈ T.regularSet Ω Vout := mem_of_mem_nhds hw₀
  -- the field `V_n(A; W)` and the Jacobian ratio are continuous at `W₀`
  have key {β : Type} [TopologicalSpace β]
      (f : ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) ×
        (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) → β)
      (hf : ContinuousOn f (T.regularSet Ω Vout ×ˢ
        fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))) :
      ContinuousAt (fun w ↦ f (w, A)) w₀ := by
    have h : ContinuousWithinAt (fun w ↦ f (w, A)) (T.regularSet Ω Vout) w₀ :=
      (hf.continuousWithinAt (Set.mk_mem_prod hw₀' hA)).comp_of_eq
        (continuousWithinAt_id.prodMk (continuousWithinAt_const (b := A)))
        (fun w hw ↦ Set.mk_mem_prod hw hA) rfl
    exact h.continuousAt hw₀
  have hV : ContinuousAt (fun w ↦ H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w
      (T.outField Ω Vout)) w₀ :=
    key _ (H.continuousOn_stepField (T.isStepReferenceFamily Ω Vout) T.hyp.mul_stepRadius_le
      T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl)
  have hJ : ContinuousAt (fun w ↦ H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w
      (T.outField Ω Vout)) w₀ :=
    key _ (continuousOn_stepJacobianRatio_prod (T.isStepReferenceFamily Ω Vout)
      T.hyp.mul_stepRadius_le T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl)
  -- near `W₀` the tests of the step pass at `V_n(A; W)`
  have hT : ∀ᶠ w in 𝓝 w₀, H.StepTestsPass ℓ (.ofCascade Ω ∅ univ)
      (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) :=
    ((show ∀ᶠ w in 𝓝 w₀, w ∈ T.regularSet Ω Vout from hw₀).and
      (((T.continuousOn_regionTest_univ hΩ Vout).continuousAt hw₀).eventually_ne hχ)).mono
      fun w hw ↦ T.stepTestsPass_stepField_univ hΩ hw.1 hw.2 hA hAϑ
  -- there `χ_n(Ω_n) = χ_n(∅) = 1`, and `V_n(A; W)` lies in the domain of the mean
  have hlab (Vn : GField G (C.cellNum n)) (hTn : H.StepTestsPass ℓ (.ofCascade Ω ∅ univ) Vn) :
      H.labelTest ℓ Vn = 1 := by
    rw [T.holds.labelTest_eq_regionTest_sdiff T.hyp.numbers hTn]
    change H.regionTest n hk.le (ℓ.densityTestRegion \
      (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset (C.r (n + 1) hk).Idx))) Vn = 1
    rw [hΩ, univ_subset_iff.1 (subset_enlarge univ), unionSites_univ,
      sdiff_eq_empty_iff_subset.2 (subset_univ _), regionTest_empty]
  have hmean (Vn : GField G (C.cellNum n)) (hTn : H.StepTestsPass ℓ (.ofCascade Ω ∅ univ) Vn)
      (z : Site (C.cellNum n)) :
      C.MeanDomain hk (meanRadiusOf H.cubeTest.r) Vn.toConfig z := by
    rw [T.minimiserSetting.r_eq]
    refine T.meanDomain_of_stepTestsPass _ hTn ?_
    change _ ∈ (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset (C.r (n + 1) hk).Idx))
    rw [hΩ, univ_subset_iff.1 (subset_enlarge univ), unionSites_univ]
    exact mem_univ _
  -- at `𝕋` the weight is `ζ(∅) e^{-g_n^{-2} 𝐆}`, with `ζ(∅)` constant
  have hW (X : Finset (C.r (n + 1) hk).Idx) (hX : X = univ) (Vn : GField G (C.cellNum n))
      (Vn' : GField G (C.cellNum (n + 1))) :
      H.stepFieldWeight ℓ X T.g Vn Vn' = H.stepZeta ℓ hk T.g univ 1 1 *
        Real.exp (-(1 / T.g ^ 2) * H.𝔱.gaugeFixingFunction n hk
          ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites univ)) Vn) := by
    subst hX
    rw [stepFieldWeight_univ, stepZeta_univ_eq]
  -- the factors near `W₀`
  have heq : (fun w ↦ (H.stepZeta ℓ hk T.g univ 1 1 *
      Real.exp (-(1 / T.g ^ 2) * H.𝔱.gaugeFixingFunction n hk
        ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites univ))
          (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))) *
      H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) •
      Ψ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))) =ᶠ[𝓝 w₀]
      fun w ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout) := by
    filter_upwards [hT] with w hTw
    change _ = (H.stepFieldWeight ℓ (Ω : Finset (C.r (n + 1) hk).Idx) T.g _ _ *
      H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) •
        Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))
    rw [hW _ hΩ, hΦΨ _ (hlab _ hTw)]
  refine ContinuousAt.congr ?_ heq
  -- the gauge fixing reads the mean transports, continuous on the domain of the mean
  have hG : ContinuousAt (fun w ↦ H.𝔱.gaugeFixingFunction n hk
      ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites univ))
        (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))) w₀ := by
    rw [T.usesMeanTransports.transport_eq]
    exact TransportRule.continuousAt_gaugeFixingFunction_mean _ _ hV fun z _ ↦
      hT.mono fun w hTw ↦ hmean _ hTw z
  exact ((continuousAt_const.mul ((continuousAt_const.mul hG).rexp)).mul hJ).smul
    (hΨ.comp_of_eq hV rfl)

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
