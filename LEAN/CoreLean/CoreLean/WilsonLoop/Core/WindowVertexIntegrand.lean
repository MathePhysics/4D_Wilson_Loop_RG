module

public import CoreLean.WilsonLoop.Core.BlochPairRegular
public import CoreLean.WilsonLoop.Core.LevelRegularStepGamma
public import CoreLean.WilsonLoop.Core.OneLoopMixedIntegrand
public import CoreLean.WilsonLoop.Core.WindowLoopIntegrand

/-!
# The vertex of the current as the one-loop integrand of a mixed derivative

The vertex of the term of the current is tested at `Qᵀ` of a plane wave in the current and at a
plane wave in the background (Supplement `S-prop:current-terms`(d),
`S-eq:current-polarisation-split`).  At the characters off `ℤψ_q` it is `-½` times the integrand
(`mixedFibreIntegrand`) of the family `(x, y) ↦ Γ̃^{(j)}(U(x), Qᵀ y)` of two coarse fields, the
background and the current, built with the regular gauge parameter and analytic at `0`.

## Main definitions

* `ZeroCouplingSetting.windowVertexFamily`: the family `(x, y) ↦ Γ̃^{(j)}(U(x), Qᵀ y)`.

## Main statements

* `ZeroCouplingSetting.eventually_analyticAt_windowVertexFamily`,
  `ZeroCouplingSetting.windowVertexFamily_zero`.
* `ZeroCouplingSetting.eventually_windowVertexTrace_eq_mixedFibreIntegrand`: **the vertex is the
  integrand of the mixed derivative of the family**.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-prop:current-terms`(b)–(d),
  `S-eq:theta-trace`, `S-eq:current-polarisation-split`.
-/

@[expose] public section

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

section General

variable {K : ℕ} [NeZero K] {E X V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {ρ : Representation ℝ (Multiplicative (Site K)) V}
  {σ : Representation ℂ (Multiplicative (Site K)) W} {e : RealForm V W} {q : Site K}
  {χ : AddChar (Site K) ℂ}

/-- **The trace of a character in the mixed second derivative, from a family regular on the whole
space** (Supplement `S-eq:theta-trace`, `S-sec:symbols`, "Cosets"): if on the block of `χ`, near `0`
and on the fields invariant under `T_p`, the family `A(x, c)` at the currents `c = κ y` is
`F(x, y)`, its matrix at the plane waves is the integrand of `F`. -/
theorem planeWaveForm_blochPairTrace_eq_mixedFibreIntegrand (hρσ : e.IsComplexification ρ σ)
    {A : (Fin 4 × Site K → E) × X → Module.End ℝ V}
    {F : (Fin 4 × Site K → E) × (Fin 4 × Site K → E) → V →L[ℝ] V} {b : V →L[ℝ] V}
    (κ : (Fin 4 × Site K → E) →L[ℝ] X)
    (hb : ρ.IsKerIntertwining ρ (planeWave q) (b : V →ₗ[ℝ] V))
    (hA : ∀ v ∈ ρ.blochBlock (planeWave q) ((planeWave q).blochPair χ),
      AnalyticAt ℝ (fun x ↦ A x v) 0) (hF : ContDiffAt ℝ 2 F 0)
    (hk : ∀ᶠ p : (Fin 4 × Site K → E) × (Fin 4 × Site K → E) in 𝓝 0,
      ρ.IsKerIntertwining ρ (planeWave q)
        (F (planeWaveAverage E q p.1, planeWaveAverage E q p.2) : V →ₗ[ℝ] V))
    (he : ∀ᶠ p : (Fin 4 × Site K → E) × (Fin 4 × Site K → E) in 𝓝 0,
      ∀ v ∈ ρ.blochBlock (planeWave q) ((planeWave q).blochPair χ),
        A (p.1, κ (planeWaveAverage E q p.2)) v =
          F (planeWaveAverage E q p.1, planeWaveAverage E q p.2) v) :
    planeWaveForm ((blochPairTrace ρ σ e (planeWave q) A b χ).bilinearComp
        (ContinuousLinearMap.inr ℝ _ _ ∘L κ) (ContinuousLinearMap.inl ℝ _ _)) q =
      mixedFibreIntegrand σ e b F q χ := by
  set Pr := planeWaveAverage E q
  have hPr (x) : Pr (Pr x) = Pr x := fieldMatrixMap_translationAverage_idem x
  set T := Pr.prodMap Pr
  have hF0 : ContDiffAt ℝ 2 F (T 0) := by rwa [map_zero]
  have key := blochPairTrace_eq_fibreOneLoopForm hρσ (A := A) (χ := χ) (b := b)
    ((ContinuousLinearMap.id ℝ (Fin 4 × Site K → E)).prodMap (κ ∘L Pr)) (R := fun p ↦ F (T p))
    hb hA (hF0.comp 0 T.contDiff.contDiffAt) hk he
  refine planeWaveForm_congr_of_planeWaveAverage fun x y ↦ ?_
  have hd (u) : fderiv ℝ (fun p ↦ F (T p)) 0 u = fderiv ℝ F 0 (T u) := by
    have h := ((hF0.differentiableAt two_ne_zero).hasFDerivAt.comp 0 T.hasFDerivAt).fderiv
    rw [map_zero] at h
    exact congr($h u)
  have hd₂ (u v) : fderiv ℝ (fderiv ℝ fun p ↦ F (T p)) 0 u v =
      fderiv ℝ (fderiv ℝ F) 0 (T u) (T v) := by
    have h := T.fderiv_fderiv_comp_right_apply hF0 u v
    rwa [map_zero] at h
  have e := key (0, Pr x) (Pr y, 0)
  simp only [fibreOneLoopForm_apply, hd, hd₂] at e
  simpa [fibreOneLoopForm_apply, T, hPr] using e

end General

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **`(x, y) ↦ Γ̃^{(j)}(U(x), Qᵀ y)`** (Supplement `S-prop:current-terms`(b), (d)): the operator of
the last level at the Landau configuration of the background `x` and the current `Q_{j+1}ᵀ y`, built
with the regular gauge parameter. -/
def windowVertexFamily (j m : ℕ)
    (p : (Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) → LieSpace h𝔤) ×
      (Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) → LieSpace h𝔤)) :
    (PiLp 2 fun _ : (P.levelSets j m j le_rfl).starBonds ↦ LieSpace h𝔤) →L[ℝ]
      PiLp 2 fun _ : (P.levelSets j m j le_rfl).starBonds ↦ LieSpace h𝔤 :=
  LinearMap.toContinuousLinearMap (P.levelRegularStepGamma j m j le_rfl
    (P.chainLandauConfig j m p.1) (P.currentAverageTranspose j m p.2))

/-- At `0` the family is `Γ^{(j)}(1, 0)`. -/
theorem windowVertexFamily_zero (j m : ℕ) : P.windowVertexFamily j m 0 =
    LinearMap.toContinuousLinearMap (P.levelStepGamma j m j le_rfl 1 0) := by
  rw [windowVertexFamily, Prod.fst_zero, Prod.snd_zero, map_zero, P.chainLandauConfig_zero,
    levelRegularStepGamma_one_zero]

/-- **The family is analytic at `0`** in the background and the current together (Supplement
`S-prop:current-terms`(c)). -/
theorem eventually_analyticAt_windowVertexFamily [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ j m : ℕ,
      AnalyticAt ℝ (P.windowVertexFamily j m) 0 := by
  filter_upwards [eventually_analyticAt_chainLandauConfig_comp] with P hU j m
  obtain ⟨h1, hA⟩ := hU j m
    (f := Prod.fst (α := Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) → LieSpace h𝔤)
      (β := Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) → LieSpace h𝔤)) (x₀ := 0)
    analyticAt_fst rfl
  have ht : Tendsto (Prod.fst (α := Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) →
      LieSpace h𝔤) (β := Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) → LieSpace h𝔤))
      (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  refine analyticAt_levelRegularStepGamma le_rfl hA h1 ?_ (c := fun p ↦
    P.currentAverageTranspose j m p.2) ?_ (map_zero _)
  · filter_upwards [ht.eventually (P.eventually_isGField_levelLandauConfig j m j le_rfl)]
      with x hx σ w
    exact G.carrier_le_complexified (hx σ w)
  · exact ((P.currentAverageTranspose j m).toContinuousLinearMap.analyticAt _).comp analyticAt_snd

/-- On the blocks of the cosets `𝒪 ≠ ℤp` the operator of the window at the pair `(x, Qᵀ P y)`, `P`
the average over `T_p`, is that of the family at `(P x, P y)`, which commutes with `T_p`. -/
private theorem eventually_windowStepGamma_apply_eq [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ (j m : ℕ)
      (q : Site ((P.chainScales j m).cellNum (j + 1))),
      ∀ O ∈ (planeWave q).nonzeroBlochPairs,
        ∀ᶠ p : (Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) → LieSpace h𝔤) ×
          (Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) → LieSpace h𝔤) in 𝓝 0,
        (P.levelStarRep j m j le_rfl (P.levelTranslationHom j m j)).IsKerIntertwining
            (P.levelStarRep j m j le_rfl (P.levelTranslationHom j m j)) (planeWave q)
            (P.windowVertexFamily j m (planeWaveAverage _ q p.1, planeWaveAverage _ q p.2) :
              _ →ₗ[ℝ] _) ∧
          ∀ v ∈ (P.levelStarRep j m j le_rfl
              (P.levelTranslationHom j m j)).blochBlock (planeWave q) O,
            P.windowStepGamma j m j le_rfl q
                (p.1, P.windowCurrentTest j m q (planeWaveAverage _ q p.2)) v =
              P.windowVertexFamily j m (planeWaveAverage _ q p.1, planeWaveAverage _ q p.2) v := by
  filter_upwards [eventually_levelStepGamma_apply_eq] with P he j m q O hO
  set κ := (P.currentAverageTranspose j m).toContinuousLinearMap ∘L
    (planeWaveAverage (LieSpace h𝔤) q ∘L ContinuousLinearMap.snd ℝ
      (Fin 4 × Site ((P.chainScales j m).cellNum (j + 1)) → LieSpace h𝔤) _) with hκ
  have hκ' (x) : κ x = P.currentAverageTranspose j m (planeWaveAverage _ q x.2) := rfl
  refine (he j m j le_rfl q (ContinuousLinearMap.fst ℝ _ _) κ (fun x ↦ ?_) O hO).mono
    fun p hp ↦ ?_
  · rw [hκ']
    exact P.currentAverageTranspose_planeWaveAverage_mem j m q x.2
  · rw [hκ'] at hp
    refine ⟨hp.1, fun v hv ↦ ?_⟩
    rw [windowStepGamma, coe_windowCurrentTest_planeWaveAverage]
    exact hp.2 v hv

/-- **The vertex of the current is the integrand of the mixed derivative of
`(x, y) ↦ Γ̃^{(j)}(U(x), Qᵀ y)`** (Supplement `S-eq:theta-trace`, `S-prop:current-terms`(d)), at the
characters off `ℤψ_q`. -/
theorem eventually_windowVertexTrace_eq_mixedFibreIntegrand [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ (j m : ℕ)
      (q : Site ((P.chainScales j m).cellNum (j + 1))),
      ∀ χ, χ ∉ AddSubgroup.zmultiples (planeWave q) →
        P.windowVertexTrace j m q χ = (-(2 : ℝ)⁻¹) • mixedFibreIntegrand
          ((P.levelSets j m j le_rfl).complexStarRep
            (P.isTranslationInvariant_levelSets j m j le_rfl) (P.levelTranslationHom j m j) h𝔤)
          (RealForm.piLp (fun _ : (P.levelSets j m j le_rfl).starBonds ↦ LieSpace.realForm h𝔤) 2)
          (Ring.inverse (P.windowVertexFamily j m 0)) (P.windowVertexFamily j m) q χ := by
  filter_upwards [eventually_analyticAt_windowVertexFamily, eventually_analyticAt_windowStepGamma,
    eventually_isKerIntertwining_windowStepGamma, eventually_windowStepGamma_apply_eq]
    with P hF hA hk he j m q χ hχ
  have hO : (planeWave q).blochPair χ ∈ (planeWave q).nonzeroBlochPairs :=
    AddChar.blochPair_mem_nonzeroBlochPairs_iff.2 hχ
  have h0 : LinearMap.toContinuousLinearMap (P.windowStepGamma j m j le_rfl q 0) =
      P.windowVertexFamily j m 0 := by
    rw [windowStepGamma, Prod.fst_zero, Prod.snd_zero, windowConfig, map_zero,
      P.chainLandauConfig_zero, ZeroMemClass.coe_zero, P.windowVertexFamily_zero]
  have h := he j m q _ hO
  have hb := IsKerIntertwining.ringInverse_continuousLinearMap
    (a := LinearMap.toContinuousLinearMap (P.windowStepGamma j m j le_rfl q 0))
      (hk j m j le_rfl q).self_of_nhds
  rw [h0] at hb
  have key := planeWaveForm_blochPairTrace_eq_mixedFibreIntegrand
    (A := P.windowStepGamma j m j le_rfl q) (F := P.windowVertexFamily j m)
    ((P.levelSets j m j le_rfl).isComplexification_starRep
      (P.isTranslationInvariant_levelSets j m j le_rfl) (P.levelTranslationHom j m j) h𝔤)
    (P.windowCurrentTest j m q) hb (hA j m j le_rfl q _ hO) (hF j m).contDiffAt
    (h.mono fun p hp ↦ hp.1) (h.mono fun p hp ↦ hp.2)
  rw [windowVertexTrace, windowCurrentFibreForm, h0, ← key, ← planeWaveForm_smul]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
