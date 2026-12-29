module

public import CoreLean.WilsonLoop.Core.CurrentVertexWard
public import CoreLean.WilsonLoop.Core.PlaneWaveFormSplit

/-!
# The current polarisation through the joint derivative

The vertex and the loop of the current are the second order of `B ↦ 𝓕(U(B), J(U(B)))`.  By the
chain rule this is read on the joint second derivative of `𝓕(U(B), c)` in the field and an
independent current, along the leg `j₁` in the slots of the current.  On a plane wave the leg is
`Qᵀ Δ̂ B`, which gives the split along the minimal symbol.

## Main definitions

* `ZeroCouplingSetting.windowLoopMatrix` is the loop `Q 𝓕_{jj} Qᵀ` at the plane waves.  The
  vertex is `ZeroCouplingSetting.windowVertexMatrix`.

## Main statements

* `ZeroCouplingSetting.eventually_star_windowCurrentBilinear`: the joint derivative is Hermitian.
* `ZeroCouplingSetting.eventually_polarisation_eq_windowCurrentBilinear` gives the two mixed
  derivatives and the current-current derivative, before the leg is computed.
* `ZeroCouplingSetting.eventually_planeWaveSymbol_eq_polarisationSplitForm_windowMatrix` gives
  the finite split along the minimal symbol.

## Implementation notes

`𝓕(U, 0) = 0` and `∂_c 𝓕(1, 0) = 0` (the drift, by simplicity of the group), so that the second
derivative of the current `J(U(B))` does not enter.

## References

Supplement `S-prop:current-terms` (b), (c), `S-eq:current-leg`,
`S-eq:current-polarisation-split`, `S-sec:symbols`.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **The loop `Q 𝓕_{jj} Qᵀ` at the plane waves of `q`**, before division by the volume
(`S-prop:current-terms` (c), `S-eq:current-polarisation-split`): the second derivative of
`𝓕(U(B), c)` in the current, with both slots tested against `Qᵀ` of the wave. -/
def windowLoopMatrix (P : ZeroCouplingSetting G L) (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) : Matrix (Fin 4) (Fin 4) ℂ :=
  planeWaveForm ((P.windowCurrentBilinear n m n le_rfl q).bilinearComp
    (ContinuousLinearMap.inr ℝ _ _ ∘L P.windowCurrentTest n m q)
    (ContinuousLinearMap.inr ℝ _ _ ∘L P.windowCurrentTest n m q)) q

variable [ConnectedSpace G.carrier]

/-- The matrix of joint derivatives is Hermitian, by symmetry of each real
polarisation (`S-prop:current-terms` (c)). -/
theorem eventually_star_windowCurrentBilinear :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))) x y,
      star (P.windowCurrentBilinear n m j hj q x y) =
        P.windowCurrentBilinear n m j hj q y x := by
  filter_upwards [eventually_analyticAt_levelCurrentLogDet_windowConfig]
    with P hF n m j hj q x y
  rw [windowCurrentBilinear_apply, windowCurrentBilinear_apply, star_sum]
  refine Finset.sum_congr rfl fun O hO ↦ ?_
  rw [polarisation_comm (hF n m j hj q O hO).contDiffAt, Complex.star_def, Complex.conj_ofReal]

/-- **The three terms before substitution of the leg** (`S-prop:current-terms` (c)).
The two mixed derivatives contribute in opposite orders. There is one copy of the
current-current derivative, since polarisation differentiates twice. -/
theorem eventually_polarisation_eq_windowCurrentBilinear (hsimple : G.IsSimple) :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))) x y,
      (polarisation (fun B ↦ P.windowCurrentVertex n m j hj q B +
        P.windowCurrentLoop n m j hj q B) x y : ℂ) =
          P.windowCurrentBilinear n m j hj q (0, P.windowCurrentLeg n m j hj q x) (y, 0) +
            P.windowCurrentBilinear n m j hj q (x, 0) (0, P.windowCurrentLeg n m j hj q y) +
            P.windowCurrentBilinear n m j hj q (0, P.windowCurrentLeg n m j hj q x)
              (0, P.windowCurrentLeg n m j hj q y) := by
  filter_upwards [eventually_polarisation_windowCurrentLogDet,
    eventually_analyticAt_levelCurrentLogDet_windowConfig,
    eventually_analyticAt_levelCurrent_windowConfig, eventually_coe_windowLevelCurrent]
    with P hp hF hJ hcoe n m j hj q x y
  have he : polarisation (P.windowCurrentLogDet n m j hj q) =
      polarisation (fun B ↦ P.windowCurrentVertex n m j hj q B +
        P.windowCurrentLoop n m j hj q B) := by
    simpa [windowCurrentDrift, P.levelCurrentGradient_one hsimple, levelCurrentPairing] using
      hp n m j hj q
  let C := P.invariantLevelCurrents n m j hj q
  let g := P.windowLevelCurrent n m j hj q
  have hg : ContDiffAt ℝ 2 g 0 :=
    ((C.orthogonalProjectionOnto.analyticAt _).comp (hJ n m j hj q)).contDiffAt
  have hu := P.windowConfig_zero n m q
  have hg0 : g 0 = 0 := by simp [g, windowLevelCurrent, hu]
  let H := fun O (p : P.WindowCurrentFields n m j hj q) ↦
    P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
      (P.windowConfig n m q p.1) p.2
  have hH : ∀ O ∈ (planeWave q).nonzeroBlochPairs, ContDiffAt ℝ 2 (H O) 0 :=
    fun O hO ↦ (hF n m j hj q O hO).contDiffAt
  have hlog : P.windowCurrentLogDet n m j hj q =ᶠ[𝓝 0] fun B ↦
      ∑ O ∈ (planeWave q).nonzeroBlochPairs, H O (B, g B) := by
    filter_upwards [hcoe n m j hj q] with B hB
    simp only [windowCurrentLogDet, H, g, hB]
  have hcomp : ∀ O ∈ (planeWave q).nonzeroBlochPairs,
      ContDiffAt ℝ 2 (fun B ↦ H O (B, g B)) 0 := by
    intro O hO
    exact ContDiffAt.comp (g := H O) (f := fun B ↦ (B, g B)) 0
      (by simp only [hg0]; exact hH O hO) (contDiffAt_id.prodMk hg)
  rw [← he, polarisation_congr hlog, polarisation, fderiv_fderiv_sum _ hcomp,
    _root_.sum_apply, _root_.sum_apply, Complex.ofReal_sum]
  simp only [windowCurrentBilinear_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun O hO ↦ ?_
  have hD : fderiv ℝ (fun c ↦ H O (0, c)) 0 = 0 := by
    ext d
    have hd : DifferentiableAt ℝ (fun c ↦ H O (0, c)) 0 :=
      ((hH O hO).differentiableAt (by norm_num)).comp (0 : C)
        ((differentiableAt_const _).prodMk differentiableAt_id)
    simp only [H, hu] at hd ⊢
    rw [← P.levelCurrentPairing_levelCurrentGradient hd d, levelCurrentGradient_one _ hsimple,
      levelCurrentPairing_eq]
    simp
  rw [← polarisation_apply, polarisation_comp_prodMk_of_fderiv_eq_zero (hH O hO)
    (.of_forall fun _ ↦ P.levelCurrentLogDet_zero n m j hj _ _ O _) hD hg hg0,
    Complex.ofReal_add, Complex.ofReal_add]
  rfl

/-- **The split at every nonzero label** (`S-prop:current-terms` (c), `S-eq:current-leg`,
`S-eq:current-polarisation-split`): the symbol of the vertex and the loop is the split of the
vertex matrix `Q Θ₁` and the loop matrix `Q 𝓕_{jj} Qᵀ` along `Δ̂`, divided by the volume.
Labels with `2q = 0` are included. -/
theorem eventually_planeWaveSymbol_eq_polarisationSplitForm_windowMatrix (hsimple : G.IsSimple) :
    ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 →
      planeWaveSymbol (fun B ↦ P.windowCurrentVertex n m n le_rfl q B +
        P.windowCurrentLoop n m n le_rfl q B) q =
        (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ •
          polarisationSplitForm (minimalSymbol (Blocks.half L (n + 1)) (momentum q))
            (P.windowVertexMatrix n m q) (P.windowVertexMatrix n m q)
            (P.windowLoopMatrix n m q) := by
  filter_upwards [eventually_windowCurrentLeg_planeWaveField, eventually_star_windowCurrentBilinear,
    eventually_polarisation_eq_windowCurrentBilinear hsimple] with P hleg hstar hp n m q hq
  let E := Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
    LieSpace G.lieInput_of_compactSpace
  let C := P.invariantLevelCurrents n m n le_rfl q
  refine planeWaveForm_eq_polarisationSplitForm
    (q := q) (Δ := minimalSymbol (Blocks.half L (n + 1)) (momentum q))
    (Φ := P.windowCurrentBilinear n m n le_rfl q)
    (A := ContinuousLinearMap.inl ℝ E C)
    (J := ContinuousLinearMap.inr ℝ E C ∘L P.windowCurrentLeg n m n le_rfl q)
    (D := ContinuousLinearMap.inr ℝ E C ∘L P.windowCurrentTest n m q)
    (F := fun B ↦ P.windowCurrentVertex n m n le_rfl q B + P.windowCurrentLoop n m n le_rfl q B)
    ?_ (hstar n m n le_rfl q) (hp n m n le_rfl q)
  intro c φ
  have he := congrArg C.orthogonalProjectionOnto (hleg n m q hq c φ)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at he
  exact congrArg (ContinuousLinearMap.inr ℝ E C) he

end ZeroCouplingSetting

end CoreLean.WilsonLoop
