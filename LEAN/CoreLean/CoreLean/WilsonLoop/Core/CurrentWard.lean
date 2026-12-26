module

public import CoreLean.WilsonLoop.Core.CoarsePlaneWave
public import CoreLean.WilsonLoop.Core.CurrentSplit
public import CoreLean.WilsonLoop.Core.LevelLandauConfigAd
public import CoreLean.WilsonLoop.Core.LevelLandauGaugeCovariance

/-!
# Gauge invariance of the second order of the current determinant

Supplement `S-prop:current-terms` (b), (c), (e), on the finite tori of the chain.  On each
Bloch block the gauge transformation of the configuration transports the current by the adjoint
action.  Thus the determinant with the current inserted is invariant under the gauge
transformations preserving the block.  Differentiating on the fields invariant under `T_p`
gives the identity on gradients for the sum of the vertex and the loop.

## Main statements

* `ZeroCouplingSetting.levelCurrentLogDet_ad_gauge` gives step (b) on each block for an
  independent current. `ZeroCouplingSetting.levelCurrentLogDet_gauge` inserts `J(U)`.
* `ZeroCouplingSetting.eventually_annihilates_planeWaveSymbol_windowCurrentVertex_add_loop`
  gives the two-sided identity of step (e) for the second order at the plane wave.

## Implementation notes

We apply the gauge identity of `stepUnitForm` directly to `𝓕_𝒪(U, J(U))`.  This checks the
choice of the frozen factor `H₁(U, J(U))` and avoids the change of variables of step (b).
The identity for the combined symbol is a consequence of the source's `Θ₁ B = 0` on gradients.
It can be proved independently of the trace formula for `Θ₁`.

## References

* Supplement `S-sec:symbols`, `S-eq:current-term-determinant`, `S-prop:current-terms` (b)–(e).
-/

@[expose] public section

open Filter Finset Matrix CoreLean.MomentumSymbols
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages StraightExtension

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {L : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Change the presentation of the step data and of a current on its fine lattice
(`S-prop:current-terms` (b)). -/
theorem UnitFormData.currentLogDet_congr {m : ℕ} [NeZero (L * m)] [NeZero m]
    {hG : G.LieInput} {d d' : UnitFormData N L m}
    {H : Type*} [AddCommGroup H] [Fintype H] {φ : H →+ Site m} {ψ : AddChar H ℂ}
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ)}
    {hS : d.sets.IsTranslationInvariant} {hS' : d'.sets.IsTranslationInvariant}
    {c : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d.S))}
    {c' : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 d'.S))}
    (he : d' = d) (hc : HEq c' c) :
    d'.currentLogDet hG hS' φ ψ O c' = d.currentLogDet hG hS φ ψ O c := by
  subst d'
  rw [eq_of_heq hc]

/-- Gauge invariance of the determinant at the projected current of the data, on a block
preserved by the transformation (`S-prop:current-terms` (b)).  Projection onto the Lie algebra
commutes with the adjoint action. -/
theorem UnitFormData.currentLogDet_proj_gauge {m : ℕ} [NeZero (L * m)] [NeZero m]
    {hG : G.LieInput} {d d' : UnitFormData N L m}
    {u : Site (SequenceAverages.N0 d.S) → GLN}
    {H : Type*} [AddCommGroup H] [Fintype H] {φ : H →+ Site m} {ψ : AddChar H ℂ}
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ)}
    {hS : d.sets.IsTranslationInvariant} {hS' : d'.sets.IsTranslationInvariant}
    (he : d' = d.gauge u) (hd : d.HasMeanTransports) (hu : ∀ x, u x ∈ G.carrier)
    (hn : d.n ≤ d.S.k) (hv : d.IsKerInvariantSiteAd hG hu φ ψ) :
    d'.currentLogDet hG hS' φ ψ O (LieSpace.projForm1L2 hG _ d'.J) =
      d.currentLogDet hG hS φ ψ O (LieSpace.projForm1L2 hG _ d.J) := by
  subst d'
  have hJ : LieSpace.projForm1L2 hG _ (d.gauge u).J =
      LieSpace.adL2 hG (fun b : Fin 4 × Site (SequenceAverages.N0 d.S) ↦ ⟨u b.2, hu b.2⟩)
        (LieSpace.projForm1L2 hG _ d.J) :=
    LieSpace.projL2_Ad (fun b : Fin 4 × Site (SequenceAverages.N0 d.S) ↦ ⟨u b.2, hu b.2⟩)
      (Function.uncurry d.J)
  rw [hJ]
  exact UnitFormData.currentLogDet_gauge hd hu hn hv _

variable [CompactSpace G.carrier]

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- The induced action on step sites preserves each block when the fine transformation
is fixed by the lifts of the translations in `T_p` (`S-prop:current-terms` (b)). -/
theorem isKerInvariantSiteAd_levelUnitData {n m j : ℕ} (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    {U : Config N (P.chainScales n m).size}
    (u : Site (P.chainScales n m).size → G.carrier)
    (hu : ∀ t ∈ (planeWave q).ker, ∀ z, u (z + ((P.chainScales n m).cells (n + 1)
        (P.succ_le_chainScales_k m (Fin.last n))).centre t) = u z) :
    (P.levelUnitData n m j hj U).IsKerInvariantSiteAd G.lieInput_of_compactSpace
        (u := Site.castGauge (P.size_eq_N0_levelSeq n m j hj) u)
        (Site.castGauge_mem (P.size_eq_N0_levelSeq n m j hj) u) (P.levelTranslationHom n m j)
        (planeWave q) := by
  have hv := siteGauge_torusUnitData G.lieInput_of_compactSpace (e := P.e)
    (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (hn := Nat.succ_le_succ hj) U
    fun x ↦ (u x : GLN)
  intro t ht x
  apply congrArg (LieSpace.adHom G.lieInput_of_compactSpace)
  apply Subtype.ext
  refine (congrFun hv _).trans (Eq.trans ?_ (congrFun hv _).symm)
  refine congrArg Subtype.val ((Scales.unitGauge_add_scaleSite _ (Nat.succ_le_succ hj) u x
    (P.levelTranslationHom n m j t)).trans ?_)
  rw [P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ t]
  exact hu t ht _

/-- Gauge covariance with an independent current (`S-prop:current-terms` (b)).
The action on currents is at the initial site of each fine bond. -/
theorem levelCurrentLogDet_ad_gauge {n m j : ℕ} (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    {U : Config N (P.chainScales n m).size} (hd : (P.levelUnitData n m j hj U).HasMeanTransports)
    (u : Site (P.chainScales n m).size → G.carrier)
    (hu : ∀ t ∈ (planeWave q).ker, ∀ z, u (z + ((P.chainScales n m).cells (n + 1)
        (P.succ_le_chainScales_k m (Fin.last n))).centre t) = u z)
    (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q))) (c : P.LevelCurrents n m j hj) :
    P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
      (U.gauge fun x ↦ (u x : GLN))
      (LieSpace.adL2 G.lieInput_of_compactSpace
        (fun b ↦ u (b.2.cast (P.size_eq_N0_levelSeq n m j hj).symm)) c) =
    P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O U c := by
  have e := torusUnitData_gauge G.lieInput_of_compactSpace (S := P.chainScales n m) (e := P.e)
    (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (n := j) (hn := Nat.succ_le_succ hj)
    (U := U) (u := fun x ↦ (u x : GLN)) (fun x ↦ (u x).2)
  unfold levelCurrentLogDet
  refine Eq.trans (UnitFormData.currentLogDet_congr
    (hS := P.isTranslationInvariant_levelSets n m j hj) e HEq.rfl) ?_
  exact UnitFormData.currentLogDet_gauge hd _ (P.levelUnitData_n_le n m j hj U)
    (P.isKerInvariantSiteAd_levelUnitData hj q u hu) c

/-- The determinant of the level with its own current inserted is gauge invariant on each
Bloch block if the fine gauge transformation is invariant under the lifts of `T_p`
(`S-prop:current-terms` (b)). -/
theorem levelCurrentLogDet_gauge {n m j : ℕ} (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    {U : Config N (P.chainScales n m).size} (hd : (P.levelUnitData n m j hj U).HasMeanTransports)
    (u : Site (P.chainScales n m).size → G.carrier)
    (hu : ∀ t ∈ (planeWave q).ker, ∀ z, u (z + ((P.chainScales n m).cells (n + 1)
        (P.succ_le_chainScales_k m (Fin.last n))).centre t) = u z)
    (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q))) :
    P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
        (U.gauge fun x ↦ (u x : GLN)) (P.levelCurrent n m j hj (U.gauge fun x ↦ (u x : GLN))) =
      P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O U
        (P.levelCurrent n m j hj U) := by
  have hu' : ∀ x, ((u x : G.carrier) : GLN) ∈ G.carrier := fun x ↦ (u x).2
  have e := torusUnitData_gauge G.lieInput_of_compactSpace (S := P.chainScales n m) (e := P.e)
    (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (n := j) (hn := Nat.succ_le_succ hj)
    (U := U) hu'
  unfold levelCurrentLogDet levelCurrent
  refine UnitFormData.currentLogDet_proj_gauge e hd (fun _ ↦ hu' _)
    (P.levelUnitData_n_le n m j hj U) (P.isKerInvariantSiteAd_levelUnitData hj q u hu)

/-- Analyticity at the origin after inserting the current of the configuration in the
determinant (`S-prop:current-terms` (b)).  Near zero the projection onto the invariant
currents fixes the current of the window. -/
theorem eventually_analyticAt_windowCurrentLogDet [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))),
      AnalyticAt ℝ (P.windowCurrentLogDet n m j hj q) 0 := by
  filter_upwards [eventually_analyticAt_levelCurrentLogDet_windowConfig,
    eventually_analyticAt_levelCurrent_windowConfig, eventually_coe_windowLevelCurrent]
    with P hF hJ hcoe n m j hj q
  have hU0 : P.windowConfig n m q 0 = 1 := by
    rw [windowConfig, map_zero, P.chainLandauConfig_zero]
  set C := P.invariantLevelCurrents n m j hj q
  set g := P.windowLevelCurrent n m j hj q
  have hg : AnalyticAt ℝ g 0 :=
    (C.orthogonalProjectionOnto.analyticAt _).comp (hJ n m j hj q)
  have hg0 : g 0 = 0 := by simp [g, windowLevelCurrent, hU0]
  unfold windowCurrentLogDet
  refine Finset.analyticAt_fun_sum _ fun O hO ↦ ?_
  refine ((hF n m j hj q O hO).comp_of_eq (analyticAt_id.prod hg) (Prod.ext rfl hg0)).congr ?_
  filter_upwards [hcoe n m j hj q] with B hb
  simp only [Function.comp_apply, id_eq, g, hb]

/-- On a block, the determinant in the Landau gauge with the current inserted is locally
gauge invariant on fields invariant under `T_p` (`S-prop:current-terms` (b)).  The gauge
transformation on the top torus lifts to one preserving the block. -/
theorem eventually_isLocallyGaugeInvariantOn_levelCurrentLogDet [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1)))
      (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
        AddSubgroup.zmultiples (planeWave q))),
      IsLocallyGaugeInvariantOn G.lieInput_of_compactSpace (planeWave q).ker fun B ↦
        P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
          (P.chainLandauConfig n m B) (P.levelCurrent n m j hj (P.chainLandauConfig n m B)) := by
  filter_upwards [eventually_levelLandauConfig_logField_gauge,
    eventually_isRealRegime_levelUnitData_chainLandauConfig] with P hcov hR n m j hj q O
  have ht : Tendsto (Prod.fst : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) × (Site ((P.chainScales n m).cellNum (n + 1)) →
      G.carrier) → _) (𝓝 (0, 1)) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  filter_upwards [hcov n m n le_rfl (planeWave q).ker,
    ht.eventually (hR n m ⟨j, Nat.lt_succ_of_le hj⟩)] with x hc hx hA hg
  obtain ⟨u, hu, he⟩ := hc hA hg
  rw [chainLandauConfig, he]
  exact P.levelCurrentLogDet_gauge hj q hx.hasMeanTransports u hu O

/-- Constant conjugations leave the current determinant invariant near zero
(`S-prop:current-terms` (c)).  They commute with the average over `T_p`. -/
theorem eventually_windowCurrentLogDet_comp_adField [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))) (w : G.carrier),
      P.windowCurrentLogDet n m j hj q ∘ adField G.lieInput_of_compactSpace _ w =ᶠ[𝓝 0]
        P.windowCurrentLogDet n m j hj q := by
  filter_upwards [eventually_isRealRegime_levelUnitData_chainLandauConfig,
    eventually_levelLandauConfig_adField] with P hR hAd n m j hj q w
  have hd := hR n m ⟨j, Nat.lt_succ_of_le hj⟩
  have ht := tendsto_planeWaveAverage_nhds_zero (LieSpace G.lieInput_of_compactSpace) q
  filter_upwards [ht.eventually (hAd n m n le_rfl w), ht.eventually hd] with B hB hRB
  have hk := kerAverage_adField G.lieInput_of_compactSpace (AddMonoidHom.id _) (planeWave q) w B
  rw [kerAverage_id_planeWave] at hk
  simp only [Function.comp_apply, windowCurrentLogDet, windowConfig, hk, chainLandauConfig, hB]
  exact sum_congr rfl fun O _ ↦ P.levelCurrentLogDet_gauge hj q hRB.hasMeanTransports
    (fun _ ↦ w) (fun _ _ _ ↦ rfl) O

/-- The second order of the current determinant vanishes on gradients on the finite torus
(`S-prop:current-terms` (b), (e)).  The local gauge transformation lifts to one preserving
each block.  Constant conjugation commutes with the average over `T_p` and kills the first
derivative by simplicity. -/
theorem eventually_vanishesOnGradients_windowCurrentLogDet [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))),
      VanishesOnGradients (P.windowCurrentLogDet n m j hj q) := by
  filter_upwards [eventually_isLocallyGaugeInvariantOn_levelCurrentLogDet,
    eventually_windowCurrentLogDet_comp_adField, eventually_analyticAt_windowCurrentLogDet]
    with P hcov hAd hC n m j hj q
  let F := fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
      (P.chainLandauConfig n m B) (P.levelCurrent n m j hj (P.chainLandauConfig n m B))
  have hi : IsLocallyGaugeInvariantOn G.lieInput_of_compactSpace (planeWave q).ker F :=
    IsLocallyGaugeInvariantOn.sum fun O _ ↦ hcov n m j hj q O
  have e : P.windowCurrentLogDet n m j hj q = F ∘ fieldMatrixMap _
      (translationAverage (planeWave q).ker) := rfl
  have hC' := hC n m j hj q
  have hw := hAd n m j hj q
  rw [e] at hC' hw ⊢
  exact vanishesOnGradients_of_isLocallyGaugeInvariantOn hsimple hi hC'.contDiffAt hw

/-- **Finite gauge invariance of the vertex and loop** (`S-prop:current-terms` (c), (e)).
The plane-wave symbol of their sum annihilates `d1sym p` on both sides, including at the
self-opposite labels.  The drift in the second order vanishes since `Θ(1) = 0`. -/
theorem eventually_annihilates_planeWaveSymbol_windowCurrentVertex_add_loop
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))),
      (planeWaveSymbol (fun B ↦ P.windowCurrentVertex n m j hj q B +
        P.windowCurrentLoop n m j hj q B) q).Annihilates (d1sym (momentum q)) := by
  filter_upwards [eventually_analyticAt_windowCurrentLogDet,
    eventually_vanishesOnGradients_windowCurrentLogDet hsimple,
    eventually_polarisation_windowCurrentLogDet] with P hA hV hpol n m j hj q
  have hPi := annihilates_polarisationMatrix_bondGradient (hA n m j hj q).contDiffAt
    (hV n m j hj q) (planeWave q)
  rw [bondGradient_planeWave, ← planeWaveMatrix_mulVec] at hPi
  have he : polarisation (P.windowCurrentLogDet n m j hj q) =
      polarisation (fun B ↦ P.windowCurrentVertex n m j hj q B +
        P.windowCurrentLoop n m j hj q B) := by
    simpa [windowCurrentDrift, P.levelCurrentGradient_one hsimple, levelCurrentPairing] using
      hpol n m j hj q
  rw [← planeWaveSymbol_congr_polarisation he]
  exact hPi.conjTranspose_mul_mul.smul _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
