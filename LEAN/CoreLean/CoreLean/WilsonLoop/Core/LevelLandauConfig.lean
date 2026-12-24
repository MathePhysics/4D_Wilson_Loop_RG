module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.LandauTrivialFieldTranslation
public import CoreLean.WilsonLoop.Core.LayerRowsTranslation
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance

@[expose] public section

/-!
# The configuration in the Landau gauge on the tori of the chain

Step 1 of the proof of Supplement `S-prop:one-loop-window` passes from the moved minimiser
`U_k(e^{iτB})`, in the axial gauge, to the configuration `U(τ) = e^{ia₀𝓗_k(τB)}` in the Landau gauge
(the paragraph before `S-lem:top-taylor`): the two differ by a gauge transformation with values in
`G` (`S-lem:level-lift`(i), Core `eq:moved-minimiser`), so the normalisations `Z^{(j)}` agree at
them; and `U(τ)`, unlike the minimiser, commutes with the translations of `T^{(k)}`
(`S-lem:top-taylor`(i)), so that each `log Z^{(j)}` splits over the Bloch cosets.

This file defines `U(B)` at every level `j + 1 ≤ n + 1` of the torus `𝕋_m` of the chain, from the
Landau-gauge background field at the trivial base (`RetainedVariational.trivialLandauConfig`,
`Core/LandauTrivialField.lean`), and proves the gauge relation and the equality of the
normalisations.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelLandauConfig P n m j hj B`: `U_{j+1}(B)`, the
  configuration in the Landau gauge of the data `e^{iB}` of the level `j + 1`;
  `chainLandauConfig P n m B` its last level, `U(B)` of the Supplement.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_axialCriticalField_levelMinimiser`:
  `U_{j+1}(e^{iB})` is a regular critical configuration of the data `e^{iB}` in the axial gauge,
  with any given constant, for `B` near `0`.
* `CoreLean.WilsonLoop.eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`:
  `U_{j+1}(e^{iB})` is the transform of `U_{j+1}(B)` by a gauge transformation with values in `G`.
* `CoreLean.WilsonLoop.eventually_levelNormalisation_levelLandauConfig`:
  `Z^{(i)}(U_{j+1}(B)) = Z^{(i)}(U_{j+1}(e^{iB}))` for `i ≤ j`, in particular
  `Z^{(i)}(U(B)) = Z^{(i)}(U_{n+1}(e^{iB}))` (`eventually_levelNormalisation_chainLandauConfig`).
* `CoreLean.WilsonLoop.levelLandauConfig_translate`: `U_{j+1}(B)` commutes with the translations
  of `T^{(j+1)}` (the part of `S-lem:top-taylor`(i) on the configuration, at real fields).

## Implementation notes

* **Real fields.**  `U_{j+1}(B)` is defined for the real fields `B` of `T^{(j+1)}`, as
  `levelMinimiser` is.  `RetainedVariational.trivialLandauField` is holomorphic near `0`, but on
  the complex rows the chosen family is determined only through the identity theorem, which is not
  used here, and off the rows with values in `𝔤^c` it is arbitrary; the Supplement's `U(τ)` for
  complex `τ` is not yet read from it.
* **The choice.**  `U_{j+1}(B)` is read from a chosen trivial Landau family; on the real `B` near
  `0` it does not depend on the choice (`RetainedVariational.exists_trivialLandauField_spec`).

## References

* Supplement `S-prop:one-loop-window` (Step 1), `S-sec:symbols`, `S-lem:top-taylor`(i),
  `S-lem:level-lift`(i).
* Core `thm:background-field`, `eq:moved-minimiser`, `thm:minimiser`(ii), `def:unit-form`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The configuration in the Landau gauge of the data `e^{iB}` at the level `j + 1 ≤ n + 1`** on
the torus `𝕋_m` of the chain for the step `n + 1` (Core `eq:moved-minimiser` at the trivial base;
the configuration `U(τ) = e^{ia₀𝓗_k(τB)}` of the Supplement, `S-sec:symbols`): the configuration
`e^{ia₀𝓗(𝔟_B)}` of the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{j+1}` (`trivialLandauConfig`) at the rows
of the field `B` of `T^{(j+1)}` (`DomainSeq.layerRows`).  Its transform by a gauge transformation
with values in `G` is `levelMinimiser` for `B` near `0`
(`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`). -/
def levelLandauConfig (n m j : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Config N (P.chainScales n m).size :=
  (trivialLandauConfig
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
        (Nat.succ_le_succ hj)).toSeqDom G.lieInput_of_compactSpace
      ((DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
        (Nat.succ_le_succ hj)).layerRows G.lieInput_of_compactSpace (j + 1) B)).cast
    (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ hj)).size_eq_N0.symm

/-- **`U(B)`, the configuration in the Landau gauge of the last level** on the torus `𝕋_m` of the
chain (Supplement, `S-sec:symbols`: `U(τ) = e^{ia₀𝓗_k(τB)}`, `k = n + 1`). -/
abbrev chainLandauConfig (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Config N (P.chainScales n m).size :=
  P.levelLandauConfig n m n le_rfl B

/-- **`U_{j+1}(e^{iB})` is a regular critical configuration of the data `e^{iB}` in the axial
gauge, with any given constant `α > 0`, for `B` near `0`** (Core `thm:minimiser`(i), (ii),
`def:axial-gauge`): for every setting with `L ≤ L^e`, on every torus of the chain which admits the
step `n + 1` and at every level `j + 1 ≤ n + 1`.  The point of the step at the data `e^{iB}` is in
the setting of a step for `B` near `0` with a constant `ε` so small that `B₃ ε ≤ α`
(`eventually_isStepSetting_levelStepPoint`), where the background is a regular critical
configuration in the axial gauge (`DomainSeq.IsStepSetting.axialCriticalField_stepBackground`). -/
theorem eventually_axialCriticalField_levelMinimiser (hLe : L ≤ L ^ P.e) {n m j : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ B in 𝓝 0, AxialCriticalField
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
        (Nat.succ_le_succ hj)).toSeqDom G.lieInput_of_compactSpace α
      (retainedBackgroundMovedData 1
        ((DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
          (Nat.succ_le_succ hj)).layerRows G.lieInput_of_compactSpace (j + 1) B))
      RelativeAverage.oneC
      ((P.levelMinimiser n m j hj B).cast
        (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
          (Nat.succ_le_succ hj)).size_eq_N0) := by
  have hL3 := P.three_le_L
  have hB₃ := P.K.one_le_B₃
  set α₀ := min α (regAvgSmallConst G P.r L)
  have hα₀ : 0 < α₀ := lt_min hα (regAvgSmallConst_pos G P.isLogRadius.pos (by omega))
  set ε := min α₀ P.K.a₁v / (4 * P.K.B₃)
  have h4 : 4 * P.K.B₃ * ε = min α₀ P.K.a₁v := mul_div_cancel₀ _ (by positivity)
  have hε : 0 < ε := div_pos (lt_min hα₀ P.K.a₁v_pos) (by positivity)
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := h4 ▸ min_le_right _ _
  have hαε : P.K.B₃ * ε ≤ α₀ := by nlinarith [min_le_left α₀ P.K.a₁v]
  have hεa : ε ≤ P.K.a₁v := by nlinarith
  filter_upwards [P.eventually_isStepSetting_levelStepPoint hm hj hLe hε h₄] with B hs
  have hs : (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ hj)).IsStepSetting P.isLogRadius G.lieInput_of_compactSpace P.K.a₀v
      P.K.a₁v P.K.B₃ L j (Data.expLayer G.lieInput_of_compactSpace (j + 1) B) ε := hs
  have hU := hs.axialCriticalField_stepBackground le_rfl (by linarith) hεa
    (hαε.trans (min_le_right _ _))
  rw [DomainSeq.toLayer_expLayer] at hU
  exact hU.mono (hαε.trans (min_le_left _ _))

end ZeroCouplingSetting

/-- **`U_{j+1}(e^{iB})` is a gauge transform of the configuration `U_{j+1}(B)` in the Landau gauge**
(Supplement `S-lem:level-lift`(i) and the paragraph before `S-lem:top-taylor`; Core
`thm:background-field`(iii), `eq:moved-minimiser`, `thm:minimiser`(ii)): in the regime, on every
torus of the chain which admits the step `n + 1` and at every level `j + 1 ≤ n + 1`, for the real
fields `B` of `T^{(j+1)}` near `0` there is a gauge transformation `u` of the fine lattice with
values in `G` such that the moved minimiser `U_{j+1}(e^{iB})` (`levelMinimiser`) is the transform by
`u` of `U_{j+1}(B) = e^{ia₀𝓗(𝔟_B)}` (`levelLandauConfig`).

The proof: `U_{j+1}(B)` has a transform with values in `G` which is the only regular critical
configuration of the data `e^{iB}` in the axial gauge (`exists_trivialLandauField_spec`), and
`U_{j+1}(e^{iB})` is such a configuration
(`ZeroCouplingSetting.eventually_axialCriticalField_levelMinimiser`). -/
theorem eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, ∃ u : Site (P.chainScales n m).size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ x, u x ∈ G.carrier) ∧
            P.levelMinimiser n m j hj B = (P.levelLandauConfig n m j hj B).gauge u := by
  obtain ⟨Mc, aV0, haV0, hspec⟩ := exists_trivialLandauField_spec G.lieInput_of_compactSpace
    G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, max Mc L, fun P _ h ↦ h⟩]
    with P hMc n m hm j hj
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
    (Nat.succ_le_succ hj)
  obtain ⟨-, -, hax⟩ := hspec D.toSeqDom rfl (le_of_max_le_left hMc) P.twentySeven_le_R
  have ht : Tendsto (D.layerRows G.lieInput_of_compactSpace (j + 1)) (𝓝 0) (𝓝 0) :=
    (D.layerRows G.lieInput_of_compactSpace (j + 1)).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [ht.eventually hax, P.eventually_axialCriticalField_levelMinimiser
    (le_of_max_le_right hMc) hm hj haV0] with B hB hU
  obtain ⟨w, hw, -, huniq⟩ := hB fun c ↦ DomainSeq.lieRows_mem_lie _ c
  refine ⟨fun x ↦ w (x.cast D.size_eq_N0), fun x ↦ hw _, ?_⟩
  have key := congrArg (Config.cast D.size_eq_N0.symm) (huniq _ hU)
  rw [Config.cast_gauge] at key
  simp only [Config.cast_cast, Config.cast_rfl] at key
  exact key

/-- **`Z^{(i)}` at the configuration in the Landau gauge is `Z^{(i)}` at the moved minimiser**
(Step 1 of the proof of Supplement `S-prop:one-loop-window`: "each normalisation `Z^{(j)}` is
invariant under the gauge transformations with values in `G`, and `U(τ)` is a transform of
`U_k(e^{iτB})` by such a transformation"): in the regime, on every torus of the chain which admits
the step `n + 1`, at every level `j + 1 ≤ n + 1` and every step `i ≤ j`,
`Z^{(i)}(U_{j+1}(B)) = Z^{(i)}(U_{j+1}(e^{iB}))` for the real fields `B` of `T^{(j+1)}` near `0`.
The transports read by the form of the step `i` are means at `U_{j+1}(e^{iB})`
(`eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le`), where `Z^{(i)}` is gauge
invariant (`gaussianNormalisation_gauge`), and `U_{j+1}(B)` is the transform of `U_{j+1}(e^{iB})` by
a gauge transformation with values in `G`
(`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`). -/
theorem eventually_levelNormalisation_levelLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ i j (hi : i ≤ j) (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, P.levelNormalisation n m i (hi.trans hj) (P.levelLandauConfig n m j hj B) =
          P.levelNormalisation n m i (hi.trans hj) (P.levelMinimiser n m j hj B) := by
  filter_upwards [eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig] with P hP n m hm
    i j hi hj
  filter_upwards [hP n m hm j hj,
    eventually_hasMeanTransports_levelUnitData_levelMinimiser_of_le P hm hj hi] with B ⟨u, hu, hB⟩
    hmean
  have h := gaussianNormalisation_gauge _ hmean (u := fun x ↦ (u x)⁻¹) fun x ↦
    G.carrier.inv_mem (hu x)
  rwa [hB, RelativeAverage.gauge_gauge_inv, ← hB] at h

/-- **`Z^{(i)}(U(B)) = Z^{(i)}(U_{n+1}(e^{iB}))`** for every step `i ≤ n`, in the regime, on every
torus of the chain which admits the step `n + 1`, for the real fields `B` of `T^{(n+1)}` near `0`:
the last level of `eventually_levelNormalisation_levelLandauConfig`.  These are the terms of the
Gaussian total `ℒ_{n+1}` (`gaussianTotal`) at `U(B)`. -/
theorem eventually_levelNormalisation_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ i (hi : i ≤ n),
        ∀ᶠ B in 𝓝 0, P.levelNormalisation n m i hi (P.chainLandauConfig n m B) =
          P.levelNormalisation n m i hi (P.chainMinimiser n m B) := by
  filter_upwards [eventually_levelNormalisation_levelLandauConfig] with P hP n m hm i hi
  exact hP n m hm i n hi le_rfl

/-- **`U_{j+1}(B)` commutes with the translations of `T^{(j+1)}`** (Supplement
`S-lem:top-taylor`(i): "`A(τ)` … commute[s] with the translations of `T^{(k)}`", in part): in the
regime, on every torus of the chain which admits the step `n + 1`, at every level `j + 1 ≤ n + 1`
and for every translation `h` of `T^{(j+1)}` by a site `a`, the configuration in the Landau gauge
of the translated field `hB` is the translate by the lift `ĥ` of `h` to the fine lattice of that
of `B`, for `B` near `0`.  In particular `U_{j+1}(B)` is invariant under the translations which
fix `B`.  Compare `ZeroCouplingSetting.levelMinimiser_latticeSymm`, where the minimiser in the
axial gauge commutes with the symmetries only up to a gauge transformation.

This covers only the configuration `U_{j+1}(B) = e^{ia₀𝓗(𝔟_B)}`, at the real fields `B` near `0`,
which is what Step 1 of `S-prop:one-loop-window` uses.  It says nothing about the field `A(τ)`
itself, about `J(τ)` or `B_k(τB)`, or about complex `τ`.

The source's proof: at the trivial pair the operators of the Landau gauge, the averages and the
remainder of the constraint commute with the translations, so the Landau critical field does.  In
Lean the lift of the translation is an isometry of the torus sequence
(`DomainSeq.isoData_torus`), which moves the rows of `B` to those of `hB`
(`DomainSeq.layerRows_torus_fieldEquiv_translation`); the translate of the chosen family is again a
trivial Landau family, so it agrees with `trivialLandauField` near `0`
(`RetainedVariational.exists_trivialLandauField_translate`). -/
theorem levelLandauConfig_translate [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n)
        (a : Site ((P.chainScales n m).cellNum (j + 1))),
        ∀ᶠ B in 𝓝 0, P.levelLandauConfig n m j hj ((LatticeSymm.translation a).fieldEquiv _ B) =
          AverageHolo.act (((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).liftSymm
            (LatticeSymm.translation a))⁻¹.bond (P.levelLandauConfig n m j hj B) := by
  obtain ⟨Mc, hθ⟩ := exists_trivialLandauField_translate G.lieInput_of_compactSpace
    G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, max Mc L, fun P _ h ↦ h⟩]
    with P hMc n m _ j hj a
  -- the statement reads `j + 1 ≤ k` from `Nat.succ_le_succ hj : j.succ ≤ n.succ`, along which
  -- `rw` fails; the proof works with `hk`
  have hk : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1) hk
  have hd := DomainSeq.isoData_torus RetainedSmallField.SignedPerm.idPerm hk
    (D.ef_cast_centre_mem_TL hk a)
  have ht : Tendsto (D.layerRows G.lieInput_of_compactSpace (j + 1)) (𝓝 0) (𝓝 0) :=
    (D.layerRows G.lieInput_of_compactSpace (j + 1)).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [ht.eventually
    (hθ D.toSeqDom rfl (le_of_max_le_left hMc) P.twentySeven_le_R hd)] with B hB
  obtain ⟨-, hU⟩ := hB fun c ↦ DomainSeq.lieRows_mem_lie _ c
  refine Eq.trans ?_ (CubeGrid.act_liftSymm_translation_inv ((P.chainScales n m).cells (j + 1) hk)
    a (P.levelLandauConfig n m j hj B)).symm
  change (trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace
      (D.layerRows G.lieInput_of_compactSpace (j + 1)
        ((LatticeSymm.translation a).fieldEquiv _ B))).cast D.size_eq_N0.symm =
    StraightExtension.translate ((trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace
      (D.layerRows G.lieInput_of_compactSpace (j + 1) B)).cast D.size_eq_N0.symm)
      (((P.chainScales n m).cells (j + 1) hk).centre a)
  rw [DomainSeq.layerRows_torus_fieldEquiv_translation, hU, Config.cast_translate, Site.cast_cast,
    Site.cast_rfl]

end CoreLean.WilsonLoop
