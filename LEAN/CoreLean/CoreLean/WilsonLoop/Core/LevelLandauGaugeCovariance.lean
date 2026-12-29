module

public import CoreLean.WilsonLoop.Core.GaugeWard
public import CoreLean.WilsonLoop.Core.InvariantGaugeTransform
public import CoreLean.WilsonLoop.Core.LevelCurrentCovariance
public import CoreLean.WilsonLoop.Core.LevelLandauConfigMeans
public import CoreLean.WilsonLoop.Core.LevelLandauGaugeOrbit

/-!
# The terms of the current at the levels along the gauge transformations of the level

Supplement `S-prop:current-total`, "The lift": the term `𝒥^{(j)}` of the current read on the level
`j + 1` has a polarisation which "annihilates the pure gauge fields", from "the invariance of the
coset sums of `𝒥^{(j)}` at `U^L_{j+1}(⟨B'⟩_p)` under the gauge transformations of the level which
commute with `T_p`" and the Ward identity.  This file proves the invariance from two inputs:

* the covariance of the configuration `U^L_{j+1}(B')` of the level in the Landau gauge under the
  gauge transformations `g` of the level `T^{(j+1)}` near the identity: the field of the data
  `(e^{iB'})^g` gives `U^L_{j+1}(B')^u` for a gauge transformation `u` of the fine lattice
  invariant under the lifts of the translations which fix `B'` and `g`
  (`eventually_levelLandauConfig_logField_gauge`: Core `lem:problem-covariance` with
  `thm:minimiser`(ii) give a gauge transformation with values in `G`,
  `eventually_exists_levelLandauConfig_logField_gauge_eq_gauge`, and the mean of its translates
  (`Config.eventually_exists_invariant_gauge_eq`) is invariant);
* the invariance of the terms `𝒥^{(j)}_𝒪` under the gauge transformations of the fine lattice whose
  conjugations commute with `T_p` (`levelBlochCurrentTerm_gauge`).

The periodicity of the conjugations on the fine lattice is read on the levels of upstream's tower
through the centres of the cells (`Scales.ups_add_towerCentreHom`): the site `L^i y` of the fine
lattice of a site `y` of `T^{(i)}` moves by the centre of the cell of `a` when `y` moves by the
reading of `a` on `T^{(i)}`.

## Main statements

* `Scales.ups_add_towerCentreHom`: `L^i(y + a_i) = L^i y + a_0` for the readings `a_i` of a
  translation of a coarse lattice on the levels of the tower.
* `CubeGrid.act_liftSymm_translation_eq_self_iff`: invariance under a lifted translation, read as
  the translation by the centre.
* `ZeroCouplingSetting.eventually_levelLandauConfig_add_centre`: `U^L_{j+1}(B)` is invariant
  under the lifts of the translations which fix `B`.
* `ZeroCouplingSetting.levelBlochCurrentTerm_gauge_of_add_centre`: `𝒥^{(j)}_𝒪` is invariant under
  the gauge transformations whose conjugations are invariant under the lifts of `T_p`.
* `ZeroCouplingSetting.eventually_levelLandauConfig_logField_gauge`: **the configuration of the
  level in the Landau gauge is covariant under the gauge transformations of the level**.
* `ZeroCouplingSetting.eventually_isLocallyGaugeInvariantOn_levelBlochCurrentTerm`: **the terms
  of the current at `U^L_{j+1}` are locally gauge invariant on `T_p`**
  (`IsLocallyGaugeInvariantOn`), the input of the Ward identity
  `vanishesOnGradients_of_isLocallyGaugeInvariantOn`.

## References

* Supplement `S-prop:current-total` ("The lift"), `S-prop:current-terms` (steps (e), (f)),
  `S-sec:symbols` ("Cosets").
* Core `lem:problem-covariance`, `thm:minimiser`(ii), `thm:background-field`, `lem:ward`(ii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages

/-! ### The translations of a coarse lattice on the fine lattice of the tower -/

namespace Scales

variable (S : Scales) {J : ℕ}

/-- **`L^i` carries the readings of a translation of `T^{(J)}` on the levels to its reading on the
fine lattice**: `L^i (y + a_i) = L^i y + a_0`, `i ≤ J`, `a_i = towerCentreHom i a`
(`up_towerCentreHom`, upstream's `LevelsBridge.up_add`). -/
theorem ups_add_towerCentreHom (hJ : J ≤ S.k) (a : Site (S.cellNum J)) :
    ∀ {i : ℕ}, i ≤ J → ∀ y : Site (nn S.blockRadius S.mT S.k i),
      SFCov.ups S.blockRadius S.mT S.k i (y + S.towerCentreHom hJ i a) =
        SFCov.ups S.blockRadius S.mT S.k i y + S.towerCentreHom hJ 0 a
  | 0, _, _ => rfl
  | i + 1, hi, y => by
    simp only [SFCov.ups]
    rw [LevelsBridge.up_add _ _ _ i (by omega), S.up_towerCentreHom hJ hi,
      ups_add_towerCentreHom hJ a (by omega)]

/-- **The reading of a translation of `T^{(J)}` on the fine lattice of the tower is the centre of
its cell** (`towerCentreHom_zero`, read back on the fine lattice). -/
@[simp]
theorem cast_towerCentreHom_zero (hJ : J ≤ S.k) (a : Site (S.cellNum J)) :
    (S.towerCentreHom hJ 0 a).cast S.size_eq_nn.symm = (S.cells J hJ).centre a := by
  rw [S.towerCentreHom_zero hJ, Site.cast_cast, Site.cast_rfl]

end Scales

/-! ### Invariance under translations -/

variable {N : ℕ}

/-- **A configuration is invariant under the lift of a translation iff it is invariant under the
translate by the centre of its vector** (`CubeGrid.act_liftSymm_translation_inv`). -/
theorem CubeGrid.act_liftSymm_translation_eq_self_iff {n : ℕ} [NeZero n] (g : CubeGrid n)
    (a : g.Idx) (U : Config N n) :
    AverageHolo.act (g.liftSymm (LatticeSymm.translation a)).bond U = U ↔
      StraightExtension.translate U (g.centre a) = U := by
  rw [← LatticeSymm.act_inv_eq_self_iff, CubeGrid.act_liftSymm_translation_inv]

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### Gauge transformations of the fine lattice periodic under the lifts of `T_p` -/

/-- **A gauge transformation whose conjugations are invariant under the fine translations by the
centres of the cells of `φ(ker ψ₀)` is invariant under them on every level of the tower**: the
hypothesis of `levelBlochCurrentTerm_gauge`, read through `L^i`
(`Scales.ups_add_towerCentreHom`). -/
theorem adHom_ups_towerTranslationHom {n m : ℕ} {H : Type*} [AddCommGroup H]
    (φ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
    {u : Site (P.chainScales n m).size → G.carrier}
    (hu : ∀ t ∈ ψ₀.ker, ∀ z, LieSpace.adHom G.lieInput_of_compactSpace
      (u (z + ((P.chainScales n m).cells (n + 1)
        (P.succ_le_chainScales_k m (Fin.last n))).centre (φ t))) =
        LieSpace.adHom G.lieInput_of_compactSpace (u z))
    {i : ℕ} (hi : i ≤ n + 1) (t : H) (ht : t ∈ ψ₀.ker) (x : Site (P.levelSize n m i)) :
    LieSpace.adHom G.lieInput_of_compactSpace (u ((SFCov.ups _ _ _ i
        (x + ((P.towerTranslationHom n m i).comp φ) t)).cast (P.chainScales n m).size_eq_nn.symm)) =
      LieSpace.adHom G.lieInput_of_compactSpace
        (u ((SFCov.ups _ _ _ i x).cast (P.chainScales n m).size_eq_nn.symm)) := by
  rw [AddMonoidHom.comp_apply, towerTranslationHom_eq_towerCentreHom,
    Scales.ups_add_towerCentreHom _ _ _ hi, Site.cast_add, Scales.cast_towerCentreHom_zero]
  exact hu t ht _

/-- **The term of the current on a block is invariant under the gauge transformations with values
in `G` whose conjugations commute with the lifts of `T_p`** (Supplement `S-prop:current-total`,
"The lift": "invariant under the gauge transformations with values in `G`", on the cosets those
which commute with `T_p`): for a gauge transformation `u` of the fine lattice whose conjugations
`Ad_u` are invariant under the fine translations by the centres of the cells of `φ(ker ψ₀)`, at a
configuration `U` whose steps up to `j + 1` read means and whose step `j` is in the domain of its
form, `𝒥^{(j)}_O(U^u) = 𝒥^{(j)}_O(U)`, the translations of `T^{(n+1)}` being read on the levels
through `φ` (`levelBlochCurrentTerm_gauge`, `levelBlochLogNormalisation_gauge_of_add_centre`,
`adHom_ups_towerTranslationHom`). -/
theorem levelBlochCurrentTerm_gauge_of_add_centre {n m j : ℕ} (hj : j ≤ n) {H : Type*}
    [AddCommGroup H] [Fintype H] (φ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) {u : Site (P.chainScales n m).size → G.carrier}
    (hu : ∀ t ∈ ψ₀.ker, ∀ z, LieSpace.adHom G.lieInput_of_compactSpace
      (u (z + ((P.chainScales n m).cells (n + 1)
        (P.succ_le_chainScales_k m (Fin.last n))).centre (φ t))) =
        LieSpace.adHom G.lieInput_of_compactSpace (u z))
    {U : Config N (P.chainScales n m).size}
    (hU : StepTransportsGood (Average.InBall P.r) Average.logU (P.towerConfig n m U) (j + 1))
    (hd : (P.levelUnitData n m j hj U).HasMeanTransports)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochCurrentTerm n m (fun i ↦ (P.levelTranslationHom n m i).comp φ)
        (fun i ↦ (P.towerTranslationHom n m i).comp φ) ψ₀ (U.gauge fun x ↦ (u x : GLN)) j O =
      P.levelBlochCurrentTerm n m (fun i ↦ (P.levelTranslationHom n m i).comp φ)
        (fun i ↦ (P.towerTranslationHom n m i).comp φ) ψ₀ U j O := by
  refine P.levelBlochCurrentTerm_gauge _ _ ψ₀ hj u hU
    (fun i hi t ht x ↦ P.adHom_ups_towerTranslationHom φ ψ₀ hu (by omega) t ht x) O ?_
  refine P.levelBlochLogNormalisation_gauge_of_add_centre hj _ ψ₀ u (fun t ht z ↦ ?_) hd O
  rw [AddMonoidHom.comp_apply, P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ (φ t)]
  exact hu t ht z

/-! ### The configuration of the level along the gauge transformations of the level -/

/-- **`U^L_{j+1}(B)` is invariant under the lifts of the translations which fix `B`**, for `B`
near `0`, in the regime, on every torus of the chain and at every level `j + 1 ≤ n + 1`: if `B` is
invariant under the translation of `T^{(j+1)}` by `a`, then `U^L_{j+1}(B)` is invariant under the
fine translation by the centre of the cell of `a` (`eventually_act_levelLandauConfig_eq_self`,
`CubeGrid.act_liftSymm_translation_eq_self_iff`). -/
theorem eventually_levelLandauConfig_add_centre [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n),
      ∀ᶠ B in 𝓝 0, ∀ a : Site ((P.chainScales n m).cellNum (j + 1)),
        (LatticeSymm.translation a).fieldEquiv _ B = B → ∀ μ z,
          P.levelLandauConfig n m j hj B μ
              (z + ((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).centre a) =
            P.levelLandauConfig n m j hj B μ z := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self] with P hP n m j hj
  filter_upwards [hP n m j hj] with B hB a ha
  exact StraightExtension.translate_eq_self_iff.1
    ((CubeGrid.act_liftSymm_translation_eq_self_iff _ _ _).1 (hB a ha))

/-- **The configuration of the level in the Landau gauge is covariant under the gauge
transformations of the level** (Core `lem:problem-covariance` with the uniqueness clause of
`thm:minimiser`(ii), and the mean of `def:group-mean`; Supplement `S-prop:current-total`, "The
lift"): in the regime, on every torus of the chain, at every level `j + 1 ≤ n + 1` and for every
subgroup `S` of the translations of
`T^{(j+1)}`: for a field `B'` of the level near `0` and a gauge transformation `g` of the level
near the identity, both invariant under `S`, the configuration of the field of the data
`(e^{iB'})^g` is `U^L_{j+1}(B')^u`, for a gauge transformation `u` of the fine lattice with values
in `G` which is invariant under the fine translations by the centres of the cells of `S`.

The proof: `U^L_{j+1}(B'') = U^L_{j+1}(B')^u`, `B'' = log((e^{iB'})^g)`, for a gauge
transformation `u` with values in `G`
(`eventually_exists_levelLandauConfig_logField_gauge_eq_gauge`, Core `lem:problem-covariance`,
`thm:minimiser`(ii)); `u` is determined only up to the stabiliser of `U^L_{j+1}(B')`, and need not
be invariant.  But both configurations are invariant under the lifts `τ_c` of the translations
`c ∈ S`, which fix `B'` and `B''` (`eventually_levelLandauConfig_add_centre`,
`logField_expField_gauge_add`), so every translate `u ∘ τ_c` carries the one to the other; and both
are near `1` (`tendsto_levelLandauConfig`).  So the mean of the translates of `u`
(`Config.eventually_exists_invariant_gauge_eq`, Core `def:group-mean`, `lem:group-mean`) is
invariant under the `τ_c` and still carries `U^L_{j+1}(B')` to `U^L_{j+1}(B'')`: the centre of mass
of the source's proof, which trivialises the cocycle `c ↦ u⁻¹ (u ∘ τ_c)` with values in the
stabiliser, also at the degenerate backgrounds where the stabiliser is larger than the centre. -/
theorem eventually_levelLandauConfig_logField_gauge [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ n m : ℕ,
      ∀ (j : ℕ) (hj : j ≤ n)
        (S : AddSubgroup (Site ((P.chainScales n m).cellNum (j + 1)))),
        ∀ᶠ x in 𝓝 ((0 : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
            LieSpace G.lieInput_of_compactSpace),
          (1 : Site ((P.chainScales n m).cellNum (j + 1)) → G.carrier)),
          (∀ s ∈ S, ∀ c : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)),
            x.1 (c.1, c.2 + s) = x.1 c) →
          (∀ s ∈ S, ∀ y, x.2 (y + s) = x.2 y) →
          ∃ u : Site (P.chainScales n m).size → G.carrier,
            (∀ s ∈ S, ∀ z, u (z + ((P.chainScales n m).cells (j + 1)
                (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩)).centre s) = u z) ∧
            P.levelLandauConfig n m j hj
                (logField G.lieInput_of_compactSpace 1
                  ((expField G.lieInput_of_compactSpace 1 x.1).gauge x.2)) =
              (P.levelLandauConfig n m j hj x.1).gauge fun z ↦ (u z : GLN) := by
  filter_upwards [eventually_exists_levelLandauConfig_logField_gauge_eq_gauge,
    eventually_levelLandauConfig_add_centre] with P hex htr n m j hj S
  set hG := G.lieInput_of_compactSpace
  set g := (P.chainScales n m).cells (j + 1) (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩)
  -- the translations of `S` read on the fine lattice
  set φ : Site ((P.chainScales n m).cellNum (j + 1)) →+ Site (P.chainScales n m).size :=
    AddMonoidHom.mk' g.centre g.centre_add
  -- `U^L_{j+1}(B)` is invariant under the lifts of the translations which fix `B`
  have hinv : ∀ᶠ B in 𝓝 0, ∀ s ∈ S, (∀ c : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)),
      B (c.1, c.2 + s) = B c) → ∀ μ z,
        P.levelLandauConfig n m j hj B μ (z + φ s) = P.levelLandauConfig n m j hj B μ z :=
    (htr n m j hj).mono fun B hB s _ hBs ↦
      hB s (LatticeSymm.fieldEquiv_translation_eq_self_iff.2 hBs)
  -- both configurations tend to `1`
  have hfst : Tendsto (Prod.fst : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace hG) × (Site ((P.chainScales n m).cellNum (j + 1)) → G.carrier) → _) (𝓝 (0, 1))
      (𝓝 0) :=
    continuous_fst.tendsto' _ _ rfl
  have hΦ := tendsto_logField_expField_gauge hG (n := (P.chainScales n m).cellNum (j + 1))
  have hV := P.tendsto_levelLandauConfig n m j hj
  filter_upwards [hex n m j hj,
    hfst.eventually (P.eventually_isGField_levelLandauConfig n m j hj), hfst.eventually hinv,
    hΦ.eventually hinv, ((hV.comp hfst).prodMk_nhds (hV.comp hΦ)).eventually
      (Config.eventually_exists_invariant_gauge_eq hG P.isLogRadius (S.map φ))]
    with x ⟨u, hu, he⟩ hG₁ hi₁ hi₂ hrig hA hgS
  -- the mean of the translates of the gauge transformation is invariant
  obtain ⟨v, hv, hvS, hve⟩ := hrig hG₁
    (fun _ hs μ z ↦ by
      obtain ⟨s, hsS, rfl⟩ := AddSubgroup.mem_map.1 hs
      exact hi₁ s hsS (hA s hsS) μ z)
    (fun _ hs μ z ↦ by
      obtain ⟨s, hsS, rfl⟩ := AddSubgroup.mem_map.1 hs
      exact hi₂ s hsS (logField_expField_gauge_add hG (hA s hsS) (hgS s hsS)) μ z)
    u hu he.symm
  exact ⟨fun z ↦ ⟨v z, hv z⟩, fun s hs z ↦ Subtype.ext (hvS _ (AddSubgroup.mem_map_of_mem φ hs) z),
    hve.symm⟩

/-- **The terms of the current at the configuration of the level are locally gauge invariant**
(Supplement `S-prop:current-total`, "The lift": "the invariance of the coset sums of `𝒥^{(j)}` at
`U^L_{j+1}(⟨B'⟩_p)` under the gauge transformations of the level which commute with `T_p`"): in
the regime, on every torus of the chain, at every level `j ≤ n`, for
a group `H` of translations of `T^{(n+1)}` read through `φ` and a character `ψ₀`, the term
`𝒥^{(j)}_𝒪` at `U^L_{j+1}(B')` is locally gauge invariant on the readings of the translations of
`ker ψ₀` (`IsLocallyGaugeInvariantOn`), on every block `𝒪`.

The configuration of the transformed data is `U^L_{j+1}(B')^u` with `u` periodic under the lifts
of `T_p` (`eventually_levelLandauConfig_logField_gauge`), at which `𝒥^{(j)}_𝒪` is unchanged
(`levelBlochCurrentTerm_gauge`, `levelBlochLogNormalisation_gauge_of_add_centre`), the steps
reading means and the data of the step being in the real regime near `0`. -/
theorem eventually_isLocallyGaugeInvariantOn_levelBlochCurrentTerm
    [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ n m : ℕ,
      ∀ (j : ℕ) (hj : j ≤ n)
        {H : Type*} [AddCommGroup H] [Fintype H]
        (φ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
        (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)),
        IsLocallyGaugeInvariantOn G.lieInput_of_compactSpace
          (ψ₀.ker.map ((P.levelTranslationHom n m j).comp φ)) fun B ↦
            P.levelBlochCurrentTerm n m (fun i ↦ (P.levelTranslationHom n m i).comp φ)
              (fun i ↦ (P.towerTranslationHom n m i).comp φ) ψ₀
              (P.levelLandauConfig n m j hj B) j O := by
  filter_upwards [eventually_levelLandauConfig_logField_gauge,
    eventually_isRealRegime_levelUnitData_levelLandauConfig] with P hcov hR n m j hj H _ _ φ ψ₀ O
  have ht : Tendsto (Prod.fst : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace G.lieInput_of_compactSpace) × (Site ((P.chainScales n m).cellNum (j + 1)) →
        G.carrier) → _) (𝓝 (0, 1)) (𝓝 0) :=
    continuous_fst.tendsto' _ _ rfl
  filter_upwards [hcov n m j hj (ψ₀.ker.map ((P.levelTranslationHom n m j).comp φ)),
    ht.eventually (P.eventually_stepTransportsGood_levelLandauConfig n m j hj),
    ht.eventually (hR n m j hj)]
    with x hc hSx hRx hA hg
  obtain ⟨u, hu, he⟩ := hc hA hg
  -- the periodicity of `Ad_u` under the lifts of `T_p`
  have hu' : ∀ t ∈ ψ₀.ker, ∀ z, LieSpace.adHom G.lieInput_of_compactSpace
      (u (z + ((P.chainScales n m).cells (n + 1)
        (P.succ_le_chainScales_k m (Fin.last n))).centre (φ t))) =
      LieSpace.adHom G.lieInput_of_compactSpace (u z) :=
    fun t ht z ↦ congrArg _ <| by
      rw [← P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ (φ t)]
      exact hu _ (AddSubgroup.mem_map_of_mem _ ht) z
  rw [he]
  exact P.levelBlochCurrentTerm_gauge_of_add_centre hj φ ψ₀ hu' hSx hRx.hasMeanTransports O

end ZeroCouplingSetting

end CoreLean.WilsonLoop
