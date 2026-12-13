import CoreLean.ZoneFull
import CoreLean.WilsonLoop.Core.LevelRegularFamily
import CoreLean.WilsonLoop.Core.LocalRegularTerms
import CoreLean.WilsonLoop.Core.TorusIsometryCells
import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance
import CoreLean.WilsonLoop.Core.ZoneFullOrbit

/-!
# The minimal configurations of a level and the covariance of the sum

Core `lem:minimal-sums` studies the minimal configurations of the sequence `𝖲_j` with
`Ω_1 = ⋯ = Ω_j = 𝕋` for the data `e^{iB}`, `B` real near `0`: (i) the moved minimiser
`U_j(e^{iB})` is one of them, and every other one is its transform by a gauge transformation with
values in `G`; (iii) the isometries `r` of the torus which map `T^{(j)}` onto itself map them onto
the minimal configurations for the data `e^{irB}`.  The proof of Supplement
`S-lem:zero-order-family`, the property (iv), reads these facts with [WL]
`lem:zero-coupling-family`: the sum of the family of order zero at a minimal configuration `U` is
`log Z^{(j)}(U)` up to a constant, and `Z^{(j)}(rU) = Z^{(j)}(U)`.

This file proves these facts at the levels `j + 1` of the tori of the chain, in upstream's
language (`MinimalField` of `fullSeq`, `TorusIsometry`, `isometryConfig`), and derives from them
the covariance of the sum (Core `def:regular-terms`(iv), `WilsonLoop.SumCovariant`) for every
family whose sum is `log Z^{(j)}` up to a constant at the minimal configurations.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_minimalField_levelMinimiser`: the moved
  minimiser of a level is upstream's minimal field of `fullSeq` for the data `e^{iιB}`, `B` near
  `0`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_eq_gauge_levelMinimiser_of_minimalField`: every
  minimal configuration for small real data `e^{iB}` is a gauge transform of the moved minimiser
  at a field `B₀` as close to `0` as wanted.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_levelNormalisation_isometryConfig`:
  `Z^{(j)}(rU) = Z^{(j)}(U)` at these minimal configurations.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_minimalField_isometryConfig` (sorried): Core
  `lem:minimal-sums`(iii), the isometries map the minimal configurations to minimal
  configurations.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.sumCovariant_of_sum_eq_log_levelNormalisation`: the
  covariance of the sum of a family whose sum is `log Z^{(j)} - const` at the minimal
  configurations.

## References

* Core `lem:minimal-sums`, `thm:minimiser`(ii), `thm:background-field`(iii), `def:regular-terms`.
* [WL] `lem:zero-coupling-family`; Supplement `S-lem:zero-order-family`, the property (iv).
-/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ZeroCouplingSetting

/-! ### The minimiser of a level as a minimal configuration -/

/-- **The moved minimiser of a level is a minimal configuration of the step** (Core
`def:regular-terms`(iv), `thm:background-field`(iii), `thm:minimiser`(ii)): for good constants
`P₀` on a sequence `R₀` of side `L`, on every torus `𝕋_m` of the chain which admits the step
`n + 1`, at every level `j + 1 ≤ n + 1` and for every pair setting `Q` of `prop:polarisation` at
`P₀` on the sequence of the level, for the real fields `B` of `T^{(j+1)}` near `0` the moved
minimiser `U_{j+1}(e^{iB})` (`levelMinimiser`) is upstream's minimal field of the sequence
`Ω_1 = ⋯ = Ω_{j+1} = 𝕋` (`fullSeq`), with the constant `a^v_0` of `Q`, for the data `e^{iιB}`
(upstream's field `ι B`, `zoneField`, at the bonds of the layers, `zoneFullBond`).

The chart at the trivial pair gives a minimal configuration `C(B)` of the data `e^{iιB}`, a gauge
transform of `e^{ia₀ℋ(ιB)}`; the moved minimiser is another gauge transform of it
(`eventually_levelMinimiser_eq_gauge_zoneE`), hence minimal for the transformed data
(`MinimalField.gauge`), and these are its own data, `e^{iιB}`
(`eventually_levelMinimiser_mem_zoneFibre`). -/
theorem eventually_minimalField_levelMinimiser [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) {j : ℕ} (hj : j ≤ n)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
        GaugeGroup.LieSpace G.lieInput_of_compactSpace),
      MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
        G.lieInput_of_compactSpace Q.P.aV0
        (fun c ↦ expU (Complex.I • dataL G.lieInput_of_compactSpace _
          (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B)
          ((zoneFullBond _ Q (Nat.succ_le_succ hj)).symm c)))
        ((P.levelMinimiser n m j hj B).cast (P.size_eq_N0_levelSeqDom hj)) := by
  obtain ⟨c⟩ := zone_chart_univ _ G.isClosed_mats R₀ P₀ hP₀ _ Q hR₀.symm hSame hϱ hM
    (Nat.succ_pos j) (Nat.succ_le_succ hj)
  have hComplex := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  have haV0 : 0 ≤ Q.P.aV0 := by
    obtain ⟨-, -, -, h, -⟩ := id hP₀
    exact hSame.2.2.2.1 ▸ h.le
  -- upstream's field `ι B` of `B` near `0` is in the domain of the chart
  filter_upwards [P.eventually_levelMinimiser_mem_zoneFibre R₀ hR₀ P₀ hP₀ hm hj Q hSame hϱ hM,
    P.eventually_levelMinimiser_eq_gauge_zoneE R₀ hR₀ P₀ hP₀ hm hj Q hSame hϱ hM c,
    eventually_norm_dataL_zoneField_lt Q _ (P.nn_levelSeqDom hj) (C_d_mul_cubeEps_pos Q)]
    with B hX hw' hB
  obtain ⟨w, hw, hU⟩ := hw'
  set ιB := dataL G.lieInput_of_compactSpace _
    (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B)
  have hιB : ∀ cb, ιB cb ∈ G.lie := fun _ ↦ GaugeGroup.LieSpace.val_mem _
  -- the minimal configuration `C(B)` of the chart, a gauge transform of `e^{ia₀ℋ(ιB)}`
  obtain ⟨u, hu, hmin⟩ : ∃ u : Site (SequenceAverages.N0 (P.levelSeqDom n m j hj)) → Matˣ,
      (∀ x, u x ∈ G.carrier) ∧
        SupportedMinimalField (zoneT _ Q univ (j + 1) (Nat.succ_le_succ hj))
          G.lieInput_of_compactSpace ((zoneT _ Q univ (j + 1) (Nat.succ_le_succ hj)).ef ⁻¹' univ)
          Q.P.aV0 (retainedBackgroundMovedData (zoneV0 _ Q univ (j + 1) (Nat.succ_le_succ hj)) ιB)
          (restrictSupport (zoneT _ Q univ (j + 1) (Nat.succ_le_succ hj)) _
            ((zoneE c ιB).gauge u)) := by
    obtain ⟨-, -, hAll⟩ := c.move
    obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll ιB hB fun cb ↦ G.lie_subset_lieC (hιB cb)
    obtain ⟨-, hu, -, hm⟩ := hreal hιB
    exact ⟨_, hu, hm⟩
  -- the moved minimiser is the transform of `C(B)` by `w u⁻¹`
  have h₁ := (minimalField_full_of_zone _ Q (Nat.succ_le_succ hj) haV0 hmin).gauge hComplex
    (fun x ↦ w x * (u x)⁻¹) fun x ↦ mul_mem (hw x) (inv_mem (hu x))
  have hgauge : ((zoneE c ιB).gauge u).gauge (fun x ↦ w x * (u x)⁻¹) = (zoneE c ιB).gauge w := by
    rw [RetainedSmallField.gauge_gauge]
    simp
  -- whose data are `e^{iιB}`
  convert h₁ using 2
  · rename_i c'
    rw [← h₁.1.2]
    refine Eq.trans ?_ (congrArg (fun U ↦ layerData _ U c') (hU.trans hgauge.symm))
    refine Eq.trans ?_ (congrFun hX.1.2 ((zoneFullBond _ Q (Nat.succ_le_succ hj)).symm c')).symm
    exact (mul_one _).symm.trans
      (congrArg (_ * ·) (congrFun (zoneV0_one _ Q univ (Nat.succ_le_succ hj)) _).symm)
  · exact hU.trans hgauge.symm

/-! ### The orbit of the minimal configurations -/

/-- **Every minimal configuration of a level for small real data is a gauge transform of the moved
minimiser** (Core `lem:minimal-sums`(i), its last assertion, with `thm:minimiser`(ii)): in the
setting of `eventually_minimalField_levelMinimiser`, for every neighbourhood `𝒱` of `0` in the
real fields of `T^{(j+1)}` there is `ε > 0` such that, for every real field `B` on the bonds of
the layers with `‖B‖_∞ ≤ ε` and every configuration `U` of the torus which is upstream's minimal
field of `fullSeq` for the data `e^{iB}`, `U = U_{j+1}(e^{iB₀})^w` for a field `B₀ ∈ 𝒱` (the field
`B`, read on the bonds of `T^{(j+1)}`) and a gauge transformation `w` with values in `G`.

Both `U` and `U_{j+1}(e^{iB₀})` are minimal for the data `e^{iB}`
(`eventually_minimalField_levelMinimiser`), and two such configurations differ by a gauge
transformation (`exists_eq_gauge_of_minimalField_fullSeq`). -/
theorem exists_eq_gauge_levelMinimiser_of_minimalField [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) {j : ℕ} (hj : j ≤ n)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e)
    {𝒱 : Set (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace G.lieInput_of_compactSpace)} (h𝒱 : 𝒱 ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ B : LBond (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj)) → Mat,
      (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) → ∀ U : Config N (P.chainScales n m).size,
      MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
        G.lieInput_of_compactSpace Q.P.aV0 (fun c ↦ expU (Complex.I • B c))
        (U.cast (P.size_eq_N0_levelSeqDom hj)) →
      ∃ B₀ ∈ 𝒱, ∃ w : Site (P.chainScales n m).size → Matˣ, (∀ x, w x ∈ G.carrier) ∧
        U = (P.levelMinimiser n m j hj B₀).gauge w := by
  obtain ⟨r₃, hr₃, horbit⟩ := exists_eq_gauge_of_minimalField_fullSeq G G.lieInput_of_compactSpace
    G.isClosed_mats R₀ P₀ hP₀
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem h𝒱 (P.eventually_minimalField_levelMinimiser hR₀ hP₀ hm hj hSame hϱ hM))
  refine ⟨min r₃ (δ / 2), lt_min hr₃ (half_pos hδ), fun B hB hBε U hU ↦ ?_⟩
  -- the field `B` read on the bonds of `T^{(j+1)}`
  set B₀ : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace G.lieInput_of_compactSpace := fun b ↦
    LieSpace.mk (B (zoneFullBond _ Q _ (levelBondEquiv _ Q _ (P.nn_levelSeqDom hj) b))) (hB _)
  have hι (c) : dataL G.lieInput_of_compactSpace _
      (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B₀)
      ((zoneFullBond _ Q (Nat.succ_le_succ hj)).symm c) = B c :=
    congrArg B ((congrArg (zoneFullBond _ Q _) (Equiv.apply_symm_apply _ _)).trans
      (Equiv.apply_symm_apply _ _))
  obtain ⟨h𝒱B₀, hmin⟩ : B₀ ∈ 𝒱 ∩ _ := hball <| mem_ball_zero_iff.2 <|
    ((pi_norm_le_iff_of_nonneg (half_pos hδ).le).2 fun b ↦ by
      rw [LieSpace.norm_eq_hs, LieSpace.val_mk]
      exact (hs_le_opNorm (NeZero.pos N) _).trans ((hBε _).trans (min_le_right _ _))).trans_lt
      (half_lt_self hδ)
  -- the data of both configurations are `e^{iB}`
  have hdata : (fun c ↦ retainedBackgroundMovedData (zoneV0 _ Q univ (j + 1) (Nat.succ_le_succ hj))
      (dataL G.lieInput_of_compactSpace _
        (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B₀))
      ((zoneFullBond _ Q (Nat.succ_le_succ hj)).symm c)) = fun c ↦ expU (Complex.I • B c) := by
    funext c
    refine (congrArg (_ * ·) (congrFun (zoneV0_one _ Q univ (Nat.succ_le_succ hj)) _)).trans ?_
    rw [Pi.one_apply, mul_one, hι]
  have hdata' : (fun c ↦ expU (Complex.I • dataL G.lieInput_of_compactSpace _
      (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B₀)
      ((zoneFullBond _ Q (Nat.succ_le_succ hj)).symm c))) = fun c ↦ expU (Complex.I • B c) := by
    funext c
    rw [hι]
  replace hmin : MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
      G.lieInput_of_compactSpace Q.P.aV0 (fun c ↦ expU (Complex.I • B c))
      ((P.levelMinimiser n m j hj B₀).cast (P.size_eq_N0_levelSeqDom hj)) := by
    rw [← hdata']
    exact hmin
  obtain ⟨w, hw, -, hUw⟩ := horbit _ Q hR₀.symm hSame hϱ hM (Nat.succ_pos j)
    (Nat.succ_le_succ hj) _ (fun _ ↦ LieSpace.val_mem _)
    ((pi_norm_le_iff_of_nonneg hr₃.le).2 fun b ↦ by
      have := hι (zoneFullBond _ Q _ b)
      simp only [Equiv.symm_apply_apply] at this
      exact (le_of_eq (congrArg norm this)).trans ((hBε _).trans (min_le_left _ _)))
    _ _ (hdata ▸ hU) (hdata ▸ hmin)
  refine ⟨B₀, h𝒱B₀, fun x ↦ w (x.cast (P.size_eq_N0_levelSeqDom hj)), fun x ↦ hw _, ?_⟩
  have key {a b : ℕ} (e : a = b) (U V : Config N a) (w : Site b → Matˣ)
      (h : U.cast e = (V.cast e).gauge w) : U = V.gauge fun x ↦ w (x.cast e) := by
    subst e
    exact h
  exact key (P.size_eq_N0_levelSeqDom hj) U _ w hUw

/-! ### The normalisation at the minimal configurations -/

/-- **`Z^{(j)}` is invariant under the symmetries of `T^{(j+1)}` along the orbit of the moved
minimiser** near `0` (the proof of Supplement `S-lem:zero-order-family`(iv)): for `B` near `0`,
every isometry `h` of `T^{(j+1)}` and every gauge transformation `w` with values in `G`,
`Z^{(j)}(ĥ⁻¹(U_{j+1}(e^{iB})^w)) = Z^{(j)}(U_{j+1}(e^{iB})^w)`, `ĥ` the lift of `h` to the fine
lattice.  The transform `ĥ⁻¹(U^w) = (ĥ⁻¹U)^{w ∘ ĥ⁻¹}` (`LatticeSymm.act_bond_gauge`), and
`ĥ⁻¹U_{j+1}(e^{iB})` is a gauge transform of `U_{j+1}(e^{i hB})` (`levelMinimiser_latticeSymm`);
`Z^{(j)}` is gauge invariant where the transports are means (`gaussianNormalisation_gauge`), which
holds near `0` for all the finitely many `h` at once, and
`Z^{(j)}(U_{j+1}(e^{i hB})) = Z^{(j)}(U_{j+1}(e^{iB}))`
(`levelNormalisation_levelMinimiser_comp_latticeSymm`). -/
theorem eventually_levelNormalisation_act_gauge_levelMinimiser (P : ZeroCouplingSetting G L)
    {n m j : ℕ} (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) :
    ∀ᶠ B in 𝓝 0, ∀ (h : LatticeSymm ((P.chainScales n m).cellNum (j + 1)))
      (w : Site (P.chainScales n m).size → Matˣ), (∀ x, w x ∈ G.carrier) →
      P.levelNormalisation n m j hj (AverageHolo.act
          (((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).liftSymm h)⁻¹.bond
          ((P.levelMinimiser n m j hj B).gauge w)) =
        P.levelNormalisation n m j hj ((P.levelMinimiser n m j hj B).gauge w) := by
  have hmean := eventually_hasMeanTransports_levelUnitData_levelMinimiser P hm hj
  filter_upwards [hmean, eventually_all.2 fun h : LatticeSymm _ ↦
      ((h.fieldEquiv (LieSpace G.lieInput_of_compactSpace)).continuous.tendsto' 0 0
        (map_zero _)).eventually hmean,
    eventually_all.2 fun h ↦ levelNormalisation_levelMinimiser_comp_latticeSymm P hm hj le_rfl h]
    with B h₀ h₁ h₂ h w hw
  obtain ⟨u, -, hU⟩ := P.levelMinimiser_latticeSymm hm hj h B
  have h₁' := h₁ h
  rw [hU] at h₁'
  -- `Z^{(j)}(ĥ⁻¹U_{j+1}(e^{iB})) = Z^{(j)}(U_{j+1}(e^{i hB}))`
  have e := gaussianNormalisation_gauge _ h₁' (u := fun x ↦ ((u x : G.carrier) : _)⁻¹)
    fun x ↦ G.carrier.inv_mem (u x).2
  rw [RelativeAverage.gauge_gauge_inv] at e
  have hd := (hasMeanTransports_torusUnitData_gauge_iff _ fun x ↦ (u x).2).1 h₁'
  refine (congrArg _ (LatticeSymm.act_bond_gauge _ _ _)).trans
    ((gaussianNormalisation_gauge _ hd fun x ↦ hw _).trans (e.trans ?_))
  have h₂' : P.levelNormalisation n m j hj (P.levelMinimiser n m j hj
      (h.fieldEquiv (LieSpace G.lieInput_of_compactSpace) B)) =
      P.levelNormalisation n m j hj (P.levelMinimiser n m j hj B) := by
    have := h₂ h
    simp only [Function.comp_apply] at this
    exact this
  rw [← hU]
  exact h₂'.trans (gaussianNormalisation_gauge _ h₀ hw).symm

/-- **`Z^{(j)}(rU) = Z^{(j)}(U)` at the minimal configurations of a level** (the proof of
Supplement `S-lem:zero-order-family`(iv), the step `log Z^{(j)}(rU) = log Z^{(j)}(U)`): in the
setting of `eventually_minimalField_levelMinimiser` there is `ε > 0` such that, for every
isometry `r` of the torus which maps `T^{(j+1)}` onto itself (`TorusIsometry`), every real field
`B` on the bonds of the layers with `‖B‖_∞ ≤ ε` and every configuration `U` of the torus which is
upstream's minimal field of `fullSeq` for the data `e^{iB}`, `Z^{(j)}(rU) = Z^{(j)}(U)`, `rU` the
transport of `U` (`isometryConfig`).

`U` is a gauge transform of the moved minimiser near `0`
(`exists_eq_gauge_levelMinimiser_of_minimalField`), `r` is the lift of an isometry of
`T^{(j+1)}` (`TorusIsometry.isometryConfig_cast`), and `Z^{(j)}` is invariant along the orbit
(`eventually_levelNormalisation_act_gauge_levelMinimiser`). -/
theorem exists_levelNormalisation_isometryConfig [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) {j : ℕ} (hj : j ≤ n)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry (P.levelSeqDom n m j hj) (j + 1))
      (B : LBond (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj)) → Mat),
      (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) → ∀ U : Config N (P.chainScales n m).size,
      MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
        G.lieInput_of_compactSpace Q.P.aV0 (fun c ↦ expU (Complex.I • B c))
        (U.cast (P.size_eq_N0_levelSeqDom hj)) →
      P.levelNormalisation n m j hj ((isometryConfig (P.levelSeqDom n m j hj) r
          (U.cast (P.size_eq_N0_levelSeqDom hj))).cast (P.size_eq_N0_levelSeqDom hj).symm) =
        P.levelNormalisation n m j hj U := by
  obtain ⟨ε, hε, horbit⟩ := P.exists_eq_gauge_levelMinimiser_of_minimalField hR₀ hP₀ hm hj hSame
    hϱ hM (eventually_levelNormalisation_act_gauge_levelMinimiser P hm hj)
  refine ⟨ε, hε, fun r B hB hBε U hU ↦ ?_⟩
  obtain ⟨B₀, hB₀, w, hw, rfl⟩ := horbit B hB hBε U hU
  rw [TorusIsometry.isometryConfig_cast r (Nat.succ_le_succ hj), Config.cast_cast,
    Config.cast_rfl]
  exact hB₀ (r.cellSymm (Nat.succ_le_succ hj)) w hw

/-! ### The isometries and the minimal configurations -/

/-- **The isometries of the torus map the minimal configurations of a level to minimal
configurations** (Core `lem:minimal-sums`(iii), its first assertion): in the setting of
`eventually_minimalField_levelMinimiser`, for every `ε > 0` there is `δ > 0` such that, for every
isometry `r` of the torus which maps `T^{(j+1)}` onto itself, every real field `B` on the bonds
of the layers with `‖B‖_∞ ≤ δ` and every configuration `U` which is upstream's minimal field of
`fullSeq` for the data `e^{iB}`, the transport `rU` is a minimal field for data `e^{iB'}` with
`B'` real and `‖B'‖_∞ ≤ ε`.

The source gives `B' = rB`, `(rB)(rc) = B(c)`, with `‖rB‖_∞ = ‖B‖_∞`: the averages of `rU` are
the transports of those of `U` (Core `lem:average`(iv)), and the action and the regular
configurations are invariant under `r`.  In upstream's language the data `layerData` are read
along fixed paths, which `r` does not map to the paths of the image bonds; the averages are
covariant (`fieldAverage_pullback`) and are the data at the regular configurations
(`layerData_eq_toLayer_iff`).  A second route: `U = U_{j+1}(e^{iB₀})^w` with `w` fixing the
determining set (`exists_eq_gauge_of_minimalField_fullSeq`), and
`rU = U_{j+1}(e^{i hB₀})^{u⁻¹ (w ∘ ĥ⁻¹)}` with `u ∈ 𝒢_𝐁` (`levelMinimiser_latticeSymm`), a
transformation equal to `1` at the ends of the bonds of the layer, so that `rU` has the data of
`U_{j+1}(e^{i hB₀})`. -/
theorem exists_minimalField_isometryConfig [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) {j : ℕ} (hj : j ≤ n)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ (r : TorusIsometry (P.levelSeqDom n m j hj) (j + 1))
      (B : LBond (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj)) → Mat),
      (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ δ) →
      ∀ U : Config N (SequenceAverages.N0 (P.levelSeqDom n m j hj)),
      MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
        G.lieInput_of_compactSpace Q.P.aV0 (fun c ↦ expU (Complex.I • B c)) U →
      ∃ B' : LBond (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj)) → Mat,
        (∀ c, B' c ∈ G.lie) ∧ (∀ c, ‖B' c‖ ≤ ε) ∧
        MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
          G.lieInput_of_compactSpace Q.P.aV0 (fun c ↦ expU (Complex.I • B' c))
          (isometryConfig (P.levelSeqDom n m j hj) r U) := by
  sorry

/-! ### The covariance of the sum -/

/-- **The sum of a family which gives `log Z^{(j)}` at the minimal configurations is covariant**
(Core `def:regular-terms`(iv); the proof of Supplement `S-lem:zero-order-family`(iv)): in the
setting of `eventually_minimalField_levelMinimiser`, if the sum over the points of `T^{(j+1)}` of
a family `𝐄` is `log Z^{(j)}(U) - const` at the minimal configurations `U` for the data `e^{iB}`,
`B` real with `‖B‖_∞ ≤ ε` (the hypothesis of `IsNormalisationFamily`), then `𝐄` has the property
(iv): `Σ_z 𝐄(rU, z) = log Z^{(j)}(rU) - const = log Z^{(j)}(U) - const = Σ_z 𝐄(U, z)`, `rU`
being again minimal for small real data (`exists_minimalField_isometryConfig`) and
`Z^{(j)}(rU) = Z^{(j)}(U)` (`exists_levelNormalisation_isometryConfig`). -/
theorem sumCovariant_of_sum_eq_log_levelNormalisation [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) {j : ℕ} (hj : j ≤ n)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) {α₀ α₁ : ℝ}
    {E : TermFamily (N := N) (P.levelSeqDom n m j hj)} {const : ℂ}
    (hE : ∃ ε : ℝ, 0 < ε ∧
      ∀ B : LBond (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj)) → Mat,
      (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) → ∀ U : Config N (P.chainScales n m).size,
      MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
        G.lieInput_of_compactSpace Q.P.aV0 (fun c ↦ expU (Complex.I • B c))
        (U.cast (P.size_eq_N0_levelSeqDom hj)) →
      ∑ᶠ (z : Tor (ellT (P.levelSeqDom n m j hj).L (P.levelSeqDom n m j hj).mT))
          (_ : z ∈ (P.levelSeqDom n m j hj).TL (j + 1)),
          regularSumAt G.lieInput_of_compactSpace (j + 1) E
            (U.cast (P.size_eq_N0_levelSeqDom hj)) z =
        (Real.log (P.levelNormalisation n m j hj U) : ℂ) - const) :
    SumCovariant Q (j + 1) α₀ α₁ E := by
  have hsize := P.size_eq_N0_levelSeqDom (m := m) hj
  obtain ⟨ε₁, hε₁, hE⟩ := hE
  obtain ⟨ε₂, hε₂, hZ⟩ := P.exists_levelNormalisation_isometryConfig hR₀ hP₀ hm hj hSame hϱ hM
  refine sumCovariant_of_sum_eq
    (fun U ↦ (Real.log (P.levelNormalisation n m j hj (U.cast hsize.symm)) : ℂ) - const)
    (fun _ ↦ ⟨ε₁, hε₁, fun B hB hBε U hU ↦ ?_⟩) (fun _ ↦ ⟨ε₂, hε₂, fun r B hB hBε U hU ↦ ?_⟩)
    (fun _ ↦ P.exists_minimalField_isometryConfig hR₀ hP₀ hm hj hSame hϱ hM)
  · have hUU : (U.cast hsize.symm).cast hsize = U := by rw [Config.cast_cast, Config.cast_rfl]
    have h := hE B hB hBε (U.cast hsize.symm) (Eq.mpr (congrArg (MinimalField
      (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj)) G.lieInput_of_compactSpace
      Q.P.aV0 (fun c ↦ expU (Complex.I • B c))) hUU) hU)
    rwa [hUU] at h
  · have hUU : (U.cast hsize.symm).cast hsize = U := by rw [Config.cast_cast, Config.cast_rfl]
    have h := hZ r B hB hBε (U.cast hsize.symm) (Eq.mpr (congrArg (MinimalField
      (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj)) G.lieInput_of_compactSpace
      Q.P.aV0 (fun c ↦ expU (Complex.I • B c))) hUU) hU)
    rw [hUU] at h
    rw [h]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
