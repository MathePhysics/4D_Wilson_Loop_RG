module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.ChainPairSetting
public import CoreLean.WilsonLoop.Core.PolarisationDictionary
public import CoreLean.WilsonLoop.Core.SeqDomComparison
public import CoreLean.WilsonLoop.Core.ZeroCouplingStep
public import CoreLean.WilsonLoop.Core.ZoneChartOrbit

@[expose] public section

/-!
# The minimiser of a level is a gauge transform of upstream's chart — `thm:background-field`(iii)

Core `def:polarisation` evaluates the family of a step at `U_j(e^{iB})`, the configuration of
`thm:background-field`(iii) at the trivial pair.  Our minimiser of the level `j + 1` of a torus of
the chain (`ZeroCouplingSetting.levelMinimiser`, the minimal configuration of the data `e^{iB}`
in the axial gauge of the mean transports) and upstream's chart (`zoneE c`, the configuration
`e^{ia₀ℋ(B)}` of a `ZoneChart` on the minimal sequence `zoneT` of the torus) are two
parametrisations of the same orbit: for real `B` near `0` the first is the transform of the
second by a gauge transformation with values in `G`.  The orbit is that of the regular critical
configurations of the data `e^{iB}` (Core `thm:minimiser`(ii),
`RetainedSmallField.exists_eq_gauge_zoneE`), and our minimiser lies in it: it is regular and
critical for the torus sequence of the level (`IsStepSetting.axialCriticalField_stepBackground`),
hence for the minimal sequence of the torus, which has the same domains
(`prop:comparison`(i), `CriticalField.of_Ω_subset`, `RegularField.of_Ω_subset`), and its data are
upstream's `e^{iB}` read through `zoneField` (`layerRows_zoneTorusBond`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.zoneTorusBond`: the bonds of the layers of the minimal sequence
  of the torus are those of the torus sequence of the same order.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.toSeqDom_torus_Ω`, `zoneT_Ω_torus`: the domains of the torus
  sequence of the order `p` and of the minimal sequence of the torus of the order `p`.
* `CoreLean.WilsonLoop.DomainSeq.layerRows_zoneTorusBond`: the rows of a field of `T^{(p)}` are
  upstream's field of it (`zoneField`).
* `CoreLean.WilsonLoop.eventually_norm_dataL_zoneField_lt`: upstream's field `ιB` of a real field
  `B` near `0` is small; with `RetainedSmallField.C_d_mul_cubeEps_pos`, it lies in the domain of
  upstream's charts.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_levelMinimiser_mem_zoneFibre`: the minimiser
  of the level is regular and critical in the fibre of upstream's data `e^{iιB}` on the minimal
  sequence of the torus.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_levelMinimiser_eq_gauge_zoneE`: **the
  minimiser of the level is a gauge transform of upstream's `e^{ia₀ℋ(B)}`**, for every pair
  setting of `prop:polarisation` and every chart at the trivial pair.

## References

* Core `thm:background-field`(iii), `thm:minimiser`(ii), `prop:comparison`(i),
  `def:polarisation`.
-/

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  RetainedSmallField _root_.CoreLean.GaugeGroup

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- The domains of the torus sequence of the order `p`, read as upstream's sequence. -/
theorem toSeqDom_torus_Ω (p : ℕ) (hp : p ≤ S.k) (i : ℕ) :
    (torus S e he R p hp).toSeqDom.Ω i = if i ≤ p then univ else ∅ := by
  by_cases h : i ≤ p
  · rw [ite_eq_left h, toSeqDom_Ω, torus_Ω_of_le h, Scales.toTorus_univ]
    rfl
  · rw [ite_eq_right h, toSeqDom_Ω, torus_Ω_of_lt (Nat.lt_of_not_ge h), Scales.toTorus_empty]
    rfl

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {p : ℕ} {hp : p ≤ S.k}
  (Q : PairSetting hG (torus S e he R p hp).toSeqDom)

/-- **The minimal sequence of the torus of the order `p` has the domains of the torus sequence of
the order `p`** (upstream's `zone_univ_Ω_eq`): `𝕋` up to `p`, empty after. -/
theorem zoneT_Ω_torus (i : ℕ) :
    (zoneT _ Q univ p hp).Ω i = (torus S e he R p hp).toSeqDom.Ω i :=
  (zone_univ_Ω_eq _ Q hp i).trans (toSeqDom_torus_Ω p hp i).symm

/-- A bond of the torus is a bond of the layers of the minimal sequence of the torus of the order
`p` iff it is one of the torus sequence of the order `p` (upstream's `isLayerBond_zone_iff` for
`fullSeq`): the two sequences have the same domains (`zoneT_Ω_torus`). -/
theorem isLayerBond_zoneT_torus_iff (q : ℕ × Tor (ellT S.L S.mT) × Fin 4) :
    SequenceIndex.IsLayerBond (zoneT _ Q univ p hp) q ↔
      SequenceIndex.IsLayerBond (torus S e he R p hp).toSeqDom q := by
  unfold SequenceIndex.IsLayerBond
  rw [zoneT_Ω_torus, zoneT_Ω_torus]
  rfl

/-- **The bonds of the layers of the minimal sequence of the torus of the order `p` are those of
the torus sequence of the order `p`**: both are the bonds of `T^{(p)}` (upstream's
`zoneFullBond` for upstream's sequence `fullSeq`).  Upstream's `fullSeq (torus …).toSeqDom p hp`
and the torus sequence agree as sequences of domains, but not by definition (the domains of the
torus sequence are `Scales.toTorus` of ours); this copy of `zoneFullBond` lands in the bonds of
the torus sequence directly, which avoids casts along that equality. -/
def zoneTorusBond : LBond (zoneT _ Q univ p hp) ≃ LBond (torus S e he R p hp).toSeqDom :=
  Equiv.subtypeEquivRight (isLayerBond_zoneT_torus_iff Q)

@[simp]
theorem zoneTorusBond_val (c : LBond (zoneT _ Q univ p hp)) : (zoneTorusBond Q c).val = c.val :=
  rfl

/-- The data of a configuration on the layers of the minimal sequence of the torus are its data on
the layers of the torus sequence (upstream's `layerData_zoneFull` for `fullSeq`). -/
theorem layerData_zoneTorusBond (U : Config N (SequenceAverages.N0 (torus S e he R p hp).toSeqDom))
    (c : LBond (zoneT _ Q univ p hp)) :
    layerData (torus S e he R p hp).toSeqDom U (zoneTorusBond Q c) =
      layerData (zoneT _ Q univ p hp) U c :=
  rfl

/-- **The rows of a field of `T^{(p)}` are upstream's field of it**: on the torus sequence of the
order `p`, the row (`layerRows`) of a field `B` of `𝔤` on the bonds of `T^{(p)}` at a bond of the
layers is the value at the corresponding bond of upstream's field `ι B` (`zoneField`, read in
`M_N(ℂ)` by `dataL`). -/
theorem layerRows_zoneTorusBond (B : Fin 4 × Site (S.cellNum p) → LieSpace hG)
    (c : LBond (zoneT _ Q univ p hp)) :
    (torus S e he R p hp).layerRows hG p B (zoneTorusBond Q c) =
      dataL hG _ (zoneField _ Q hp ((torus S e he R p hp).cellNum_eq_nn hp).symm B) c := by
  obtain ⟨y, κ, rfl⟩ : ∃ y κ, c = zoneBond _ Q hp y κ := ⟨_, _, eq_zoneBond _ Q hp c⟩
  obtain ⟨y', rfl⟩ : ∃ y' : Site (S.cellNum p),
      y = y'.cast ((torus S e he R p hp).cellNum_eq_nn hp) :=
    ⟨y.cast ((torus S e he R p hp).cellNum_eq_nn hp).symm, (Site.cast_cast_symm _ _).symm⟩
  have hb : (κ, y') ∈ (torus S e he R p hp).layerBonds p hp := by simp [mem_layerBonds]
  have hc : zoneTorusBond Q (zoneBond _ Q hp (y'.cast ((torus S e he R p hp).cellNum_eq_nn hp)) κ)
      = (torus S e he R p hp).toLBond hp (κ, y') hb :=
    Subtype.ext (Prod.ext rfl (Prod.ext ((torus S e he R p hp).levelPoint_cast hp y') rfl))
  rw [hc, dataL_apply, layerRows_apply, lieRows_toLBond _ _ _ hb, Pi.single_eq_same]
  refine Eq.trans ?_ (congrArg Subtype.val (zoneField_zoneBond _ Q hp _ B _ κ)).symm
  rw [LieSpace.coe_toLieC, Site.cast_cast, Site.cast_rfl]

/-- **The data `e^{iB}` of the torus sequence are upstream's data `e^{iιB}` of the chart at the
trivial pair**: at a bond of the layers of the minimal sequence of the torus, the data `e^{iB}`
moved from the trivial configuration (`retainedBackgroundMovedData 1` of the rows of `B`) are
upstream's data moved from the trivial pair `zoneV0` at the field `ι B` (`zoneField`). -/
theorem retainedBackgroundMovedData_zoneTorusBond (B : Fin 4 × Site (S.cellNum p) → LieSpace hG)
    (c : LBond (zoneT _ Q univ p hp)) :
    retainedBackgroundMovedData 1 ((torus S e he R p hp).layerRows hG p B) (zoneTorusBond Q c) =
      retainedBackgroundMovedData (zoneV0 _ Q univ p hp)
        (dataL hG _ (zoneField _ Q hp ((torus S e he R p hp).cellNum_eq_nn hp).symm B)) c := by
  simp only [retainedBackgroundMovedData, layerRows_zoneTorusBond]
  exact congrArg (_ * ·) (congrFun (zoneV0_one _ Q univ hp) c).symm

end DomainSeq

/-! ### The radius of upstream's chart and the fields near `0` -/

section ZoneField

open MultiscaleAverages

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)

/-- The constant `ε = a^v_1'/C'_d` of upstream's cube chart is positive. -/
theorem _root_.CoreLean.RetainedSmallField.cubeEps_pos : 0 < cubeEps S Q :=
  div_pos Q.P.aV1'_pos Q.P.C_d'_pos

/-- The radius `C_d ε` of the domain of upstream's charts (`zoneE`, `zoneHK`) is positive. -/
theorem _root_.CoreLean.RetainedSmallField.C_d_mul_cubeEps_pos : 0 < Q.P.C_d * cubeEps S Q :=
  mul_pos (one_pos.trans_le Q.P.one_le_C_d) (cubeEps_pos Q)

variable {j : ℕ} (hj : j ≤ S.k) {c : ℕ} (h : nn (hS S) S.mT S.k j = c)

/-- Upstream's field `ιB` of a real field `B` of `T^{(j)}` tends to `0` with `B`. -/
theorem tendsto_zoneField : Tendsto (zoneField S Q hj h) (𝓝 0) (𝓝 0) :=
  (zoneField S Q hj h).continuous.tendsto' 0 0 (map_zero _)

/-- For a real field `B` of `T^{(j)}` near `0`, upstream's field `ιB`, as a field of `𝔤^c`, has
norm below any given `r > 0`; for `r = C_d ε` (`C_d_mul_cubeEps_pos`), `ιB` lies in the domain of
upstream's charts. -/
theorem eventually_norm_dataL_zoneField_lt {r : ℝ} (hr : 0 < r) :
    ∀ᶠ B in 𝓝 0, ‖dataL hG _ (zoneField S Q hj h B)‖ < r := by
  simp only [norm_dataL]
  exact (tendsto_zoneField Q hj h).norm.eventually_lt_const (by rwa [norm_zero])

end ZoneField

/-! ### The minimiser of a level and upstream's chart -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The minimiser of a level is regular and critical in the fibre of upstream's chart** (Core
`def:step-setting`, `thm:minimiser`(i), `prop:comparison`(i)): for good constants `P₀` on a sequence
`R₀` of side `L`, for every setting `P`, on every torus `𝕋_m` of the chain which admits the step
`n + 1`, at every level `j + 1 ≤ n + 1` and for every pair setting `Q` of `prop:polarisation` at
`P₀` on the sequence of the level (`levelSeqDom`), for the real fields `B` of `T^{(j+1)}` near `0`
the moved minimiser `U_{j+1}(e^{iB})` (`levelMinimiser`), read on the minimal sequence of the torus
(`zoneT`), has upstream's data `e^{iιB}` moved from the trivial pair (`zoneV0`, at upstream's field
`ι B`, `zoneField`), is regular with the constant `a^v_0` of `Q` and is critical.

It is regular and critical with the data `e^{iB}` for the torus sequence of the level
(`IsStepSetting.axialCriticalField_stepBackground`), hence for the minimal sequence of the torus,
which has the same domains (`CriticalField.of_Ω_subset`, `RegularField.of_Ω_subset`), and its
data are upstream's (`retainedBackgroundMovedData_zoneTorusBond`). -/
theorem ZeroCouplingSetting.eventually_levelMinimiser_mem_zoneFibre (P : ZeroCouplingSetting G L)
    (R₀ : SeqDom) (hR₀ : R₀.L = L) (P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L)
    (hP₀ : P₀.Good) {n m : ℕ} (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) {j : ℕ}
    (hj : j ≤ n) (Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj))
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
        LieSpace G.lieInput_of_compactSpace),
      (P.levelMinimiser n m j hj B).cast (P.size_eq_N0_levelSeqDom hj) ∈
          DataFibre (zoneT _ Q univ (j + 1) (Nat.succ_le_succ hj)) G
            (retainedBackgroundMovedData (zoneV0 _ Q univ (j + 1) (Nat.succ_le_succ hj))
              (dataL G.lieInput_of_compactSpace _
                (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B))) ∧
        RegularField (zoneT _ Q univ (j + 1) (Nat.succ_le_succ hj)) G.lieInput_of_compactSpace
          ((P.levelMinimiser n m j hj B).cast (P.size_eq_N0_levelSeqDom hj)) Q.P.aV0 ∧
        CriticalField (zoneT _ Q univ (j + 1) (Nat.succ_le_succ hj)) G.lieInput_of_compactSpace
          ((P.levelMinimiser n m j hj B).cast (P.size_eq_N0_levelSeqDom hj)) := by
  obtain ⟨-, -, -, haV0, -, -, -⟩ := id hP₀
  have hLe : L ≤ L ^ P.e :=
    le_trans (by nlinarith [Nat.one_le_pow Q.mc L (by have := P.three_le_L; omega)]) hM
  have hL3 := P.three_le_L
  have h27 := P.twentySeven_le_R
  -- the constant `ε` of the regularity of the data, with `B₃ ε` below `a^v_0` and `c₂`
  obtain ⟨ε, hε, hε4⟩ : ∃ ε : ℝ, 0 < ε ∧
      4 * P.K.B₃ * ε = min (min P₀.aV0 (regAvgSmallConst G P.r L)) P.K.a₁v :=
    ⟨_, div_pos (lt_min (lt_min haV0 (regAvgSmallConst_pos G P.isLogRadius.pos (by omega)))
      P.K.a₁v_pos) (by linarith [P.K.one_le_B₃]), mul_div_cancel₀ _ (by linarith [P.K.one_le_B₃])⟩
  have hB₃ε : P.K.B₃ * ε ≤ 4 * P.K.B₃ * ε := by nlinarith [P.K.one_le_B₃]
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := hε4 ▸ min_le_right _ _
  have hεa : ε ≤ P.K.a₁v := by nlinarith [P.K.one_le_B₃]
  have hαa : P.K.B₃ * ε ≤ P₀.aV0 :=
    hB₃ε.trans (hε4 ▸ (min_le_left _ _).trans (min_le_left _ _))
  have hαc : P.K.B₃ * ε ≤ regAvgSmallConst G P.r L :=
    hB₃ε.trans (hε4 ▸ (min_le_left _ _).trans (min_le_right _ _))
  filter_upwards [P.eventually_isStepSetting_levelStepPoint hm hj hLe hε h₄] with B hs
  have hs : (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ hj)).IsStepSetting P.isLogRadius G.lieInput_of_compactSpace P.K.a₀v
      P.K.a₁v P.K.B₃ L j (Data.expLayer G.lieInput_of_compactSpace (j + 1) B) ε := hs
  -- `U_{j+1}(e^{iB})` is regular and critical with the data `e^{iB}` for the torus sequence
  have hU := hs.axialCriticalField_stepBackground le_rfl (by linarith [P.K.one_le_B₃]) hεa hαc
  rw [DomainSeq.toLayer_expLayer] at hU
  -- hence for the minimal sequence of the torus, with upstream's data `e^{iι B}`
  have hRM : 2 * L ≤ P.R * L ^ P.e := by nlinarith
  obtain ⟨-, hRMz, -⟩ := zone_setting_facts G G.lieInput_of_compactSpace R₀ P₀ hP₀ _ Q hR₀.symm
    hSame hϱ hM (Nat.succ_pos j) (Nat.succ_le_succ hj) (isCubeUnion_univ _ _ j)
  have hΩ : ∀ i (x : Site (SequenceAverages.N0 (P.levelSeqDom n m j hj))),
      (zoneT _ Q univ (j + 1) (Nat.succ_le_succ hj)).ef x ∈
        (zoneT _ Q univ (j + 1) (Nat.succ_le_succ hj)).Ω i →
      (P.levelSeqDom n m j hj).ef x ∈ (P.levelSeqDom n m j hj).Ω i :=
    fun i x hx ↦ (Set.ext_iff.1 (DomainSeq.zoneT_Ω_torus (S := P.chainScales n m)
      (p := j + 1) (hp := Nat.succ_le_succ hj) Q i) _).1 hx
  have hQa : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  refine ⟨⟨hU.mem_dataFibre.1, funext fun c ↦ ?_⟩, hQa ▸ ?_, ?_⟩
  · exact (DomainSeq.layerData_zoneTorusBond Q _ c).symm.trans
      ((congrFun hU.mem_dataFibre.2 (DomainSeq.zoneTorusBond Q c)).trans
        (DomainSeq.retainedBackgroundMovedData_zoneTorusBond Q B c))
  · exact RegularField.of_Ω_subset (S := P.levelSeqDom n m j hj)
      (T := zoneT _ Q univ (j + 1) (Nat.succ_le_succ hj)) G.lieInput_of_compactSpace rfl rfl rfl
      hΩ (α := P₀.aV0) haV0.le (retained_regularField_mono _ _ _ hαa hU.regularField)
  · exact CriticalField.of_Ω_subset (S := P.levelSeqDom n m j hj)
      (T := zoneT _ Q univ (j + 1) (Nat.succ_le_succ hj)) G.lieInput_of_compactSpace rfl rfl rfl
      hRM hRMz hΩ hU.criticalField

/-- **The minimiser of a level is a gauge transform of upstream's `e^{ia₀ℋ(B)}`** (Core
`thm:background-field`(iii) with `thm:minimiser`(ii), `def:polarisation`): for good constants
`P₀` on a sequence `R₀` of side `L`, for every setting `P`, on every torus `𝕋_m` of the chain which
admits the step `n + 1`, at every level `j + 1 ≤ n + 1`, for every pair setting `Q` of
`prop:polarisation` at `P₀` on the sequence of the level (`levelSeqDom`) and every chart `c` at its
trivial pair, for the real fields `B` of `T^{(j+1)}` near `0` the moved minimiser `U_{j+1}(e^{iB})`
(`levelMinimiser`) is the transform of upstream's `e^{ia₀ℋ(ιB)}` (`zoneE c`, at upstream's field
`ι B`, `zoneField`) by a gauge transformation with values in `G`.  No condition of the regime is
needed: the block size of the pair setting, `2(27 + L)L^{m_c} ≤ L^e`, makes `L ≤ L^e`.

The proof is the Core's: `U_{j+1}(e^{iB})` is regular and critical with the data `e^{iB}` for the
torus sequence of the level, hence for the minimal sequence of the torus, which has the same
domains (`prop:comparison`(i), `eventually_levelMinimiser_mem_zoneFibre`); so it lies in the orbit
of the configuration of the chart (`thm:minimiser`(ii),
`RetainedSmallField.exists_eq_gauge_zoneE`). -/
theorem ZeroCouplingSetting.eventually_levelMinimiser_eq_gauge_zoneE (P : ZeroCouplingSetting G L)
    (R₀ : SeqDom) (hR₀ : R₀.L = L) (P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L)
    (hP₀ : P₀.Good) {n m : ℕ} (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) {j : ℕ}
    (hj : j ≤ n) (Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj))
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e)
    (c : ZoneChart (P.levelSeqDom n m j hj) Q univ (j + 1) (Nat.succ_le_succ hj)) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
        LieSpace G.lieInput_of_compactSpace),
      ∃ w : Site (SequenceAverages.N0 (P.levelSeqDom n m j hj)) → Matˣ,
        (∀ x, w x ∈ G.carrier) ∧
          (P.levelMinimiser n m j hj B).cast (P.size_eq_N0_levelSeqDom hj) =
            (zoneE c (dataL G.lieInput_of_compactSpace _
              (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B))).gauge w := by
  obtain ⟨r₃, hr₃, horb⟩ := exists_eq_gauge_zoneE G _ G.isClosed_mats R₀ P₀ hP₀
  -- upstream's field `ι B` of `B` near `0` is in the domain of the orbit and of the chart
  filter_upwards [P.eventually_levelMinimiser_mem_zoneFibre R₀ hR₀ P₀ hP₀ hm hj Q hSame hϱ hM,
    eventually_norm_dataL_zoneField_lt Q _ (P.nn_levelSeqDom hj) hr₃,
    eventually_norm_dataL_zoneField_lt Q _ (P.nn_levelSeqDom hj) (C_d_mul_cubeEps_pos Q)]
    with B hX hB₃ hB
  -- the minimiser lies in the orbit of the configuration of the chart
  exact horb _ Q hR₀.symm hSame hϱ hM (Nat.succ_pos j) (Nat.succ_le_succ hj) c _
    (fun _ ↦ LieSpace.val_mem _) hB₃.le hB _ hX.1 hX.2.1 hX.2.2

end CoreLean.WilsonLoop
