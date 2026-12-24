module

public import CoreLean.QLie
public import CoreLean.SS6c
public import CoreLean.WilsonLoop.Core.LevelBlochFunctional
public import CoreLean.WilsonLoop.Core.LandauBlochNormalisation
public import CoreLean.WilsonLoop.Core.NormsContinuous
public import CoreLean.WilsonLoop.Core.ScalesCellCentres
public import CoreLean.WilsonLoop.Core.SignedPermPairTransport
public import CoreLean.WilsonLoop.Core.UnitConfigAnalytic

@[expose] public section

/-!
# The steps of the levels preserve the `𝔤`-valued forms

Core `prop:relative-average`: at a configuration with values in `G`, the relative average
`𝓜_V(B)` of a form `B` with values in `𝔤` is a field with values in `G` near `1`, so that its
logarithm `(1/i) Log 𝓜_V(tB)` has values in `𝔤` for small real `t`, and its linear part `Q(V)` maps
the `𝔤`-valued forms to `𝔤`-valued ones.  Upstream proves the first statement at the
configurations whose plaquettes are near `1` (`QLie.rayLie_of_regular`, from
`relative_average_lie`) and the last at the trivial configuration
(`RetainedUnit.Qcomp_oneC_mem_lie`).  This file states the last at every configuration with values
in `G` whose plaquettes are near `1`, for the steps `Q(M^i(U))` of the levels
(`exists_pos_forall_Qstep_mem_lie`), and discharges with it the hypothesis of `seqComp_levelStep`:
the composite `Q̃_{j-1} ⋯ Q̃_0` of the real steps of the levels is the compression of
`L^{2j} Q_j(U)` (`exists_pos_seqComp_levelStep`, and
`ZeroCouplingSetting.exists_pos_seqComp_chainLevelStep` on the tori of the chain), in particular
at the configuration `U(B)` in the Landau gauge for `B` near `0`, whose averages are near `1`.

## Main statements

* `CoreLean.QLie.exists_pos_forall_rayLie`: `(1/i) Log 𝓜_V(tB) ∈ 𝔤` for small real `t`, at every
  bond of a configuration with values in `G` whose plaquettes are within a fixed distance of `1`.
* `CoreLean.WilsonLoop.exists_pos_forall_Qstep_mem_lie`: **`Q(V)` preserves the `𝔤`-valued
  forms** at such a configuration of a level.
* `CoreLean.WilsonLoop.exists_pos_seqComp_levelStep`: **`Q̃_{j-1} ⋯ Q̃_0` is the compression of
  `L^{2j} Q_j(U)`** when the averaged configurations `M^i(U)`, `i < j`, are such configurations.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_pos_seqComp_chainLevelStep`: the same at the
  levels of the chain, for a configuration `U` with values in `G`.
* `CoreLean.WilsonLoop.eventually_tendsto_Mpow_chainLandauConfig`: the averaged configurations of
  `U(B)` tend to `1` as `B → 0`;
  `CoreLean.WilsonLoop.eventually_hs_plaq_Mpow_chainLandauConfig_sub_one_le`: so do their
  plaquettes.
* `CoreLean.WilsonLoop.eventually_seqComp_chainLevelStep_chainLandauConfig`: **at `U(B)`, for `B`
  near `0`, `Q̃_{j-1} ⋯ Q̃_0` is the compression of `L^{2j} Q_j(U(B))`**, the hypothesis of
  `seqComp_levelStep` discharged at the configuration of Step 1 of `S-prop:one-loop-window`.

## Implementation notes

* `Q̃_j` here is the real compression of the step `Q(M^j U)` of the levels (`levelStep`,
  `chainLevelStep`), not the Supplement's `\tilde Q`, the plain average.
* `U(B)` is read from the Landau-gauge background field at the trivial base
  (`Core/LandauTrivialField.lean`).

## References

* Core `prop:relative-average`, `eq:linear-part`, `eq:composite-linear-part`,
  `lem:average`(i).
* Supplement `S-sec:symbols` ("The operators").
-/

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace QLie

/-- **The logarithm of the relative average of a `𝔤`-valued form stays in `𝔤` along real rays at
a configuration with values in `G` near `1`** (Core `prop:relative-average`): there is a number
`c > 0`, depending on `G` and `h` only, such that at every configuration `V` with values in `G` of
a lattice with `n ≥ 4h + 4` points per side whose plaquettes are within `c` of `1` in the
Hilbert–Schmidt norm, `RayLie` holds at every bond (`rayLie_of_regular` at the form `0`). -/
theorem exists_pos_forall_rayLie (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] (V : Config N n), LatticeKappa.IsGField G V →
      4 * h + 4 ≤ n → (∀ μ ν z, hs (((plaq V μ ν z : GLN) : Mat) - 1) ≤ c) →
        ∀ y μ, RayLie G V y μ h := by
  choose c hc hray using rayLie_of_regular G hGc h
  refine ⟨univ.inf' univ_nonempty c, (lt_inf'_iff _).2 fun μ _ ↦ hc μ, ?_⟩
  intro n _ V hV hn hplaq y μ
  refine hray μ V hV hn y _ 0 ((lt_inf'_iff _).2 fun μ _ ↦ hc μ).le le_rfl
    (inf'_le _ (mem_univ μ)) (hc μ).le (fun μ' ν' z _ ↦ hplaq μ' ν' z) 0
    (fun _ _ ↦ G.zero_mem_lie) (fun _ _ _ ↦ by simp) V fun ν z _ _ ↦ ?_
  rw [AverageHolo.moveC_zero]

end QLie

namespace WilsonLoop

open MultiscaleAverages GaugeGroup

/-- **The linear part of the relative average of a level preserves the `𝔤`-valued forms near `1`**
(Core `prop:relative-average`, `eq:linear-part`): there is `c > 0`, depending on `G` and `h`
only, such that at every configuration `V` with values in `G` of the level `j` of upstream's tower,
with `nn j ≥ 4h + 4` and plaquettes within `c` of `1`, `Q(V)B` has values in `𝔤` for every form
`B` with values in `𝔤` (`QLie.Qlin_mem_lie`, `QLie.exists_pos_forall_rayLie`).  Upstream's
`RetainedUnit.Qcomp_oneC_mem_lie` is the case `V = 1`. -/
theorem exists_pos_forall_Qstep_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m k j : ℕ} (V : Config N (nn h m k j)), LatticeKappa.IsGField G V →
      4 * h + 4 ≤ nn h m k j → (∀ μ ν z, hs (((plaq V μ ν z : GLN) : Mat) - 1) ≤ c) →
        ∀ B : Form1 N (nn h m k j), (∀ μ x, B μ x ∈ G.lie) →
          ∀ μ y, Qstep h m k j V B μ y ∈ G.lie := by
  obtain ⟨c, hc, hray⟩ := QLie.exists_pos_forall_rayLie G hGc h
  exact ⟨c, hc, fun V hV hn hplaq B hB μ y ↦
    QLie.Qlin_mem_lie hG hGc (hray V hV hn hplaq _ μ) fun ρ z ↦ hB ρ z⟩

/-- **The composite of the real steps of the levels is the compression of `L^{2j} Q_j(U)`** (Core
`eq:composite-linear-part`, Supplement `S-sec:symbols`): there is `c > 0`, depending on `G` and
`h` only, such that if the averaged configurations `M^i(U)`, `i < j`, have their values in `G`,
`nn i ≥ 4h + 4` points per side and plaquettes within `c` of `1`, then
`Q̃_{j-1} ⋯ Q̃_0 = proj ∘ L^{2j} Q_j(U) ∘ val` (`seqComp_levelStep`, whose hypothesis holds by
`exists_pos_forall_Qstep_mem_lie`). -/
theorem exists_pos_seqComp_levelStep [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m k : ℕ) (inN : GLN → Prop) (log : GLN → Mat)
      (U : Config N (nn h m k 0)) (j : ℕ),
      (∀ i < j, LatticeKappa.IsGField G (Mpow h m k inN log U i) ∧ 4 * h + 4 ≤ nn h m k i ∧
        ∀ μ ν z, hs (((plaq (Mpow h m k inN log U i) μ ν z : GLN) : Mat) - 1) ≤ c) →
      seqComp (levelStep hG h m k inN log U) j =
        LieSpace.compressForm1L2 hG
          ((((2 * h + 1 : ℕ) : ℂ) ^ (2 * j) • Qcomp h m k inN log U j).restrictScalars ℝ) := by
  obtain ⟨c, hc, hQ⟩ := exists_pos_forall_Qstep_mem_lie hG hGc h
  exact ⟨c, hc, fun m k inN log U j hU ↦ seqComp_levelStep hG h m k inN log U fun i hi ↦
    hQ _ (hU i hi).1 (hU i hi).2.1 (hU i hi).2.2⟩

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The composite of the steps of the levels of the chain is the compression of
`L^{2j} Q_j(U)`**
(Core `eq:composite-linear-part`, Supplement `S-sec:symbols`, "The operators": the `j`-fold average
of the functionals `F_j` is the linear part `Q_j(U)` of the relative average of the order `j`):
there is `c > 0`, depending on `G` and `L` only, such that for every setting, on every torus of
the chain for the step `n + 1`, at every configuration `U` with values in `G` and every level
`j ≤ n + 1` such that the averaged configurations `M^i(U)`, `i < j`, have plaquettes within `c` of
`1`, the composite `Q̃_{j-1} ⋯ Q̃_0` of the steps of the levels (`chainLevelStep`) is the
compression of `L^{2j} Q_j(U)`.  The averages of a
configuration with values in `G` have values in `G` (`isGField_Mpow_inBall`). -/
theorem exists_pos_seqComp_chainLevelStep :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : ZeroCouplingSetting G L) (n m : ℕ)
      (U : Config N (P.chainScales n m).size), LatticeKappa.IsGField G U → ∀ j ≤ n + 1,
      (∀ i < j, ∀ μ ν z, hs (((plaq (Mpow (P.chainScales n m).blockRadius
        (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU
          (P.towerConfig n m U) i) μ ν z : GLN) : Mat) - 1) ≤ c) →
      seqComp (P.chainLevelStep n m U) j =
        LieSpace.compressForm1L2 G.lieInput_of_compactSpace
          ((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ (2 * j) •
            Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
              (Average.InBall P.r) Average.logU (P.towerConfig n m U) j).restrictScalars ℝ) := by
  obtain ⟨c, hc, hseq⟩ := exists_pos_seqComp_levelStep G.lieInput_of_compactSpace
    G.isClosed_mats ((L - 1) / 2)
  refine ⟨c, hc, fun P n m U hU j hj hplaq ↦ ?_⟩
  rw [show (L - 1) / 2 = (P.chainScales n m).blockRadius from rfl] at hseq
  exact hseq _ _ _ _ _ j fun i hi ↦
    ⟨isGField_Mpow_inBall P.isLogRadius (show i ≤ n + 1 by omega)
        ((LatticeKappa.isGField_cast _).2 hU),
      (P.chainScales n m).four_mul_blockRadius_add_four_le_nn (show i < n + 1 by omega),
      hplaq i hi⟩

end ZeroCouplingSetting

/-! ### The averaged configurations of `U(B)` are near `1` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

open SequenceIndex RetainedVariational in
/-- **The averaged configurations of `U(B)` tend to `1` as `B → 0`** (the paragraph before
Supplement `S-lem:top-taylor`: `U(τ) = e^{ia₀𝓗_k(τB)}` with `𝓗_k` holomorphic and `𝓗_k(0) = 0`;
Core `lem:average-domain`(ii)): in the regime, on every torus of the chain for the step `n + 1`
and at every level `i ≤ n + 1`, the averaged configuration `M^i(U(B))` tends to `1` as the real
field `B` of `T^{(n+1)}` tends to `0`.  The Landau-gauge field of the rows is holomorphic at `0`
with the value `0` (`exists_trivialLandauField_spec`), so `M^i` of the configuration of the rows
`Y` is holomorphic at `Y = 0`, where it is `1` (`MultiscaleAverages.analyticAt_Mpow_inBall_apply`,
`Mpow_inBall_one`), and the rows of `B` tend to `0` with `B`. -/
theorem eventually_tendsto_Mpow_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ i ≤ n + 1,
      Tendsto (fun B ↦ Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT
        (P.chainScales n m).k (Average.InBall P.r) Average.logU
          (P.towerConfig n m (P.chainLandauConfig n m B)) i) (𝓝 0) (𝓝 1) := by
  obtain ⟨Mc, _, _, hspec⟩ := exists_trivialLandauField_spec G.lieInput_of_compactSpace
    G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩]
    with P hMc n m i hi
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
    (Nat.succ_le_succ le_rfl)
  obtain ⟨⟨han, h0, -⟩, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  -- the averaged configuration of the configuration in the Landau gauge of the rows `Y`
  let W : (LBond D.toSeqDom → Mat) → Config N (P.levelSize n m 0) := fun Y ↦
    P.towerConfig n m ((trivialLandauConfig D.toSeqDom G.lieInput_of_compactSpace Y).cast
      D.size_eq_N0.symm)
  have hW : ∀ σ w, AnalyticAt ℂ (fun Y ↦ ((W Y σ w : GLN) : Mat)) 0 := fun σ w ↦ by
    simp only [W, ZeroCouplingSetting.towerConfig, Config.cast_cast, Config.cast_apply,
      trivialLandauConfig]
    exact (RelativeAverage.moveC_analyticAt _ _ σ _).comp
      (han.const_smul (c := PairConcrete.aC D.toSeqDom))
  have hW1 : W 0 = 1 := by
    simp only [W, ZeroCouplingSetting.towerConfig, trivialLandauConfig, h0, smul_zero,
      AverageHolo.moveC_zero, RelativeAverage.oneC_eq_one, Config.cast_one]
  have hM1 : Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
      (Average.InBall P.r) Average.logU (W 0) i = 1 := by
    rw [hW1, Mpow_inBall_one (show i ≤ (P.chainScales n m).k from hi)]
  have hM : ∀ σ w, ContinuousAt (fun Y ↦ ((Mpow (P.chainScales n m).blockRadius
      (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU (W Y) i σ w :
        GLN) : Mat)) 0 := fun σ w ↦
    (analyticAt_Mpow_inBall_apply P.isLogRadius.lt_one.le hW i hi (fun i' hi' μ' y ↦ by
      rw [hW1, Mpow_inBall_one (show i' ≤ (P.chainScales n m).k from (show i' ≤ n + 1 by omega)),
        Config.cast_one]
      exact Config.avgLoopsLtAt_one P.isLogRadius.pos) σ w).continuousAt
  have ht : Tendsto (D.layerRows G.lieInput_of_compactSpace (n + 1)) (𝓝 0) (𝓝 0) :=
    (D.layerRows G.lieInput_of_compactSpace (n + 1)).continuous.tendsto' 0 0 (map_zero _)
  refine tendsto_pi_nhds.2 fun σ ↦ tendsto_pi_nhds.2 fun w ↦ ?_
  rw [Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff]
  have h := (hM σ w).tendsto.comp ht
  rwa [hM1] at h

open SequenceIndex RetainedVariational in
/-- **The plaquettes of the averaged configurations of `U(B)` tend to `1` as `B → 0`** (the
paragraph before Supplement `S-lem:top-taylor`; Core `lem:average-domain`(ii)): in the regime, on
every torus of the chain for the step `n + 1`, for every level `i ≤ n + 1` and every `c > 0`, the
plaquettes of the averaged configuration `M^i(U(B))` are within `c` of `1` for the real fields
`B` of `T^{(n+1)}` near `0`: the averaged configurations tend to `1`
(`eventually_tendsto_Mpow_chainLandauConfig`) and the plaquettes are continuous in the
configuration. -/
theorem eventually_hs_plaq_Mpow_chainLandauConfig_sub_one_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ i ≤ n + 1, ∀ c > (0 : ℝ),
      ∀ᶠ B in 𝓝 0, ∀ μ ν z, hs (((plaq (Mpow (P.chainScales n m).blockRadius
        (P.chainScales n m).mT (P.chainScales n m).k (Average.InBall P.r) Average.logU
          (P.towerConfig n m (P.chainLandauConfig n m B)) i) μ ν z : GLN) : Mat) - 1) ≤ c := by
  filter_upwards [eventually_tendsto_Mpow_chainLandauConfig] with P hM n m i hi c hc
  have hcont : ∀ μ ν z, Continuous fun V : Config N (P.levelSize n m i) ↦
      hs (((plaq V μ ν z : GLN) : Mat) - 1) := fun μ ν z ↦
    continuous_hs.comp ((Units.continuous_val.comp (RetainedUnit.continuous_hol _)).sub
      continuous_const)
  filter_upwards [(hM n m i hi).eventually (eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦
    eventually_all.2 fun z ↦ (hcont μ ν z).continuousAt.eventually (gt_mem_nhds (by
      simpa only [plaq_one, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero] using hc)))]
    with B hB μ ν z
  exact (hB μ ν z).le

/-- **The composite of the steps of the levels at `U(B)` is the compression of `L^{2j} Q_j(U(B))`,
for `B` near `0`** (Core `eq:composite-linear-part`, Supplement `S-sec:symbols`, "The operators", at
the configuration `U(τ)` of Step 1 of `S-prop:one-loop-window`): in the regime, on every torus of
the chain which admits the step `n + 1`, for the real fields `B` of `T^{(n+1)}` near `0`, the
composite `Q̃_{j-1} ⋯ Q̃_0` of the steps of the levels at `U(B)` is the compression of
`L^{2j} Q_j(U(B))`, `j ≤ n + 1`: `U(B)` has its values in `G`
(`eventually_isGField_levelLandauConfig`) and the plaquettes of its averages are near `1`
(`eventually_hs_plaq_Mpow_chainLandauConfig_sub_one_le`), so that the steps preserve the
`𝔤`-valued forms (`ZeroCouplingSetting.exists_pos_seqComp_chainLevelStep`). -/
theorem eventually_seqComp_chainLevelStep_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ᶠ B in 𝓝 0, ∀ j ≤ n + 1, seqComp (P.chainLevelStep n m (P.chainLandauConfig n m B)) j =
          LieSpace.compressForm1L2 G.lieInput_of_compactSpace
            ((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ (2 * j) •
              Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
                (Average.InBall P.r) Average.logU
                  (P.towerConfig n m (P.chainLandauConfig n m B)) j).restrictScalars ℝ) := by
  obtain ⟨c, hc, hseq⟩ := ZeroCouplingSetting.exists_pos_seqComp_chainLevelStep (G := G) (L := L)
  filter_upwards [eventually_isGField_levelLandauConfig,
    eventually_hs_plaq_Mpow_chainLandauConfig_sub_one_le] with P hG hplaq n m hm
  filter_upwards [hG n m hm n le_rfl, eventually_all.2 fun i : Fin (n + 1) ↦
    hplaq n m i (by omega) c hc] with B hGB hB j hj
  exact hseq P n m _ hGB j hj fun i hi ↦ hB ⟨i, by omega⟩

end WilsonLoop

end CoreLean
