import CoreLean.WilsonLoop.Core.LevelUnitLattice
import CoreLean.WilsonLoop.Core.UnitGaugeFixingMap
import CoreLean.WilsonLoop.Core.WindowIdentity

/-!
# The coarse gauge average of a level on its unit lattice

On the torus of the chain for the step `n + 1`, the coarse gauge average `P̃_j = L² Q'(M^j(U))` of
the level `j ≤ n` (`chainLevelGaugeAverage`, Supplement `S-eq:linear-setting`) lives on the lattice
`T^{(j)}` of upstream's tower, and the gauge fixing `A` (`unitGaugeFixingMap`, Core
`eq:unit-gauge-fixing`) on the unit lattice of the data of the level (`levelUnitData`).  The two
lattices are the same (`levelSize_eq_L_mul_cellNum`) and the configuration of the data is
`V^{(j)} = M^j(U)` (`levelUnitData_config`).  This file shows that the blocks and their transports
agree too: the block of upstream's site `up y` of radius `h` is the block of `L y` of radius
`⌊L/2⌋ = h` on the unit lattice (`MultiscaleAverages.up_eq_cast_scaleSite`), so that the transports
and the block averages of the tower are those of the unit lattice
(`MultiscaleAverages.trans_cast_scaleSite`, `MultiscaleAverages.blockAvg_cast_scaleSite`).

Hence the kernel of `P̃_j` consists of the gauge parameters whose block average `Q'(V^{(j)})` on
the unit lattice vanishes (`ZeroCouplingSetting.mem_ker_chainLevelGaugeAverage_iff`), the kernel on
which the Gram form of the gauge fixing is computed
(`norm_unitGaugeFixingMap_covariantDerivative_sq`), and the regularity of `M^j(U)` at its step
(`MultiscaleAverages.IsRegularStep`) gives the
hypotheses of that computation at `V^{(j)}`: values in `G`, transports which are holomorphic means
(`Config.HasBlockMeanTransports`) and lie in `G` (`Config.HasBlockTransportsIn`).  They hold at
`U(B)` for `B` near `0` (`eventually_levelUnitData_windowConfig_conditions`).

## Main statements

* `CoreLean.RelativeAverage.blockAvg_cast`, `CoreLean.RelativeAverage.goodAt_cast_iff`: the block
  averages and the condition `GoodAt` do not see the transport of the lattice along an equality of
  sizes.
* `CoreLean.GaugeGroup.LieSpace.proj_eq_zero_iff_of_mem`: a matrix of `𝔤` projects to `0` iff it
  is `0`.
* `CoreLean.MultiscaleAverages.trans_cast_scaleSite`,
  `CoreLean.MultiscaleAverages.blockAvg_cast_scaleSite`: the transports and the block averages of
  the unit lattice of `T^{(j+1)}` are those of upstream's tower.
* `CoreLean.MultiscaleAverages.hasBlockTransportsIn_cast_iff`,
  `CoreLean.MultiscaleAverages.hasBlockMeanTransports_cast_iff`: the transports of the unit lattice
  of `T^{(j+1)}` lie in `G`, or are holomorphic means, iff those of upstream's tower do.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.chainLevelGaugeAverage_apply`: the value of `P̃_j ω` at
  a site `y` is the projection of `L²` times the block average of `ω` at `L y`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.mem_ker_chainLevelGaugeAverage_iff`:
  **`ω ∈ ker P̃_j` iff the block average of `ω` on the unit lattice of the level vanishes.**
* `CoreLean.WilsonLoop.eventually_levelUnitData_windowConfig_conditions`: at `U(B)` near `B = 0`,
  the configurations of the data of the levels satisfy the hypotheses of the gauge fixing.

## References

* Supplement `S-eq:linear-setting`, `S-prop:current-terms` (step (b)).
* Core `eq:block-average`, `def:unit-form`, `eq:unit-gauge-fixing`, `prop:relative-average`.
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RelativeAverage

variable {n n' : ℕ} (e : n = n')

/-- **The block average does not see the transport of the lattice** (Core `eq:block-average`):
the block average of a configuration and a `0`-form transported along an equality of sizes, at a
transported centre, is that of the configuration and the `0`-form. -/
theorem blockAvg_cast (V : Config N n) (lam : Form0 N n) (y : Site n) (r : ℕ) :
    blockAvg (V.cast e) (Form0.castₗ e lam) (y.cast e) r = blockAvg V lam y r := by
  subst e
  rfl

/-- **The transports of a transported configuration are holomorphic means iff those of the
configuration are** (upstream's `GoodAt`). -/
theorem goodAt_cast_iff {V : Config N n} {y : Site n} {r : ℕ} :
    GoodAt (V.cast e) (y.cast e) r ↔ GoodAt V y r := by
  subst e
  rfl

end RelativeAverage

namespace MultiscaleAverages

open RelativeAverage BlockPaths WilsonLoop

variable {h m k j L c : ℕ} [NeZero c] [NeZero (L * c)]

/-- **The transports of the unit lattice of `T^{(j+1)}` are those of upstream's tower**: for
`L = 2h + 1`, read on the unit lattice of a lattice `Site c` equal to `T^{(j+1)}`, along
`e : T^{(j)} = L c`, the transport `V(L y, x)` of the block of radius `h` is the transport
`V(up y, x)` of the tower (`up_eq_cast_scaleSite`, `RelativeAverage.trans_cast`). -/
theorem trans_cast_scaleSite (hL : L = 2 * h + 1) (hj : j < k) (e : nn h m k j = L * c)
    (ec : c = nn h m k (j + 1)) (V : Config N (nn h m k j)) (y : Site c) (x : Pts h) :
    trans (V.cast e) (scaleSite L y) h x = trans V (up h m k j (y.cast ec)) h x := by
  subst ec
  rw [Site.cast_rfl, up_eq_cast_scaleSite hL hj e.symm, ← trans_cast e V, Site.cast_cast_symm]

/-- **The block averages of the unit lattice of `T^{(j+1)}` are those of upstream's tower**
(Core `eq:block-average`): for `L = 2h + 1`, the block average of the block of radius
`⌊L/2⌋ = h` of `L y` on the unit lattice is the block average `Q'(V)` at `up y`
(`SequenceOperators.QpStep`). -/
theorem blockAvg_cast_scaleSite (hL : L = 2 * h + 1) (hj : j < k) (e : nn h m k j = L * c)
    (ec : c = nn h m k (j + 1)) (V : Config N (nn h m k j)) (lam : Form0 N (nn h m k j))
    (y : Site c) :
    blockAvg (V.cast e) (Form0.castₗ e lam) (scaleSite L y) (L / 2) =
      blockAvg V lam (up h m k j (y.cast ec)) h := by
  obtain rfl : h = L / 2 := by omega
  subst ec
  rw [Site.cast_rfl, up_eq_cast_scaleSite hL hj e.symm, ← blockAvg_cast e V lam,
    Site.cast_cast_symm]

/-- **The transports of the unit lattice of `T^{(j+1)}` lie in `G` iff those of upstream's tower
do** (`trans_cast_scaleSite`). -/
theorem hasBlockTransportsIn_cast_iff {G : GaugeGroup N} (hL : L = 2 * h + 1) (hj : j < k)
    (e : nn h m k j = L * c) (ec : c = nn h m k (j + 1)) (V : Config N (nn h m k j)) :
    (V.cast e).HasBlockTransportsIn G L Finset.univ ↔
      ∀ y x, trans V (up h m k j y) h x ∈ G.carrier := by
  obtain rfl : h = L / 2 := by omega
  rw [Site.forall_cast ec]
  refine ⟨fun H y x ↦ ?_, fun H y _ x ↦ ?_⟩
  · have := H.mem (Finset.mem_univ y) x
    rwa [unitTransport_def, trans_cast_scaleSite hL hj e ec] at this
  · rw [unitTransport_def, trans_cast_scaleSite hL hj e ec]
    exact H y x

/-- **The transports of the unit lattice of `T^{(j+1)}` are holomorphic means iff those of
upstream's tower are** (`up_eq_cast_scaleSite`, `RelativeAverage.goodAt_cast_iff`). -/
theorem hasBlockMeanTransports_cast_iff (hL : L = 2 * h + 1) (hj : j < k)
    (e : nn h m k j = L * c) (ec : c = nn h m k (j + 1)) (V : Config N (nn h m k j)) :
    (V.cast e).HasBlockMeanTransports L Finset.univ ↔ ∀ y, GoodAt V (up h m k j y) h := by
  obtain rfl : h = L / 2 := by omega
  subst ec
  have key (y : Site (nn (L / 2) m k (j + 1))) :
      GoodAt (V.cast e) (scaleSite L y) (L / 2) ↔ GoodAt V (up (L / 2) m k j y) (L / 2) := by
    rw [up_eq_cast_scaleSite hL hj e.symm, ← goodAt_cast_iff e, Site.cast_cast_symm]
  exact ⟨fun H y ↦ (key y).1 (H y (Finset.mem_univ y)), fun H y _ ↦ (key y).2 (H y)⟩

end MultiscaleAverages

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} {hG : G.LieInput} {ι κ : Type*}

/-- **A matrix of `𝔤` projects to `0` iff it is `0`.** -/
theorem proj_eq_zero_iff_of_mem {A : Mat} (hA : A ∈ G.lie) : proj hG A = 0 ↔ A = 0 := by
  rw [proj_eq_mk hA, ← val_injective.eq_iff, val_mk, map_zero]

end GaugeGroup.LieSpace

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages RelativeAverage

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {n m j : ℕ}

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop} {U : Config N (P.chainScales n m).size}

/-- **The configuration of the data of a level has its values in `G`** where `M^j(U)` is regular
at its step (`levelUnitData_config`, `LatticeKappa.isGField_cast`). -/
theorem isGField_levelUnitData_config (hj : j ≤ n)
    (hV : IsRegularStep G inN (P.chainScales n m).blockRadius j
      (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        (Average.InBall P.r) Average.logU (P.towerConfig n m U) j)) :
    LatticeKappa.IsGField G (P.levelUnitData n m j hj U).config :=
  (LatticeKappa.isGField_cast _).2 hV.isGField

/-- **The transports of the blocks of the unit lattice of a level are holomorphic means iff those
of the tower are** (`MultiscaleAverages.hasBlockMeanTransports_cast_iff`): the configuration of the
data of the level `j ≤ n` is `M^j(U)` (`levelUnitData_config`), and its blocks are those of the
step `j` of upstream's tower. -/
theorem hasBlockMeanTransports_levelUnitData_config_iff (hj : j ≤ n) :
    (P.levelUnitData n m j hj U).config.HasBlockMeanTransports (P.chainScales n m).L
      Finset.univ ↔
      ∀ y, GoodAt (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT
          (P.chainScales n m).k (Average.InBall P.r) Average.logU (P.towerConfig n m U) j)
        (up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j y)
        (P.chainScales n m).blockRadius :=
  hasBlockMeanTransports_cast_iff (P.chainScales n m).L_eq_two_mul_blockRadius_add_one
    (P.le_chainScales_k m (Nat.succ_le_succ hj)) (P.levelSize_eq_L_mul_cellNum n m j hj)
    ((P.chainScales n m).cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))) _

/-- **The transports of the blocks of the unit lattice of a level lie in `G` iff those of the
tower do** (`MultiscaleAverages.hasBlockTransportsIn_cast_iff`). -/
theorem hasBlockTransportsIn_levelUnitData_config_iff (hj : j ≤ n) :
    (P.levelUnitData n m j hj U).config.HasBlockTransportsIn G (P.chainScales n m).L
      Finset.univ ↔
      ∀ y x, trans (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT
          (P.chainScales n m).k (Average.InBall P.r) Average.logU (P.towerConfig n m U) j)
        (up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j y)
        (P.chainScales n m).blockRadius x ∈ G.carrier :=
  hasBlockTransportsIn_cast_iff (P.chainScales n m).L_eq_two_mul_blockRadius_add_one
    (P.le_chainScales_k m (Nat.succ_le_succ hj)) (P.levelSize_eq_L_mul_cellNum n m j hj)
    ((P.chainScales n m).cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))) _

/-- **The transports of the blocks of the unit lattice of a level are holomorphic means** where
`M^j(U)` is regular at its step (Core `def:unit-form`, `lem:group-mean`). -/
theorem hasBlockMeanTransports_levelUnitData_config (hj : j ≤ n)
    (hV : IsRegularStep G inN (P.chainScales n m).blockRadius j
      (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        (Average.InBall P.r) Average.logU (P.towerConfig n m U) j)) :
    (P.levelUnitData n m j hj U).config.HasBlockMeanTransports (P.chainScales n m).L
      Finset.univ :=
  (P.hasBlockMeanTransports_levelUnitData_config_iff hj).2 hV.goodAt

/-- **The transports of the blocks of the unit lattice of a level lie in `G`** where `M^j(U)` is
regular at its step (Core `lem:group-mean`, the clause on `G`). -/
theorem hasBlockTransportsIn_levelUnitData_config (hj : j ≤ n)
    (hV : IsRegularStep G inN (P.chainScales n m).blockRadius j
      (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
        (Average.InBall P.r) Average.logU (P.towerConfig n m U) j)) :
    (P.levelUnitData n m j hj U).config.HasBlockTransportsIn G (P.chainScales n m).L
      Finset.univ :=
  (P.hasBlockTransportsIn_levelUnitData_config_iff hj).2 hV.trans_mem

/-- **The values of the coarse gauge average of a level, on its unit lattice** (Supplement
`S-eq:linear-setting`; Core `eq:block-average`): at the site `y` of `T^{(j+1)}`, the value of
`P̃_j ω = L² Q'(M^j(U)) ω` is the projection onto `𝔤` of `L²` times the block average
`Q'(V^{(j)})` of `ω` on the unit lattice of the level at `L y`, `V^{(j)}` the configuration of the
data of the level (`MultiscaleAverages.blockAvg_cast_scaleSite`). -/
theorem chainLevelGaugeAverage_apply (hj : j ≤ n)
    (ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)))
    (y : Site ((P.chainScales n m).cellNum (j + 1))) :
    (P.chainLevelGaugeAverage n m U j ω).ofLp
        (y.cast ((P.chainScales n m).cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj)))) =
      LieSpace.proj G.lieInput_of_compactSpace (((P.chainScales n m).L : ℂ) ^ 2 •
        blockAvg (P.levelUnitData n m j hj U).config
          (LieSpace.valL2 G.lieInput_of_compactSpace _ ((P.levelUnitL2 n m j hj).symm ω))
          (scaleSite (P.chainScales n m).L y) ((P.chainScales n m).L / 2)) := by
  rw [chainLevelGaugeAverage, levelGaugeAverage, LieSpace.compressL2_apply,
    LieSpace.ofLp_projL2_apply, levelUnitL2, LieSpace.castL2_symm, LieSpace.valL2_castL2,
    levelUnitData_config,
    blockAvg_cast_scaleSite (P.chainScales n m).L_eq_two_mul_blockRadius_add_one
      (P.le_chainScales_k m (Nat.succ_le_succ hj)) _
      ((P.chainScales n m).cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))),
    LinearMap.coe_restrictScalars, LinearMap.smul_apply, Pi.smul_apply,
    (P.chainScales n m).L_eq_two_mul_blockRadius_add_one]
  rfl

/-- **The kernel of the coarse gauge average of a level, on its unit lattice** (Supplement
`S-eq:linear-setting`, `S-prop:current-terms`(b); Core `eq:block-average`): where the transports
of the blocks of the unit lattice of the level `j ≤ n` lie in `G`, a gauge parameter `ω` of
`T^{(j)}` lies in the kernel of `P̃_j = L² Q'(M^j(U))` iff its block average
`Q'(V^{(j)})` on the unit lattice of the level vanishes at every site, `V^{(j)}` the configuration
of the data of the level.  The values of `P̃_j ω` are the projections onto `𝔤` of these block
averages (`chainLevelGaugeAverage_apply`), and, as the transports lie in `G`, the block averages
lie in `𝔤` (`RelativeAverage.blockAvg_mem_lie`), so that the projection changes nothing. -/
theorem mem_ker_chainLevelGaugeAverage_iff (hj : j ≤ n)
    (hT : (P.levelUnitData n m j hj U).config.HasBlockTransportsIn G (P.chainScales n m).L
      Finset.univ)
    (ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
    ω ∈ LinearMap.ker (P.chainLevelGaugeAverage n m U j) ↔
      ∀ y, blockAvg (P.levelUnitData n m j hj U).config
        (LieSpace.valL2 G.lieInput_of_compactSpace _ ((P.levelUnitL2 n m j hj).symm ω))
        (scaleSite (P.chainScales n m).L y) ((P.chainScales n m).L / 2) = 0 := by
  have hL : ((P.chainScales n m).L : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (by
      rw [(P.chainScales n m).L_eq_two_mul_blockRadius_add_one]; exact Nat.succ_ne_zero _))
  rw [LinearMap.mem_ker, ← (WithLp.ofLp_injective 2).eq_iff, funext_iff,
    Site.forall_cast ((P.chainScales n m).cellNum_eq_nn (P.le_chainScales_k m
      (Nat.succ_le_succ hj)))]
  refine forall_congr' fun y ↦ ?_
  rw [WithLp.ofLp_zero, Pi.zero_apply, P.chainLevelGaugeAverage_apply hj ω y,
    LieSpace.proj_eq_zero_iff_of_mem, smul_eq_zero, or_iff_right hL]
  rw [← Nat.cast_pow]
  exact G.natCast_smul_mem_lie (blockAvg_mem_lie G.lieInput_of_compactSpace
    (hT.mem (Finset.mem_univ y)) (LieSpace.valL2_apply_mem _)) _

end ZeroCouplingSetting

/-- **The hypotheses of the gauge fixing at the configurations of the levels at `U(B)`**
(Supplement `S-prop:current-terms`(b); Core `def:unit-form`, `lem:group-mean`,
`prop:relative-average`): in the regime, on every torus of the chain which admits the step
`n + 1`, for every label `q` of `T^{(n+1)}` and the fields `U(B)` of the cosets of `q` with `B`
near `0` (`windowConfig`), the configuration `V^{(j)} = M^j(U(B))` of the data of every level
`j ≤ n` has its values in `G`, and the transports of the blocks of its unit lattice are
holomorphic means and lie in `G`: the hypotheses of the Gram formulas of the gauge fixing
(`norm_unitGaugeFixingMap_covariantDerivative_sq`) and of
`ZeroCouplingSetting.mem_ker_chainLevelGaugeAverage_iff`.  The averaged configurations of `U(B)`
are regular at their steps near `B = 0` (`eventually_isRegularStep_Mpow_chainLandauConfig`), and
the average over the translations of `T_p` is continuous. -/
theorem eventually_levelUnitData_windowConfig_conditions [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ᶠ B in 𝓝 0, ∀ j (hj : j ≤ n),
          LatticeKappa.IsGField G (P.levelUnitData n m j hj (P.windowConfig n m q B)).config ∧
          (P.levelUnitData n m j hj (P.windowConfig n m q B)).config.HasBlockMeanTransports
            (P.chainScales n m).L Finset.univ ∧
          (P.levelUnitData n m j hj (P.windowConfig n m q B)).config.HasBlockTransportsIn G
            (P.chainScales n m).L Finset.univ := by
  filter_upwards [eventually_isRegularStep_Mpow_chainLandauConfig] with P hP n m hm q
  have ht : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  filter_upwards [ht.eventually (hP n m hm)] with B hB j hj
  exact ⟨P.isGField_levelUnitData_config hj (hB j hj),
    P.hasBlockMeanTransports_levelUnitData_config hj (hB j hj),
    P.hasBlockTransportsIn_levelUnitData_config hj (hB j hj)⟩

end WilsonLoop

end CoreLean
