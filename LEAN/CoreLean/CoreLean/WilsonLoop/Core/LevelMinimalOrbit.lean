module

public import CoreLean.WilsonLoop.Core.LevelRegularFamily
public import CoreLean.WilsonLoop.Core.LocalRegularTerms
public import CoreLean.WilsonLoop.Core.TorusDeterminingSet
public import CoreLean.WilsonLoop.Core.TorusIsometryCells
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance
public import CoreLean.WilsonLoop.Core.ZoneChartMinimiser
public import CoreLean.WilsonLoop.Core.ZoneFullOrbit
public import CoreLean.ZoneFull

/-!
# The minimal configurations of a level and the covariance of the sum

Core `lem:minimal-sums` studies the minimal configurations of the sequence `𝖲_j` with
`Ω_1 = ⋯ = Ω_j = 𝕋` for the data `e^{iB}`, `B` real near `0`: (i) the moved minimiser
`U_j(e^{iB})` is one of them, and every other one is its transform by a gauge transformation of
`𝒢_𝐁`; (iii) the isometries `r` of the torus which map `T^{(j)}` onto itself map them onto the
minimal configurations for the data `e^{irB}`.  Read with [WL] `eq:zero-coupling-family`, the sum
of a family of order zero at a minimal configuration `U` is `log Z^{(j)}(U)` up to a constant, and
`Z^{(j)}(rU) = Z^{(j)}(U)`; so the sum is covariant (Core `def:regular-terms`(iv)).  This is our
route to (iv); the Supplement's proof of `S-lem:zero-order-family`(iv) instead takes the limit of
vanishing threshold `ε^f → 0` of the whole family of the step.

This file proves these facts at the levels `j + 1` of the tori of the chain, in upstream's
language (`MinimalField` of `fullSeq`, `TorusIsometry`, `isometryConfig`), and derives from them
the covariance of the sum (`WilsonLoop.SumCovariant`) for every family whose sum is `log Z^{(j)}`
up to a constant at the minimal configurations (`IsNormalisationFamily`).

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelExpData`: the data `e^{iιB}` of a real field `B`
  of `T^{(j+1)}` on the bonds of the layers of `fullSeq`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsNormalisationFamily`: the sum of a family at every
  minimal configuration for small real data is `log Z^{(j)}` up to a constant ([WL]
  `eq:zero-coupling-family`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsNormalisationFamilyChain`: families of terms on the
  tori `𝕋_m, 𝕋_{m+1}, …` with this property, which agree on the small domains;
  `ZeroCouplingSetting.HasNormalisationFamilyChain`: a level has such families, with given numbers
  and constants, starting at every torus.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_minimalField_levelMinimiser`: the moved
  minimiser of a level is upstream's minimal field of `fullSeq` for the data `e^{iιB}`, `B` near
  `0`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_eq_gauge_levelMinimiser_of_minimalField`: every
  minimal configuration for small real data is a transform of the moved minimiser, at a field
  `B₀` as close to `0` as wanted, by a gauge transformation which fixes the determining set.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_levelNormalisation_isometryConfig`:
  `Z^{(j)}(rU) = Z^{(j)}(U)` at these minimal configurations.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_minimalField_isometryConfig`: Core
  `lem:minimal-sums`(iii), `U ↦ rU` maps the minimal configurations for `e^{iιB}` to those for
  `e^{iι(rB)}`; `exists_isSmallMinimal_isometryConfig`: the form used for the covariance.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsNormalisationFamily.sumCovariant`: the covariance of
  the sum of such a family.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsNormalisationFamily.isLevelFamily`: such a family gives
  the functional of the level; `HasNormalisationFamilyChain.hasFamilyChain_levelFunction`: the same
  along the chain.

## References

* Core `lem:minimal-sums`, `thm:minimiser`(ii), `thm:background-field`(iii), `def:regular-terms`.
* [WL] `lem:zero-coupling-family`, `eq:zero-coupling-family`; Supplement
  `S-lem:zero-order-family`, the property (iv) (proved there differently).
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ZeroCouplingSetting

/-! ### The data of a real field of a level -/

section LevelData

variable (P : ZeroCouplingSetting G L) {n m j : ℕ} (hj : j ≤ n)
  (Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj))

/-- **The data `e^{iιB}` of a real field `B` of `T^{(j+1)}`** on the bonds of the layers of the
sequence `Ω_1 = ⋯ = Ω_{j+1} = 𝕋` (upstream's `fullSeq`): upstream's field `ιB` (`zoneField`) at
the bonds of the layers (`zoneFullBond`), exponentiated.  These are the data of the moved
minimiser `U_{j+1}(e^{iB})` (`eventually_minimalField_levelMinimiser`). -/
def levelExpData
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace)
    (c : LBond (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))) : Matˣ :=
  expU (Complex.I • dataL G.lieInput_of_compactSpace _
    (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B)
    ((zoneFullBond _ Q (Nat.succ_le_succ hj)).symm c))

/-- **The data `e^{iιB}` are upstream's moved data of `ιB`** at the trivial background
(`zoneV0_one`): the data of the orbit theorem `exists_eq_gauge_of_minimalField_fullSeq` at the
field `ιB` are `levelExpData`. -/
theorem movedData_zoneField_eq_levelExpData
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    (fun c ↦ retainedBackgroundMovedData (zoneV0 _ Q univ (j + 1) (Nat.succ_le_succ hj))
      (dataL G.lieInput_of_compactSpace _
        (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B))
      ((zoneFullBond _ Q (Nat.succ_le_succ hj)).symm c)) = P.levelExpData hj Q B := by
  funext c
  refine (congrArg (_ * ·) (congrFun (zoneV0_one _ Q univ (Nat.succ_le_succ hj)) _)).trans ?_
  rw [Pi.one_apply, mul_one]
  rfl

/-- **Every real field on the bonds of the layers of `fullSeq` is `ιB₀`** for a real field `B₀` of
`T^{(j+1)}` (the bonds of `T^{(j+1)}` are those of the layer, `levelBondEquiv`), with
`‖B₀(b)‖ ≤ ‖B(b)‖`, the Hilbert–Schmidt norm being at most the operator norm. -/
theorem exists_dataL_zoneField_eq
    (B : LBond (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj)) → Mat)
    (hB : ∀ c, B c ∈ G.lie) :
    ∃ B₀ : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
        LieSpace G.lieInput_of_compactSpace,
      (∀ b, ‖B₀ b‖ ≤ ‖B (zoneFullBond _ Q _ (levelBondEquiv _ Q _ (P.nn_levelSeqDom hj) b))‖) ∧
      ∀ c, dataL G.lieInput_of_compactSpace _
        (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B₀)
        ((zoneFullBond _ Q (Nat.succ_le_succ hj)).symm c) = B c := by
  refine ⟨fun b ↦ LieSpace.mk (B (zoneFullBond _ Q _ (levelBondEquiv _ Q _ (P.nn_levelSeqDom hj)
    b))) (hB _), fun b ↦ ?_, fun c ↦ ?_⟩
  · rw [LieSpace.norm_eq_hs, LieSpace.val_mk]
    exact hs_le_opNorm (NeZero.pos N) _
  · exact congrArg B ((congrArg (zoneFullBond _ Q _) (Equiv.apply_symm_apply _ _)).trans
      (Equiv.apply_symm_apply _ _))

end LevelData

/-! ### The minimiser of a level as a minimal configuration -/

/-- **The moved minimiser of a level is a minimal configuration of the step** (Core
`def:regular-terms`(iv), `thm:background-field`(iii), `thm:minimiser`(ii)): for good constants
`P₀` on a sequence `R₀` of side `L`, on every torus `𝕋_m` of the chain, at every level
`j + 1 ≤ n + 1` and for every pair setting `Q` of `prop:polarisation` at
`P₀` on the sequence of the level, for the real fields `B` of `T^{(j+1)}` near `0` the moved
minimiser `U_{j+1}(e^{iB})` (`levelMinimiser`) is upstream's minimal field of the sequence
`Ω_1 = ⋯ = Ω_{j+1} = 𝕋` (`fullSeq`), with the constant `a^v_0` of `Q`, for the data `e^{iιB}`
(`levelExpData`: upstream's field `ι B`, `zoneField`, at the bonds of the layers,
`zoneFullBond`).

The chart at the trivial pair gives a minimal configuration `C(B)` of the data `e^{iιB}`, a gauge
transform of `e^{ia₀ℋ(ιB)}`; the moved minimiser is another gauge transform of it
(`eventually_levelMinimiser_eq_gauge_zoneE`), hence minimal for the transformed data
(`MinimalField.gauge`), and these are its own data, `e^{iιB}`
(`eventually_levelMinimiser_mem_zoneFibre`). -/
theorem eventually_minimalField_levelMinimiser [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) {n m j : ℕ}
    (hj : j ≤ n)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
        GaugeGroup.LieSpace G.lieInput_of_compactSpace),
      MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
        G.lieInput_of_compactSpace Q.P.aV0 (P.levelExpData hj Q B)
        ((P.levelMinimiser n m j hj B).cast (P.size_eq_N0_levelSeqDom hj)) := by
  obtain ⟨c⟩ := zone_chart_univ _ G.isClosed_mats R₀ P₀ hP₀ _ Q hR₀.symm hSame hϱ hM
    (Nat.succ_pos j) (Nat.succ_le_succ hj)
  have hComplex := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  have haV0 : 0 ≤ Q.P.aV0 := by
    obtain ⟨-, -, -, h, -⟩ := id hP₀
    exact hSame.2.2.2.1 ▸ h.le
  -- upstream's field `ι B` of `B` near `0` is in the domain of the chart
  filter_upwards [P.eventually_levelMinimiser_mem_zoneFibre R₀ hR₀ P₀ hP₀ hj Q hSame hϱ hM,
    P.eventually_levelMinimiser_eq_gauge_zoneE R₀ hR₀ P₀ hP₀ hj Q hSame hϱ hM c,
    eventually_norm_dataL_zoneField_lt Q _ (P.nn_levelSeqDom hj) (C_d_mul_cubeEps_pos Q)]
    with B hX hw' hB
  obtain ⟨w, hw, hU⟩ := hw'
  unfold levelExpData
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

/-! ### The identity of the family of order zero -/

/-- **A family gives the normalisation of the step at the minimal configurations** ([WL]
`eq:zero-coupling-family`): there is `ε > 0` such that, for every configuration `U` of the torus
which is a minimal configuration of the sequence `Ω_1 = ⋯ = Ω_{j+1} = 𝕋` for the data `e^{iB}` of
a real field `B` with `‖B‖_∞ ≤ ε` (`IsSmallMinimal`, upstream's `MinimalField` of `fullSeq` with
the constant `a^v_0` of the pair setting `Q`, as in `def:regular-terms`(iv), read on upstream's
fine lattice, `size_eq_N0_levelSeqDom`), the sum of the family over the points of `T^{(j+1)}`
(`levelTotal`) is `Σ_z 𝐄(U, z) = log Z^{(j)}(U) - const`, with `Z^{(j)}` the normalisation of the
step (`levelNormalisation`).

The source states the identity at the configurations of the torus setting, the minimal
configurations in the axial gauge; at the others, their transforms by `𝒢_𝐁` (Core
`thm:minimiser`(ii)), both sides take the same values: the terms are gauge invariant
(`def:regular-terms`(ii)), and so is `Z^{(j)}` (`gaussianNormalisation_gauge`) where the
transports read by the form of the step are means, which holds at the moved minimiser for small
data (`eventually_hasMeanTransports_levelUnitData_levelMinimiser`) and so along its orbit
(`hasMeanTransports_torusUnitData_gauge_iff`). -/
def IsNormalisationFamily {P : ZeroCouplingSetting G L} {n m j : ℕ} {hj : j ≤ n}
    (Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj))
    (E : TermFamily (N := N) (P.levelSeqDom n m j hj)) (const : ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ U : Config N (P.chainScales n m).size,
    IsSmallMinimal (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace (j + 1)
      (Nat.succ_le_succ hj) Q.P.aV0 ε (U.cast (P.size_eq_N0_levelSeqDom hj)) →
    P.levelTotal n m j hj E U = (Real.log (P.levelNormalisation n m j hj U) : ℂ) - const

/-- **Families of order zero along the chain** ([WL] `lem:zero-coupling-family` with
`lem:infinite-volume`(ii)): on the tori `𝕋_m, 𝕋_{m+1}, …`, families `𝐄_i` of the level `j + 1` with
the properties of `def:regular-terms` other than the covariance of the sum (`LocalRegularTerms`) in
the pair settings of the numbers `A` (`levelPairSetting`), with one set of constants, and constants
such that `𝐄_i` gives the normalisation `Z^{(j)}` of the step on `𝕋_{m+i}` at the minimal
configurations (`IsNormalisationFamily`) and the families of two consecutive tori agree on the small
domains (`Cover.AgreeOnSmallDomains`).  It is the counterpart of `IsFamilyChain` for the identity at
the minimal configurations. -/
structure IsNormalisationFamilyChain {P : ZeroCouplingSetting G L} {n m : ℕ} {j : Fin (n + 1)}
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} {A : PairSettingNumbers P₀}
    {hM : A.blockThreshold ≤ L ^ P.e} {α₀ α₁ E₀ κ : ℝ}
    (T : ∀ i : ℕ,
      LocalRegularTerms (P.levelPairSetting A hM n (m + i) j j.is_le) (j + 1) α₀ α₁ E₀ κ)
    (const : ℕ → ℂ) : Prop where
  /-- The family `𝐄_i` gives the normalisation of the step at the minimal configurations. -/
  isNormalisationFamily : ∀ i, IsNormalisationFamily
    (P.levelPairSetting A hM n (m + i) j j.is_le) (T i).E (const i)
  /-- The families of consecutive tori agree on the small domains. -/
  agree : ∀ i, Cover.AgreeOnSmallDomains (P.isCover_levelSeqDom n (m + i) j j.is_le)
    (P.levelPairSetting A hM n (m + i) j j.is_le)
    (P.levelPairSetting A hM n (m + (i + 1)) j j.is_le) (j + 1) α₀ α₁ (T i).E (T (i + 1)).E

/-- **The normalisations of the level `j + 1` on the tori of the chain for the step `n + 1` are
given by families of terms along the chain** ([WL] `lem:zero-coupling-family` with
`lem:infinite-volume`(ii)), with the numbers `K` and the constants `α`: when the block size `L^e` is
above the threshold of the numbers, for every torus `𝕋_m` there are families
with the local properties of regular terms on the tori `𝕋_m, 𝕋_{m+1}, …`, at the scale `j + 1` in
the pair settings of the numbers (`levelPairSetting`), which give `Z^{(j)}` at the minimal
configurations up to constants and agree on the small domains of consecutive tori
(`IsNormalisationFamilyChain`).  It is the counterpart of `HasFamilyChain`, which it implies for the
functionals of the level (`HasNormalisationFamilyChain.hasFamilyChain_levelFunction`). -/
def HasNormalisationFamilyChain (P : ZeroCouplingSetting G L) (K : RegularFamilyNumbers G L)
    (α : RegularFamilyConstants) {n : ℕ} (j : Fin (n + 1)) : Prop :=
  ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ),
    ∃ (T : ∀ i : ℕ, LocalRegularTerms (P.levelPairSetting K.A hM n (m + i) j j.is_le) (j + 1)
        α.α₀ α.α₁ α.E₀ K.κ) (const : ℕ → ℂ), IsNormalisationFamilyChain T const

/-! ### The orbit of the minimal configurations -/

/-- **Every minimal configuration of a level for small real data is a transform of the moved
minimiser by `𝒢_𝐁`** (Core `lem:minimal-sums`(i), its last assertion, with `thm:minimiser`(ii)):
in the setting of `eventually_minimalField_levelMinimiser`, for every neighbourhood `𝒱` of `0` in
the real fields of `T^{(j+1)}` there is `ε > 0` such that every configuration `U` of the torus
which is a minimal configuration for real data `e^{iB}` with `‖B‖_∞ ≤ ε` (`IsSmallMinimal`) is
`U_{j+1}(e^{iB₀})^w` for a field `B₀ ∈ 𝒱` (the field `B`, read on the bonds of `T^{(j+1)}`) and a
gauge transformation `w` with values in `G` which fixes the determining set (upstream's
`FixesDetermining`, read on upstream's fine lattice).

Both `U` and `U_{j+1}(e^{iB₀})` are minimal for the data `e^{iB}`
(`eventually_minimalField_levelMinimiser`), and two such configurations differ by such a gauge
transformation (`exists_eq_gauge_of_minimalField_fullSeq`). -/
theorem exists_eq_gauge_levelMinimiser_of_minimalField [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) {n m j : ℕ}
    (hj : j ≤ n)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e)
    {𝒱 : Set (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace G.lieInput_of_compactSpace)} (h𝒱 : 𝒱 ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U : Config N (P.chainScales n m).size,
      IsSmallMinimal (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace (j + 1)
        (Nat.succ_le_succ hj) Q.P.aV0 ε (U.cast (P.size_eq_N0_levelSeqDom hj)) →
      ∃ B₀ ∈ 𝒱, ∃ w : Site (P.chainScales n m).size → Matˣ, (∀ x, w x ∈ G.carrier) ∧
        RetainedAxialRepresentative.FixesDetermining
          (zoneT (P.levelSeqDom n m j hj) Q univ (j + 1) (Nat.succ_le_succ hj))
          (fun y ↦ w (y.cast (P.size_eq_N0_levelSeqDom hj).symm)) ∧
        U = (P.levelMinimiser n m j hj B₀).gauge w := by
  obtain ⟨r₃, hr₃, horbit⟩ := exists_eq_gauge_of_minimalField_fullSeq G G.lieInput_of_compactSpace
    G.isClosed_mats R₀ P₀ hP₀
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem h𝒱 (P.eventually_minimalField_levelMinimiser hR₀ hP₀ hj hSame hϱ hM))
  refine ⟨min r₃ (δ / 2), lt_min hr₃ (half_pos hδ), fun U ⟨B, hB, hBε, hU⟩ ↦ ?_⟩
  -- the field `B` read on the bonds of `T^{(j+1)}`
  obtain ⟨B₀, hB₀, hι⟩ := P.exists_dataL_zoneField_eq hj Q B hB
  obtain ⟨h𝒱B₀, hmin⟩ : B₀ ∈ 𝒱 ∩ _ := hball <| mem_ball_zero_iff.2 <|
    ((pi_norm_le_iff_of_nonneg (half_pos hδ).le).2 fun b ↦
      (hB₀ b).trans ((hBε _).trans (min_le_right _ _))).trans_lt (half_lt_self hδ)
  -- the data of both configurations are `e^{iB}`
  have hdata' : P.levelExpData hj Q B₀ = fun c ↦ expU (Complex.I • B c) := by
    funext c
    rw [levelExpData, hι]
  have hdata := (P.movedData_zoneField_eq_levelExpData hj Q B₀).trans hdata'
  replace hmin : MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
      G.lieInput_of_compactSpace Q.P.aV0 (fun c ↦ expU (Complex.I • B c))
      ((P.levelMinimiser n m j hj B₀).cast (P.size_eq_N0_levelSeqDom hj)) := by
    rw [← hdata']
    exact hmin
  obtain ⟨w, hw, hwD, hUw⟩ := horbit _ Q hR₀.symm hSame hϱ hM (Nat.succ_pos j)
    (Nat.succ_le_succ hj) _ (fun _ ↦ LieSpace.val_mem _)
    ((pi_norm_le_iff_of_nonneg hr₃.le).2 fun b ↦ by
      have := hι (zoneFullBond _ Q _ b)
      simp only [Equiv.symm_apply_apply] at this
      exact (le_of_eq (congrArg norm this)).trans ((hBε _).trans (min_le_left _ _)))
    _ _ (hdata ▸ hU) (hdata ▸ hmin)
  refine ⟨B₀, h𝒱B₀, fun x ↦ w (x.cast (P.size_eq_N0_levelSeqDom hj)), fun x ↦ hw _,
    fun p ↦ (congrArg w (Site.cast_cast_symm _ _)).trans (hwD p), ?_⟩
  have key {a b : ℕ} (e : a = b) (U V : Config N a) (w : Site b → Matˣ)
      (h : U.cast e = (V.cast e).gauge w) : U = V.gauge fun x ↦ w (x.cast e) := by
    subst e
    exact h
  exact key (P.size_eq_N0_levelSeqDom hj) U _ w hUw

/-! ### The normalisation at the minimal configurations -/

/-- **`Z^{(j)}` is invariant under the symmetries of `T^{(j+1)}` along the orbit of the moved
minimiser** near `0`: for `B` near `0`, every isometry `h` of `T^{(j+1)}` and every gauge
transformation `w` with values in `G`,
`Z^{(j)}(ĥ⁻¹(U_{j+1}(e^{iB})^w)) = Z^{(j)}(U_{j+1}(e^{iB})^w)`, `ĥ` the lift of `h` to the fine
lattice.  The transform `ĥ⁻¹(U^w) = (ĥ⁻¹U)^{w ∘ ĥ⁻¹}`
(`LatticeSymm.act_bond_gauge`), and `ĥ⁻¹U_{j+1}(e^{iB})` is a gauge transform of
`U_{j+1}(e^{i hB})` (`levelMinimiser_latticeSymm`); `Z^{(j)}` is gauge invariant where the
transports are means (`gaussianNormalisation_gauge`), which holds near `0` for all the finitely
many `h` at once, and `Z^{(j)}(U_{j+1}(e^{i hB})) = Z^{(j)}(U_{j+1}(e^{iB}))`
(`levelNormalisation_levelMinimiser_comp_latticeSymm`). -/
theorem eventually_levelNormalisation_act_gauge_levelMinimiser (P : ZeroCouplingSetting G L)
    {n j : ℕ} (m : ℕ) (hj : j ≤ n) :
    ∀ᶠ B in 𝓝 0, ∀ (h : LatticeSymm ((P.chainScales n m).cellNum (j + 1)))
      (w : Site (P.chainScales n m).size → Matˣ), (∀ x, w x ∈ G.carrier) →
      P.levelNormalisation n m j hj (AverageHolo.act
          (((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).liftSymm h)⁻¹.bond
          ((P.levelMinimiser n m j hj B).gauge w)) =
        P.levelNormalisation n m j hj ((P.levelMinimiser n m j hj B).gauge w) := by
  have hmean := eventually_hasMeanTransports_levelUnitData_levelMinimiser P m hj
  filter_upwards [hmean, eventually_all.2 fun h : LatticeSymm _ ↦
      ((h.fieldEquiv (LieSpace G.lieInput_of_compactSpace)).continuous.tendsto' 0 0
        (map_zero _)).eventually hmean,
    eventually_all.2 fun h ↦ levelNormalisation_levelMinimiser_comp_latticeSymm P hj le_rfl h]
    with B h₀ h₁ h₂ h w hw
  obtain ⟨u, -, hU⟩ := P.levelMinimiser_latticeSymm hj h B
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

/-- **`Z^{(j)}(rU) = Z^{(j)}(U)` at the minimal configurations of a level** (the step
`log Z^{(j)}(rU) = log Z^{(j)}(U)` of our route to `def:regular-terms`(iv)): in the setting of
`eventually_minimalField_levelMinimiser` there is `ε > 0` such that, for every isometry `r` of the
torus which maps `T^{(j+1)}` onto itself (`TorusIsometry`) and every configuration `U` of the
torus which is a minimal configuration for real data `e^{iB}` with `‖B‖_∞ ≤ ε`
(`IsSmallMinimal`), `Z^{(j)}(rU) = Z^{(j)}(U)`, `rU` the transport of `U` (`isometryConfig`).

`U` is a gauge transform of the moved minimiser near `0`
(`exists_eq_gauge_levelMinimiser_of_minimalField`), `r` is the lift of an isometry of
`T^{(j+1)}` (`TorusIsometry.isometryConfig_cast`), and `Z^{(j)}` is invariant along the orbit
(`eventually_levelNormalisation_act_gauge_levelMinimiser`). -/
theorem exists_levelNormalisation_isometryConfig [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) {n m j : ℕ}
    (hj : j ≤ n)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry (P.levelSeqDom n m j hj) (j + 1))
      (U : Config N (P.chainScales n m).size),
      IsSmallMinimal (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace (j + 1)
        (Nat.succ_le_succ hj) Q.P.aV0 ε (U.cast (P.size_eq_N0_levelSeqDom hj)) →
      P.levelNormalisation n m j hj ((isometryConfig (P.levelSeqDom n m j hj) r
          (U.cast (P.size_eq_N0_levelSeqDom hj))).cast (P.size_eq_N0_levelSeqDom hj).symm) =
        P.levelNormalisation n m j hj U := by
  obtain ⟨ε, hε, horbit⟩ := P.exists_eq_gauge_levelMinimiser_of_minimalField hR₀ hP₀ hj hSame
    hϱ hM (eventually_levelNormalisation_act_gauge_levelMinimiser P m hj)
  refine ⟨ε, hε, fun r U hU ↦ ?_⟩
  obtain ⟨B₀, hB₀, w, hw, -, rfl⟩ := horbit U hU
  rw [TorusIsometry.isometryConfig_cast r (Nat.succ_le_succ hj), Config.cast_cast,
    Config.cast_rfl]
  exact hB₀ (r.cellSymm (Nat.succ_le_succ hj)) w hw

/-! ### The isometries and the minimal configurations -/

/-- **The isometries of the torus map the minimal configurations for `e^{iB}` to those for
`e^{irB}`** (Core `lem:minimal-sums`(iii), its first assertion, at the levels of the chain): in the
setting of `eventually_minimalField_levelMinimiser` there is `ρ > 0` (the source's radius is
`C_d ε_*`) such that, for every isometry `r` of the torus which maps `T^{(j+1)}` onto itself, with
its symmetry `h` of `T^{(j+1)}` (`TorusIsometry.cellSymm`), and every real field `B` of `T^{(j+1)}`
with `‖B‖_∞ < ρ`, the transport `rU` of every minimal configuration `U` for the data `e^{iιB}`
(`levelExpData`) is a minimal configuration for the data `e^{iι(rB)}`, `rB = hB`
(`LatticeSymm.fieldEquiv`, the signed permutation of the bonds, so that `‖rB‖_∞ = ‖B‖_∞`).

The source says "onto"; this states "into", and "onto" follows by applying it to the inverse
isometry.  It is stated on the levels of the chain rather than on a general torus sequence because
the transport `B ↦ rB` of the data is available there, on the bonds of `T^{(j+1)}`
(`LatticeSymm.fieldEquiv`); upstream's transport of the bonds of the layers (`SignedPerm.lbImg`)
is set up on its minimal sequence only, with hypotheses on the configuration.

Proof: `U_{j+1}(e^{iB})` is minimal for the data `e^{iιB}`
(`eventually_minimalField_levelMinimiser`), so `U = U_{j+1}(e^{iB})^w` with `w` fixing the
determining set (`exists_eq_gauge_of_minimalField_fullSeq`); and
`rU = U_{j+1}(e^{i hB})^{(w ∘ ĥ⁻¹) u⁻¹}` with `u ∈ 𝒢_𝐁` (`levelMinimiser_latticeSymm`,
`LatticeSymm.act_bond_gauge`, `TorusIsometry.isometryConfig_cast`).  That transformation is `1`
at the centres of the cells of `T^{(j+1)}`, since `ĥ⁻¹` maps centres to centres
(`CubeGrid.centre_site`), so it fixes the data of `fullSeq` (`gaugeLayerData_fullSeq_eq_self`)
and `rU` is minimal (`MinimalField.gauge`) for the data of `U_{j+1}(e^{i hB})`, which are
`e^{iι(hB)}`.  The source's proof instead reads the averages of `rU` as the transports of those
of `U` (Core `lem:average`(iv)); in upstream's language the data `layerData` are read along fixed
paths, which `r` does not map to the paths of the image bonds. -/
theorem exists_minimalField_isometryConfig [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) {n m j : ℕ}
    (hj : j ≤ n)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (r : TorusIsometry (P.levelSeqDom n m j hj) (j + 1))
      (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
        LieSpace G.lieInput_of_compactSpace), ‖B‖ < ρ →
      ∀ U : Config N (SequenceAverages.N0 (P.levelSeqDom n m j hj)),
      MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
        G.lieInput_of_compactSpace Q.P.aV0 (P.levelExpData hj Q B) U →
      MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
        G.lieInput_of_compactSpace Q.P.aV0
        (P.levelExpData hj Q ((r.cellSymm (Nat.succ_le_succ hj)).fieldEquiv _ B))
        (isometryConfig (P.levelSeqDom n m j hj) r U) := by
  have hComplex := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  have e := P.size_eq_N0_levelSeqDom (m := m) hj
  obtain ⟨r₃, hr₃, horbit⟩ := exists_eq_gauge_of_minimalField_fullSeq G G.lieInput_of_compactSpace
    G.isClosed_mats R₀ P₀ hP₀
  have hmin := P.eventually_minimalField_levelMinimiser hR₀ hP₀ hj hSame hϱ hM
  -- the fields near `0` all of whose transports have minimal moved minimisers, and whose field
  -- `ιB` is in the domain of the orbit theorem
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 <| inter_mem (inter_mem hmin
    (eventually_all.2 fun h : LatticeSymm ((P.chainScales n m).cellNum (j + 1)) ↦
      ((h.fieldEquiv (LieSpace G.lieInput_of_compactSpace)).continuous.tendsto' 0 0
        (map_zero _)).eventually hmin))
    (eventually_norm_dataL_zoneField_lt Q _ (P.nn_levelSeqDom hj) hr₃)
  refine ⟨ρ, hρ, fun r B hB U hU ↦ ?_⟩
  obtain ⟨⟨hB₁, hB₂⟩, hB₃⟩ := hball (mem_ball_zero_iff.2 hB)
  set h := r.cellSymm (Nat.succ_le_succ hj)
  set g := (P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)
  -- `U = U_{j+1}(e^{iB})^w` with `w` fixing the determining set
  obtain ⟨w, hw, hwD, rfl⟩ := horbit _ Q hR₀.symm hSame hϱ hM (j := j + 1) (Nat.succ_pos j)
    (Nat.succ_le_succ hj) (dataL G.lieInput_of_compactSpace _
      (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj) B)) (fun _ ↦ LieSpace.val_mem _)
    hB₃.le U ((P.levelMinimiser n m j hj B).cast e)
    (by rwa [P.movedData_zoneField_eq_levelExpData hj Q B])
    (by rwa [P.movedData_zoneField_eq_levelExpData hj Q B])
  -- `U_{j+1}(e^{i hB}) = (ĥ⁻¹U_{j+1}(e^{iB}))^u` with `u ∈ 𝒢_𝐁`
  obtain ⟨u, hu, hU'⟩ := P.levelMinimiser_latticeSymm hj h B
  -- the transformation from `U_{j+1}(e^{i hB})` to `rU`
  set v : Site (SequenceAverages.N0 (P.levelSeqDom n m j hj)) → Matˣ := fun x ↦
    w (((g.liftSymm h)⁻¹.site (x.cast e.symm)).cast e) * ((u (x.cast e.symm) : Matˣ))⁻¹ with hv
  have hrU : isometryConfig (P.levelSeqDom n m j hj) r
      (((P.levelMinimiser n m j hj B).cast e).gauge w) =
      ((P.levelMinimiser n m j hj (h.fieldEquiv _ B)).cast e).gauge v := by
    have hw' : ((P.levelMinimiser n m j hj B).cast e).gauge w =
        ((P.levelMinimiser n m j hj B).gauge fun x ↦ w (x.cast e)).cast e := by
      rw [Config.cast_gauge]
      exact congrArg _ (funext fun y ↦ congrArg w (Site.cast_cast_symm e y).symm)
    have hact : AverageHolo.act (g.liftSymm h)⁻¹.bond (P.levelMinimiser n m j hj B) =
        (P.levelMinimiser n m j hj (h.fieldEquiv _ B)).gauge fun x ↦ ((u x : Matˣ))⁻¹ := by
      rw [hU', RelativeAverage.gauge_gauge_inv]
    rw [hw', TorusIsometry.isometryConfig_cast r (Nat.succ_le_succ hj), LatticeSymm.act_bond_gauge,
      hact, RetainedSmallField.gauge_gauge, Config.cast_gauge]
    rfl
  -- `v` is `1` at the centres of the cells of `T^{(j+1)}`, the ends of the bonds of the layer
  have hvD : RetainedAxialRepresentative.FixesDetermining
      (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj)) v := by
    set D := P.levelTorus n m j hj
    have hwc := (D.forall_mem_TL_crd_zero_iff (Nat.succ_le_succ hj) (w · = 1)).1
      (((fixesDetermining_fullSeq_iff (P.levelSeqDom n m j hj) (Nat.succ_le_succ hj) w).1
        ((fixesDetermining_zoneT_univ_iff _ _ Q w).1 hwD)))
    refine (fixesDetermining_fullSeq_iff (P.levelSeqDom n m j hj) (Nat.succ_le_succ hj) v).2 <|
      (D.forall_mem_TL_crd_zero_iff (Nat.succ_le_succ hj) (v · = 1)).2 fun c ↦ ?_
    have hc : (g.liftSymm h)⁻¹.site (g.centre c) = g.centre (h⁻¹.site c) :=
      (congrArg (fun k : LatticeSymm _ ↦ k.site (g.centre c)) (g.liftSymm_inv h)).symm.trans
        (CubeGrid.centre_site h⁻¹ c).symm
    simp only [hv, Site.cast_cast, Site.cast_rfl, DomainSeq.mem_torus_detGauges_iff.1 hu c,
      OneMemClass.coe_one, inv_one, mul_one]
    exact (congrArg (fun x ↦ w (x.cast e)) hc).trans (hwc _)
  have := (hB₂ h).gauge hComplex v fun x ↦ G.carrier.mul_mem (hw _) (G.carrier.inv_mem (u _).2)
  rw [gaugeLayerData_fullSeq_eq_self _ _ _ hvD] at this
  exact (congrArg (MinimalField (fullSeq (P.levelSeqDom n m j hj) (j + 1) (Nat.succ_le_succ hj))
    G.lieInput_of_compactSpace Q.P.aV0 (P.levelExpData hj Q (h.fieldEquiv _ B))) hrU).mpr this

/-- **The isometries map the minimal configurations for small real data to minimal configurations
for small real data** (`exists_minimalField_isometryConfig`, in the form used by
`sumCovariant_of_sum_eq`): for every `ε > 0` there is `δ > 0` such that `rU` satisfies
`IsSmallMinimal` with `ε` whenever `U` does with `δ`.  The field `B` of `U` is `ιB₀`
(`exists_dataL_zoneField_eq`), and `rU` has the data `e^{iι(hB₀)}`, small with `B₀` for all the
finitely many `h`. -/
theorem exists_isSmallMinimal_isometryConfig [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good) {n m j : ℕ}
    (hj : j ≤ n)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ (r : TorusIsometry (P.levelSeqDom n m j hj) (j + 1))
      (U : Config N (SequenceAverages.N0 (P.levelSeqDom n m j hj))),
      IsSmallMinimal (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace (j + 1)
        (Nat.succ_le_succ hj) Q.P.aV0 δ U →
      IsSmallMinimal (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace (j + 1)
        (Nat.succ_le_succ hj) Q.P.aV0 ε (isometryConfig (P.levelSeqDom n m j hj) r U) := by
  intro ε hε
  obtain ⟨ρ, hρ, hiso⟩ := P.exists_minimalField_isometryConfig hR₀ hP₀ hj hSame hϱ hM
  -- the fields `B₀` near `0` all of whose transports have entries of norm at most `ε`
  have hsmall : ∀ᶠ B₀ in 𝓝 (0 : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace G.lieInput_of_compactSpace), ∀ (h : LatticeSymm ((P.chainScales n m).cellNum
        (j + 1))) (b : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1))),
      ‖LieSpace.val (h.fieldEquiv _ B₀ b)‖ ≤ ε :=
    eventually_all.2 fun h ↦ eventually_all.2 fun b ↦
      ((LieSpace.continuous_norm_val_apply b).comp (h.fieldEquiv _).continuous).continuousAt
        |>.eventually (Iic_mem_nhds (by simpa using hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hsmall (Metric.ball_mem_nhds _ hρ))
  refine ⟨δ / 2, half_pos hδ, fun r U ⟨B, hB, hBδ, hU⟩ ↦ ?_⟩
  obtain ⟨B₀, hB₀, hι⟩ := P.exists_dataL_zoneField_eq hj Q B hB
  obtain ⟨hB₀ε, hB₀ρ⟩ := hball <| mem_ball_zero_iff.2 <|
    ((pi_norm_le_iff_of_nonneg (half_pos hδ).le).2 fun b ↦ (hB₀ b).trans (hBδ _)).trans_lt
      (half_lt_self hδ)
  have hdata : P.levelExpData hj Q B₀ = fun c ↦ expU (Complex.I • B c) := by
    funext c
    rw [levelExpData, hι]
  refine ⟨fun c ↦ dataL G.lieInput_of_compactSpace _
      (zoneField _ Q (Nat.succ_le_succ hj) (P.nn_levelSeqDom hj)
        ((r.cellSymm (Nat.succ_le_succ hj)).fieldEquiv _ B₀))
      ((zoneFullBond _ Q (Nat.succ_le_succ hj)).symm c),
    fun _ ↦ LieSpace.val_mem _, fun _ ↦ hB₀ε _ _,
    hiso r B₀ (mem_ball_zero_iff.1 hB₀ρ) U (by rw [hdata]; exact hU)⟩

/-! ### The covariance of the sum -/

/-- **A family which gives the normalisation at the minimal configurations has the covariance of
the sum** (Core `def:regular-terms`(iv), by our route through [WL] `eq:zero-coupling-family`; the
Supplement's proof of `S-lem:zero-order-family`(iv) takes instead the limit of vanishing threshold
of the whole family): in the setting of `eventually_minimalField_levelMinimiser`,
`Σ_z 𝐄(rU, z) = log Z^{(j)}(rU) - const = log Z^{(j)}(U) - const = Σ_z 𝐄(U, z)`, `rU` being again
minimal for small real data (`exists_isSmallMinimal_isometryConfig`) and
`Z^{(j)}(rU) = Z^{(j)}(U)` (`exists_levelNormalisation_isometryConfig`). -/
theorem IsNormalisationFamily.sumCovariant [ConnectedSpace G.carrier]
    {P : ZeroCouplingSetting G L} {n m j : ℕ} {hj : j ≤ n}
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)} {α₀ α₁ : ℝ}
    {E : TermFamily (N := N) (P.levelSeqDom n m j hj)} {const : ℂ}
    (hT : IsNormalisationFamily Q E const) {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good)
    (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    SumCovariant Q (j + 1) α₀ α₁ E := by
  have hsize := P.size_eq_N0_levelSeqDom (m := m) hj
  have hUU (U : Config N (SequenceAverages.N0 (P.levelSeqDom n m j hj))) :
      (U.cast hsize.symm).cast hsize = U := by
    rw [Config.cast_cast, Config.cast_rfl]
  obtain ⟨ε₁, hε₁, hE⟩ := hT
  obtain ⟨ε₂, hε₂, hZ⟩ := P.exists_levelNormalisation_isometryConfig hR₀ hP₀ hj hSame hϱ hM
  refine sumCovariant_of_sum_eq
    (fun U ↦ (Real.log (P.levelNormalisation n m j hj (U.cast hsize.symm)) : ℂ) - const)
    (fun _ ↦ ⟨ε₁, hε₁, fun U hU ↦ ?_⟩) (fun _ ↦ ⟨ε₂, hε₂, fun r U hU ↦ ?_⟩)
    (fun _ ↦ P.exists_isSmallMinimal_isometryConfig hR₀ hP₀ hj hSame hϱ hM)
  · have h := hE (U.cast hsize.symm) (Eq.mpr (congrArg (IsSmallMinimal _
      G.lieInput_of_compactSpace (j + 1) (Nat.succ_le_succ hj) Q.P.aV0 ε₁) (hUU U)) hU)
    rwa [levelTotal, hUU] at h
  · have h := hZ r (U.cast hsize.symm) (Eq.mpr (congrArg (IsSmallMinimal _
      G.lieInput_of_compactSpace (j + 1) (Nat.succ_le_succ hj) Q.P.aV0 ε₂) (hUU U)) hU)
    rw [hUU] at h
    rw [h]

/-! ### The functional of the level -/

variable {P : ZeroCouplingSetting G L} {n m : ℕ} {j : Fin (n + 1)}

variable {α₀ α₁ E₀ κ : ℝ} {R₀ : SeqDom} {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}
  {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le)}

/-- **A family which gives the normalisation at the minimal configurations gives the functional
of the level** ([WL] `eq:zero-coupling-family` at `U = U_{j+1}(e^{iB})`): in a pair setting `Q`
of `prop:polarisation` at good constants `P₀` on the sequence of the level, a family of regular
terms which gives the normalisation of the step at the minimal configurations
(`IsNormalisationFamily`) gives `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` near `0`
(`IsLevelFamily`): the moved minimiser is a minimal configuration for the data `e^{iιB}`
(`eventually_minimalField_levelMinimiser`), and `ιB → 0` with `B`. -/
theorem IsNormalisationFamily.isLevelFamily [ConnectedSpace G.carrier]
    {T : RegularTerms Q (j + 1) α₀ α₁ E₀ κ} {const : ℂ} (hT : IsNormalisationFamily Q T.E const)
    (hR₀ : R₀.L = L) (hP₀ : P₀.Good)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    IsLevelFamily T const := by
  obtain ⟨ε, hε, hT⟩ := hT
  filter_upwards [P.eventually_minimalField_levelMinimiser hR₀ hP₀ j.is_le hSame hϱ hM,
    eventually_norm_dataL_zoneField_lt Q _ (P.nn_levelSeqDom j.is_le) hε] with B hU hB
  have hBε : ∀ c, ‖dataL G.lieInput_of_compactSpace _
      (zoneField _ Q (Nat.succ_le_succ j.is_le) (P.nn_levelSeqDom j.is_le) B)
      ((zoneFullBond _ Q (Nat.succ_le_succ j.is_le)).symm c)‖ ≤ ε := fun c ↦
    (norm_le_pi_norm _ _).trans hB.le
  rw [levelFunction_apply, ← sub_eq_iff_eq_add,
    ← hT _ ⟨_, fun _ ↦ GaugeGroup.LieSpace.val_mem _, hBε, hU⟩]
  exact (sum_levelPoint _ (Nat.succ_le_succ j.is_le) _).symm

/-- **Families of order zero along the chain give the functionals of the level** ([WL]
`lem:zero-coupling-family`, `lem:infinite-volume`(ii)): if the normalisations of the level `j + 1`
are given by families along the chain with the numbers `K` and the constants `α`
(`HasNormalisationFamilyChain`), then the functionals `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of
the level are given by families of regular terms along the chain, with the same numbers and
constants (`HasFamilyChain`).  The families are the given ones: the sum is covariant
(`IsNormalisationFamily.sumCovariant`), and the moved minimiser is a minimal configuration
(`IsNormalisationFamily.isLevelFamily`). -/
theorem HasNormalisationFamilyChain.hasFamilyChain_levelFunction [ConnectedSpace G.carrier]
    {K : RegularFamilyNumbers G L} {α : RegularFamilyConstants}
    (h : P.HasNormalisationFamilyChain K α j) :
    P.HasFamilyChain K α j fun m ↦ P.levelFunction n m j := by
  intro hM m
  obtain ⟨T, const, hT⟩ := h hM m
  have hM' (i : ℕ) := K.A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n (m + i) j j.is_le) hM
  exact ⟨fun i ↦ (T i).toRegularTerms ((hT.isNormalisationFamily i).sumCovariant
      (R₀ := refSeqDom L P.odd_L K.A.three_le_L) rfl K.isAdmissible.good (.refl _)
      K.isAdmissible.ϱ_le (hM' i)), const,
    fun i ↦ IsNormalisationFamily.isLevelFamily (T := (T i).toRegularTerms _)
      (R₀ := refSeqDom L P.odd_L K.A.three_le_L) (hT.isNormalisationFamily i) rfl
      K.isAdmissible.good (.refl _) K.isAdmissible.ϱ_le (hM' i), hT.agree⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
