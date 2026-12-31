module

public import CoreLean.WilsonLoop.Core.PartialCovariance
public import CoreLean.WilsonLoop.Core.SmallMinConst
public import CoreLean.WilsonLoop.Core.TorusIsometryCells
public import CoreLean.WilsonLoop.Proof.CellEnergy
public import CoreLean.WilsonLoop.Proof.FamilyTotalSetting

/-!
# The covariance of the total of a family at the minimal configurations

Core `def:regular-terms`(iv) asks that the sum of the terms of a family over the torus is invariant
under the isometries of the torus which map `T^{(j)}` onto itself, at the minimal configurations for
small data (`RegularFamily.SumCovariant`, a condition of `def:density`).  The estimates of
`lem:cell-energy` use it as the invariance of the total `B ↦ ∑_z 𝐄(𝕋, U_j(e^{iB}), z)` near `B = 0`
under the symmetries of `T^{(j)}`, at the minimal configurations in the axial gauge
(`DensityConstants.IsCovariantFamily`).  This file derives the second from the first.

## Main definitions

* `CoreLean.RetainedSmallField.TorusIsometry.ofCellSymm`: the isometry of the torus of a symmetry of
  `T^{(p)}`, the inverse of `TorusIsometry.cellSymm`.

## Main statements

* `RetainedSmallField.ZoneChart.eventually_isSmallMinimal`: near `B = 0` the configurations
  `e^{ia₀ℋ(B)}` of a chart at the trivial pair are minimal configurations for small data.
* `RegularFamily.SumCovariant.isCovariantFamily`: a family of regular terms with
  `def:regular-terms`(iv) is covariant in the sense of `lem:cell-energy`.

## Implementation notes

The minimal configuration `U_{j+1}(e^{iB})` in the axial gauge is a gauge transform of the
configuration `e^{ia₀ℋ(B)}` of a chart at the trivial pair, which is itself a minimal configuration
for small data, since its averages are near `1`; and `U_{j+1}(e^{ihB})` is a gauge transform of its
image under the isometry of `h` (`torusMovedMinimiser_latticeSymm`).  The terms are gauge invariant
on the spaces of pairs, which contain the pairs of both near the trivial data
(`eventually_ofCurrent_act_zoneE_mem_pairSpace`).
The number `ε` of `SumCovariant` is not used: only the germ at `0` enters.

## References

* Core `def:regular-terms`(iv), `eq:regular-covariance`, `lem:cell-energy`, `thm:minimiser`(ii).
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational RetainedSmallField
  RetainedGauge WilsonLoop

/-! ### The isometry of a symmetry of the cells -/

namespace RetainedSmallField.TorusIsometry

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {p : ℕ}

/-- **The isometry of the torus of a symmetry of `T^{(p)}`** (Core `def:regular-terms`(iv)): its
signed permutation, and the translation by the centre of the cell of its translation. -/
def ofCellSymm (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) : TorusIsometry D.toSeqDom p where
  P := ⟨h.perm, fun μ ↦ !h.sign μ⟩
  t := ((S.cells p hp).centre h.shift).cast D.size_eq_N0
  t_mem := by
    rw [DomainSeq.ef_eq_emb]
    refine Scales.emb_mem_T_iff.2 ?_
    rw [Site.cast_cast, Site.cast_rfl]
    exact CubeGrid.centre_cubeOf_eq_self_iff.1 (congrArg _ ((S.cells p hp).cubeOf_centre h.shift))

/-- Every symmetry of `T^{(p)}` is that of an isometry of the torus. -/
@[simp]
theorem cellSymm_ofCellSymm (hp : p ≤ S.k) (h : LatticeSymm (S.cellNum p)) :
    (ofCellSymm (D := D) hp h).cellSymm hp = h := by
  refine LatticeSymm.ext (by rfl) (funext fun μ ↦ Bool.not_not _) ?_
  change (S.cells p hp).cubeOf
    ((((S.cells p hp).centre h.shift).cast D.size_eq_N0).cast D.size_eq_N0.symm) = _
  rw [Site.cast_cast, Site.cast_rfl]
  exact (S.cells p hp).cubeOf_centre h.shift

end RetainedSmallField.TorusIsometry

/-! ### The configurations of the chart as minimal configurations -/

section Chart

variable {N : ℕ}

/-- **The averages of a configuration tend to `1` with the configuration** (Core
`lem:average-domain`(ii)), for upstream's averages, on a fixed lattice: they are holomorphic at the
trivial configuration. -/
theorem RetainedGauge.tendsto_averaged_one (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) :
    Tendsto (fun U : Config N (SequenceAverages.N0 S) ↦ averaged S U j) (𝓝 1) (𝓝 1) := by
  have hc : ContinuousAt (fun U : Config N (SequenceAverages.N0 S) ↦ averaged S U j) 1 := by
    refine AverageHolo.continuousAt_comp_moveC_iff.1 ?_
    refine continuousAt_pi.2 fun κ ↦ continuousAt_pi.2 fun y ↦ ?_
    rw [Units.isOpenEmbedding_val.isInducing.continuousAt_iff]
    refine (SFAnalytic.Mpow_analyticAt_active _
      (RelativeAverage.moveC_analyticAt (1 : Config N (SequenceAverages.N0 S)) 0)
      (fun l hl ↦ RetainedInteriorAveragesStep.level_size S hl) j hj κ y ?_).continuousAt
    rw [AverageHolo.moveC_zero]
    exact qGood1_oneC _ _ _ j κ y
  rwa [ContinuousAt, averaged_one] at hc

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **Minimal configurations for data near `1` are minimal configurations for small data** (the
logarithm of `G`, `lem:logarithm`): data with values in `G` near `1` are `e^{iB}` with a small real
`B`. -/
theorem exists_isSmallMinimal_of_near_one (hGc : IsClosed G.mats) {S : SeqDom} {j : ℕ}
    (hj : j ≤ S.k) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : LBond (fullSeq S j hj) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (U : Config N (SequenceAverages.N0 S)), (∀ b, V b ∈ G.carrier) →
      (∀ b, ‖(V b : Matrix (Fin N) (Fin N) ℂ) - 1‖ < δ) →
      MinimalField (fullSeq S j hj) hG a V U → IsSmallMinimal S hG j hj a ε U := by
  obtain ⟨rl, hrl, hrl4, hlog⟩ := RelativeAverage.log_mem_lie G hGc
  refine ⟨min rl (ε / 2), lt_min hrl (half_pos hε), fun V U hV hV1 h ↦ ?_⟩
  have hl (b) := hlog _ (hV b) _ (hV1 b).le (min_le_left _ _)
  refine ⟨fun b ↦ (1 / Complex.I) • LogM (V b : Matrix (Fin N) (Fin N) ℂ),
    fun b ↦ (hl b).1, fun b ↦ (hl b).2.1.trans ?_, ?_⟩
  · have := min_le_right rl (ε / 2)
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  · have e : V = fun b ↦ expU (Complex.I • (1 / Complex.I) •
        LogM (V b : Matrix (Fin N) (Fin N) ℂ)) := by
      refine funext fun b ↦ Units.ext ?_
      rw [expU_val, ← (hl b).2.2]
      exact (exp_LogM ((hV1 b).trans_le ((min_le_left _ _).trans (hrl4.trans (by norm_num))))).symm
    exact e ▸ h

variable [NeZero N]

/-- The configuration `e^{ia₀ℋ(B)}` of a chart at the trivial pair tends to `1` with `B`. -/
theorem RetainedSmallField.ZoneChart.tendsto_zoneE_one {S : SeqDom} {Q : PairSetting hG S} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q univ j hj) :
    Tendsto (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG ↦
      (zoneE c (dataL hG _ B) : Config N (SequenceAverages.N0 S))) (𝓝 0) (𝓝 1) := by
  have hr := C_d_mul_cubeEps_pos Q
  have hH : Tendsto (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG ↦
      liftForm hG (zoneHK c B)) (𝓝 0) (𝓝 0) := by
    have h := (zoneHK_analyticAt c (B := 0) (by rwa [norm_zero])).continuousAt.tendsto
    rw [zoneHK_zero c] at h
    exact tendsto_pi_nhds.2 fun μ ↦ tendsto_pi_nhds.2 fun x ↦
      (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h μ) x)
  have hexp : Tendsto (fun A : Form1 N (SequenceAverages.N0 S) ↦ expMul (PairConcrete.aC S) A 1)
      (𝓝 0) (𝓝 1) := by
    refine Continuous.tendsto' ?_ _ _ (expMul_zero' _ _)
    refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
    exact (continuous_expU.comp ((continuous_apply_apply μ x).const_smul
      (Complex.I * PairConcrete.aC S))).mul continuous_const
  refine (hexp.comp hH).congr' ?_
  filter_upwards [Metric.ball_mem_nhds 0 hr] with B hB
  exact (zoneE_eq c (mem_ball_zero_iff.1 hB)).symm

/-- **The configurations of the chart are minimal configurations for their own averages** (Core
`thm:background-field`(iii)): for real `B` in the domain of the chart, `e^{ia₀ℋ(B)}` is a minimal
configuration of the sequence `Ω_1 = ⋯ = Ω_j = 𝕋`, since a gauge transform of it is one for the
data `e^{iB}`. -/
theorem RetainedSmallField.ZoneChart.exists_minimalField (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {S : SeqDom}
    {Q : PairSetting hG S} (haV0 : 0 ≤ Q.P.aV0) {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q univ j hj) {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG}
    (hB : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q)
    (hreal : ∀ b, (B b : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) :
    ∃ V : LBond (fullSeq S j hj) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ b, V b ∈ G.carrier) ∧
      MinimalField (fullSeq S j hj) hG Q.P.aV0 V
        (zoneE c (dataL hG _ B) : Config N (SequenceAverages.N0 S)) := by
  obtain ⟨u, hu, hmin⟩ : ∃ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ x, u x ∈ G.carrier) ∧
        SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
          (retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B))
          (restrictSupport (zoneT S Q univ j hj) _ ((zoneE c (dataL hG _ B)).gauge u)) := by
    obtain ⟨-, -, hAll⟩ := c.move
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hAll _ hB fun b ↦ (B b).2
    obtain ⟨-, hu, -, hm⟩ := h fun b ↦ hreal b
    exact ⟨_, hu, hm⟩
  have h := (minimalField_full_of_zone S Q hj haV0 hmin).gauge
    (AverageHolo.carrier_le_complexified G hGc hconn) (fun x ↦ (u x)⁻¹)
    fun x ↦ G.carrier.inv_mem (hu x)
  have e : ((zoneE c (dataL hG _ B) : Config N (SequenceAverages.N0 S)).gauge u).gauge
      (fun x ↦ (u x)⁻¹) = zoneE c (dataL hG _ B) := RelativeAverage.gauge_gauge_inv _ _
  refine ⟨_, fun b ↦ ?_, Eq.mp (congrArg (fun U : Config N (SequenceAverages.N0 S) ↦
    MinimalField (fullSeq S j hj) hG Q.P.aV0 _ U) e) h⟩
  have hd (b) : retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B) b ∈
      G.carrier := by
    rw [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one, dataL_apply]
    exact expU_mem_of_lie (hreal _)
  exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hu _)) (hd _))
    (G.carrier.inv_mem (G.carrier.inv_mem (hu _)))

/-- **The configurations of the chart are minimal configurations for small data** (Core
`thm:background-field`(iii), `def:regular-terms`(iv)): for real `B` near `0` the configuration
`e^{ia₀ℋ(B)}` of a chart at the trivial pair on the torus is a minimal configuration of the sequence
`Ω_1 = ⋯ = Ω_j = 𝕋` for data `e^{iB'}` with `B'` as small as we want. -/
theorem RetainedSmallField.ZoneChart.eventually_isSmallMinimal (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {S : SeqDom}
    {Q : PairSetting hG S} (haV0 : 0 ≤ Q.P.aV0) {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q univ j hj) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B in 𝓝 (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
      (∀ b, (B b : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
        IsSmallMinimal S hG j hj Q.P.aV0 ε (zoneE c (dataL hG _ B)) := by
  obtain ⟨δ, hδ, H⟩ := exists_isSmallMinimal_of_near_one (hG := hG) hGc hj Q.P.aV0 hε
  have hdata : ∀ᶠ U in 𝓝 (1 : Config N (SequenceAverages.N0 S)), ∀ b : LBond (fullSeq S j hj),
      ‖((layerData (fullSeq S j hj) U b : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ < δ := by
    refine eventually_all.2 fun b ↦ ?_
    have h := tendsto_averaged_one (N := N) (fullSeq S j hj) b.2.1
    have h' := (Units.continuous_val.tendsto _).comp
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h b.1.2.2) (crd (fullSeq S j hj) b.scale b.1.2.1))
    refine (h'.sub_const 1).norm.eventually_lt_const (lt_of_eq_of_lt ?_ hδ)
    exact (congrArg norm (sub_self _)).trans norm_zero
  filter_upwards [c.tendsto_zoneE_one.eventually hdata,
    Metric.ball_mem_nhds 0 (C_d_mul_cubeEps_pos Q)] with B hB hBr hreal
  obtain ⟨V, hV, h⟩ := c.exists_minimalField hGc hconn haV0
    (by rw [norm_dataL]; exact mem_ball_zero_iff.1 hBr) hreal
  exact H V _ hV (fun b ↦ by rw [← h.1.2]; exact hB b) h

end Chart

/-! ### The covariance -/

namespace WilsonLoop.RegularFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

variable {P : PairSpaceParams N C G} {P₀ : DerivedConstants P.setting.hG C.L}
  {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {α₀ α₁ E₀ κ : ℝ}

/-- **The sums of a covariant family at the configurations of the chart** (Core
`def:regular-terms`(iv)): for real `B` near `0` the sum of a covariant family at the image of the
configuration `e^{ia₀ℋ(B)}` of a chart at the trivial pair under a symmetry of `T^{(j+1)}` is that
at the configuration itself.  The constant `a` of the action in `SumCovariant` is arbitrary
(`smallMin_change_const`). -/
theorem SumCovariant.eventually_sum_sumIn_act_zoneE (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hβ : P.βd ≤ P₀.βb) (hL : 28 ≤ C.L)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) {a : ℝ} (ha : 0 < a)
    (hs : E.SumCovariant P.setting.hG hj a
      (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀))
    (z : ZoneChart C.seqDom P.setting.pair univ (j + 1) hj)
    (h : LatticeSymm (C.cellNum (j + 1))) :
    ∀ᶠ B in 𝓝 (0 : LBond (zoneT C.seqDom P.setting.pair univ (j + 1) hj) →
        G.lieCSubmodule P.setting.hG),
      (∀ b, (B b : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
        ∑ x, E.sumIn (C.spacing 0 : ℂ) P.setting.hG Finset.univ
          (AverageHolo.act ((C.cells (j + 1) hj).liftSymm h)⁻¹.bond
            ((zoneE z (dataL P.setting.hG _ B)).cast C.size_eq_N0.symm)) x =
        ∑ x, E.sumIn (C.spacing 0 : ℂ) P.setting.hG Finset.univ
          ((zoneE z (dataL P.setting.hG _ B)).cast C.size_eq_N0.symm) x := by
  have hM := P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)
  have haV0 : 0 < P.setting.pair.P.aV0 := by
    obtain ⟨-, -, -, h, -⟩ := id hP₀
    exact hP.2.2.2.1 ▸ h
  -- the isometry of the torus of `h`
  let r : TorusIsometry C.seqDom (j + 1) := TorusIsometry.ofCellSymm
    (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) hj h
  have hr (V : Config N C.size) : isometryConfig C.seqDom r (V.cast C.size_eq_N0) =
      (AverageHolo.act ((C.cells (j + 1) hj).liftSymm h)⁻¹.bond V).cast C.size_eq_N0 := by
    have := TorusIsometry.isometryConfig_cast
      (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hj V
    rwa [TorusIsometry.cellSymm_ofCellSymm] at this
  -- the covariance for the constant of the chart
  obtain ⟨ε, hε, hcov⟩ := hs.change_const (smallMin_change_const G P.setting.hG G.isClosed_mats
    G.isConnected_carrier C.seqDom P₀ hP₀ C.seqDom P.setting.pair rfl hP P.setting.layer_ϱb.ge hM
    (hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hβ) (Nat.succ_pos j) hj haV0 ha)
  -- the pairs of the configurations and of their images lie in the spaces
  have hmem (g : LatticeSymm C.size) : ∀ᶠ B in 𝓝 (0 : LBond (zoneT C.seqDom P.setting.pair univ
      (j + 1) hj) → G.lieCSubmodule P.setting.hG), ∀ X, PairOn.ofCurrent (C.spacing 0 : ℂ)
        P.setting.hG ((C.pi (j + 1) hj).unionSites X) (AverageHolo.act g⁻¹.bond
          ((zoneE z (dataL P.setting.hG _ B)).cast C.size_eq_N0.symm)) ∈
            pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ :=
    eventually_all.2 fun X ↦ eventually_ofCurrent_act_zoneE_mem_pairSpace hP₀ hP hL hj z g _ hα₀ hα₁
  filter_upwards [hmem 1, hmem ((C.cells (j + 1) hj).liftSymm h),
    z.eventually_isSmallMinimal G.isClosed_mats G.isConnected_carrier haV0.le hε]
    with B h₁ h₂ hB hreal
  refine hcov r _ _ ?_ (hr _).symm (fun X _ ↦ ?_) fun X _ ↦ h₂ X
  · rw [Config.cast_cast, Config.cast_rfl]
    exact hB hreal
  · have := h₁ X
    rwa [inv_one, LatticeSymm.act_one] at this

/-- **The total of a covariant family of regular terms is covariant** (Core `def:regular-terms`(iv),
as `lem:cell-energy` uses it): if the sums of a family of regular terms on the spaces
`𝔘^c_{j+1}(X; α₀, α₁)` are invariant under the isometries at the minimal configurations for small
data (`SumCovariant`), then its total at the minimal configurations in the axial gauge
(`familyTotal`) is invariant near `B = 0` under the symmetries of `T^{(j+1)}`. -/
theorem SumCovariant.isCovariantFamily {c : DensityConstants C G} (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hβ : P.βd ≤ P₀.βb) (hL : 28 ≤ C.L)
    (H : c.minimiser.IsMinimalOrbit c.hr c.hG) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
      E₀ κ)
    (hs : E.SumCovariant c.hG hj c.a₀v
      (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)) :
    c.IsCovariantFamily hj E := by
  intro h
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have hK := c.fits_torus hj
  have h21 := c.minimiser.twentyOne_mul_le_R₂
  have hLR : C.L ≤ c.minimiser.R₂ := by omega
  have hLe : C.L ≤ C.L ^ c.eMc := hLR.trans <|
    (Nat.le_mul_of_pos_right _ c.minimiser.M₁_pos).trans c.R₂_mul_M₁_le
  obtain ⟨z⟩ := zone_chart_univ P.setting.hG G.isClosed_mats C.seqDom P₀ hP₀ C.seqDom
    P.setting.pair rfl hP P.setting.layer_ϱb.ge
    (P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) (Nat.succ_pos j) hj
  have hmem (g : LatticeSymm C.size) : ∀ᶠ B in 𝓝 (0 : LBond (zoneT C.seqDom P.setting.pair univ
      (j + 1) hj) → G.lieCSubmodule P.setting.hG), ∀ X, PairOn.ofCurrent (C.spacing 0 : ℂ)
        P.setting.hG ((C.pi (j + 1) hj).unionSites X) (AverageHolo.act g⁻¹.bond
          ((zoneE z (dataL P.setting.hG _ B)).cast C.size_eq_N0.symm)) ∈
            pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀ :=
    eventually_all.2 fun X ↦ eventually_ofCurrent_act_zoneE_mem_pairSpace hP₀ hP hL hj z g _ hα₀ hα₁
  have hι := tendsto_zoneField P.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm
  filter_upwards [eventually_torusMovedMinimiser_eq_gauge_cast_zoneE hP₀ hP hL H hK
      (by omega : 27 ≤ c.minimiser.R₂) hLe z,
    hι.eventually (hmem 1), hι.eventually (hmem ((C.cells (j + 1) hj).liftSymm h)),
    hι.eventually (hs.eventually_sum_sumIn_act_zoneE hP₀ hP hβ hL hα₀ hα₁ c.minimiser.a₀v_pos z h)]
    with B hU h₁ h₂ hcov
  obtain ⟨w, hw, hU⟩ := hU
  -- the minimal configuration of the image of the field is a gauge transform of the image
  obtain ⟨u, -, hu⟩ := torusMovedMinimiser_latticeSymm hK.two_mul_L_le (H.minimalOrbit_univ hK)
    c.minimiser.a₁v_pos.le h B
  rw [hU, LatticeSymm.act_gauge, Config.gauge_gauge] at hu
  refine ((Finset.sum_congr rfl fun x _ ↦ ?_).trans
    (hcov fun b ↦ GaugeGroup.LieSpace.val_mem _)).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  · exact (congrArg (E.sumIn (C.spacing 0 : ℂ) c.hG Finset.univ · x) hu).trans
      (hE.sumIn_gauge _ _ h₂ (fun x ↦ G.carrier.mul_mem (u x).2 (hw _)) x)
  · refine ((congrArg (E.sumIn (C.spacing 0 : ℂ) c.hG Finset.univ · x) hU).trans
      (hE.sumIn_gauge _ _ (fun X ↦ ?_) hw x)).symm
    have := h₁ X
    rwa [inv_one, LatticeSymm.act_one] at this

end WilsonLoop.RegularFamily

end CoreLean
