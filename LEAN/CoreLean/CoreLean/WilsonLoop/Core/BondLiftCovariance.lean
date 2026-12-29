module

public import CoreLean.LocalUnitsStar
public import CoreLean.SFGaugeTransfer
public import CoreLean.WilsonLoop.Core.AverageDefinedGauge
public import CoreLean.WilsonLoop.Core.BondLiftLocality
public import CoreLean.WilsonLoop.Core.BoundaryTransportField
public import CoreLean.WilsonLoop.Core.LoopsGauge

/-!
# The lift of a bond is covariant under complex gauge transformations

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-fields`): "the construction commutes
with gauge transformations".  In the proof of `lem:cut-source-size` this is used for the complex
transformation `k₂` of the frame of the second pair, of which only a bound `‖Ad‖ ≤ 16` is known.

The lift `I_c` and the averages `Q` are made of mean transports, and these are covariant where the
transports of the configuration and those of its transform both lie in the chart of the group mean.
So the covariance at a bond `c` of the layers is stated here under upstream's condition
`SFCov.QGood1` at `c` for both configurations.  It asks nothing of the transformation.

For a transformation with `‖u‖ ‖u⁻¹‖ ≤ K` both conditions hold at the configurations `e^{iX}U` of
the setting of the lift (`IsBondLiftSetting`), for a constant which depends on `K` too.

## Main definitions

* `CoreLean.SequenceOperators.IsGaugeChartAt`: the averages below a bond `c` of the layers are in
  the charts at `U` and at `U^u`.
* `CoreLean.SequenceOperators.HasGaugeCharts`: this holds in the setting of the lift for the
  transformations bounded by `K`.

## Main statements

* `CoreLean.MultiscaleAverages.compLift_gauge`: the composite lift is covariant.
* `CoreLean.SequenceOperators.IsGaugeChartAt.bondLift_gauge`,
  `CoreLean.SequenceOperators.IsGaugeChartAt.bondLiftAdjoint_gauge`: `I_c` and its adjoint are
  covariant.
* `CoreLean.SequenceOperators.QseqStar_gauge_apply`: `Q^*μ` is covariant at a bond which lies in the
  blocks of bonds with this property only.
* `CoreLean.SequenceOperators.exists_hasGaugeCharts`: `HasGaugeCharts` holds for some `a > 0`.

## References

* Core `def:chain-fields`, `eq:cut-source`, `lem:cut-source-size`, `prop:relative-average`(ii),
  `lem:group-mean`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

open Lattices SeqDom SequenceIndex LatticePaths BlockPaths AxialReference RetainedGauge
  RelativeAverage RegularAverages BoxGeometry LatticeKappa AverageHolo
open scoped Matrix.Norms.L2Operator

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **The lift by one level is covariant** (Core `def:chain-fields`), where the transports of the
blocks at the bonds of the form are. -/
theorem stepLift_gauge (hj : j < k) {V : Config N (nn h m k j)} {u : Site (nn h m k j) → GLN}
    {C : Form1 N (nn h m k (j + 1))}
    (hV : ∀ κ y, C κ y ≠ 0 → IsTransCovariantAt V u (up h m k j y) h) :
    stepLift h m k j (V.gauge u) (AdF1 (u ∘ up h m k j) C) = AdF1 u (stepLift h m k j V C) := by
  change _ = AdFL u (stepLift h m k j V C)
  rw [stepLift_apply, stepLift_apply, map_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h0 : C κ y = 0
  · rw [h0, map_zero, map_zero, AdF1, h0]
    exact (congrArg _ (map_zero (AdL (u (up h m k j y))))).trans (map_zero _)
  · exact faceLift_gauge (hV κ y h0) (four_mul_add_two_le_nn h m k j hj) _

/-- **The composite lift is covariant** (Core `def:chain-fields`: "the construction commutes with
gauge transformations"): `𝓛(U^u) Ad_u C = Ad_u 𝓛(U) C` for a form `C` on the bonds at which the
averages below are in the charts of the group mean for `U` and for `U^u`. -/
theorem compLift_gauge {U : Config N (nn h m k 0)} {u : Site (nn h m k 0) → GLN} :
    ∀ {j : ℕ}, j ≤ k → ∀ {C : Form1 N (nn h m k j)},
      (∀ κ y, C κ y ≠ 0 → SFCov.QGood1 h m k U j κ y ∧ SFCov.QGood1 h m k (U.gauge u) j κ y) →
      compLift h m k (U.gauge u) j (AdF1 (u ∘ SFCov.ups h m k j) C) =
        AdF1 u (compLift h m k U j C)
  | 0, _, _, _ => rfl
  | j + 1, hj, C, hC => by
    have hM := SFCov.Mpow_gauge h m k U u j (by omega)
    have hs : stepLift h m k j (Mpow h m k (fun _ ↦ True) logM (U.gauge u) j)
        (AdF1 (u ∘ SFCov.ups h m k (j + 1)) C) =
          AdF1 (u ∘ SFCov.ups h m k j)
            (stepLift h m k j (Mpow h m k (fun _ ↦ True) logM U j) C) := by
      rw [hM]
      refine stepLift_gauge (u := u ∘ SFCov.ups h m k j) (by omega) fun κ y hy ↦ ?_
      obtain ⟨h1, h2⟩ := hC κ y hy
      have h2 := h2.1
      rw [hM] at h2
      exact trans_gauge_on_chart _ _ _ _ (SFCov.chart_of_goodAt h1.1) (SFCov.chart_of_goodAt h2)
    rw [compLift_succ, compLift_succ, LinearMap.comp_apply, LinearMap.comp_apply, hs]
    refine compLift_gauge (j := j) (by omega) fun κ z hz ↦ ?_
    obtain ⟨y, hy, hm, hp⟩ := exists_of_stepLift_apply_ne_zero (by omega) hz
    have hb : BoxBond (up h m k j y) h κ κ z :=
      ⟨.inl hm, .inr ((bp_up_iff (by omega)).2 hp)⟩
    exact ⟨(hC κ y hy).1.2.2.2 κ z hb, (hC κ y hy).2.2.2.2 κ z hb⟩

end MultiscaleAverages

namespace SequenceOperators

open MultiscaleAverages SequenceAverages RetainedUnit WalkLocal ConcretePairing PairConcrete
  BlockFormDirichlet RetainedVariational

variable {S : SeqDom}

/-! ### The covariance at a bond -/

/-- **The averages below a bond `c` of the layers are in the charts of the group mean at `U` and at
`U^u`** (upstream's `SFCov.QGood1`, with `MeanTransportChartAt`).  Then the operators at `c` which
are made of the mean transports are covariant, without a condition on `u`. -/
structure IsGaugeChartAt (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (c : LBond S) : Prop where
  /-- The charts at `U`. -/
  good : SFCov.QGood1 (hS S) S.mT S.k U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)
  /-- The charts at `U^u`. -/
  good_gauge : SFCov.QGood1 (hS S) S.mT S.k (U.gauge u) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)

variable {U : Config N (SequenceAverages.N0 S)}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {c : LBond S}

/-- **The lift `I_c` is covariant**: `I_c(U^u) Ad_{u(c_-)} Z = Ad_u I_c(U) Z` (Core
`def:chain-fields`). -/
theorem IsGaugeChartAt.bondLift_gauge (hc : IsGaugeChartAt U u c) (Z : Mat) :
    bondLift S (U.gauge u) c (Ad (SFCov.uC S u c) Z) = AdF1 u (bondLift S U c Z) := by
  classical
  have h : bondSingle S c (Ad (SFCov.uC S u c) Z) =
      AdF1 (u ∘ SFCov.ups (hS S) S.mT S.k c.1.1) (bondSingle S c Z) := by
    funext κ y
    simp only [AdF1, bondSingle_apply]
    by_cases hκ : κ = c.1.2.2
    · subst hκ
      by_cases hy : y = crd S c.1.1 c.1.2.1
      · subst hy
        simp only [Pi.single_eq_same]
        rfl
      · simp [Pi.single_eq_of_ne hy, Ad]
    · simp [Pi.single_eq_of_ne hκ, Ad]
  rw [bondLift, LinearMap.comp_apply, h]
  refine compLift_gauge c.2.1 fun κ y hy ↦ ?_
  rw [bondSingle_apply] at hy
  obtain rfl : κ = c.1.2.2 := by
    by_contra hκ
    exact hy (by rw [Pi.single_eq_of_ne hκ, Pi.zero_apply])
  obtain rfl : y = crd S c.1.1 c.1.2.1 := by
    by_contra hy'
    exact hy (by rw [Pi.single_eq_same, Pi.single_eq_of_ne hy'])
  exact ⟨hc.good, hc.good_gauge⟩

variable [NeZero N] {G : GaugeGroup N}

/-- **The adjoint of the lift is covariant**: `(I_c^* Ad_u J)(U^u) = Ad_{u(c_-)} (I_c^* J)(U)` (Core
`eq:cut-source`), for a transformation whose value at `c_-` preserves `𝔤ᶜ`. -/
theorem IsGaugeChartAt.bondLiftAdjoint_gauge (hc : IsGaugeChartAt U u c) (hG : G.LieInput)
    (hu : SFCov.uC S u c ∈ G.lieCStabilizer) (J : Form1 N (SequenceAverages.N0 S)) :
    bondLiftAdjoint hG (U.gauge u) (AdF1 u J) c =
      Ad (SFCov.uC S u c) (bondLiftAdjoint hG U J c) := by
  set g := SFCov.uC S u c
  have hac : ((c.ac ^ 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_pos (LBond.ac_pos c) 4).ne'
  -- the two sides have their values in `𝔤ᶜ`, and the same pairings with `𝔤ᶜ`
  have hR : Ad g (bondLiftAdjoint hG U J c) ∈ G.lieC :=
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer hu (bondLiftAdjoint_mem_lieC hG J c)
  have key (Z : Mat) (hZ : Z ∈ G.lieC) :
      ntr (bondLiftAdjoint hG (U.gauge u) (AdF1 u J) c * Z) =
        ntr (Ad g (bondLiftAdjoint hG U J c) * Z) := by
    have hZ' : Ad g⁻¹ Z ∈ G.lieC :=
      GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (inv_mem hu) hZ
    have e : Z = Ad g (Ad g⁻¹ Z) := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
    refine mul_left_cancel₀ hac ?_
    rw [← pairForm1_bondLift hG _ c hZ]
    conv_lhs => rw [e, hc.bondLift_gauge]
    conv_rhs => rw [e, SFCov.ntr_Ad_Ad]
    rw [SFBounds.pairForm1_AdF1, pairForm1_bondLift hG J c hZ']
  refine WalkFamilies.eq_of_ntr_mul fun Z ↦ ?_
  have h1 := key (piProj hG Z) (proj_mem hG Z)
  rwa [← CriticalSequence.ntr_proj_symm, ← CriticalSequence.ntr_proj_symm,
    RelativeAverage.piProj_self hG (bondLiftAdjoint_mem_lieC hG _ c),
    RelativeAverage.piProj_self hG hR, ntr_mul_comm, ntr_mul_comm _ Z] at h1

/-- **`Q^*` is covariant at a bond of the fine lattice**: `Q^*(U^u)(Ad_u μ) = Ad_u Q^*(U)μ` at a
bond which lies in the blocks of those bonds `c` of the layers only at which `μ(c) = 0`, or at which
`Q` is covariant. -/
theorem QseqStar_gauge_apply (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {μ : LBond S → Mat} {i : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h : ∀ c, μ c ≠ 0 → (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → IsGaugeChartAt U u c) :
    QseqStar S (fun _ ↦ True) logM (U.gauge u) (fun c ↦ Ad (SFCov.uC S u c) (μ c)) i x =
      Ad (u x) (QseqStar S (fun _ ↦ True) logM U μ i x) := by
  classical
  let I : Set (LBond S) := {c | (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2}
  have h1 := WalkFamilies.QseqStar_gauge_of U u hn (I.indicator μ) fun c hc ↦ by
    have hcI := Set.mem_of_indicator_ne_zero hc
    rw [Set.indicator_of_mem hcI] at hc
    exact ⟨(h c hc hcI).good, (h c hc hcI).good_gauge⟩
  rw [QseqStar_apply_congr_data (μ' := fun c ↦ Ad (SFCov.uC S u c) (I.indicator μ c))
      fun c hc ↦ by rw [Set.indicator_of_mem (show c ∈ I from hc)],
    QseqStar_apply_congr_data (U := U) (μ' := I.indicator μ)
      fun c hc ↦ (Set.indicator_of_mem (show c ∈ I from hc) μ).symm]
  exact congrFun (congrFun h1 i) x

/-! ### The charts for bounded transformations -/

/-- A layer bond is itself a face bond at its own level (Core `def:chain-fields`). -/
theorem isFaceBond_self (c : LBond S) :
    IsFaceBond S c c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) := by
  refine ⟨rfl, subset_rfl, subset_rfl, ?_⟩
  rw [min_eq_right (Nat.le_succ _), RetainedInteriorStraddling.levelPoint_step S c.2.1,
    levelPoint_crd S c.2.1 c.2.2.1]
  exact c.2.2.2.1

/-- The two blocks of a bond `c` of the layers are blocks of its level. -/
theorem crd_mem_bondsIn_sitesWithBlocksIn (c : LBond S) :
    (c.1.2.2, crd S c.1.1 c.1.2.1) ∈ Form1.bondsIn
      (· ∈ sitesWithBlocksIn S (S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2) c.1.1) := by
  have h := (isFaceBond_self c).blockN_subset_blocks
  exact Form1.mem_bondsIn.2 ⟨⟨c.2.1, h.1⟩, c.2.1, h.2⟩

omit [NeZero N] in
/-- **The condition on the averages below `c` reads the configuration on the bonds in and between
the blocks of `c`.** -/
theorem QGood1_congr (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {V W : Config N (SequenceAverages.N0 S)} {c : LBond S}
    (h : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → V i x = W i x)
    (hV : SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    SFCov.QGood1 (hS S) S.mT S.k W c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) :=
  SFCov.QGood1_local hn c.1.1 _ _ (SFCov.coneB_of_isBlockClosed
    (P := fun i x ↦ V i x = W i x) c.2.1 (isBlockClosed_sitesWithBlocksIn S _ c.1.1)
      (fun b hb ↦ by
        obtain ⟨h1, h2⟩ := Form1.mem_bondsIn.1 hb
        exact h _ _ ⟨h1.2 (mem_blockN_zero _), by
          rw [← SFBounds.ef_add_unit]; exact h2.2 (mem_blockN_zero _)⟩) _ le_rfl _
      (crd_mem_bondsIn_sitesWithBlocksIn c)) hV

omit [NeZero N] in
/-- The configuration `U^u` on the bonds in and between the blocks of `c`. -/
theorem gauge_congr_of_mem_Bc {V W : Config N (SequenceAverages.N0 S)} {c : LBond S}
    {v w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → V i x = W i x)
    (hv : ∀ x, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 → v x = w x) {i : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2) :
    V.gauge v i x = W.gauge w i x := by
  simp only [Config.gauge]
  rw [h i x hx, hv x hx.1, hv _ (by rw [SFBounds.ef_add_unit]; exact hx.2)]

omit [NeZero N] in
/-- **The charts at `c` read the configuration and the transformation on the blocks of `c`.** -/
theorem IsGaugeChartAt.congr (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {V W : Config N (SequenceAverages.N0 S)} {c : LBond S}
    {v w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hV : IsGaugeChartAt V v c)
    (h : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → V i x = W i x)
    (hv : ∀ x, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 → v x = w x) : IsGaugeChartAt W w c :=
  ⟨QGood1_congr hn h hV.good,
    QGood1_congr hn (fun _ _ hx ↦ gauge_congr_of_mem_Bc h hv hx) hV.good_gauge⟩

/-- **The setting of the lift in the charts of a bounded transformation** (Core
`prop:relative-average`(ii), `lem:group-mean`), at fixed constants `K` and `a`: a configuration `W`
which is `e^{iX}U` on the bonds in and between the blocks of `c`, for `U` and `X` in the setting of
the lift with the constant `a`, has the averages below `c` in the charts of the group mean, and so
has `W^u` for every `u` with `‖u‖ ‖u⁻¹‖ ≤ K` on the blocks of `c`. -/
def HasGaugeCharts (G : GaugeGroup N) (L : ℕ) (K a : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L → 2 ≤ S.mT → ∀ (U W : Config N (SequenceAverages.N0 S))
    (X : Form1 N (SequenceAverages.N0 S)) (c : LBond S), IsBondLiftSetting G a U X c →
      (∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → W i x = moveC U X i x) →
      ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        (∀ x, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 →
          ‖(u x : Mat)‖ * ‖(((u x)⁻¹ : GLN) : Mat)‖ ≤ K) → IsGaugeChartAt W u c

omit [NeZero N] in
/-- Apply the chart bound at a layer bond where the configuration agrees with the moved field
and the transformation is bounded on both blocks (Core `prop:relative-average`(ii)). -/
theorem HasGaugeCharts.isGaugeChartAt {L : ℕ} {K a : ℝ} (h : HasGaugeCharts G L K a)
    (hL : S.L = L) (hmT : 2 ≤ S.mT) {U W : Config N (SequenceAverages.N0 S)}
    {X : Form1 N (SequenceAverages.N0 S)} {c : LBond S} (hc : IsBondLiftSetting G a U X c)
    (hW : ∀ i x, (S.ef x, i) ∈ S.Bc c.1.1 c.1.2.1 c.1.2.2 → W i x = moveC U X i x)
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 →
      ‖(u x : Mat)‖ * ‖(((u x)⁻¹ : GLN) : Mat)‖ ≤ K) :
    IsGaugeChartAt W u c :=
  h S hL hmT U W X c hc hW u hu

omit [NeZero N] in
/-- The property at a constant gives it at the smaller ones. -/
theorem HasGaugeCharts.mono {L : ℕ} {K a a' : ℝ} (h : HasGaugeCharts G L K a) (ha : a' ≤ a) :
    HasGaugeCharts G L K a' :=
  fun S hSL hmT U W X c hc ↦ h S hSL hmT U W X c (hc.mono ha)

/-- **The charts for the transformations bounded by `K`**, for `L ≥ 3` and a constant `a > 0` which
depends on `L`, `G` and `K` only: the loops of the averages lie in a ball whose radius is small with
`1/K`. -/
theorem exists_hasGaugeCharts (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ} (hL : 3 ≤ L)
    {K : ℝ} (hK : 1 ≤ K) : ∃ a > 0, HasGaugeCharts G L K a := by
  obtain ⟨h, hh, hLh⟩ : ∃ h, 1 ≤ h ∧ (L - 1) / 2 = h := ⟨_, by omega, rfl⟩
  obtain ⟨c₁, hc₁, K₁, hK₁, hloops⟩ := exists_loopsIn_moveC_of_regionBoundsOn G G.isClosed_mats hh
  obtain ⟨ε, hε, hval⟩ := exists_Mpow_moveC_eq_on_boxBond G G.isClosed_mats hh
    (show (0 : ℝ) < 1 / 4 by norm_num)
  set ρ : ℝ := (2 ^ 14 * 4 ^ (2 * h + 1) * K)⁻¹ with hρ
  have hρ₀ : 0 < ρ := by positivity
  obtain ⟨c₂, hc₂, hrad⟩ := Real.exists_pos_forall_exp_mul_sub_one_le hK₁ hρ₀
  set e : ℝ := min (min c₁ ε) (c₂ / 2)
  have he : 0 < e := by positivity
  have he₁ : e ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have he₂ : e ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have he₃ : e ≤ c₂ / 2 := min_le_right _ _
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  refine ⟨e / (L : ℝ) ^ 2, by positivity, fun S hSL hmT U W X c hc hW ↦ ?_⟩
  obtain rfl : hS S = h := by rw [hS, hSL, hLh]
  subst hSL
  have hae : e / (S.L : ℝ) ^ 2 ≤ e :=
    div_le_self he.le (one_le_pow₀ (Nat.one_le_cast.2 S.Lpos))
  have hn := nn_ge_of S hL hmT
  set Q : Set (Site (SequenceAverages.N0 S)) := S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2
  have hY := isBlockClosed_sitesWithBlocksIn S Q c.1.1
  -- the bounds on the bonds of the lower levels
  have hR : RegionBoundsOn S c.1.1 (sitesWithBlocksIn S Q) U X e e := fun l hl b hb ↦ by
    obtain ⟨h1, h2⟩ := Form1.mem_bondsIn.1 hb
    refine ⟨(hc.plaqLeOnRegion (by positivity) hl h1.2 h2.2).mono (le_of_eq ?_),
      (hc.normLeOnRegion (by positivity) hl h1.2 h2.2).mono ?_⟩
    · rw [div_mul_cancel₀ _ hL0.ne']
    · exact mul_le_mul_of_nonneg_right hae (by positivity)
  have hlp := hloops rfl c.2.1 hc.mem_carrier he.le he₁ he.le he₁ hR
  have key (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (hu : ∀ x ∈ Q, ‖(u x : Mat)‖ * ‖(((u x)⁻¹ : GLN) : Mat)‖ ≤ K) :
      SFCov.QGood1 (hS S) S.mT S.k (W.gauge u) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) := by
    refine QGood1_congr hn (fun i x hx ↦ gauge_congr_of_mem_Bc (fun i x hx ↦ (hW i x hx).symm)
      (fun _ _ ↦ rfl) hx) (SFCov.QGood1_of_isBlockClosed c.2.1 hY (fun l hl b hb ↦ ?_) _ le_rfl _
        (crd_mem_bondsIn_sitesWithBlocksIn c))
    obtain ⟨h1, h2⟩ := Form1.mem_bondsIn.1 hb
    have hlk : l < S.k := hl.trans_le c.2.1
    have huY {y : Site (nn (hS S) S.mT S.k (l + 1))} (hy : blockN S (l + 1) y ⊆ Q) :
        ‖((u ∘ SFCov.ups (hS S) S.mT S.k l) (up (hS S) S.mT S.k l y) : Mat)‖ *
          ‖((((u ∘ SFCov.ups (hS S) S.mT S.k l) (up (hS S) S.mT S.k l y))⁻¹ : GLN) : Mat)‖ ≤ K :=
      hu _ (hy (WilsonLoop.ups_mem_blockN S hlk y))
    obtain ⟨-, -, A', hA'⟩ := hval hlk (fun i _ ↦ hn i) U hc.mem_carrier X b.1 b.2
      ((hR l hl b hb).1.mono (by gcongr)) ((hR l hl b hb).2.mono (by gcongr))
    rw [SFCov.Mpow_gauge _ _ _ _ _ _ hlk.le]
    refine goodAt_gauge_of_loopsIn_of_le (by have := hn l; omega) hρ₀.le hK
      (by rw [hρ]; field_simp; rfl)
      ((hlp l hl b hb).mono fun W hW ↦ hW.trans (hrad _ (by linarith))) (fun ν z hz ↦ ?_)
      (huY h1.2) (by rw [cPlus_up hlk]; exact huY h2.2)
    obtain ⟨h3, h4⟩ := hA' ν z hz
    rw [h3]
    exact WilsonLoop.norm_expU_mul_le_two (by rwa [norm_smul, Complex.norm_I, one_mul])
      (RetainedRegionalRegularAverages.chartLevels_real G.isClosed_mats _ _ _ U hc.mem_carrier
        l ν z)
  refine fun u hu ↦ ⟨?_, key u hu⟩
  have h1 := key (fun _ ↦ 1) fun x _ ↦ by
    rw [_root_.inv_one, Units.val_one]
    nlinarith [norm_one_mat_le (N := N), norm_nonneg (1 : Mat)]
  rwa [cfg_gauge_one] at h1

end SequenceOperators

end CoreLean
