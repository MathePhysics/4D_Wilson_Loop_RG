import CoreLean.RetainedBackgroundOriginalOrbit
import CoreLean.RetainedLandauBoxAxial
import CoreLean.RetainedStepSetting
import CoreLean.RetainedLandauBox

/-! # The axial minimiser of regular data (J7.1 of `SECTION10_PLAN.md`)

`def:step-setting`(iii) takes "the minimal configuration for `V` in the axial gauge". The existence comes from
`thm:minimiser`(i), (ii) (the minimal orbit) and `lem:axial-representative`. The constants are those of
`retained_background_original_orbit_uniform`, which are the constants of `retained_background_field`. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedAxialRepresentative WalkLocal
open RelativeAverage RetainedGaugedBound RetainedInteriorParentChain MultiscaleAverages LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The axial gauge relative to the trivial configuration is the axial gauge of `def:step-setting`: the mean
transports of the averages from the parents are `id` on every determining block. -/
theorem axialOnBlock_of_inAxialGauge_oneC (S : SeqDom) (U : Cfg[S])
    (h : InAxialGauge S .mean oneC U) (p : BPt S) : AxialOnBlock S p U := by
  intro j hj x hx
  have hz := parent_mem_determining_block S p hj x hx
  have e := h p j hj (parent S j x) hz (parentCoordinate S j x)
  unfold transportFromParent
  rw [e]
  simp only [blockTransport, averaged_oneC, trans_oneC]

omit [NeZero N] in
/-- The children of a point of a determining block lie in the block (as the private
`child_in_determining_block` of `RetainedAxialRepresentative`). -/
theorem child_mem_block (S : SeqDom) (p : BPt S) {j : ℕ} (hj : j < p.val.1)
    (y : Site (nn (hS S) S.mT S.k (j + 1))) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) (x : BlockPaths.Pts (hS S)) :
    levelPoint S j (ofs (up (hS S) S.mT S.k j y) (BlockPaths.offP (hS S) x)) ∈ S.Δy p.val := by
  have hjk := hj.trans_le p.property.1
  refine S.mem_Δy.mpr ⟨(block_contains_cell S p hj.succ_le y hy)
    (child_mem_parent_cell S hjk y _ (BlockPaths.offP_inM _ _)), ?_⟩
  exact SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hjk.le _)

omit [NeZero N] in
/-- Conversely, the axial gauge of `def:step-setting` is the axial gauge relative to the trivial configuration. -/
theorem inAxialGauge_oneC_of_axialOnBlock (S : SeqDom) (U : Cfg[S]) (h : ∀ p : BPt S, AxialOnBlock S p U) :
    InAxialGauge S .mean oneC U := by
  intro y j hj z hz x
  have hjk := hj.trans_le y.property.1
  have e := h y j hj _ (child_mem_block S y hj z hz x)
  unfold transportFromParent at e
  rw [parent_of_child S hjk z _ (BlockPaths.offP_inM _ _), parentCoordinate_child S hjk z x] at e
  simp only [blockTransport, averaged_oneC, trans_oneC] at e ⊢
  exact e

omit [NeZero N] in
/-- `U.gauge 1 = U`. -/
theorem gauge_one_cfg (S : SeqDom) (U : Cfg[S]) : U.gauge (fun _ => 1) = U := by
  funext μ x
  simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]

omit [NeZero N] in
/-- The reblocked minimal orbit with the regularity `B₃ε` and the criticality of the minimiser kept. -/
theorem retained_background_reblocked_minimal_orbit' {S : SeqDom} {m : ℕ} (hm : m ≤ S.mM)
    (hG : G.LieInput) (V : LBond S → Matˣ)
    {R : ℕ} {aV0 aV1 B₃ ε a : ℝ} {CI : ℝ → ℝ} (ha : a ≤ aV0) (hSmall : B₃ * ε ≤ a)
    (hAt : RetainedMinimalOrbitAt hG (retainedBaseReblock S m hm (retained_base_cells hm))
      S.L m R aV0 aV1 B₃ ε V CI) :
    ∃ U : Cfg[S], RegularField S hG U (B₃ * ε) ∧ MinimalField S hG a V U ∧ CriticalField S hG U ∧
      ∀ W : Cfg[S], W ∈ DataFibre S G V → RegularField S hG W a → CriticalField S hG W →
        ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ W = U.gauge u := by
  let T := retainedBaseReblock S m hm (retained_base_cells hm)
  obtain ⟨U,hSmallU,hMin,hOrbit,_⟩ := hAt
  have hU : RegularField S hG U a :=
    retained_regularField_mono hG S U hSmall hSmallU
  refine ⟨U, hSmallU, ⟨hMin.1,hU,?_⟩, ?_, ?_⟩
  · intro W hF hR
    exact hMin.2.2 W hF (retained_regularField_mono hG T W ha hR)
  · have h1 := (hOrbit U).2 ⟨fun _ => 1, fun _ => G.carrier.one_mem, fun _ => rfl,
      (gauge_one_cfg T U).symm⟩
    exact h1.2.2
  · intro W hF hR hCritical
    exact (hOrbit W).1 ⟨hF, retained_regularField_mono hG T W ha hR, hCritical⟩

/-- `retained_background_original_orbit_uniform` with the regularity `B₃ε` and the criticality of the minimiser kept;
the same proof. -/
theorem retained_background_original_orbit_uniform' (T : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ (mOld RMin : ℕ) (aV0 aV1 B₃ : ℝ),
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧
      ∀ S : SeqDom, S.L = T.L → mOld ≤ S.mM → RMin ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      RetainedMinimalOrbitGaugeAt hG S aV0 ∧
      ∀ (V : LBond S → Matˣ) (ε : ℝ), (∀ c, V c ∈ G.carrier) → 0 ≤ ε → ε ≤ aV1 → RegularData S V ε →
      ∃ U : Cfg[S], RegularField S hG U (B₃ * ε) ∧ MinimalField S hG aV0 V U ∧ CriticalField S hG U ∧
        ∀ W : Cfg[S], W ∈ DataFibre S G V → RegularField S hG W aV0 → CriticalField S hG W →
          ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ W = U.gauge u := by
  obtain ⟨mOld, _, _, _, _, _, _, _, _, _, _, _, hOrbit⟩ := retained_minimal_orbit T hG hGc hconn
  obtain ⟨R₂, aLarge, aLargeV1, B₃, _, _, haLarge, haLargeV1, hB₃, _, _, _, _, _, _, _, _, _, hMin⟩ := hOrbit
  have hh : 1 ≤ hS T := by unfold hS; have := T.three_le_L; omega
  obtain ⟨cGauge, hcGauge, hGauge⟩ := retained_minimal_orbit_gauge_chart hG hGc hconn (hS T) hh
  have hL : 0 < (T.L : ℝ) := by exact_mod_cast T.Lpos
  let aV0 := min aLarge (cGauge / (T.L : ℝ)^2)
  let aV1 := min aLargeV1 (aV0 / B₃)
  let RMin := max R₂ (2 * T.L)
  have haV0 : 0 < aV0 := lt_min haLarge (div_pos hcGauge (pow_pos hL _))
  have hB₃' : 0 < B₃ := zero_lt_one.trans_le hB₃
  have haV1 : 0 < aV1 := lt_min haLargeV1 (div_pos haV0 hB₃')
  refine ⟨mOld, RMin, aV0, aV1, B₃, haV0, haV1, hB₃, ?_⟩
  intro S hSL hm hR hTor
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    rw [hSL] at ⊢
    exact ((le_max_right R₂ (2 * T.L)).trans hR).trans (Nat.le_mul_of_pos_right S.R (pow_pos T.Lpos _))
  have hSmallGauge : (S.L : ℝ)^2 * aV0 ≤ cGauge := by
    have h := (le_div_iff₀ (pow_pos hL 2)).mp
      (min_le_right aLarge (cGauge / (T.L : ℝ)^2))
    simpa only [hSL, mul_comm] using h
  have hS : hS S = hS T := by simp only [hS, hSL]
  refine ⟨hGauge S hS hRM aV0 haV0.le hSmallGauge, ?_⟩
  intro V ε hV hε hεsmall hReg
  let S' := retainedBaseReblock S mOld hm (retained_base_cells hm)
  have hR' : R₂ ≤ S'.R := ((le_max_left _ _).trans hR).trans
    (Nat.le_mul_of_pos_right S.R (pow_pos S.Lpos _))
  have hTor' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hTor
  have hReg' : RegularData S' V ε := hReg
  have hAt := hMin S' hSL rfl hR' hTor' V hV ε hε
    (hεsmall.trans (min_le_left aLargeV1 (aV0 / B₃))) hReg'
  have hAtS : RetainedMinimalOrbitAt hG S' S.L mOld R₂ aLarge aLargeV1 B₃ ε V InteriorSchauder.CI := by
    rw [hSL]
    exact hAt
  have hεV : B₃ * ε ≤ aV0 := by
    have he := (le_div_iff₀ hB₃').mp (hεsmall.trans (min_le_right aLargeV1 (aV0 / B₃)))
    rwa [mul_comm] at he
  exact retained_background_reblocked_minimal_orbit' hm hG V
    (min_le_left aLarge (cGauge / (T.L : ℝ)^2)) hεV hAtS

/-- **J7.1, the axial minimiser of regular data**: from the minimal orbit, the axial gauge chart, and the axial
representative relative to the trivial configuration (`lem:axial-representative`), there is a minimal configuration
for `V` with the regularity `B₃ε`, which is critical and in the axial gauge of `def:step-setting`. -/
theorem exists_axial_minimiser (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (hG : G.LieInput) (S : SeqDom) (hRM : S.L ≤ S.R * S.L ^ S.mM) {aV0 B₃ ε : ℝ} (V : LBond S → Matˣ)
    (hGauge : RetainedMinimalOrbitGaugeAt hG S aV0) (hε : B₃ * ε ≤ aV0) (haV0 : 0 ≤ aV0)
    (hExist : ∃ U : Cfg[S], RegularField S hG U (B₃ * ε) ∧ MinimalField S hG aV0 V U ∧ CriticalField S hG U ∧
        ∀ W : Cfg[S], W ∈ DataFibre S G V → RegularField S hG W aV0 → CriticalField S hG W →
          ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ W = U.gauge u) :
    ∃ U : Cfg[S], RegularField S hG U (B₃ * ε) ∧ MinimalField S hG aV0 V U ∧ CriticalField S hG U ∧
      ∀ p : BPt S, AxialOnBlock S p U := by
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨U, hRegU, hMin, hCrit, -⟩ := hExist
  have hRegU0 : RegularField S hG U aV0 := retained_regularField_mono hG S U hε hRegU
  have hAxU := hGauge.axial U hRegU0
  have hAx1 := hGauge.axial oneC (regular_oneC S hG aV0 haV0)
  obtain ⟨u, ⟨hu, hFix, hAx⟩, -⟩ := retained_axial_representative_unique S .mean oneC U hAx1 hAxU
  refine ⟨U.gauge u, hRegU.gauge hComplex u hu, ⟨⟨fun μ x => G.carrier.mul_mem (G.carrier.mul_mem (hu x)
    (hMin.1.1 μ x)) (G.carrier.inv_mem (hu _)), ?_⟩, hRegU0.gauge hComplex u hu, ?_⟩,
    hGauge.critical U hRegU0 hCrit u hu, fun p => axialOnBlock_of_inAxialGauge_oneC S _ hAx p⟩
  · rw [layerData_gauge_fixing_determining S U u hFix hRM]
    exact hMin.1.2
  · intro W hW hR
    rw [action_gauge]
    exact hMin.2.2 W hW hR

/-- **J7.2, uniqueness of the axial minimiser**: a configuration in the fibre, regular and critical, in the axial
gauge, equals the minimiser in the axial gauge, by the orbit (`thm:minimiser`(ii)) and the uniqueness of the axial
representative (`lem:axial-representative`). -/
theorem axial_minimiser_unique (hG : G.LieInput) (S : SeqDom) {aV0 : ℝ} (V : LBond S → Matˣ)
    (hGauge : RetainedMinimalOrbitGaugeAt hG S aV0) (haV0 : 0 ≤ aV0) (U U' : Cfg[S])
    (hU : RegularField S hG U aV0) (hAxU : ∀ p : BPt S, AxialOnBlock S p U)
    (hOrbit : ∀ W : Cfg[S], W ∈ DataFibre S G V → RegularField S hG W aV0 → CriticalField S hG W →
      ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ W = U.gauge u)
    (hF : U' ∈ DataFibre S G V) (hR : RegularField S hG U' aV0) (hC : CriticalField S hG U')
    (hAxU' : ∀ p : BPt S, AxialOnBlock S p U') : U' = U := by
  obtain ⟨u, hu, hfix, rfl⟩ := hOrbit U' hF hR hC
  have hAx1 := hGauge.axial oneC (regular_oneC S hG aV0 haV0)
  obtain ⟨v, -, hv⟩ := retained_axial_representative_unique S .mean oneC U hAx1 (hGauge.axial U hU)
  have h1 : u = v := hv u ⟨hu, hfix, inAxialGauge_oneC_of_axialOnBlock S _ hAxU'⟩
  have h2 : (fun _ => (1 : Matˣ)) = v := hv _ ⟨fun _ => G.carrier.one_mem, fun _ => rfl, by
    rw [gauge_one_cfg]; exact inAxialGauge_oneC_of_axialOnBlock S U hAxU⟩
  rw [h1, ← h2, gauge_one_cfg]

/-- The axial gauge relative to a configuration in the axial gauge is the axial gauge. -/
theorem axialOnBlock_of_inAxialGauge (S : SeqDom) (U W : Cfg[S]) (hU : ∀ p : BPt S, AxialOnBlock S p U)
    (hW : InAxialGauge S .mean U W) (p : BPt S) : AxialOnBlock S p W := by
  have hU1 := inAxialGauge_oneC_of_axialOnBlock S U hU
  exact axialOnBlock_of_inAxialGauge_oneC S W
    (fun y j hj z hz x => (hW y j hj z hz x).trans (hU1 y j hj z hz x)) p

omit [NeZero N] in
/-- Two configurations in the axial gauge are in the axial gauge of each other. -/
theorem inAxialGauge_of_axialOnBlock (S : SeqDom) (U W : Cfg[S]) (hU : ∀ p : BPt S, AxialOnBlock S p U)
    (hW : ∀ p : BPt S, AxialOnBlock S p W) : InAxialGauge S .mean U W := by
  have hU1 := inAxialGauge_oneC_of_axialOnBlock S U hU
  have hW1 := inAxialGauge_oneC_of_axialOnBlock S W hW
  exact fun y j hj z hz x => (hW1 y j hj z hz x).trans (hU1 y j hj z hz x).symm

/-- **J7.4c**: a configuration with the data `V`, regular, critical, and in the axial gauge relative to a
configuration in the axial gauge, is the axial minimiser `U'` of `V`. -/
theorem eq_axial_minimiser_of_relative (hG : G.LieInput) (S : SeqDom) {aV0 : ℝ} (V : LBond S → Matˣ)
    (hGauge : RetainedMinimalOrbitGaugeAt hG S aV0) (haV0 : 0 ≤ aV0) (U' : Cfg[S])
    (hU' : RegularField S hG U' aV0) (hAxU' : ∀ p : BPt S, AxialOnBlock S p U')
    (hOrbit : ∀ W : Cfg[S], W ∈ DataFibre S G V → RegularField S hG W aV0 → CriticalField S hG W →
      ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ W = U'.gauge u)
    (U W : Cfg[S]) (hU : ∀ p : BPt S, AxialOnBlock S p U) (hW : InAxialGauge S .mean U W)
    (hF : W ∈ DataFibre S G V) (hR : RegularField S hG W aV0) (hC : CriticalField S hG W) : W = U' :=
  axial_minimiser_unique hG S V hGauge haV0 U' W hU' hAxU' hOrbit hF hR hC
    (axialOnBlock_of_inAxialGauge S U W hU hW)

end

end CoreLean.RetainedVariational
