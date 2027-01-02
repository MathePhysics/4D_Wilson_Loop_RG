module

public import CoreLean.WilsonLoop.Core.OperationRowPoint
public import CoreLean.WilsonLoop.Core.OuterGaugeNear
public import CoreLean.WilsonLoop.Core.SourceNumbers

/-!
# The transformation of the second link outside the components

Core, `prop:second-configuration`, `lem:argument-gauge`(ii), `prop:third-pair`(iv): at a site of the reading set outside the treated components `k₂ = hg₂⁻¹`, and with the gauge `g₀` of the base and the gauge `û` of the argument
`k₂⁻¹û = (g₂g₀⁻¹)(g₀h⁻¹g₀⁻¹)(g₀û)`. The first factor is bounded by the sources of the second link, the second by those of the first link, and the third by the move of the argument. All three are small multiples of the radius at the site.

* `forSmall_firstNumbers`: the sources of the first link outside the components.
* `forSmall_outerGaugeOutside`: outside the components `k₂⁻¹û` is close to `1`, with any multiple of the room of the rotations which is chosen before `c_b`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

open OperationFamily

/-- The constant `c_b` is small against every number which is chosen before it. -/
theorem forSmall_boundaryConstant (B : OperationBase G) {b : OperationConstants G B → ℝ} (hb : ∀ K, 0 < b K) (hbb : OperationConstants.IsBoundaryFree b) : ForSmallOperations B fun {K _ _ _ _ _ _ _} _ ↦ K.cb ≤ b K :=
  ⟨0, 1, b, one_pos, hb, fun K _ _ h ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨1 / 2, by norm_num, by norm_num, fun _ _ _ _ _ _ _ _ _ _ _ ↦ h.trans_eq (hbb K)⟩⟩⟩

variable {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} in
/-- **The gauge of the argument at a point**, `1` at the points of the determining set (Core, `eq:argument-gauge`). -/
abbrev OperationFamily.PointValues.argGauge {S : OperationFamily G K T f c ϖ a C n} (V : S.PointValues) (x : Site C.size) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  RetainedSmallField.blockChainTransport S.ℓ.toDomainSeq.toSeqDom (V.args.config.cast S.ℓ.toDomainSeq.size_eq_N0) (x.cast S.ℓ.toDomainSeq.size_eq_N0)

/-- **The sources of the first link outside the components, at a point** (Core, the proof of `prop:chain-excess`, the source `S₃`; `eq:excess-room`). -/
theorem forSmall_firstNumbers_point (B : OperationBase G) {κ : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) (hκb : OperationConstants.IsBoundaryFree κ) : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → ∀ x ∉ S.ξ.region,
    S.A.h𝒳.firstBound S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.centre K.m.Cfl K.m.Cl S.e₃ V.𝔄 V.args.form₃ x ≤ κ K * S.siteRadius x := by
  have hr : 0 < B.rate := B.hrate
  obtain ⟨F, hF⟩ : ∃ F : OperationConstants G B → ℝ, ∀ K, F K = 4 * (K.ν.boundFactor B.L K.m.Cfl) + 1 := ⟨_, fun _ ↦ rfl⟩
  have hF₀ (K : OperationConstants G B) : 0 < F K := by
    rw [hF]
    linarith only [show 0 ≤ K.ν.boundFactor B.L K.m.Cfl from FlowNumbers.boundFactor_nonneg K.hcol.nonneg]
  have hFb (K : OperationConstants G B) : F K.boundaryFree = F K := by rw [hF, hF]; rfl
  have hCl (K : OperationConstants G B) : 0 < 1 + K.m.Cl := by linarith only [show 0 ≤ K.m.Cl from K.hlink.nonneg]
  -- the number `c_b`
  have hb₀ (K : OperationConstants G B) : 0 < κ K / (2 * F K * (1 + K.m.Cl)) := div_pos (hκ K) (mul_pos (mul_pos two_pos (hF₀ K)) (hCl K))
  have hbb : OperationConstants.IsBoundaryFree fun K : OperationConstants G B ↦ κ K / (2 * F K * (1 + K.m.Cl)) := fun K ↦ by
    change κ K.boundaryFree / (2 * F K.boundaryFree * (1 + K.m.Cl)) = κ K / (2 * F K * (1 + K.m.Cl))
    rw [hκb K, hFb K]
  -- the numbers `R_i`
  obtain ⟨w, hw⟩ : ∃ w : OperationConstants G B → ℝ, ∀ K, w K = 2 * F K * (K.Cς * Real.exp (B.rate / 4)) / κ K := ⟨_, fun _ ↦ rfl⟩
  have hBς (K : OperationConstants G B) : 0 ≤ K.Cς * Real.exp (B.rate / 4) := mul_nonneg K.hCς (Real.exp_pos _).le
  have hw₀ (K : OperationConstants G B) : 0 < w K + 1 := by
    rw [hw]
    exact add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (mul_pos two_pos (hF₀ K)).le (hBς K)) (hκ K).le) one_pos
  have hE : 0 < 1 + 1 / (B.rate / 8) := by positivity
  refine (((forSmall_layerKernel B).and (forSmall_boundaryConstant B hb₀ hbb)).and (forSmall_boxes B fun K ↦ (1 + 1 / (B.rate / 8)) * (w K + 1) ^ 2)).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨hρ, _, hprof⟩, hcb⟩, hR⟩ L V hpt x hx
  have hrν : K.ν.rate = B.rate := K.hνr
  have hk := hpt.profile.firstSource_le (Cl := K.m.Cl) (e₃ := S.e₃) (Cς := K.Cς) K.hlink.nonneg K.hcb.le S.he₃.1 S.he₃.2 (hrν ▸ hr) hρ hprof K.hCς x
  have hx' : x ∉ S.ℓ.treatedRegion S.ξ.treated := hx
  obtain ⟨R, hRe⟩ : ∃ R, R = S.siteRadius x := ⟨_, rfl⟩
  have hR' : R = 2⁻¹ ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) := by rw [hRe, OperationFamily.siteRadius, ite_eq_right hx]
  have hR₀ : 0 ≤ R := hR' ▸ mul_nonneg (by positivity) (hρ _)
  -- the three units agree outside the components
  have h₁ : (S.A.h𝒳.chainNewSeq S.A.hL).spacingAt x = S.ℓ.toDomainSeq.spacingAt x := congrArg C.spacing (S.A.h𝒳.sc_chainNewSeq_of_notMem S.A.hL hx')
  have h₂ : (S.A.h𝒳.chainOldSeq S.A.hL).spacingAt x = S.ℓ.toDomainSeq.spacingAt x := congrArg C.spacing (RetainedSmallField.sc_eq_of_iff (S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq S.ℓ.toDomainSeq.toDomSeq rfl x fun i ↦
    (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainOldSeq S.A.hL)).trans ((Label.mem_chainOldΩ_of_notMem_treatedRegion hx').trans (DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).symm))
  have h₀ : S.ℓ.toDomainSeq.spacingAt x ≠ 0 := (S.ℓ.toDomainSeq.spacingAt_pos x).ne'
  have hA : 0 ≤ (1 + K.m.Cl) * K.cb := mul_nonneg (hCl K).le K.hcb.le
  have h₃ := S.A.h𝒳.labelUnit_mul_sourceProfile_le S.A.hL (c := B.rate / 8) (ϱ := (1 + 1 / (B.rate / 8)) * (w K + 1) ^ 2) (by linarith only [hr]) (mul_pos hE (pow_pos (hw₀ K) 2)) hR hρ S.hΦ.valid.growth₀ hA (hBς K) x
  have hs : Real.sqrt ((1 + 1 / (B.rate / 8)) / ((1 + 1 / (B.rate / 8)) * (w K + 1) ^ 2)) = 1 / (w K + 1) := by
    rw [div_mul_cancel_left₀ hE.ne', ← one_div, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (hw₀ K).le]
  rw [hs, Label.AreSmallOld.sourceProfile, h₁, h₂, div_self h₀, one_mul, mul_one, ← hR'] at h₃
  rw [hrν] at hk
  have hn₁ : F K * ((1 + K.m.Cl) * K.cb) ≤ κ K / 2 := by
    have h := (le_div_iff₀ (mul_pos (mul_pos two_pos (hF₀ K)) (hCl K))).1 hcb
    linarith only [h]
  have hn₂ : F K * (K.Cς * Real.exp (B.rate / 4) * (1 / (w K + 1))) ≤ κ K / 2 := by
    have e : F K * (K.Cς * Real.exp (B.rate / 4)) = w K * κ K / 2 := by
      rw [hw, div_mul_cancel₀ _ (hκ K).ne']
      ring
    rw [← mul_assoc, e, mul_one_div, div_le_iff₀ (hw₀ K)]
    linarith only [hκ K]
  have hbf : 0 ≤ K.ν.boundFactor B.L K.m.Cfl := FlowNumbers.boundFactor_nonneg K.hcol.nonneg
  have hq := mul_le_mul_of_nonneg_left h₃ (by norm_num : (0 : ℝ) ≤ 4)
  have hAB : 0 ≤ ((1 + K.m.Cl) * K.cb + K.Cς * Real.exp (B.rate / 4) * (1 / (w K + 1))) * R := mul_nonneg (add_nonneg hA (mul_nonneg (hBς K) (one_div_pos.2 (hw₀ K)).le)) hR₀
  rw [Label.AreSmallOld.firstBound, hrν, S.hCL, ← hRe]
  calc K.ν.boundFactor B.L K.m.Cfl * _ ≤ K.ν.boundFactor B.L K.m.Cfl * (4 * (((1 + K.m.Cl) * K.cb + K.Cς * Real.exp (B.rate / 4) * (1 / (w K + 1))) * R)) := mul_le_mul_of_nonneg_left (hk.trans hq) hbf
    _ ≤ F K * (((1 + K.m.Cl) * K.cb + K.Cς * Real.exp (B.rate / 4) * (1 / (w K + 1))) * R) := by
      rw [hF]
      linarith only [hAB]
    _ = (F K * ((1 + K.m.Cl) * K.cb) + F K * (K.Cς * Real.exp (B.rate / 4) * (1 / (w K + 1)))) * R := by ring
    _ ≤ κ K * R := mul_le_mul_of_nonneg_right (by linarith only [hn₁, hn₂]) hR₀

/-- **The sources of the first link outside the components** (Core, the proof of `prop:chain-excess`, the source `S₃`; `eq:excess-room`): they are at most any multiple of the radius at the site which is chosen before `c_b`. -/
theorem forSmall_firstNumbers (B : OperationBase G) {κ : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) (hκb : OperationConstants.IsBoundaryFree κ) : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ ∀ L : S.SecondLink, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∉ S.ξ.region,
    S.A.h𝒳.firstBound S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.centre K.m.Cfl K.m.Cl S.e₃ (L.𝔄 (y * Complex.I)) (S.args (y * Complex.I)).form₃ x ≤ κ K * S.siteRadius x :=
  (forSmall_firstNumbers_point B hκ hκb).mono fun _ H L y hy ↦ H L (L.member (y * Complex.I)) (L.isPoint_member hy)

/-- **The transformation of the second link outside the components, in the size of the site** (Core, `lem:argument-gauge`(ii), `prop:third-pair`(iv)): at the members and at the real centre `k₂⁻¹û` differs from `1` by at most a small multiple of the radius at the site, where `û` is the gauge of the argument. -/
theorem forSmall_outerGaugeRadius_point (B : OperationBase G) {κr : OperationConstants G B → ℝ} (hκr : ∀ K, 0 < κr K) (hκrb : OperationConstants.IsBoundaryFree κr) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.HasSource → ∀ B₃ : ℝ,
    S.setting₂.D'.MinimiserUniquenessHyp B.hr S.setting₂.Y B.hG K.ν.a₀v K.ν.a₁v B₃ → S.setting₂.D'.HasCollar S.setting₂.Y →
    (∀ x ∈ S.setting₂.X, ∀ m < S.setting₂.D.toDomSeq.sc x, (TransportRule.mean C.toScales B.hr B.hG).chainStep B.hr (S.base₂.extend 1) m x = 1) →
    S.setting₂.IsReferenceCentre B.hr B.hG K.ν S.base₂ L.Zr →
    ∀ x ∈ S.A.outerReadingSet, x ∉ S.ξ.region → AnchorBound ((V.k₂ x)⁻¹ * V.argGauge x) (κr K * S.siteRadius x) := by
  obtain ⟨Kb, hc, hKb, hblock⟩ := (LocalisedSetting.exists_norm_gauge_block (N := N) B.hr B.hG B.L).choose_spec
  have hcf : flowGaugeRadius B.hr B.hG B.L ≤ (LocalisedSetting.exists_norm_gauge_block (N := N) B.hr B.hG B.L).choose := flowGaugeRadius_le_gaugeBlock B.hr B.hG B.L
  obtain ⟨c, hce⟩ : ∃ c : ℝ, c = (LocalisedSetting.exists_norm_gauge_block (N := N) B.hr B.hG B.L).choose := ⟨_, rfl⟩
  rw [← hce] at hc hcf hblock
  -- the constants
  obtain ⟨Q, hQ⟩ : ∃ Q : OperationConstants G B → ℝ, ∀ K, Q K = 1 + 18 * K.m.cg + Kb := ⟨_, fun _ ↦ rfl⟩
  have hQ₀ (K : OperationConstants G B) : 1 ≤ Q K := by
    rw [hQ]
    linarith only [K.hm.1, hKb]
  have hQ₁ (K : OperationConstants G B) : 0 < Q K := one_pos.trans_le (hQ₀ K)
  obtain ⟨κ, hκ⟩ : ∃ κ : OperationConstants G B → ℝ, ∀ K, κ K = min 1 (κr K / (7 * Q K)) := ⟨_, fun _ ↦ rfl⟩
  have hκ₀ (K : OperationConstants G B) : 0 < κ K := by
    rw [hκ]
    exact lt_min one_pos (div_pos (hκr K) (mul_pos (by norm_num) (hQ₁ K)))
  have hκb : OperationConstants.IsBoundaryFree κ := fun K ↦ by
    have e₁ : Q K.boundaryFree = Q K := by rw [hQ, hQ]; rfl
    rw [hκ, hκ, hκrb K, e₁]
  have hδ (K : OperationConstants G B) : 0 < min (1 / (4 * Q K)) c := lt_min (div_pos one_pos (mul_pos (by norm_num) (hQ₁ K))) hc
  have hbase : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ S.t₀ ≤ min c (1 / (2 * Kb)) ∧ S.τ₀ ≤ min c (1 / (2 * Kb)) :=
    ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, min c (1 / (2 * Kb)), le_rfl, one_pos, lt_min hc (div_pos one_pos (mul_pos two_pos hKb)), fun T f c' ϖ _ _ _ _ _ _ _ ↦ ⟨1 / 2, by norm_num, by norm_num, fun γ _ _ _ _ _ n S ht hτ _ ↦ ⟨S.ht₁.trans ht, hτ⟩⟩⟩⟩
  refine ((((forSmall_sourceNumbers_profile B (κ := κ) (τ := fun _ ↦ 1) hκ₀ hκb fun _ ↦ one_pos).and (forSmall_firstNumbers_point B (κ := κ) hκ₀ hκb)).and ((forSmall_boundaryConstant B (b := κ) hκ₀ hκb).and hbase)).and (forSmall_sizes B hδ)).mono ?_
  intro K T f c' ϖ a C n S ⟨⟨⟨⟨σ, hσ, hsrc⟩, hfirst⟩, ⟨hcb, htc, hτc⟩⟩, ⟨_, _, hsz⟩⟩ L V hpt hV B₃ huni hcol hax hZr x hx hxr
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, hD₂₃, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hos : x ∈ S.outerSites := by
    have h : x ∈ S.A.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) := (mem_bondsIn.1 ((hg.outerStageMargins (D := S.D) hst x hx).1 0)).1
    rw [← hD₁] at h
    exact h
  have hxW : x ∈ S.ℓ.linkSupport := (Finset.mem_inter.1 (Finset.mem_inter.1 hos).2).2
  have hxY : x ∈ S.setting₂.Y := Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hD₁₂ (hD₁ ▸ (Finset.mem_inter.1 hos).1), Finset.mem_compl.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hos).2).1⟩, hxW⟩
  have hfar : ∀ w ∉ S.Y₂, 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w := Label.TermPieceChain.outerStageBoundary (A := S.A) (D := S.D) (x := x) hst hx
  have hL₀ : 0 < C.L := C.L_pos
  have hxr' : x ∉ S.ℓ.treatedRegion S.ξ.treated := hxr
  -- the layer of the site, in the sequences of the label and of the two links
  obtain ⟨i, hix⟩ : ∃ i, S.ℓ.toDomainSeq.toDomSeq.sc x = i := ⟨_, rfl⟩
  have hnew (z : Site C.size) (hz : z ∉ S.ℓ.treatedRegion S.ξ.treated) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc z = S.ℓ.toDomainSeq.toDomSeq.sc z := S.A.h𝒳.sc_chainNewSeq_of_notMem S.A.hL hz
  have hold (z : Site C.size) (hz : z ∉ S.ℓ.treatedRegion S.ξ.treated) : (S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq.sc z = S.ℓ.toDomainSeq.toDomSeq.sc z := RetainedSmallField.sc_eq_of_iff (S.A.h𝒳.chainOldSeq S.A.hL).toDomSeq S.ℓ.toDomainSeq.toDomSeq rfl z fun i ↦
    (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainOldSeq S.A.hL)).trans ((Label.mem_chainOldΩ_of_notMem_treatedRegion hz).trans (DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).symm)
  have hin : i ≤ n := by
    rw [← hix, ← hnew x hxr']
    by_contra h
    have h' : x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω (n + 1) := (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).1 (((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff x (n + 1)).2 (by omega))
    rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)] at h'
    exact Finset.notMem_empty x h'
  have hi : i ≤ C.k := hin.trans S.ℓ.ord_le
  have hsx : S.setting₂.D'.toDomSeq.sc x = i := ((hg.outerReadingUnits (hD₁ ▸ hD₁₂) hx).2.trans (hold x hxr')).trans hix
  have hdvd : (C.cells i hi).side ∣ (C.pi n S.ℓ.ord_le).side := (show C.L ^ i ∣ C.L ^ n from pow_dvd_pow C.L hin).trans (C.cells_side_dvd_pi S.ℓ.ord_le)
  -- the block of the site
  have hcell (z : Site C.size) (hz : (C.cells i hi).cubeOf z = (C.cells i hi).cubeOf x) :
      z ∉ S.ℓ.treatedRegion S.ξ.treated ∧ S.ℓ.toDomainSeq.toDomSeq.sc z = i ∧ z ∈ S.ℓ.linkSupport ∧ z ∈ S.Y₂ := by
    have h₁ : z ∉ S.ℓ.treatedRegion S.ξ.treated := fun h ↦ hxr' (((S.ℓ.isUnion_treatedRegion S.ξ.treated).of_dvd hdvd) z h (CubeGrid.mem_sites.2 hz.symm))
    have h₂ : i ≤ S.ℓ.toDomainSeq.toDomSeq.sc z := (S.ℓ.toDomainSeq.le_sc_iff_of_cubeOf_eq hi hz).2 hix.ge
    have h₃ : S.ℓ.toDomainSeq.toDomSeq.sc z ≤ i := by
      by_contra h
      have k₁ : z ∈ S.ℓ.toDomainSeq.Ω (i + 1) := (DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).1 ((S.ℓ.toDomainSeq.toDomSeq.mem_iff z (i + 1)).2 (by omega))
      have k₂ : x ∈ S.ℓ.toDomainSeq.Ω (i + 1) := S.ℓ.toDomainSeq.isUnion_cells_succ hi z k₁ (CubeGrid.mem_sites.2 hz.symm)
      have k₃ : i + 1 ≤ S.ℓ.toDomainSeq.toDomSeq.sc x := (S.ℓ.toDomainSeq.toDomSeq.mem_iff x (i + 1)).1 ((DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).2 k₂)
      omega
    have hd : dinf z x ≤ C.L ^ i := C.toScales.dinf_le_of_cubeOf_eq hi hz
    refine ⟨h₁, le_antisymm h₃ h₂, ?_, by_contra fun h ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · have k₂ : dinf z x < 1 := by
          have k := dinf_bc_lt S.ℓ.toDomainSeq.toDomSeq x
          have k' := dinf_bc_lt S.ℓ.toDomainSeq.toDomSeq z
          have kx : bc S.ℓ.toDomainSeq.toDomSeq z = bc S.ℓ.toDomainSeq.toDomSeq x := by
            rw [DomainSeq.bc_eq_centre_of_sc_eq S.ℓ.toDomainSeq (le_antisymm h₃ h₂) hi, DomainSeq.bc_eq_centre_of_sc_eq S.ℓ.toDomainSeq hix hi, hz]
          rw [hix, h0, pow_zero] at k
          rw [le_antisymm h₃ h₂, h0, pow_zero, kx] at k'
          have t := dinf_triangle z (bc S.ℓ.toDomainSeq.toDomSeq x) x
          rw [dinf_comm (bc S.ℓ.toDomainSeq.toDomSeq x) x] at t
          omega
        have k₃ : z = x := dinf_eq_zero.1 (Nat.lt_one_iff.1 k₂)
        exact k₃ ▸ hxW
      · have k₁ : z ∈ S.ℓ.toDomainSeq.Ω 1 := (DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).1 ((S.ℓ.toDomainSeq.toDomSeq.mem_iff z 1).2 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le h0 h₂)))
        exact S.ℓ.Ω_one_subset_linkSupport (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le h0 hin)) k₁
    · have k := hfar z h
      rw [dinf_comm] at hd
      have k' : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right hL₀ hin
      omega
  -- the radius at the sites of the block
  obtain ⟨R, hR⟩ : ∃ R, R = S.siteRadius x := ⟨_, rfl⟩
  have hρi := hsz i hin
  have hRe : R = 2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i := by rw [hR, OperationFamily.siteRadius, ite_eq_right hxr, hix]
  have hR₀ : 0 ≤ R := hRe ▸ mul_nonneg (by positivity) hρi.1.1.le
  have hRδ : R ≤ min (1 / (4 * Q K)) c := hRe ▸ (mul_le_of_le_one_left hρi.1.1.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hρi.1.2
  have hQR : Q K * R ≤ 1 / 4 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (hQ₁ K))).1 (hRδ.trans (min_le_left _ _))
    linarith only [h]
  have hcellR (z : Site C.size) (hz : (C.cells i hi).cubeOf z = (C.cells i hi).cubeOf x) : S.siteRadius z = R := by
    rw [OperationFamily.siteRadius, ite_eq_right (show z ∉ S.ξ.region from (hcell z hz).1), (hcell z hz).2.1, hRe]
  have hκ₁ : κ K ≤ 1 := (hκ K).trans_le (min_le_left _ _)
  have hm₀ : 0 ≤ κ K * R := mul_nonneg (hκ₀ K).le hR₀
  have hmR : κ K * R ≤ R := mul_le_of_le_one_left hR₀ hκ₁
  have O := hpt.output
  have I := hpt.input
  have hτ₀ : 0 ≤ S.τ₀ := I.base_nonneg
  have hυ : V.υ (bc S.setting₂.D'.toDomSeq x) = 1 := Label.AreSmallOld.boundaryFactor_eq_one O.chainLink hxY hfar
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = V.J.gauge x := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b₂, b₂ = bc S.setting₂.D'.toDomSeq x := ⟨_, rfl⟩
  have hbc : (C.cells i hi).cubeOf b₂ = (C.cells i hi).cubeOf x := (DomainSeq.cubeOf_eq_of_bc_eq hi hsx (hb₂ ▸ bc_bc S.setting₂.D'.toDomSeq x)).1
  -- the first factor: the sources of the second link
  have hθ : AnchorBound (V.g₂ x * g₀⁻¹) (2 * K.m.cg * (κ K * R)) := by
    have h₁ : ‖((V.g₂ x * g₀⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K.m.cg * (κ K * R) := by
      have h := O.collarFlow.norm_gauge_sub_one_le x hxY (κ K * R) fun z _ hb ↦ by
        have hz := (DomainSeq.cubeOf_eq_of_bc_eq hi hsx hb).1
        have k₁ := (hσ z).2.2
        have k₂ : S.ℓ.toDomainSeq.spacingAt z / S.setting₂.D.spacingAt z = 1 := by
          have e : S.setting₂.D.spacingAt z = S.ℓ.toDomainSeq.spacingAt z := congrArg C.spacing (hold z (hcell z hz).1)
          rw [e, div_self (S.ℓ.toDomainSeq.spacingAt_pos z).ne']
        rw [k₂, one_mul, (hcell z hz).2.1, show S.n = n from rfl, ← hRe] at k₁
        exact (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource K.hν.2.2.1).trans (((hV z).trans (hsrc z z (by rw [d1_self]; exact Nat.zero_le _))).trans k₁)
      rw [hg₀]
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right K.hm.1 ((div_le_one (S.setting₂.D.spacingAt_pos _)).2 (S.setting₂.spacingAt_le _))) hm₀)
    have h₂ : K.m.cg * (κ K * R) ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_left hmR K.hm.1
      have h' : 2 * K.m.cg * R ≤ Q K * R := mul_le_mul_of_nonneg_right (by rw [hQ]; linarith only [K.hm.1, hKb]) hR₀
      linarith only [h, h', hQR]
    exact ⟨h₁.trans (by linarith only [mul_nonneg K.hm.1 hm₀]), (Units.norm_inv_sub_one_le_two_mul _ h₁ h₂).trans_eq (by ring)⟩
  -- the bonds of the block
  have hbY (z : Site C.size) (hz : (C.cells i hi).cubeOf z = (C.cells i hi).cubeOf x) : z ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y ∧ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.spacingAt z = C.spacing i :=
    ⟨Finset.mem_inter.2 ⟨hD₂₃ ((C.pi n S.ℓ.ord_le).subset_enlargeSites 1 _ (hcell z hz).2.2.2), Finset.mem_union_left _ (hcell z hz).2.2.1⟩, congrArg C.spacing ((hnew z (hcell z hz).1).trans (hcell z hz).2.1)⟩
  have hblk := hblock S.hCL S.setting₂ K.ν B₃ huni hcol (by rw [K.hν.1]; exact B.Kₘ.a₀v_pos.le) (by rw [K.hν.1]; exact B.ha₀.trans hcf) S.base₂ L.Zr S.t₀ S.τ₀ V.J.toFlowBase I.isReferenceField S.ht₀ (htc.trans (min_le_left _ _)) hax hZr L.centre_le.1 (L.centre_le.2.trans hcf) O.linkArgument.isFlowBase (hτc.trans (min_le_left _ _))
    x hxY i hi hsx _ rfl
  -- the base
  have hg₀₁ : AdBound g₀ 4 := by
    have h₁ : AnchorBound g₀ (Kb * S.τ₀) := by
      rw [hg₀]
      refine hblk.1 S.τ₀ hτ₀ (hτc.trans (min_le_left _ _)) fun b hb ↦ ?_
      have hbz : (C.cells i hi).cubeOf b.2 = (C.cells i hi).cubeOf x := CubeGrid.mem_sites.1 (mem_bondsIn.1 hb).1
      have h₁ := (mul_norm_le_unitNorm (((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.spacingAt_pos b.2).le) b.1).trans (I.isBaseRep.unitNorm_le b.2 (hbY b.2 hbz).1)
      rw [(hbY b.2 hbz).2] at h₁
      have hJ : V.J.toFlowBase.form b.1 b.2 = V.Bf.form b.1 b.2 := congrFun (congrFun I.form_eq b.1) b.2
      rw [hJ]
      exact h₁
    have h₂ : Kb * S.τ₀ ≤ 1 / 2 := by
      have h := (le_div_iff₀ (mul_pos two_pos hKb)).1 (hτc.trans (min_le_right _ _))
      linarith only [h]
    exact ((h₁.mono h₂).adBound (b := 3) (by norm_num)).mono (by norm_num)
  -- the second factor: the sources of the first link
  have hh : AnchorBound (V.h b₂)⁻¹ (4 * K.m.cg * (κ K * R)) := by
    have hbY₂ : b₂ ∈ S.Y₂ := (hcell b₂ hbc).2.2.2
    have hs₃ : (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D'.toDomSeq.sc b₂ = i := (Label.AreSmallOld.sc_firstSetting_eq (h𝒳 := S.A.h𝒳) (𝔟 := S.A.𝔫.toBoundaryParams) (hL := S.A.hL) (Y₂ := S.Y₂) (Y₃ := S.Y₃) hD₂₃ hbY₂).trans ((hnew b₂ (hcell b₂ hbc).1).trans (hcell b₂ hbc).2.1)
    have hself : bc (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D'.toDomSeq b₂ = b₂ := by
      rw [DomainSeq.bc_eq_centre_of_sc_eq (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D' hs₃ hi, hbc, hb₂, DomainSeq.bc_eq_centre_of_sc_eq S.setting₂.D' hsx hi]
    have hm₁ : 2 * K.m.cg * (κ K * R) ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_left hmR K.hm.1
      have h' : 18 * K.m.cg * R ≤ Q K * R := mul_le_mul_of_nonneg_right (by rw [hQ]; linarith only [hKb]) hR₀
      have h'' : 0 ≤ K.m.cg * (κ K * R) := mul_nonneg K.hm.1 hm₀
      linarith only [h, h', h'', hQR]
    obtain ⟨-, h₁⟩ := hpt.near_one b₂ (Finset.mem_inter.2 ⟨hbY₂, (hcell b₂ hbc).2.2.1⟩) (hcell b₂ hbc).1 hself (κ K * R) (fun w _ hw ↦ by
      have hwz : (C.cells i hi).cubeOf w = (C.cells i hi).cubeOf x := (DomainSeq.cubeOf_eq_of_bc_eq hi hs₃ (hw.trans hself.symm)).1.trans hbc
      exact (hfirst L V hpt w (hcell w hwz).1).trans_eq (by rw [hcellR w hwz])) (hm₁.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact AnchorBound.inv ⟨h₁.trans (by linarith only [mul_nonneg K.hm.1 hm₀]), (Units.norm_inv_sub_one_le_two_mul _ h₁ hm₁).trans_eq (by ring)⟩
  -- the third factor: the move of the argument
  have hu : AnchorBound (g₀ * V.argGauge x) (Kb * (κ K * R)) := by
    have h := hblk.2 S.ℓ.toDomainSeq V.𝔄 (κ K * R) hix hm₀ (hmR.trans (hRδ.trans (min_le_right _ _))) fun b hb ↦ by
      have hbz : (C.cells i hi).cubeOf b.2 = (C.cells i hi).cubeOf x := CubeGrid.mem_sites.1 (mem_bondsIn.1 hb).1
      have h₁ := (mul_norm_le_unitNorm (((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.spacingAt_pos b.2).le) b.1).trans (hpt.profile.move_le b.2 ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y_subset_plusSites (hbY b.2 hbz).1))
      have h₂ : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ b.2 = R := by rw [Label.AreSmallOld.layerProfile, hnew b.2 (hcell b.2 hbz).1, (hcell b.2 hbz).2.1, hRe]
      rw [(hbY b.2 hbz).2, h₂] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right hcb hR₀)
    rw [hg₀, PointValues.argGauge, hpt.argument_eq]
    exact h
  -- the product
  have he : (V.k₂ x)⁻¹ * V.argGauge x = V.g₂ x * g₀⁻¹ * (g₀ * (V.h b₂)⁻¹ * g₀⁻¹) * (g₀ * V.argGauge x) := by
    rw [hpt.gauge_eq]
    dsimp only
    rw [hυ, mul_one, ← hb₂]
    group
  obtain ⟨e, hee⟩ : ∃ e, e = Q K * (κ K * R) := ⟨_, rfl⟩
  have he₀ : 0 ≤ e := hee ▸ mul_nonneg (hQ₁ K).le hm₀
  have he₁ : e ≤ 1 / 4 := hee ▸ (mul_le_mul_of_nonneg_left hmR (hQ₁ K).le).trans hQR
  have hle {q : ℝ} (hq : q ≤ Q K) : q * (κ K * R) ≤ e := hee ▸ mul_le_mul_of_nonneg_right hq hm₀
  have h₁ := hθ.mono (hle (by rw [hQ]; linarith only [K.hm.1, hKb]))
  have h₂ := (hh.conjugate hg₀₁ (by norm_num)).mono ((show 4 * (4 * K.m.cg * (κ K * R)) = 16 * K.m.cg * (κ K * R) by ring).trans_le (hle (by rw [hQ]; linarith only [K.hm.1, hKb])))
  have h₃ := hu.mono (hle (by rw [hQ]; linarith only [K.hm.1]))
  rw [he]
  refine ((h₁.mul h₂).mul h₃).mono ?_
  have hp : (1 + ((1 + e) * (1 + e) - 1)) * (1 + e) - 1 ≤ 7 * e := by
    have k₁ : e * e ≤ 1 / 4 * e := mul_le_mul_of_nonneg_right he₁ he₀
    have k₂ : e * e * e ≤ 1 / 4 * e * e := mul_le_mul_of_nonneg_right k₁ he₀
    linarith only [k₁, k₂, he₀]
  refine hp.trans ?_
  have hκ₂ : κ K * (7 * Q K) ≤ κr K := (le_div_iff₀ (mul_pos (by norm_num) (hQ₁ K))).1 ((hκ K).trans_le (min_le_right _ _))
  calc 7 * e = κ K * (7 * Q K) * R := by rw [hee]; ring
    _ ≤ κr K * R := mul_le_mul_of_nonneg_right hκ₂ hR₀
    _ = κr K * S.siteRadius x := by rw [hR]

/-- **The transformation of the second link outside the components, at a point** (Core, `lem:argument-gauge`(ii), `prop:third-pair`(iv)): the statement of `forSmall_outerGaugeOutside` at the members and at the real centre. -/
theorem forSmall_outerGaugeOutside_point (B : OperationBase G) {κr : OperationConstants G B → ℝ} (hκr : ∀ K, 0 < κr K) (hκrb : OperationConstants.IsBoundaryFree κr) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ (L : S.SecondLink) (V : S.PointValues), L.IsPoint V → V.HasSource → ∀ B₃ : ℝ,
    S.setting₂.D'.MinimiserUniquenessHyp B.hr S.setting₂.Y B.hG K.ν.a₀v K.ν.a₁v B₃ → S.setting₂.D'.HasCollar S.setting₂.Y →
    (∀ x ∈ S.setting₂.X, ∀ m < S.setting₂.D.toDomSeq.sc x, (TransportRule.mean C.toScales B.hr B.hG).chainStep B.hr (S.base₂.extend 1) m x = 1) →
    S.setting₂.IsReferenceCentre B.hr B.hG K.ν S.base₂ L.Zr →
    ∀ x ∈ S.A.outerReadingSet, x ∉ S.ξ.region → AnchorBound ((V.k₂ x)⁻¹ * V.argGauge x) (κr K * S.room x) := by
  have hrf (K : OperationConstants G B) : 0 < K.roomFactor := lt_min one_pos (mul_pos (inv_pos.2 (mul_pos (mul_pos (pow_pos (by exact_mod_cast (show 0 < 28 by norm_num).trans_le B.hL) 2) (by norm_num)) (by norm_num))) K.hcθ.2.2)
  have hκb : OperationConstants.IsBoundaryFree fun K : OperationConstants G B ↦ κr K * K.roomFactor := fun K ↦ congrArg (· * K.roomFactor) (hκrb K)
  refine ((forSmall_outerGaugeRadius_point B (κr := fun K ↦ κr K * K.roomFactor) (fun K ↦ mul_pos (hκr K) (hrf K)) hκb).and (forSmall_roomFactor B)).mono ?_
  intro K T f c' ϖ a C n S ⟨H, hroom⟩ L V hpt hV B₃ huni hcol hax hZr x hx hxr
  have h : K.roomFactor * S.siteRadius x ≤ S.room x := hroom x hx
  exact (H L V hpt hV B₃ huni hcol hax hZr x hx hxr).mono ((mul_assoc (κr K) K.roomFactor (S.siteRadius x)).trans_le (mul_le_mul_of_nonneg_left h (hκr K).le))

/-- **The transformation of the second link outside the components** (Core, `lem:argument-gauge`(ii), `prop:third-pair`(iv)): on the reading set `k₂⁻¹û` is close to `1`, where `û` is the gauge of the argument. The facts on the second link and its centre are those of
`forSmall_outerCentres`. -/
theorem forSmall_outerGaugeOutside (B : OperationBase G) {κr : OperationConstants G B → ℝ} (hκr : ∀ K, 0 < κr K) (hκrb : OperationConstants.IsBoundaryFree κr) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ (L : S.SecondLink) (B₃ : ℝ),
    S.setting₂.D'.MinimiserUniquenessHyp B.hr S.setting₂.Y B.hG K.ν.a₀v K.ν.a₁v B₃ → S.setting₂.D'.HasCollar S.setting₂.Y →
    (∀ x ∈ S.setting₂.X, ∀ m < S.setting₂.D.toDomSeq.sc x, (TransportRule.mean C.toScales B.hr B.hG).chainStep B.hr (S.base₂.extend 1) m x = 1) →
    S.setting₂.IsReferenceCentre B.hr B.hG K.ν S.base₂ L.Zr →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.outerReadingSet, x ∉ S.ξ.region → AnchorBound ((L.k₂ (y * Complex.I) x)⁻¹ * S.argGauge (y * Complex.I) x) (κr K * S.room x) := by
  refine ((forSmall_outerGaugeOutside_point B hκr hκrb).and (forSmall_hasSource B)).mono ?_
  intro K T f c' ϖ a C n S ⟨H, hS⟩ L B₃ huni hcol hax hZr y hy x hx hxr
  exact H L (L.member (y * Complex.I)) (L.isPoint_member hy) ((hS L).1 y hy) B₃ huni hcol hax hZr x hx hxr

end CoreLean.WilsonLoop

end
