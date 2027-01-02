module

public import CoreLean.WilsonLoop.Core.CentreFlowForm
public import CoreLean.WilsonLoop.Core.OperationLinkData
public import CoreLean.WilsonLoop.Core.OperationReadRotation
public import CoreLean.WilsonLoop.Core.OperationPointCharts
public import CoreLean.WilsonLoop.Core.OuterOperationCall
public import CoreLean.WilsonLoop.Core.OuterOperationThresholds

/-!
# The real centre of an operation over the gauge field of the argument

Core, `prop:chain-excess`, `prop:chain-membership`(iii), at the pair of the gauge field with its own current and with vanishing fields.

* `forSmall_centreForm`: the real centre as a small move of the gauge field.
* `forSmall_outerCentreForm`: the bounds which the change of the gauge field in the conditions of the outer family uses.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages _root_.CoreLean.WilsonLoop.RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

open OperationFamily

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The inequalities of `eq:link-product` read the gauge field within the distance `L^j + 1` of the site** (Core, `eq:unit-norms`). -/
theorem IsLinkBound.congr_field {S : Scales} {U U' : Config N S.size} {W : Finset (Site S.size)} {r β k : ℝ} {j : ℕ} {x : Site S.size} {A : Form1 N S.size} (h : IsLinkBound U r j β x A k) (hU : EqOnBondsIn W U U') (hW : ∀ w : Site S.size, dinf x w ≤ S.L ^ j + 1 → w ∈ W) : IsLinkBound U' r j β x A k := by
  have hgrad {w : Site S.size} (hw : dinf x w ≤ S.L ^ j) (i : Fin 4 × Fin 4) : gradU (S.spacing 0 : ℂ) U A i w = gradU (S.spacing 0 : ℂ) U' A i w :=
    gradU_congr_of_eqOnBondsIn (c := A) hU (S.spacing 0 : ℂ) (hW w (hw.trans (Nat.le_succ _))) (fun μ ↦ hW _ ((dinf_triangle x w _).trans (Nat.add_le_add hw (dinf_self_add_unit w μ)))) i
  have hhol {w : Site S.size} {γ : List (Bond S.size)} (hw : d1 x w ≤ S.L ^ j) (hγ : IsShortest x w γ) : U.hol γ = U'.hol γ :=
    Config.hol_congr hU fun b hb ↦ by
      obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
      exact ⟨hW _ ((dinf_le_d1 _ _).trans (by omega)), hW _ ((dinf_le_d1 _ _).trans (by omega))⟩
  have hinc {w : Site S.size} {γ : List (Bond S.size)} (hw : d1 x w ≤ S.L ^ j) (hγ : IsShortest x w γ) : gradIncrement U A x w γ = gradIncrement U' A x w γ := by
    unfold gradIncrement
    refine congrArg norm (funext fun i ↦ ?_)
    rw [hgrad ((dinf_le_d1 _ _).trans hw) i, hgrad ((dinf_self x).trans_le (Nat.zero_le _)) i, hhol hw hγ]
  refine ⟨fun w hw ↦ ?_, fun w hw γ hγ ↦ ?_⟩
  · have e : unitNorm U A r w = unitNorm U' A r w := by
      unfold unitNorm
      exact congrArg (fun t : ℝ ↦ r * ‖fun μ ↦ A μ w‖ + r ^ 2 * t) (congrArg norm (funext fun i ↦ hgrad ((dinf_le_d1 _ _).trans hw) i))
    exact e ▸ h.1 w hw
  · exact hinc hw hγ ▸ h.2 w hw γ hγ

/-- **The real centre as a move of the gauge field of the argument** (Core, `prop:chain-excess` at the pair of the gauge field with its own current and with vanishing fields, `lem:link-product`): the real centre is `(e^{ia₀𝔥}U)^g` on the reading set with a real form `𝔥`, which satisfies the
inequalities of `eq:link-product` in the units of the common sequence with a small multiple of the radius of the site, and `g` is close to the transformation of the second link at the centre. -/
theorem forSmall_centreForm [ConnectedSpace G.carrier] (B : OperationBase G) {κ : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) (hκb : OperationConstants.IsBoundaryFree κ) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → S.HasCentreComponents → ∀ L : S.ThirdLink,
    ∃ (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔥 : Form1 N C.size), (∀ x, g x ∈ G.carrier) ∧ (∀ b ∈ bondsIn S.A.outerReadingSet, 𝔥 b.1 b.2 ∈ G.lie) ∧
      EqOnBondsIn S.A.outerReadingSet (S.link.field.toConfig.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) 𝔥 S.field) ∧
      (∀ x ∈ S.A.outerReadingSet, IsLinkBound S.field (S.common.spacingAt x) (S.common.toDomSeq.sc x) S.βm x 𝔥 (κ K * S.siteRadius x)) ∧
      ∀ x ∈ S.A.outerReadingSet, ∃ b ∈ G.complexified, g x = b * L.kc₂ x ∧ ‖(b : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κ K ∧ ‖(b : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κ K * S.siteRoom x ∧
        (x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n → S.common.toDomSeq.sc x = S.old → ‖(b : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ S.small (κ K)) ∧ (x ∉ S.ξ.region → ‖(b : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κ K * S.siteRadius x) := by
  obtain ⟨δ, C₀, Cm, Cd, A₀, c₀, ϱ, rF, hδ, hC₀, hCm, hCd, hA₀, hc₀, hrF, H⟩ := MinimiserConstants.IsMinimalOrbit.exists_family_thirdScaled (hr := B.hr) (hG := B.hG) (Kd := B.Kd) B.hKₘ B.moved B.hL
  obtain ⟨Q, hQ⟩ : ∃ Q : OuterConstants, Q = ⟨δ, C₀, Cm, Cd, A₀, c₀, ϱ, rF, 1, 1, 1, hδ, hC₀, hCm, hCd, hA₀, hc₀, hrF, le_rfl, le_rfl, one_pos⟩ := ⟨_, rfl⟩
  obtain ⟨ϑ, hϑ, hnum⟩ := forSmall_outerNumbers B Q
  obtain ⟨κg, hκg⟩ : ∃ κg : OperationConstants G B → ℝ, ∀ K, κg K = κ K / 200 := ⟨_, fun _ ↦ rfl⟩
  have hκgb : OperationConstants.IsBoundaryFree κg := fun K ↦ by rw [hκg, hκg, hκb K]
  have hκg₀ (K : OperationConstants G B) : 0 < κg K := by
    rw [hκg]
    exact div_pos (hκ K) (by norm_num)
  obtain ⟨ϑ₀, hϑ₀, hrows⟩ := forSmall_outerRows_point B Q hϑ hκg₀ hκgb
  obtain ⟨ϑc, hϑc, hcentres⟩ := forSmall_outerCentres B hϑ
  obtain ⟨ϑ₁, hϑ₁⟩ : ∃ ϑ₁ : OperationConstants G B → ℝ, ∀ K, ϑ₁ K = min (min (ϑ K) (ϑ₀ K)) rF := ⟨_, fun _ ↦ rfl⟩
  have hϑ₁₀ (K : OperationConstants G B) : 0 < ϑ₁ K := by
    rw [hϑ₁]
    exact lt_min (lt_min (hϑ K) (hϑ₀ K)) hrF
  have hσ₀ (K : OperationConstants G B) : 0 < 1 / (4194304 * (κg K + 1)) := by
    have := hκg₀ K
    positivity
  refine ⟨ϑc, hϑc, ((((hnum.and hcentres).and (hrows.and (forSmall_isClose_centre B hϑ₁₀))).and ((forSmall_isPoint_centre B).and (forSmall_hasSource B))).and ((forSmall_secondPlaquettes B (ϑ := fun _ ↦ rF) fun _ ↦ hrF).and (forSmall_sizes B hσ₀))).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨⟨hnum, hcen⟩, hrow, hclo⟩, hpt, hsou⟩, hpl, hsz⟩ hfirst hcomp L
  obtain ⟨V', V₀, Z₀, h', u', q', B₃, hq', cV₁, cZ₁, cV₂, cZ₂, cV', cV₀, cη₁, cη₂, cref, cZ₀, -⟩ := hcen hfirst L
  obtain ⟨κ₀, κx, σ, ϱd, s, ηg, hmem, hV, hsize⟩ := hrow
  obtain ⟨rη, rηb, rη', rκ₀, rex, rκ, rdom, rσs, rσm, rκX, rϱ, rκs, rκs', r𝔄, rσ, rX, rlay, rsrc, rκt, rnear⟩ := hmem L
  have P : L.toSecondLink.IsPoint L.toSecondLink.centreValues := hpt hcomp L.toSecondLink
  have hcl : L.toSecondLink.centreValues.IsClose (ϑ₁ K) := hclo L
  have hϑ₁' : ϑ₁ K ≤ ϑ K ∧ ϑ₁ K ≤ ϑ₀ K ∧ ϑ₁ K ≤ rF := by
    rw [hϑ₁]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨⟨gr, hgr₁, hgr₂⟩, hσc⟩ := hV L.toSecondLink L.toSecondLink.centreValues P (hsou L.toSecondLink).2 (hcl.mono hϑ₁'.2.1) L.toSecondLink.hasThirdBound_centre
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄, n₁₅, n₁₆, n₁₇, n₁₈, n₁₉, n₂₀, n₂₁⟩ := hnum
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  subst hQ
  have hβd : 0 < K.ν.βd ∧ K.ν.βd < 1 := K.hν.2.2.2.2 ▸ B.hβd
  obtain ⟨hD₁, hD₁₂, hD₂₃, hD₃, -, -, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hmar := hg.outerStageMargins (D := S.D) hst
  obtain ⟨hdom, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hst
  have hT : S.outerSites ⊆ S.setting₂.Y := fun x hx ↦ Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hD₁₂ (hD₁ ▸ (Finset.mem_inter.1 hx).1), Finset.mem_compl.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).1⟩, (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2⟩
  have hos : S.A.outerReadingSet ⊆ S.outerSites := fun x hx ↦ by
    have h : x ∈ S.A.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) := (mem_bondsIn.1 ((hmar x hx).1 0)).1
    rw [← hD₁] at h
    exact h
  have hYX : S.setting₂.Y ⊆ S.setting₂.X := S.setting₂.Y_subset_X
  have hoX : S.A.outerReadingSet ⊆ S.setting₂.X := fun x hx ↦ hYX (hT (hos hx))
  have hu : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have hkd : K.nb.Kd = B.Kd := K.hKd
  have hccc : S.A.h𝒳.IsChainCentre S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.D.Y₁ S.Y₂ S.Y₃ S.centre := (S.hcentre S.D S.hD).1.isChainCentre
  have hc₂ : L.toSecondLink.centreValues.config₂ = S.centre.field₂.toConfig := Label.AreSmallOld.secondConfig_centre hccc
  have hc₁ : L.toSecondLink.centreValues.config₁ = S.link.field.toConfig := Label.AreSmallOld.thirdConfig_centre hccc
  -- the base of the flow is the gauge field of the centre
  have hJc : L.Jc.config = S.centre.base.toConfig := by
    have h : S.centre.arguments.config = expMul (C.spacing 0 : ℂ) (0 : Form1 N C.size) L.Jc.config := P.argument_eq
    rw [expMul_zero_left] at h
    exact h.symm
  have hUU : EqOnBondsIn S.setting₂.X S.realField S.centre.base.toConfig := SupportField.eqOnBondsIn_toConfig_extend_restrict S.setting₂.X S.centre.base 1
  have hUf : S.field = S.centre.base.toConfig := by
    change S.p.U.cast S.Φ.D₀.size_eq_N0.symm = _
    rw [S.hpU]
    funext μ x
    rw [Config.cast_apply_eq, Config.cast_apply_eq, Site.cast_cast_symm]
  -- the constant family of the centre
  obtain ⟨Fc, hFc⟩ := hcl.chart
  have hfam : S.ℓ.toDomainSeq.IsFamilyMoveOn G rF S.outerSites S.centre.base (fun _ : ℂ ↦ Fc) (fun _ : ℂ ↦ S.centre.arguments.form₁) (fun _ : ℂ ↦ L.kc₂) (fun _ : ℂ ↦ L.toSecondLink.centreValues.config₂) := {
    analyticAt_base := fun _ _ _ _ ↦ analyticAt_const
    analyticAt_form := fun _ _ _ _ ↦ analyticAt_const
    analyticAt_gauge := fun _ _ _ _ ↦ analyticAt_const
    isComplexMoveOn := fun _ _ ↦ .of_forall fun _ i hi ↦ (hFc i hi).mono subset_rfl hϑ₁'.2.2 hϑ₁'.2.2
    real := .of_forall fun _ ↦ ⟨S.centre.field₂, fun b _ ↦ by rw [hc₂], by
      rintro j hj ⟨x, μ, ν⟩ hp
      have hc : plaqCorners x μ ν ⊆ S.outerSites ∩ S.ℓ.Ω j := (mem_plaquettesIn.1 hp).2
      exact hpl L.toSecondLink j hj x μ ν (hc.trans (Finset.inter_subset_inter hT (S.A.h𝒳.Ω_subset_chainOldΩ j)))⟩
    form_mem := .of_forall fun _ d _ ↦ ⟨G.zero_mem_lie, by
      change S.ℓ.toDomainSeq.spacingAt d.2 * ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ rF
      rw [norm_zero, mul_zero]
      exact hrF.le⟩ }
  have hlab (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) : S.centre.pairLabelData S.ops S.ξ.treated S.centre.arguments S.D.Y₁ i b.1 b.2 ∈ G.carrier := by
    rw [S.centre.pairLabelData_arguments_apply (hccc.averages₁ i hi b (Finset.mem_inter.1 hb).1 (Finset.mem_inter.1 hb).2)]
    exact Subtype.coe_prop _
  have hset : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := { hu with isMinimalOrbit := B.hKₘ, R₂_mul_M₁_le := by rw [S.hCL]; exact (Nat.le_mul_of_pos_left _ (show 0 < B.L from (by norm_num : 0 < 28).trans_le B.hL)).trans (by rw [← mul_assoc]; exact n₁), eMc_le_eM₂ := S.heMc }
  have O := L.output_centre
  have hre := L.real_centre
  have hsec : EqOnBondsIn S.outerSites L.toSecondLink.centreValues.config₂ ((expMul (C.spacing 0 : ℂ) L.yc₂ L.Jc.config).gauge L.kc₂) := P.output.secondConfig.eq_gauge.mono hT
  have call := H (eMc := K.eMc) n₁ n₂ (C' := C) S.A.hL (𝔫 := S.A.𝔫) hset (n := S.n) (ℓ := S.ℓ) (P := S.ops) (𝒳 := S.ξ.treated) S.A.h𝒳 (Y₁ := S.D.Y₁) (Y₂ := S.Y₂) (Y₃ := S.Y₃)
    ?gY₁ ?gU ?gX ?gY₂ ?gsub (Z := S.centre) (ε := K.nb.ε) K.hε.1 n₄ cV₁ ?cZ₁ cV₂ ?cZ₂ (V' := V') cV' (η := ϑ K) (η' := ϑ K) (hϑ K) (hϑ K).le n₅ n₆ cη₁ cη₂ (A := fun _ ↦ S.centre.arguments)
    (fun _ _ i hi ↦ (hcl.third i hi).mono subset_rfl hϑ₁'.1) (fun _ _ i hi ↦ (hcl.second i hi).mono subset_rfl hϑ₁'.1) (fun _ _ _ _ _ _ _ ↦ analyticAt_const) (.of_forall fun _ i hi b hb _ ↦ hlab i hi b hb)
    (U₀ := S.centre.base) (B := fun _ ↦ Fc) (k₂ := fun _ ↦ L.kc₂) hfam
    (κ₀ := κ₀) (fun i hi b hb ↦ (rκ₀ i hi b hb).1) (ηg := ηg) ?hηg ?hηg' rηb (fun _ _ ↦ ⟨gr, hgr₁, hgr₂⟩) (κ := κx) rκ rdom (𝔖 := S.setting₂) (ν := K.ν) (Cfl := K.m.Cfl) (cg := K.m.cg) (t₀ := S.t₀) (τ₀ := S.τ₀) (β := K.ν.βd) (Cβ := K.m.Cβ) (V := S.base₂) (Zr := L.Zr) (σ := σ) (ϱd := ϱd) (s := s) (X := S.A.outerReadingSet)
    ?e₁ n₁₅ cref.mem_regularFields K.hν.2.2.1 K.hcol.nonneg hβd.1 le_rfl hβd.2.le ?e₉ ?e₁₀ ?e₁₁ rσs rσm n₁₇ rκX rϱ rκs rκs'
    (I := fun _ ↦ ⟨L.Jc.toFlowBase, L.𝒜c, L.Ec⟩) (𝔶 := fun _ ↦ L.yc₂) (𝔄 := fun _ ↦ 0) (gf := fun _ ↦ L.gc₂) (fun _ _ ↦ P.output.collarFlow) (fun _ _ ↦ P.output.linkArgument.isFlowBase.isBaseRep) (fun _ _ ↦ hsec)
    (fun _ _ ↦ ⟨fun _ _ ↦ (G.lieCSubmodule B.hG).zero_mem, fun x hx ↦ by rw [unitNorm_zero]; exact (hsize x hx).2.2.1⟩) (fun _ _ ↦ hσc) (fun _ _ _ _ ↦ ⟨analyticAt_const, analyticAt_const, analyticAt_const⟩)
    (.of_forall fun _ ↦ ⟨fun b hb ↦ ⟨(hre.1 b (bondsIn_mono hoX hb)).1, (hre.1 b (bondsIn_mono hoX hb)).2, G.zero_mem_lie⟩, fun x hx ↦ hre.2 x (hT (hos hx))⟩)
  case gY₁ => rw [hD₁]; exact ⟨he₁, hgr⟩
  case gU => rw [hD₁]; exact hg.cells
  case gX => rw [hD₁]; exact hg.outerPieceSaturated
  case gY₂ => exact CubeGrid.isUnion_unionSites S.D.Y₂
  case gsub => rw [hD₁]; exact hD₁₂
  case cZ₁ => exact hkd ▸ cZ₁
  case cZ₂ => exact hkd ▸ cZ₂
  case hηg => exact fun x ↦ (rη x).1
  case hηg' => exact fun x ↦ (rη x).2.trans (min_le_left _ _)
  case e₁ => exact (Nat.le_self_pow (n := C.eM) (by have h : 1 ≤ C.eM := n₂₀; omega) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  case e₉ => rw [hD₁]; exact fun x hx ↦ (hmar x hx).1
  case e₁₀ => exact fun x hx ↦ (hmar x hx).2.1
  case e₁₁ => rw [hD₁]; exact fun x hx ↦ (hmar x hx).2.2.1.trans (S.setting₂.sc_le x)
  obtain ⟨𝔡, F, w, h₁, -, h₃⟩ := call
  obtain ⟨hexc, heq, hdec, hgau⟩ := h₁ 0 ⟨by norm_num, by norm_num⟩
  obtain ⟨hre₁, -, hre₂⟩ := h₃.self_of_nhds
  rw [Complex.ofReal_zero, zero_mul] at hexc heq hdec hgau
  rw [Complex.ofReal_zero] at hre₁ hre₂
  -- the sizes
  have hκg₁ : 0 < κg K := hκg₀ K
  have hR (x : Site C.size) : 0 ≤ S.siteRadius x ∧ S.siteRadius x ≤ 1 / (4194304 * (κg K + 1)) := by
    have h := S.siteRadius_mem x
    exact ⟨(mul_nonneg (by positivity) (S.hΦ.valid.ρ₀_nonneg _)).trans h.1, h.2.trans (hsz.2.2 _ (S.ℓ.sc_le x)).1.2⟩
  have hs₁ (x : Site C.size) : κg K * S.siteRadius x ≤ 1 / 4194304 := by
    have h₀ : κg K * S.siteRadius x ≤ (κg K + 1) * (1 / (4194304 * (κg K + 1))) := mul_le_mul (by linarith only) (hR x).2 (hR x).1 (by linarith only [hκg₁])
    have h₂ : (κg K + 1) * (1 / (4194304 * (κg K + 1))) = 1 / 4194304 := by
      have h : κg K + 1 ≠ 0 := by linarith only [hκg₁]
      field_simp
    exact h₀.trans_eq h₂
  have hsum (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) : 327680 * holderDecayCost C.toScales ((1 + K.ν.βd) / 2) (Cd * κx x) + S.common.spacingAt x / S.setting₂.D'.spacingAt x * ((C.L : ℝ) ^ 2 * (K.m.Cfl * σ x)) ≤ κg K * S.siteRadius x := (hsize x hx).2.1
  have hl (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) : (C.L : ℝ) ^ 2 * (K.m.Cfl * σ x) ≤ 1 / 512 := by
    have hσ : 0 ≤ σ x := by
      have h : S.setting₂.linkSource K.ν.rate K.ν.βd S.realField L.𝒜c L.Ec x ≤ σ x := hσc x hx x (hT (hos hx)) (by rw [d1_self]; exact Nat.zero_le _)
      exact LocalisedSetting.linkSource_nonneg.trans h
    have hN : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
    have h₀ : 512 * (C.L : ℝ) ^ 2 * √N * (S.t₀ + S.τ₀ + (K.m.Cfl + K.m.Cβ K.ν.βd) * σ x) ≤ 1 := rσs x hx
    have h₂ : 0 ≤ K.m.Cβ K.ν.βd * σ x := mul_nonneg K.hm.2.1 hσ
    have h₄ : 0 ≤ K.m.Cfl * σ x := mul_nonneg K.hcol.nonneg hσ
    have hτ : 0 ≤ S.τ₀ := L.input_centre.base_nonneg
    have h₅ : K.m.Cfl * σ x ≤ S.t₀ + S.τ₀ + (K.m.Cfl + K.m.Cβ K.ν.βd) * σ x := by
      rw [add_mul]
      linarith only [h₂, hτ, S.ht₀]
    have h₆ : 512 * (C.L : ℝ) ^ 2 * 1 * (K.m.Cfl * σ x) ≤ 512 * (C.L : ℝ) ^ 2 * √N * (S.t₀ + S.τ₀ + (K.m.Cfl + K.m.Cβ K.ν.βd) * σ x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN (by positivity)) h₅ h₄ (by positivity)
    linarith only [h₀, h₆]
  -- the margins of the common sequence
  have hmT (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) : S.common.toDomSeq.sc x ≤ S.setting₂.D'.toDomSeq.sc x ∧ S.common.unitCube x ⊆ S.outerSites ∧ S.common.unitCube x ⊆ S.setting₂.Y := by
    have h := (hmar x hx).2.2
    rw [← hD₁] at h
    exact h
  have hJU : EqOnBondsIn S.setting₂.Y L.Jc.config S.realField := fun b hb ↦ by
    rw [hJc]
    exact (hUU b (bondsIn_mono hYX hb)).symm
  have hE (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) : IsLinkBound S.realField (S.setting₂.D'.spacingAt x) (S.setting₂.D'.toDomSeq.sc x) ((1 + K.ν.βd) / 2) x L.yc₂ ((C.L : ℝ) ^ 2 * (K.m.Cfl * σ x)) :=
    P.output.collarFlow.outerFlowBound (x := x) (σ := σ x) K.hν.2.2.1 K.hcol.nonneg
      ((Nat.le_self_pow (n := C.eM) (by have h : 1 ≤ C.eM := n₂₀; omega) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))) (hmar x hx).2.1 (hσc x hx)
  have hCL : 4 * C.L ≤ 27 * C.L ^ S.A.𝔫.toBoundaryParams.eMc := n₃
  obtain ⟨𝔥, h𝔥, h𝔥b⟩ := hdec.exists_isLinkBound (D₁ := S.setting₂.D') (U := S.realField) (B := L.Jc.config) (E := L.yc₂) (X := S.A.outerReadingSet) (T := S.outerSites) (Y₀ := S.setting₂.Y) (S.base₂.extend 1).isGField_toConfig hJU (β := (1 + K.ν.βd) / 2)
    (l := fun x ↦ (C.L : ℝ) ^ 2 * (K.m.Cfl * σ x)) hE hCL (hos.trans hT) (fun x hx ↦ (hmT x hx).2.1) (fun x hx ↦ (hmT x hx).1) (fun x hx ↦ (hmT x hx).2.2) (mul_nonneg hCm K.hε.1.le) (fun x _ ↦ mul_nonneg hCd (rκ x).le)
    (by linarith only [hβd.1]) (by linarith only [hβd.2]) n₁₂ hl (fun x hx ↦ (hsum x hx).trans (hs₁ x))
  have hκκ : κ K = 200 * κg K := by
    rw [hκg]
    ring
  -- the two forms agree on the bonds of the reading set
  have hform (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn S.A.outerReadingSet) : 𝔥 b.1 b.2 = 𝔡 0 b.1 b.2 := by
    have hx : b.2 ∈ S.A.outerReadingSet := (mem_bondsIn.1 hb).1
    have hle {A : Form1 N C.size} {t : ℝ} (h : unitNorm S.realField A (S.common.spacingAt b.2) b.2 ≤ t) : C.spacing 0 * ‖A b.1 b.2‖ ≤ t :=
      (mul_norm_le_unitNorm (U := S.realField) (C.spacing_pos 0).le b.1).trans ((unitNorm_mono_unit (C.spacing_pos 0).le (C.toScales.spacing_monotone (Nat.zero_le _))).trans h)
    refine eq_of_expU_I_smul_eq (C.spacing_pos 0) ((hle ((h𝔥b b.2 hx).1 b.2 (by rw [d1_self]; exact Nat.zero_le _))).trans ?_) ((hle (hexc.unitNorm_le b.2 hx)).trans ((rX b.2 hx).trans (by norm_num))) ?_
    · linarith only [hsum b.2 hx, hs₁ b.2]
    have h : expMul (C.spacing 0 : ℂ) (𝔡 0) (expMul (C.spacing 0 : ℂ) (0 : Form1 N C.size) L.Jc.config) b.1 b.2 = expMul (C.spacing 0 : ℂ) 𝔥 S.realField b.1 b.2 := h𝔥 b hb
    rw [expMul_zero_left, expMul, expMul, hJU b (bondsIn_mono (hos.trans hT) hb)] at h
    exact (mul_right_cancel h).symm
  -- the field over the gauge field of the argument
  have hball (x : Site C.size) (hx : x ∈ S.A.outerReadingSet) (z : Site C.size) (hz : dinf x z ≤ C.L ^ S.common.toDomSeq.sc x + 1) : z ∈ S.setting₂.X :=
    hYX ((hmT x hx).2.2 (S.common.mem_unitCube_of_dinf_le_succ ((dinf_comm z x).trans_le hz)))
  have hUS : EqOnBondsIn S.setting₂.X S.realField S.field := by
    rw [hUf]
    exact hUU
  classical
  refine ⟨fun x ↦ if x ∈ S.A.outerReadingSet then w 0 x else 1, 𝔥, fun x ↦ ?_, fun b hb ↦ hform b hb ▸ hre₁ b hb, fun b hb ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only
    split_ifs with hx
    · exact hre₂ x hx
    · exact one_mem _
  · obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    have h : S.link.field.toConfig b.1 b.2 = (expMul (C.spacing 0 : ℂ) (𝔡 0) (expMul (C.spacing 0 : ℂ) (0 : Form1 N C.size) L.Jc.config)).gauge (w 0) b.1 b.2 := by
      rw [← hc₁]
      exact heq b hb
    have h₂ : expMul (C.spacing 0 : ℂ) (𝔡 0) (expMul (C.spacing 0 : ℂ) (0 : Form1 N C.size) L.Jc.config) b.1 b.2 = expMul (C.spacing 0 : ℂ) 𝔥 S.realField b.1 b.2 := h𝔥 b hb
    have h₄ : S.realField b.1 b.2 = S.field b.1 b.2 := hUS b (bondsIn_mono hoX hb)
    rw [Config.gauge, h, Config.gauge, h₂, Pi.inv_apply, Pi.inv_apply, ite_eq_left hb₁, ite_eq_left hb₂, expMul, expMul, h₄]
    group
  · have hβm : S.βm = (1 + K.ν.βd) / 2 := by rw [S.hβd]
    rw [hβm]
    exact ((h𝔥b x hx).mono (by rw [hκκ]; linarith only [hsum x hx, mul_nonneg hκg₁.le (hR x).1])).congr_field hUS (hball x hx)
  · obtain ⟨p, hp, hpn, hpw⟩ := hgau x hx
    have k₁ : ηg x ≤ κg K * S.siteRoom x ∧ 2 * (C₀ * κx x) ≤ κg K * S.siteRoom x := rη' x hx
    have k₂ : 0 < ηg x ∧ ηg x ≤ κg K := ⟨(rη x).1, (rη x).2.trans (min_le_right _ _)⟩
    have k₃ : 2 * (C₀ * κx x) ≤ κg K := (rnear x hx).1
    refine ⟨p, hp, (ite_eq_left hx).trans hpw, hpn.trans (by linarith only [k₂.1, k₂.2, k₃, hκκ, hκg₁]), hpn.trans ?_, fun hxn hxs ↦ hpn.trans ?_, fun hxr ↦ hpn.trans ?_⟩
    · have h : κ K * S.siteRoom x = 200 * (κg K * S.siteRoom x) := by rw [hκκ]; ring
      linarith only [h, k₁.1, k₁.2, k₂.1]
    · have k₄ : ηg x ≤ S.small (κg K) ∧ 2 * (C₀ * κx x) ≤ S.small (κg K) := ⟨((rnear x hx).2 hxn hxs).1, ((rnear x hx).2 hxn hxs).2.1⟩
      have h : S.small (κ K) = 200 * S.small (κg K) := by
        change κ K * S.radii.ρ₁ S.old = 200 * (κg K * S.radii.ρ₁ S.old)
        rw [hκκ]
        ring
      linarith only [h, k₄.1, k₄.2, k₂.1]
    · have k₅ : ηg x ≤ κg K * S.siteRadius x := (hsize x hx).2.2.2.1 hxr
      have k₆ : 2 * (C₀ * κx x) ≤ κg K * S.siteRadius x := (hsize x hx).2.2.2.2
      have h : κ K * S.siteRadius x = 200 * (κg K * S.siteRadius x) := by rw [hκκ]; ring
      linarith only [h, k₅, k₆, k₂.1]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The radii of neighbouring layers** (Core, `lem:factor-field`, `eq:layer-factor-plus`): in the unit of the layer `i` the numbers `2^{-(n-j)}ρ_j` and `ρ_j` of a layer `j ≥ i - 1` are at most `L` times those of the layer `i`. -/
theorem neighbourRadius_le {C : CubeSystem} (hL : 28 ≤ C.L) {ρ : ℕ → ℝ} (h₀ : ∀ i, 0 ≤ ρ i) (hm : ∀ i j, i ≤ j → ρ i ≤ ρ j) (hg : RadiusGrowth ρ) {n i j : ℕ} (hj : j ≤ n) (hij : i ≤ j + 1) :
    C.spacing i / C.spacing j * (2⁻¹ ^ (n - j) * ρ j) ≤ C.L * (2⁻¹ ^ (n - i) * ρ i) ∧ C.spacing i / C.spacing j * ρ j ≤ C.L * ρ i := by
  have hL₁ : (28 : ℝ) ≤ C.L := by exact_mod_cast hL
  have hsj : 0 < C.spacing j := C.spacing_pos j
  rcases le_or_gt j i with h | h
  · have hr : C.spacing i / C.spacing j ≤ C.L := by
      rw [div_le_iff₀ hsj]
      exact (C.toScales.spacing_monotone hij).trans_eq (C.toScales.spacing_succ j)
    have hp : (2⁻¹ : ℝ) ^ (n - j) ≤ 2⁻¹ ^ (n - i) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left h n)
    exact ⟨mul_le_mul hr (mul_le_mul hp (hm j i h) (h₀ j) (by positivity)) (mul_nonneg (by positivity) (h₀ j)) (by linarith only [hL₁]), mul_le_mul hr (hm j i h) (h₀ j) (by linarith only [hL₁])⟩
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    have hgr : ρ (i + d) ≤ 2 ^ d * ρ i := by
      have h₁ : ρ (i + d) ≤ 3 / 4 * 2 ^ (i + d - i) * ρ i := hg i (i + d) h
      rw [Nat.add_sub_cancel_left] at h₁
      have h₂ : 0 ≤ 2 ^ d * ρ i := mul_nonneg (by positivity) (h₀ i)
      linarith only [h₁, h₂]
    have hpow : (4 : ℝ) ^ d ≤ (C.L : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by linarith only [hL₁]) d
    have hLd : 0 < (C.L : ℝ) ^ d := pow_pos (by linarith only [hL₁]) d
    have key : ((C.L : ℝ) ^ d)⁻¹ * ρ (i + d) ≤ 2⁻¹ ^ d * ρ i := by
      have h₁ : ((C.L : ℝ) ^ d)⁻¹ ≤ ((4 : ℝ) ^ d)⁻¹ := inv_anti₀ (by positivity) hpow
      have h₂ : ((4 : ℝ) ^ d)⁻¹ * (2 ^ d * ρ i) = 2⁻¹ ^ d * ρ i := by
        rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, inv_pow]
        field_simp
      exact (mul_le_mul h₁ hgr (h₀ _) (by positivity)).trans_eq h₂
    have hd₁ : (2⁻¹ : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [C.spacing_div_spacing_eq_inv_pow (Nat.le_add_right i d), Nat.add_sub_cancel_left]
    constructor
    · have hn : n - i = n - (i + d) + d := by omega
      have h₁ : ((C.L : ℝ) ^ d)⁻¹ * (2⁻¹ ^ (n - (i + d)) * ρ (i + d)) ≤ 2⁻¹ ^ (n - i) * ρ i := by
        rw [hn, pow_add, mul_left_comm, mul_assoc]
        exact mul_le_mul_of_nonneg_left key (by positivity)
      exact h₁.trans (le_mul_of_one_le_left (mul_nonneg (by positivity) (h₀ i)) (by linarith only [hL₁]))
    · exact key.trans ((mul_le_of_le_one_left (h₀ i) hd₁).trans (le_mul_of_one_le_left (h₀ i) (by linarith only [hL₁])))

/-- **The real centre over the gauge field of the argument** (Core, `prop:chain-excess` at the pair of the gauge field with its own current): it is a small real move of this field, in a gauge which is close to that of the second link. -/
theorem forSmall_outerCentreForm [ConnectedSpace G.carrier] (B : OperationBase G) {κ κg κr : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) (hκg : ∀ K, 0 < κg K ∧ 2 * κg K ≤ κ K) (hκgb : OperationConstants.IsBoundaryFree κg) (hκr : ∀ K, 0 < κr K) (hκrb : OperationConstants.IsBoundaryFree κr) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → S.HasCentreComponents → ∀ L : S.ThirdLink,
    ∀ (Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))) (T₁ T₂ T' : Finset (Site C.size)), (∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i)) →
      T₁ ⊆ S.A.outerReadingSet → T₂ ⊆ S.A.outerReadingSet → T' ⊆ S.A.outerReadingSet →
      (∀ x ∈ T₁, x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n → x ∈ S.ℓ.Ω (S.n - 2)) →
      (∀ x ∈ T₂, x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n ∧ x ∉ S.ℓ.Ω S.n) →
      (∀ x ∈ T', x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n ∧ (S.A.h𝒳.commonSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.A.Y₁).toDomSeq.sc x = S.old ∧ x ∈ siteNbhd (S.ℓ.chainNbhd S.ops S.ξ.treated 2) (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)) →
    ∃ (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔥 : Form1 N C.size) (p : Site C.size → ℝ) (m l m₂ l₂ : ℕ → ℝ) (m' l' : ℝ),
      let ρ := S.radii
      let q := S.small (κ K)
      let r := S.small (κg K)
      let 𝔢 := fun x : Site C.size ↦ S.Φ.D₀.toSeqDom.ef (x.cast S.Φ.D₀.size_eq_N0)
      let InL := fun (x : Site C.size) (i : ℕ) ↦ InLayer S.Φ.D₀.toSeqDom Ω S.n i (x.cast S.Φ.D₀.size_eq_N0)
      (LatticeKappa.IsGField G S.field ∧ LatticeKappa.IsGField G S.link.field.toConfig ∧ (∀ x, g x ∈ G.carrier) ∧ (∀ b ∈ bondsIn S.A.outerReadingSet, 𝔥 b.1 b.2 ∈ G.lie) ∧
        EqOnBondsIn S.A.outerReadingSet (S.link.field.toConfig.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) 𝔥 S.field) ∧ ∀ x ∈ S.A.outerReadingSet, unitNorm S.field 𝔥 (S.common.spacingAt x) x ≤ p x) ∧
      (CentreOuterNumbers ρ (1 / 2) S.n m l (zoneReserve ρ S.n) ∧ CentreShellNumbers ρ S.n m₂ l₂) ∧
      (∀ x ∈ S.A.outerReadingSet, ∀ i, InL x i → i ≤ S.common.toDomSeq.sc x ∧ ∀ y ∈ S.A.outerReadingSet, dist (𝔢 x) (𝔢 y) ≤ C.spacing i → C.spacing i / S.common.spacingAt y * p y ≤ 1 / 1024) ∧
      (∀ x ∈ T₁, ∀ i, InL x i → IsLinkBound S.field (C.spacing i) i S.βm x 𝔥 (l i) ∧ ∀ y ∈ T₁, dist (𝔢 x) (𝔢 y) ≤ C.spacing i → C.spacing i / S.common.spacingAt y * p y ≤ m i) ∧
      (∀ x ∈ T₂, ∀ i, InL x i → IsLinkBound S.field (C.spacing i) i S.βm x 𝔥 (l₂ i) ∧ ∀ y ∈ T₂, dist (𝔢 x) (𝔢 y) ≤ C.spacing i → C.spacing i / S.common.spacingAt y * p y ≤ m₂ i) ∧
      (∀ x ∈ T', S.old ≤ S.common.toDomSeq.sc x ∧ IsLinkBound S.field (C.spacing S.old) S.old S.βm x 𝔥 l' ∧
        ∀ y ∈ T', dist (𝔢 x) (𝔢 y) ≤ C.spacing S.old → C.spacing S.old / S.common.spacingAt y * p y ≤ m') ∧
      (l' < 1 / 256 ∧ m' ∈ Set.Icc 0 (1 / 1024) ∧ r + 10 * m' ≤ q ∧ r + 600 * l' * (1 + 20 * r) ≤ q) ∧
      (∀ x ∈ S.A.outerReadingSet, ∃ b ∈ G.complexified, ‖(b : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ (if x ∈ T' then q else κ K) ∧ g x = b * L.kc₂ x) ∧
      -- at the anchors the two transformations agree
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.outerReadingSet, ∀ o ∈ S.ℓ.relics, x ∈ C.relicAnchors o → AnchorBound (g x * (L.k₂ (y * Complex.I) x)⁻¹) (κr K * S.siteRoom x) := by
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A : OperationConstants G B → ℝ, ∀ K, A K = K.Cα := ⟨_, fun _ ↦ rfl⟩
  have hAb : OperationConstants.IsBoundaryFree A := fun K ↦ by
    rw [hA, hA]
    rfl
  have hA₁ (K : OperationConstants G B) : 1 ≤ A K := hA K ▸ K.hCα
  have hBL : (28 : ℝ) ≤ B.L := by exact_mod_cast B.hL
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : OperationConstants G B → ℝ, ∀ K, κ₂ K = min (κr K) 1 / 8 := ⟨_, fun _ ↦ rfl⟩
  have hκ₂b : OperationConstants.IsBoundaryFree κ₂ := fun K ↦ by rw [hκ₂, hκ₂, hκrb K]
  have hκ₂₀ (K : OperationConstants G B) : 0 < κ₂ K := by
    rw [hκ₂]
    exact div_pos (lt_min (hκr K) one_pos) (by norm_num)
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : OperationConstants G B → ℝ, ∀ K, κ₁ K = min (κ₂ K / 2) (min (1 / (2 ^ 24 * B.L * A K)) (κg K / (2 ^ 16 * A K))) := ⟨_, fun _ ↦ rfl⟩
  have hκ₁b : OperationConstants.IsBoundaryFree κ₁ := fun K ↦ by rw [hκ₁, hκ₁, hκ₂b K, hAb K, hκgb K]
  have hκ₁₀ (K : OperationConstants G B) : 0 < κ₁ K := by
    have h₁ : 0 < A K := one_pos.trans_le (hA₁ K)
    have h₂ : (0 : ℝ) < B.L := by linarith only [hBL]
    rw [hκ₁]
    exact lt_min (half_pos (hκ₂₀ K)) (lt_min (by positivity) (div_pos (hκg K).1 (by positivity)))
  have hδ (K : OperationConstants G B) : 0 < 1 / (κg K + 1) := one_div_pos.2 (by linarith only [(hκg K).1])
  obtain ⟨ϑ₁, hϑ₁, hform⟩ := forSmall_centreForm B hκ₁₀ hκ₁b
  obtain ⟨ϑ₂, hϑ₂, hcentres⟩ := forSmall_outerCentres B (ϑ := fun _ ↦ 1) fun _ ↦ one_pos
  refine ⟨fun K ↦ min (ϑ₁ K) (ϑ₂ K), fun K ↦ lt_min (hϑ₁ K) (hϑ₂ K), (((hform.and hcentres).and ((forSmall_outerGaugeOutside_point B hκ₂₀ hκ₂b).and ((forSmall_isPoint_centre B).and (forSmall_hasSource B)))).and ((OperationFamily.forSmall_siteRadii_pos B).and ((forSmall_radiusMono B).and (forSmall_sizes B hδ)))).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨hform, hcen⟩, hgau, hpt, hsou⟩, hroom, hmono, hsz⟩ hfirst hcomp L Ω T₁ T₂ T' hΩ hT₁ hT₂ hT' hfar hsh hne
  obtain ⟨g, 𝔥, hg₁, h𝔥, heq, hbd, hgk⟩ := hform (hfirst.mono (min_le_left _ _)) hcomp L
  obtain ⟨-, -, -, -, -, -, B₃, -, -, -, -, -, -, -, -, -, -, -, cuni, ccol, cax, crc, -⟩ := hcen (hfirst.mono (min_le_right _ _)) L
  -- the sizes of the constants
  have hA₀ : 0 < A K := one_pos.trans_le (hA₁ K)
  have hk₀ : 0 < κ₁ K := hκ₁₀ K
  have hkg : 0 < κg K := (hκg K).1
  have hCL : (C.L : ℝ) = B.L := by rw [S.hCL]
  have hL₀ : (0 : ℝ) < C.L := by rw [hCL]; linarith only [hBL]
  have hk₁ : κ₁ K ≤ κ₂ K / 2 := by rw [hκ₁]; exact min_le_left _ _
  have hk₂ : 2 ^ 24 * (C.L * κ₁ K * A K) ≤ 1 := by
    have h : κ₁ K ≤ 1 / (2 ^ 24 * B.L * A K) := by rw [hκ₁]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by rw [← hCL]; positivity), ← hCL] at h
    linarith only [h]
  have hk₃ : 2 ^ 16 * (κ₁ K * A K) ≤ κg K := by
    have h : κ₁ K ≤ κg K / (2 ^ 16 * A K) := by rw [hκ₁]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hk₄ : κ₁ K ≤ κ₁ K * A K := le_mul_of_one_le_right hk₀.le (hA₁ K)
  have hkκ : κ₁ K ≤ κ K := by linarith only [hk₃, hk₄, hk₀, (hκg K).2, hkg]
  -- the radii
  have hβ₀ : 0 < S.Φ.ρ.β := hsz.1
  have hvΦ : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = S.Φ.ρ.narrowScale (1 / 2) := ⟨_, rfl⟩
  have hs₁ : 1 / 2 < s ∧ s ≤ 1 := by
    have h := hvΦ.narrowScale_mem hβ₀ (σ := 1 / 2) (by norm_num) (by norm_num)
    have h₂ : S.Φ.ρ.θ = 1 / 2 := by rw [S.hρ]; rfl
    rw [← hs, h₂] at h
    exact h
  have hsr : s * S.radii.room = 1 / 64 := by
    have h : S.Φ.ρ.narrowScale (1 / 2) * (S.Φ.ρ.narrow (1 / 2)).room = 1 / 2 * S.Φ.ρ.room := hvΦ.narrow_room hβ₀ (σ := 1 / 2) (by norm_num) (by norm_num)
    have h₂ : S.Φ.ρ.room = 1 / 32 := by
      rw [S.hρ]
      change min ((1 / 8 : ℝ) * (1 / 2) / 2) ((1 - 1 / 2) * (1 - 1 / 8)) = 1 / 32
      norm_num
    rw [hs, h, h₂]
    norm_num
  have hr₀ (i : ℕ) : 0 ≤ S.Φ.ρ.ρ₀ i := hvΦ.ρ₀_nonneg i
  have hr₁ (i : ℕ) : 0 ≤ S.Φ.ρ.ρ₁ i := hvΦ.ρ₁_nonneg i
  have hrA (i : ℕ) : S.Φ.ρ.ρ₀ i ≤ A K * S.Φ.ρ.ρ₁ i := by
    have h : S.Φ.ρ.Cα = A K := by rw [hA, S.hρ]; rfl
    exact h ▸ hvΦ.ρ₀_le i
  have hδ₁ : 1 / (κg K + 1) ≤ 1 := (div_le_one (by linarith only [hkg])).2 (by linarith only [hkg])
  have hr₀₁ (i : ℕ) (hi : i ≤ S.n) : S.Φ.ρ.ρ₀ i ≤ 1 := (hsz.2.2 i hi).1.2.trans hδ₁
  have hgr₁ (i : ℕ) (hi : i ≤ S.n) : κg K * S.Φ.ρ.ρ₁ i ≤ 1 := by
    have h₁ : κg K * S.Φ.ρ.ρ₁ i ≤ (κg K + 1) * (1 / (κg K + 1)) := mul_le_mul (by linarith only) (hsz.2.2 i hi).2.2 (hr₁ i) (by linarith only [hkg])
    have h₂ : κg K + 1 ≠ 0 := by linarith only [hkg]
    rwa [mul_one_div_cancel h₂] at h₁
  have hold : S.old ≤ S.n := S.lt.le
  -- the layers
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  obtain ⟨hD₁, hD₁₂, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hsc {x : Site C.size} (hx : x ∈ S.A.outerReadingSet) : S.common.toDomSeq.sc x = S.ℓ.toDomainSeq.toDomSeq.sc x := by
    have h := (hg.outerReadingUnits hD₁₂ hx).1
    rw [← hD₁] at h
    exact h
  have hlay {x : Site C.size} {i : ℕ} (hi : InLayer S.Φ.D₀.toSeqDom Ω S.n i (x.cast S.Φ.D₀.size_eq_N0)) : S.ℓ.toDomainSeq.toDomSeq.sc x = i := by
    have h₁ : x ∈ S.ℓ.Ω i := by
      have h := hi.mem
      rw [hΩ] at h
      exact S.Φ.D₀.ef_cast_mem_toTorus_iff.1 h
    refine le_antisymm (not_lt.1 fun h ↦ hi.notMem (h.trans_le (S.ℓ.sc_le x)) ?_) ((S.ℓ.toDomainSeq.toDomSeq.mem_iff x i).1 ((DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).2 h₁))
    rw [hΩ]
    exact S.Φ.D₀.ef_cast_mem_toTorus_iff.2 ((DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).1 ((S.ℓ.toDomainSeq.toDomSeq.mem_iff x (i + 1)).2 h))
  have hnei {x y : Site C.size} (hx : x ∈ S.A.outerReadingSet) (hy : y ∈ S.A.outerReadingSet) {i : ℕ} (hi : S.ℓ.toDomainSeq.toDomSeq.sc x = i)
      (hd : dist (S.Φ.D₀.toSeqDom.ef (x.cast S.Φ.D₀.size_eq_N0)) (S.Φ.D₀.toSeqDom.ef (y.cast S.Φ.D₀.size_eq_N0)) ≤ C.spacing i) : i ≤ S.ℓ.toDomainSeq.toDomSeq.sc y + 1 := by
    have h₁ : (dinf (x.cast S.Φ.D₀.size_eq_N0) (y.cast S.Φ.D₀.size_eq_N0) : ℝ) ≤ 1 * (S.Φ.D₀.toSeqDom.L : ℝ) ^ i :=
      RetainedVariational.dist_ef_le_mul_sp_iff.1 (by rw [one_mul, S.Φ.D₀.sp_toSeqDom]; exact hd)
    rw [one_mul, dinf_cast] at h₁
    have h₂ : dinf y x ≤ C.L ^ S.common.toDomSeq.sc x := by
      rw [hsc hx, hi, dinf_comm]
      exact_mod_cast h₁
    have h₃ : C.L ≤ 27 * C.L ^ S.A.𝔫.toBoundaryParams.eMc := (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 S.A.𝔫.one_le_eMc) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    have h₄ : S.common.toDomSeq.sc x ≤ S.common.toDomSeq.sc y + 1 := S.common.toDomSeq.sc_le_succ_of_dinf_le_pow (by rw [S.common.toDomSeq_RM]; exact_mod_cast h₃) h₂
    rwa [hsc hx, hsc hy, hi] at h₄
  have hunit {y : Site C.size} (hy : y ∈ S.A.outerReadingSet) : S.common.spacingAt y = C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc y) := congrArg C.spacing (hsc hy)
  have hlink {x : Site C.size} (hx : x ∈ S.A.outerReadingSet) {i : ℕ} (hi : S.ℓ.toDomainSeq.toDomSeq.sc x = i) : IsLinkBound S.field (C.spacing i) i S.βm x 𝔥 (κ₁ K * S.siteRadius x) := by
    have h := hbd x hx
    rw [hunit hx, hsc hx, hi] at h
    exact h
  -- the radius of a site
  have hR (x : Site C.size) : 0 ≤ S.siteRadius x ∧ S.siteRadius x ≤ S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) := ⟨(mul_nonneg (by positivity) (hr₀ _)).trans (S.siteRadius_mem x).1, (S.siteRadius_mem x).2⟩
  have hR₁ {x : Site C.size} (hx : x ∈ T₁) : S.siteRadius x ≤ 4 * (2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)) := by
    have h₀ := hr₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)
    by_cases hxr : x ∈ S.ξ.region
    · have hxn : x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω S.n := by
        rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_left (le_refl S.n)]
        exact Finset.mem_union_right _ hxr
      have h₁ : S.n - 2 ≤ S.ℓ.toDomainSeq.toDomSeq.sc x := (S.ℓ.toDomainSeq.toDomSeq.mem_iff x (S.n - 2)).1 ((DomainSeq.mem_toDomSeq_Ω S.ℓ.toDomainSeq).2 (hfar x hx hxn))
      have h₂ : (2⁻¹ : ℝ) ^ 2 ≤ 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h₃ := mul_le_mul_of_nonneg_right h₂ h₀
      refine (S.siteRadius_mem x).2.trans ?_
      linarith only [h₃]
    · have h₁ : S.siteRadius x = 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) := by rw [OperationFamily.siteRadius, ite_eq_right hxr]
      have h₂ : 0 ≤ (2⁻¹ : ℝ) ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) := mul_nonneg (by positivity) h₀
      rw [h₁]
      linarith only [h₂]
  -- the number of the layers
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 1 / (2 ^ 22 * A K) := ⟨_, rfl⟩
  have hμA : μ * A K = 1 / 2 ^ 22 := by
    rw [hμ]
    field_simp
  have hμ₀ : 0 < μ := by rw [hμ]; positivity
  have hμ₁ : μ ≤ 1 / 2 ^ 22 := hμA ▸ le_mul_of_one_le_right hμ₀.le (hA₁ K)
  have hLμ : 4 * (C.L * κ₁ K) ≤ μ := by
    rw [hμ, le_div_iff₀ (by positivity)]
    linarith only [hk₂]
  have hLk₀ : 0 ≤ C.L * κ₁ K := mul_nonneg hL₀.le hk₀.le
  -- the bounds at the neighbours of a site
  have hnb {x y : Site C.size} (hx : x ∈ S.A.outerReadingSet) (hy : y ∈ S.A.outerReadingSet) {i : ℕ} (hi : S.ℓ.toDomainSeq.toDomSeq.sc x = i)
      (hd : dist (S.Φ.D₀.toSeqDom.ef (x.cast S.Φ.D₀.size_eq_N0)) (S.Φ.D₀.toSeqDom.ef (y.cast S.Φ.D₀.size_eq_N0)) ≤ C.spacing i) :
      C.spacing i / S.common.spacingAt y * (κ₁ K * S.siteRadius y) ≤ μ * S.Φ.ρ.ρ₀ i ∧ (y ∈ T₁ → C.spacing i / S.common.spacingAt y * (κ₁ K * S.siteRadius y) ≤ μ * (2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₀ i)) := by
    have hN := neighbourRadius_le (C := C) S.A.hL hr₀ hmono hvΦ.growth₀ (n := S.n) (i := i) (S.ℓ.sc_le y) (hnei hx hy hi hd)
    have hq : 0 ≤ C.spacing i / C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc y) := div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le
    rw [hunit hy, mul_left_comm]
    constructor
    · calc κ₁ K * (C.spacing i / C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc y) * S.siteRadius y) ≤ κ₁ K * (C.L * S.Φ.ρ.ρ₀ i) := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hR y).2 hq).trans hN.2) hk₀.le
        _ = C.L * κ₁ K * S.Φ.ρ.ρ₀ i := by ring
        _ ≤ μ * S.Φ.ρ.ρ₀ i := mul_le_mul_of_nonneg_right (by linarith only [hLμ, hLk₀]) (hr₀ i)
    · intro hyT
      have h₁ : C.spacing i / C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc y) * S.siteRadius y ≤ 4 * (C.L * (2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₀ i)) := by
        refine (mul_le_mul_of_nonneg_left (hR₁ hyT) hq).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hN.1 (by norm_num)
      calc κ₁ K * (C.spacing i / C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc y) * S.siteRadius y) ≤ κ₁ K * (4 * (C.L * (2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₀ i))) := mul_le_mul_of_nonneg_left h₁ hk₀.le
        _ = 4 * (C.L * κ₁ K) * (2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₀ i) := by ring
        _ ≤ μ * (2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₀ i) := mul_le_mul_of_nonneg_right hLμ (mul_nonneg (by positivity) (hr₀ i))
  have hself (x : Site C.size) (i : ℕ) : dist (S.Φ.D₀.toSeqDom.ef (x.cast S.Φ.D₀.size_eq_N0)) (S.Φ.D₀.toSeqDom.ef (x.cast S.Φ.D₀.size_eq_N0)) ≤ C.spacing i := by
    rw [dist_self]
    exact (C.spacing_pos i).le
  have hown {x : Site C.size} (hx : x ∈ S.A.outerReadingSet) {i : ℕ} (hi : S.ℓ.toDomainSeq.toDomSeq.sc x = i) : C.spacing i / S.common.spacingAt x * (κ₁ K * S.siteRadius x) = κ₁ K * S.siteRadius x := by
    rw [hunit hx, hi, div_self (C.spacing_pos i).ne', one_mul]
  -- the numbers against the radii
  have hρs₀ (i : ℕ) : S.radii.ρ₀ i = s * S.Φ.ρ.ρ₀ i := by rw [hs]; rfl
  have hρs₁ (i : ℕ) : S.radii.ρ₁ i = s * S.Φ.ρ.ρ₁ i := by rw [hs]; rfl
  have ht₀ (i : ℕ) : (0 : ℝ) ≤ 2⁻¹ ^ (S.n - i) ∧ (2⁻¹ : ℝ) ^ (S.n - i) ≤ 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hμρ {t : ℝ} (ht : 0 ≤ t) (i : ℕ) : 0 ≤ μ * (t * S.Φ.ρ.ρ₀ i) ∧ μ * (t * S.Φ.ρ.ρ₀ i) ≤ 1 / 2 ^ 22 * (t * S.Φ.ρ.ρ₀ i) ∧ μ * (t * S.Φ.ρ.ρ₀ i) ≤ 1 / 2 ^ 22 * (t * S.Φ.ρ.ρ₁ i) := by
    refine ⟨mul_nonneg hμ₀.le (mul_nonneg ht (hr₀ i)), mul_le_mul_of_nonneg_right hμ₁ (mul_nonneg ht (hr₀ i)), ?_⟩
    calc μ * (t * S.Φ.ρ.ρ₀ i) ≤ μ * (t * (A K * S.Φ.ρ.ρ₁ i)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrA i) ht) hμ₀.le
      _ = μ * A K * (t * S.Φ.ρ.ρ₁ i) := by ring
      _ = 1 / 2 ^ 22 * (t * S.Φ.ρ.ρ₁ i) := by rw [hμA]
  have hsmall {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) {i : ℕ} (hi : i ≤ S.n) : μ * (t * S.Φ.ρ.ρ₀ i) ≤ 1 / 2 ^ 22 := by
    have h₁ : t * S.Φ.ρ.ρ₀ i ≤ 1 := (mul_le_of_le_one_left (hr₀ i) ht₁).trans (hr₀₁ i hi)
    linarith only [(hμρ ht i).2.1, h₁]
  have hres (i : ℕ) (x : ℝ) : zoneReserve S.radii S.n i * (s * x) = 1 / 256 * (2⁻¹ ^ (S.n - i) * x) ∧ (1 - 1 / 2) * S.radii.room * 2⁻¹ ^ (S.n - i) * (s * x) = 1 / 128 * (2⁻¹ ^ (S.n - i) * x) := by
    constructor
    · rw [zoneReserve, show S.radii.room * 2⁻¹ ^ (S.n - i) / 4 * (s * x) = s * S.radii.room * (2⁻¹ ^ (S.n - i) * x) / 4 by ring, hsr]
      ring
    · rw [show (1 - 1 / 2) * S.radii.room * 2⁻¹ ^ (S.n - i) * (s * x) = s * S.radii.room * (2⁻¹ ^ (S.n - i) * x) / 2 by ring, hsr]
      ring
  have hwρ₀ (i : ℕ) : 0 ≤ 2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₀ i := mul_nonneg (ht₀ i).1 (hr₀ i)
  have hwρ₁ (i : ℕ) : 0 ≤ 2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₁ i := mul_nonneg (ht₀ i).1 (hr₁ i)
  -- near the old region
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = κ₁ K * A K * S.Φ.ρ.ρ₁ S.old := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M := by rw [hM]; exact mul_nonneg (mul_nonneg hk₀.le hA₀.le) (hr₁ _)
  have hMg : 2 ^ 16 * M ≤ κg K * S.Φ.ρ.ρ₁ S.old := by
    rw [hM, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk₃ (hr₁ _)
  have hg₂ : κg K * S.Φ.ρ.ρ₁ S.old ≤ 1 := hgr₁ S.old hold
  have hgq : S.small (κg K) = s * (κg K * S.Φ.ρ.ρ₁ S.old) := by
    change κg K * S.radii.ρ₁ S.old = _
    rw [hρs₁]
    ring
  have hgo : 0 ≤ κg K * S.Φ.ρ.ρ₁ S.old := mul_nonneg hkg.le (hr₁ _)
  have hr₂ : 1 / 2 * (κg K * S.Φ.ρ.ρ₁ S.old) ≤ S.small (κg K) ∧ S.small (κg K) ≤ 1 := by
    rw [hgq]
    exact ⟨mul_le_mul_of_nonneg_right hs₁.1.le hgo, (mul_le_of_le_one_left hgo hs₁.2).trans hg₂⟩
  have hro : 0 ≤ S.radii.ρ₁ S.old := by rw [hρs₁]; exact mul_nonneg (by linarith only [hs₁.1]) (hr₁ _)
  have hq₂ : 2 * S.small (κg K) ≤ S.small (κ K) := by
    change 2 * (κg K * S.radii.ρ₁ S.old) ≤ κ K * S.radii.ρ₁ S.old
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hκg K).2 hro
  have hT'o {x : Site C.size} (hx : x ∈ T') : S.common.toDomSeq.sc x = S.old ∧ S.ℓ.toDomainSeq.toDomSeq.sc x = S.old ∧ κ₁ K * S.siteRadius x ≤ M := by
    have h₁ : S.common.toDomSeq.sc x = S.old := by
      have h := (hne x hx).2.1
      rw [← hD₁] at h
      exact h
    have h₂ : S.ℓ.toDomainSeq.toDomSeq.sc x = S.old := (hsc (hT' hx)).symm.trans h₁
    refine ⟨h₁, h₂, ?_⟩
    rw [hM, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h₂ ▸ (hR x).2).trans (hrA S.old)) hk₀.le
  have hUf : S.field = S.centre.base.toConfig := by
    change S.p.U.cast S.Φ.D₀.size_eq_N0.symm = _
    rw [S.hpU]
    funext μ x
    rw [Config.cast_apply_eq, Config.cast_apply_eq, Site.cast_cast_symm]
  refine ⟨g, 𝔥, fun x ↦ κ₁ K * S.siteRadius x, fun i ↦ μ * (2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₀ i), fun i ↦ μ * (2⁻¹ ^ (S.n - i) * S.Φ.ρ.ρ₀ i), fun i ↦ μ * (1 * S.Φ.ρ.ρ₀ i), fun i ↦ μ * (1 * S.Φ.ρ.ρ₀ i), M, M,
    ⟨hUf ▸ S.centre.base.isGField_toConfig, S.link.field.isGField_toConfig, hg₁, h𝔥, heq, fun x hx ↦ (hbd x hx).1 x (by rw [d1_self]; exact Nat.zero_le _)⟩, ⟨⟨⟨by norm_num, by norm_num⟩, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩,
    fun x hx i hi ↦ ⟨((hsc hx).trans (hlay hi)).ge, fun y hy hd ↦ ?_⟩, fun x hx i hi ↦ ⟨(hlink (hT₁ hx) (hlay hi)).mono ?_, fun y hy hd ↦ (hnb (hT₁ hx) (hT₁ hy) (hlay hi) hd).2 hy⟩, fun x hx i hi ↦ ⟨(hlink (hT₂ hx) (hlay hi)).mono ?_, fun y hy hd ↦ ?_⟩,
    fun x hx ↦ ⟨(hT'o hx).1.ge, (hlink (hT' hx) (hT'o hx).2.1).mono (hT'o hx).2.2, fun y hy _ ↦ (hown (hT' hy) (hT'o hy).2.1).trans_le (hT'o hy).2.2⟩, ⟨by linarith only [hMg, hg₂], ⟨hM₀, by linarith only [hMg, hg₂]⟩, by linarith only [hMg, hr₂.1, hq₂, hM₀], ?_⟩, fun x hx ↦ ?_, fun y hy x hx o ho hxo ↦ ?_⟩
  · have h := hsmall (ht₀ i).1 (ht₀ i).2 hi
    have h₂ := (hμρ (ht₀ i).1 i).1
    exact ⟨⟨h₂, h.trans (by norm_num)⟩, h₂, h.trans_lt (by norm_num)⟩
  · rw [hρs₀, (hres i _).1, (hres i _).2]
    linarith only [(hμρ (ht₀ i).1 i).2.1, hwρ₀ i]
  · rw [hρs₁, (hres i _).1, (hres i _).2]
    linarith only [(hμρ (ht₀ i).1 i).2.2, hwρ₁ i]
  · rw [hρs₁, (hres i _).1, (hres i _).2]
    linarith only [(hμρ (ht₀ i).1 i).2.2, hwρ₁ i]
  · have h := hsmall zero_le_one le_rfl hi
    have h₂ := (hμρ zero_le_one i).1
    exact ⟨⟨h₂, h.trans (by norm_num)⟩, h₂, h.trans_lt (by norm_num)⟩
  · rw [hρs₀]
    linarith only [(hμρ zero_le_one i).2.1, mul_le_mul_of_nonneg_right hs₁.1.le (hr₀ i), hr₀ i]
  · rw [hρs₁]
    linarith only [(hμρ zero_le_one i).2.2, mul_le_mul_of_nonneg_right hs₁.1.le (hr₁ i), hr₁ i]
  · rw [hρs₁]
    linarith only [(hμρ zero_le_one i).2.2, mul_le_mul_of_nonneg_right hs₁.1.le (hr₁ i), hr₁ i]
  · have h₁ := (hnb hx hy (hlay hi) hd).1
    have h₂ := hsmall zero_le_one le_rfl hi.le
    rw [one_mul] at h₂
    exact h₁.trans (h₂.trans (by norm_num))
  · exact (hown (hT₁ hx) (hlay hi)).symm.trans_le ((hnb (hT₁ hx) (hT₁ hx) (hlay hi) (hself x i)).2 hx)
  · simp only [one_mul]
    exact (hown (hT₂ hx) (hlay hi)).symm.trans_le (hnb (hT₂ hx) (hT₂ hx) (hlay hi) (hself x i)).1
  · simp only [one_mul]
    exact (hnb (hT₂ hx) (hT₂ hy) (hlay hi) hd).1
  · have h : 600 * M * (1 + 20 * S.small (κg K)) ≤ 600 * M * 21 := mul_le_mul_of_nonneg_left (by linarith only [hr₂.2]) (by positivity)
    linarith only [h, hMg, hr₂.1, hq₂, hM₀]
  · obtain ⟨b, hb, hgb, hb₁, -, hb₃, -⟩ := hgk x hx
    refine ⟨b, hb, ?_, hgb⟩
    split_ifs with hxT
    · exact (hb₃ (hne x hxT).1 (hT'o hxT).1).trans (mul_le_mul_of_nonneg_right hkκ hro)
    · exact hb₁.trans hkκ
  · -- the anchors
    have hxr : x ∉ S.ξ.region := S.anchor_notMem_region hx ho hxo
    obtain ⟨b, hb, hgb, -, hb₂, -, -⟩ := hgk x hx
    have key (V : S.PointValues) (hV : L.toSecondLink.IsPoint V) (hVs : V.HasSource) : AnchorBound (V.k₂ x)⁻¹ (κ₂ K * S.siteRoom x) := by
      have h : AnchorBound ((V.k₂ x)⁻¹ * V.argGauge x) (κ₂ K * S.siteRoom x) := hgau L.toSecondLink V hV hVs B₃ cuni ccol cax crc x hx hxr
      have e : V.argGauge x = 1 := S.blockChainTransport_anchor V.args.config ho hxo
      rwa [e, mul_one] at h
    have h₁ : AnchorBound (L.k₂ (y * Complex.I) x)⁻¹ (κ₂ K * S.siteRoom x) := key (L.toSecondLink.member (y * Complex.I)) (L.toSecondLink.isPoint_member hy) ((hsou L.toSecondLink).1 y hy)
    have h₂ : AnchorBound (L.kc₂ x)⁻¹ (κ₂ K * S.siteRoom x) := key L.toSecondLink.centreValues (hpt hcomp L.toSecondLink) (hsou L.toSecondLink).2
    obtain ⟨hρ₀, hρ₁⟩ : 0 < S.siteRoom x ∧ S.siteRoom x ≤ 1 := siteRoom_pos (S := S) (x := x) (hroom x)
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = κ₂ K * S.siteRoom x := ⟨_, rfl⟩
    have hκ₂₁ : κ₂ K ≤ 1 / 8 ∧ 8 * κ₂ K ≤ κr K := by
      rw [hκ₂]
      exact ⟨by linarith only [min_le_right (κr K) 1], by linarith only [min_le_left (κr K) 1]⟩
    have hε₀ : 0 ≤ ε := by rw [hε]; exact mul_nonneg (hκ₂₀ K).le hρ₀.le
    have hε₁ : ε ≤ 1 / 8 := by rw [hε]; exact (mul_le_of_le_one_right (hκ₂₀ K).le hρ₁).trans hκ₂₁.1
    have hε₂ : 8 * ε ≤ κr K * S.siteRoom x := by
      rw [hε, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hκ₂₁.2 hρ₀.le
    have hbε : ‖(b : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε / 2 := by
      refine hb₂.trans ?_
      have h := mul_le_mul_of_nonneg_right hk₁ hρ₀.le
      rw [hε]
      linarith only [h]
    have h₃ : AnchorBound b ε := ⟨hbε.trans (by linarith only [hε₀]), (Units.norm_inv_sub_one_le_two_mul b hbε (by linarith only [hε₁])).trans_eq (by ring)⟩
    rw [← hε] at h₁ h₂
    have h₄ : AnchorBound (b * (L.kc₂ x * (L.k₂ (y * Complex.I) x)⁻¹)) ((1 + ε) * (1 + ((1 + ε) * (1 + ε) - 1)) - 1) := h₃.mul ((inv_inv (L.kc₂ x) ▸ h₂.inv).mul h₁)
    rw [hgb, mul_assoc]
    refine h₄.mono (le_trans ?_ hε₂)
    have h₅ : ε * ε ≤ 1 / 8 * ε := mul_le_mul_of_nonneg_right hε₁ hε₀
    have h₆ : ε * (ε * ε) ≤ 1 / 8 * (ε * ε) := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg hε₀ hε₀)
    have e : (1 + ε) * (1 + ((1 + ε) * (1 + ε) - 1)) - 1 = 3 * ε + 3 * (ε * ε) + ε * (ε * ε) := by ring
    rw [e]
    linarith only [h₅, h₆, hε₀]

end CoreLean.WilsonLoop

end
