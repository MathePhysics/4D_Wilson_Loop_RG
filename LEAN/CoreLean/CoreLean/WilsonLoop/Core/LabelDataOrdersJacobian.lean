module

public import CoreLean.WilsonLoop.Core.BoundaryTransport
public import CoreLean.WilsonLoop.Core.LabelDataComplexFamily
public import CoreLean.WilsonLoop.Core.LogNormalisation

/-!
# The Jacobian of a stage at a complex pair — Core `cor:label-data-orders`(iii)

## Main statements

* `IsCoordinateSetting.log_fluctJacobian_eq` expresses the logarithm of the real Jacobian as
  the sum of the logarithms of the Haar densities minus the sum of the log determinants.
* `IsCoordinateSetting.log_fluctJacobian_eq_logFluctJacobianAt` identifies the real logarithm
  with the branch given by the trace series at the reconstructed field.
* `Label.IsSmallOld.norm_pairJacobianTerm_sub_le` bounds the change of one such series.
* `Label.IsSmallOld.norm_logFluctJacobianAt_sub_le` bounds the change at a stage.

## Implementation notes

In the notation of `eq:label-data`, the data at the real centre come from `realStageStep`.
`Label.IsSmallOld.log_fluctJacobian_eq_realStageStep` applies the branch identity to this step.
The stage density includes the scale factor from changing variables to `P_j = g_j B_j`.
Here we take the logarithm of the remaining factor `fluctJacobian`. At fixed `P_j` the
Haar densities are constant. The map `q_c` reads only the two blocks at the ends of `c`.
On their internal bonds the data are a direct move of the real data, including on the fixed
bonds. The gauge transformation of the minimiser is not needed for the data.

## References

* Core, `lem:holomorphic-estimates`(iii), `eq:central-change`, `lem:unit-maps`,
  `lem:jacobian-factor`, `eq:stage-jacobian`, `lem:label-data-complex`,
  `cor:label-data-orders`(iii), `def:left-behind`(K6).
-/

@[expose] public section

open Finset Metric Module
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {L k : ℕ} [NeZero (L * k)]
  {r : ℝ} {S : CoordinateSets L k} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The branch of the logarithm of `𝒥` for fixed real coordinates `B` and reconstructed
data `U` (Core `def:left-behind`(K6)). The sign is positive on `𝗓_c = -tr log (I + E_c)`. -/
def logFluctJacobianAt [CompactSpace G.carrier] (hG : G.LieInput) (r : ℝ)
    (S : CoordinateSets L k)
    (B : S.starBonds → LieSpace hG) (U : Config N (L * k)) : ℂ :=
  ((∑ s, Real.log (haarDensity hG (B s))) +
    3 * finrank ℝ (LieSpace hG) * #S.coarse * Real.log L : ℝ) +
    ∑ c ∈ S.coarse, jacobianTerm hG r L U c

namespace IsCoordinateSetting

variable [CompactSpace G.carrier] {V F : GField G (L * k)} {a₈ : ℝ}
  {B : S.starBonds → LieSpace hG}

/-- **The logarithm of the stage Jacobian** (Core `cor:label-data-orders`(iii)). The
determinants are at the reconstructed field, by the cancellation of the central Haar
densities in `eq:central-change`. The absolute value in the change of variables disappears
under `Real.log`. -/
theorem log_fluctJacobian_eq
    (hr : G.IsLogRadius r) (hL : Odd L) (hk : 3 ≤ k)
    (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    (ha : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    Real.log (fluctJacobian hG r L S V.toConfig B) =
      (∑ s, Real.log (haarDensity hG (B s))) -
        ∑ c ∈ S.coarse, Real.log (LinearMap.det (unitQcLie hG r L
          (GField.glue S.fine (fluctCoord hG r L S V B) F).toConfig c)) := by
  have hσ (s : S.starBonds) : haarDensity hG (B s) ≠ 0 :=
    (haarDensity_pos ((mem_chartBall hG).2 ((norm_val_le_norm_lieForm _ s).trans_lt
      (hB.trans_lt (lt_log_two_of_mul_le_unitFixedRadius hr.pos hL.pos ha))))).ne'
  let U := (GField.glue S.fine (fluctCoord hG r L S V B) F).toConfig
  have hdet (c) (hc : c ∈ S.coarse) : |LinearMap.det (unitQcLie hG r L U c)| ≠ 0 :=
    abs_ne_zero.2 (IsRealNearTrivial.det_unitQcLie_ne_zero hG hr hL (by omega)
      (hS.isRealNearTrivial_glue_fluctCoord hr hL (by omega) ha hB c hc) le_rfl)
  rw [hS.fluctJacobian_eq_div hr hL hk ha hB, prod_coe_sort S.coarse
    (fun c ↦ |LinearMap.det (unitQcLie hG r L U c)|),
    Real.log_div (prod_ne_zero_iff.2 fun s _ ↦ hσ s) (prod_ne_zero_iff.2 hdet),
    Real.log_prod (fun s _ ↦ hσ s), Real.log_prod hdet]
  simp only [Real.log_abs, U]

/-- At real fields the series branch of `lem:jacobian-factor` gives the logarithm of
the actual factor `𝒥(W, P)` in `eq:stage-jacobian` (Core `def:left-behind`(K6)). -/
theorem log_fluctJacobian_eq_logFluctJacobianAt
    (hr : G.IsLogRadius r) (hL : Odd L) (hk : 3 ≤ k)
    (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    (ha : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    (Real.log (fluctJacobian hG r L S V.toConfig B) : ℂ) =
      logFluctJacobianAt hG r S B (GField.glue S.fine (fluctCoord hG r L S V B) F).toConfig := by
  let U := (GField.glue S.fine (fluctCoord hG r L S V B) F).toConfig
  have hnear := hS.isRealNearTrivial_glue_fluctCoord hr hL (by omega) ha hB
  have hdet (c) (hc : c ∈ S.coarse) : LinearMap.det (unitQcLie hG r L U c) ≠ 0 :=
    (hnear c hc).det_unitQcLie_ne_zero hG hr hL (by omega) le_rfl
  have hc := log_centralFactor_eq hG hL.pos.ne' hdet
  rw [centralFactor, Real.log_prod (fun c h ↦ inv_ne_zero (abs_ne_zero.2 (hdet c h)))] at hc
  simp only [Real.log_inv, Real.log_abs, sum_neg_distrib] at hc
  rw [hS.log_fluctJacobian_eq hr hL hk ha hB, sub_eq_add_neg, hc, ← add_assoc,
    Complex.ofReal_add, Complex.ofReal_sum, logFluctJacobianAt]
  exact congrArg (_ + ·) (sum_congr rfl fun c h ↦
    ((hnear c h).jacobianTerm_eq_realJacobianTerm hG hr hL (by omega) le_rfl).symm)

end IsCoordinateSetting

open scoped Classical in
/-- **Core `lem:jacobian-factor`(iii) along a local family of moves.** The hypotheses
only concern the bonds of the two blocks of `c`. Taking a logarithm there makes the
moving exponent analytic, even though `IsMoveOn` gives it separately at each point. -/
theorem IsRealNearTrivial.differentiableOn_jacobianTerm_of_isMoveOn
    (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hk : 2 ≤ k)
    {c : Fin 4 × Site k} {V : Config N (L * k)}
    (hV : IsRealNearTrivial L G V c (unitNearRadius r L))
    {s : Set E} {U : E → Config N (L * k)} {b : ℝ}
    (hb : b + unitNearRadius r L < jacobianHoloRadius r L)
    (hmv : ∀ p ∈ s, G.IsMoveOn (Form1.bondsIn (blockPair L c.1 c.2)).toFinset V b (U p))
    (han : ∀ p ∈ s, ∀ d ∈ Form1.bondsIn (blockPair L c.1 c.2),
      AnalyticAt ℂ (fun q ↦ (U q d.1 d.2 : Mat)) p) :
    DifferentiableOn ℂ (fun p ↦ jacobianTerm hG r L (U p) c) s := by
  classical
  let T := Form1.bondsIn (blockPair L c.1 c.2)
  let X (p : E) : Form1 N (L * k) := fun σ x ↦
    if (σ, x) ∈ T then (-Complex.I) • LogM ((U p σ x * (V σ x)⁻¹).val) else 0
  have hsmall : b < 1 / 10 := by
    have h₀ : 0 ≤ unitNearRadius r L := by unfold unitNearRadius; positivity
    linarith [hb.trans_le jacobianHoloRadius_le_one_div_ten]
  have hx (p) (hp : p ∈ s) (d) (hd : d ∈ T) :
      X p d.1 d.2 ∈ G.lieC ∧ ‖X p d.1 d.2‖ ≤ b ∧ U p d.1 d.2 = moveC V (X p) d.1 d.2 := by
    obtain ⟨Y, hY, hn, he⟩ := hmv p hp d (Set.mem_toFinset.2 hd)
    have heq : X p d.1 d.2 = Y := by
      rw [show X p d.1 d.2 = _ from ite_eq_left hd, he, mul_inv_cancel_right,
        neg_I_smul_LogM_expU (by linarith [Real.log_two_gt_d9])]
    rw [moveC, heq]
    exact ⟨hY, hn, he⟩
  have ha : DifferentiableOn ℂ X s := by
    intro p hp
    suffices AnalyticAt ℂ X p from this.differentiableAt.differentiableWithinAt
    refine analyticAt_pi_iff.2 fun σ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
    by_cases hd : (σ, x) ∈ T
    · have hn : ‖(U p σ x * (V σ x)⁻¹).val - 1‖ < 1 :=
        ((hmv p hp).norm_mul_inv_sub_one_le (by linarith)
          (Set.mem_toFinset.2 hd)).trans_lt (by linarith)
      simp only [ite_eq_left hd, Units.val_mul] at hn ⊢
      exact ((analyticOnNhd_LogM _ hn).comp_of_eq
        ((han p hp (σ, x) hd).fun_mul analyticAt_const) rfl).fun_const_smul
    · simp only [ite_eq_right hd]
      exact analyticAt_const
  obtain ⟨u, A, h, hA⟩ := hV
  refine (h.differentiableOn_jacobianTerm_moveC hG hr hL hk
    (hA.mono_right fun _ ↦ G.lie_subset_lieC) ha ?_ ?_).congr fun p hp ↦ ?_
  · exact fun p hp σ x hs ht ↦ (hx p hp (σ, x) ⟨hs, ht⟩).1
  · intro p hp
    have hn : blockNorm L c (X p) ≤ max b 0 :=
      (Form1.supNormOn_le_iff (le_max_right _ _)).2 fun d hd ↦
        (hx p hp d hd).2.1.trans (le_max_left _ _)
    rw [← lt_sub_iff_add_lt]
    exact hn.trans_lt (max_lt (lt_sub_iff_add_lt.2 hb)
      (sub_pos.2 (unitNearRadius_lt_jacobianHoloRadius hr.pos hL.pos)))
  · exact jacobianTerm_congr_config hG hL hk fun σ x hs ht ↦ (hx p hp (σ, x) ⟨hs, ht⟩).2.2

namespace Label.IsSmallOld

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
  {m : ℕ} {A : Label.StageForms N C n P} {W : E → ComplexData N C.toScales}
  {R ρ b B₆ Cgm : ℝ}

omit [NeZero N] in
/-- **Core `def:left-behind`(K6) at real data.** The field at which to evaluate the
logarithm of `𝒥` is the output of the stage, including the unchanged bonds. Here
`V` supplies the data of stage `m + 1` and `B` denotes the scaled coordinate `g_j B_j`. -/
theorem log_fluctJacobian_eq_realStageStep
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (hm : P.oldOrder n + m < n) {V : Data G C.toScales}
    {B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG}
    (hS : IsCoordinateSetting G 𝔫.cubeTest.r (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm)
      ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)).toConfig
      ((hX.localReferenceField hL 𝔫 m hm V).cast (ℓ.cellNum_eq_of_lt hm)).toConfig)
    {a₈ : ℝ} (ha : (2 + 4 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * a₈ ≤
      unitFixedRadius 𝔫.cubeTest.r C.L) (hB : ‖lieForm 𝔫.cubeTest.hG _ B‖ ≤ a₈) :
    (Real.log (fluctJacobian 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _
      ((hX.localReferenceField hL 𝔫 m hm V).cast (ℓ.cellNum_eq_of_lt hm)).toConfig B) : ℂ) =
      logFluctJacobianAt 𝔫.cubeTest.hG 𝔫.cubeTest.r _ B
        (((hX.realStageStep hL 𝔫 m hm B V).toComplex (P.oldOrder n + m)).cast
          (ℓ.cellNum_eq_of_lt hm)) := by
  rw [realStageStep, Data.toComplex, ← GField.toConfig_cast, cast_stageFieldData_self]
  exact hS.log_fluctJacobian_eq_logFluctJacobianAt 𝔫.cubeTest.hr C.odd_L
    (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)) ha hB

omit [NeZero N] [CompactSpace G.carrier] in
/-- Both blocks of `c ∈ 𝖼(D_j)` read layer data at stage `m`, including the fixed bonds
(Core `lem:stage-coordinates`(i), `cor:label-data-orders`(iii)). -/
theorem mem_layerBonds_of_mem_stageBlockPair (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {hm : P.oldOrder n + m < n}
    {c : Fin 4 × Site (C.cellNum (P.oldOrder n + m + 1))}
    (hc : c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm)
    {d : Fin 4 × Site (C.L * C.cellNum (P.oldOrder n + m + 1))}
    (hd : d ∈ Form1.bondsIn (blockPair C.L c.1 c.2)) :
    (d.1, d.2.cast (ℓ.cellNum_eq_of_lt hm).symm) ∈
      (hX.stageLocalSeq hL 𝔫 m).layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le := by
  have hj := hm.trans_le ℓ.ord_le
  have hc' := (hX.isPartOfStep_stageLocalSeq hL 𝔫 hm).coarse_subset_coarse hc
  have hx := C.centre_natCast_val_mem_bondCells hj hd.1
  rw [← Site.cast_eq_natCast_val (ℓ.cellNum_eq_of_lt hm).symm] at hx
  have hmem := (hX.stageLocalSeq hL 𝔫 (m + 1)).bondCells_subset_Ω_pred_of_mem_bondsMeeting
    𝔫.two_mul_L_le_mul_pow_eMc hj hc' hx
  rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff]
  constructor
  · refine Scales.mem_bondsMeeting.2 (.inl ?_)
    simp only [Nat.succ_sub_one, stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω,
      stageΩ_succ_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _))] at hmem ⊢
    exact hmem
  · have hout := Scales.mem_bondsWithin_compl.1 (Scales.unitBond_symm_mem_bondsWithin_of_blockPair
      (ℓ.toDomainSeq.isUnion_cells hj).compl
      (Scales.mem_bondsWithin_compl.2 (mem_stageCoarseBonds.1 hc).2) hd.1 hd.2)
    intro h
    refine hout (Scales.bondsMeeting_mono ?_ h)
    exact (DomainSeq.localisedSeq_Ω_subset _).trans (by
      rw [stageSeq_Ω, stageΩ_of_gt (Nat.lt_succ_self _)]
      exact subset_rfl)

variable (hm : P.oldOrder n + m < n)
    (hb : b + unitNearRadius 𝔫.cubeTest.r C.L < jacobianHoloRadius 𝔫.cubeTest.r C.L)
    (hZ : ∀ c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm,
      IsRealNearTrivial C.L G (((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex
        (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) c (unitNearRadius 𝔫.cubeTest.r C.L))
    (hmv : ∀ p ∈ ball 0 R, hX.IsMovedStage hL 𝔫 Z (W p) A B₆ Cgm m b)
    (han : ∀ p ∈ ball 0 R, ∀ d ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le, AnalyticAt ℂ (fun q ↦
        (hX.pairLabelData hL 𝔫 Z (W q) A m (P.oldOrder n + m) d.1 d.2 :
          Matrix (Fin N) (Fin N) ℂ)) p)

include hb hZ hmv han

/-- **Holomorphy of one `𝗓_c` on the outer ball** (Core `cor:label-data-orders`(iii)).
At the real centre the plaquettes of `lem:label-data-real`(ii) give `IsRealNearTrivial` by
`prop:unit-linearising`(iv) (`exists_isNearTrivialWith_of_plaqBoundHS`). The gap between the
radii in `hb` is independent of the stage. The family hypotheses are supplied by
`HasSupportMovedMinimiser.exists_labelData_complex_analytic` for fixed component fields. -/
theorem differentiableOn_pairJacobianTerm
    {c : Fin 4 × Site (C.cellNum (P.oldOrder n + m + 1))}
    (hc : c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm) :
    DifferentiableOn ℂ (fun p ↦ jacobianTerm 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L
      ((hX.pairLabelData hL 𝔫 Z (W p) A m (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) c)
      (ball 0 R) := by
  classical
  have hj := hm.trans_le ℓ.ord_le
  refine (hZ c hc).differentiableOn_jacobianTerm_of_isMoveOn 𝔫.cubeTest.hG 𝔫.cubeTest.hr
    C.odd_L (le_trans (by decide : 2 ≤ 3) (C.three_le_cellNum_succ hj)) hb ?_ ?_
  · intro p hp d hd
    have hl := hX.mem_layerBonds_of_mem_stageBlockPair hL 𝔫 hc (Set.mem_toFinset.1 hd)
    simp only [Config.cast_apply_eq]
    exact (hmv p hp).isMoveOn _ hj.le _ hl
  · intro p hp d hd
    simp only [Config.cast_apply_eq]
    exact han p hp _ (hX.mem_layerBonds_of_mem_stageBlockPair hL 𝔫 hc hd)

/-- The logarithm in `def:left-behind`(K6) is holomorphic on the outer ball for
fixed real coordinates (Core `cor:label-data-orders`(iii)). -/
theorem differentiableOn_logFluctJacobianAt
    (B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG) :
    DifferentiableOn ℂ (fun p ↦ logFluctJacobianAt 𝔫.cubeTest.hG 𝔫.cubeTest.r _ B
      ((hX.pairLabelData hL 𝔫 Z (W p) A m (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))
      (ball 0 R) := by
  unfold logFluctJacobianAt
  exact DifferentiableOn.const_add _ (DifferentiableOn.fun_sum fun c hc ↦
    differentiableOn_pairJacobianTerm hm hb hZ hmv han hc)

variable (hR : 0 < R) {u : E} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ R / 4)

include hR hu hρ

/-- **Core `cor:label-data-orders`(iii), one central bond.** Apply
`lem:holomorphic-estimates`(iii) to the term of `lem:jacobian-factor`(ii). -/
theorem norm_pairJacobianTerm_sub_le
    {c : Fin 4 × Site (C.cellNum (P.oldOrder n + m + 1))}
    (hc : c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm) :
    ‖jacobianTerm 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L
        ((hX.pairLabelData hL 𝔫 Z (W u) A m (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) c -
      jacobianTerm 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L
        ((hX.pairLabelData hL 𝔫 Z (W 0) A m (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) c‖ ≤
      (16 / 3) * finrank ℝ (LieSpace 𝔫.cubeTest.hG) * ρ / R := by
  have hd := differentiableOn_pairJacobianTerm hm hb hZ hmv han hc
  have hu' : u ∈ ball 0 R := mem_ball_zero_iff.2 (by linarith)
  have h := Complex.norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le hd hR
    (fun _ _ ↦ norm_jacobianTerm_le _) (ball_subset_closedBall hu') (norm_jacobianTerm_le _)
  rw [sub_zero, div_mul_eq_mul_div] at h
  refine h.trans (div_le_div_of_nonneg_right (mul_le_mul ?_ hu (norm_nonneg _) (by positivity))
    hR.le)
  linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ (LieSpace 𝔫.cubeTest.hG))]

/-- **Core `cor:label-data-orders`(iii), the sum over `𝖼(D_j)` at a stage.** -/
theorem norm_sum_pairJacobianTerm_sub_le :
    ‖(∑ c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm,
        jacobianTerm 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L
          ((hX.pairLabelData hL 𝔫 Z (W u) A m (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) c) -
      ∑ c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm,
        jacobianTerm 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L
          ((hX.pairLabelData hL 𝔫 Z (W 0) A m (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) c‖ ≤
      #(ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm) *
        ((16 / 3) * finrank ℝ (LieSpace 𝔫.cubeTest.hG) * ρ / R) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (fun _ hc ↦
    norm_pairJacobianTerm_sub_le hm hb hZ hmv han hR hu hρ hc)).trans ?_
  rw [sum_const, nsmul_eq_mul]

/-- **The change of the logarithm of the Jacobian of one stage**
(Core `cor:label-data-orders`(iii), `def:left-behind`(K6)). Take `B = g_j B_j`, so that
`A m hm = lieForm 𝔫.cubeTest.hG _ B` in the application. The constant part cancels for any
fixed real coordinates. -/
theorem norm_logFluctJacobianAt_sub_le
    (B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG) :
    ‖logFluctJacobianAt 𝔫.cubeTest.hG 𝔫.cubeTest.r _ B
        ((hX.pairLabelData hL 𝔫 Z (W u) A m (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) -
      logFluctJacobianAt 𝔫.cubeTest.hG 𝔫.cubeTest.r _ B
        ((hX.pairLabelData hL 𝔫 Z (W 0) A m (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))‖ ≤
      #(ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm) *
        ((16 / 3) * finrank ℝ (LieSpace 𝔫.cubeTest.hG) * ρ / R) := by
  rw [logFluctJacobianAt, logFluctJacobianAt, add_sub_add_left_eq_sub]
  exact norm_sum_pairJacobianTerm_sub_le hm hb hZ hmv han hR hu hρ

end Label.IsSmallOld

end CoreLean.WilsonLoop
