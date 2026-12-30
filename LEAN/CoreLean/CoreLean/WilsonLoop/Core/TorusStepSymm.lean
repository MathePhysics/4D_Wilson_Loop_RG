module

public import CoreLean.WilsonLoop.Core.AxialMinimiserSymm
public import CoreLean.WilsonLoop.Core.StepFunctional
public import CoreLean.WilsonLoop.Core.TorusOldActionAnalytic
public import CoreLean.WilsonLoop.Core.FluctIntegralSymm
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance

/-!
# The step functional of the torus under the symmetries of the lattice

Core (`BALABAN_CORE.tex`), the proof of `prop:polarisation`(ii), with `lem:average`(iv), `lem:group-mean`(iv), `thm:minimiser`(i), (ii), `eq:step-torus-identity`,
`def:old-terms`: a symmetry `h` of `T^{(n+1)}` acts on `T^{(j)}`, `j ≤ n + 1`, and on the fine lattice.  In the axial gauge the minimal configuration is unique, so that
`U_p(hW) = ĥU_p(W)` (`torusBackground_pullback`).  Hence the reference field, the form, the moved field, the gauge fixing function, and the exponent of a step are
covariant, and the step functional is invariant (`torusStepFunctional_pullback`), if the old action is.  By induction on the steps the old action is invariant
(`torusOldAction_pullback`), and so is the step functional of a level (`torusLevelFunctional_pullback`).

The conditions at the data of a step under which the coordinates of the fluctuation are covariant are collected in `IsSymmStepData`: a setting of the coordinates, the
loops of the averages in the ball, the transports of the form and of the moved fields in the domain of the mean, and small fluctuations.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup CubeGrid

variable {N : ℕ}

/-! ### The gauge fixing function -/

/-- **The gauge fixing function on the whole lattice is invariant**, where the transports of the field and of its image are in the domain of the mean. -/
theorem TransportRule.gaugeFixingFunction_pullback {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k) {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (h : LatticeSymm (S.cellNum (n + 1))) {V : GField G (S.cellNum n)}
    (hV : ∀ z, S.MeanDomain hn (min (meanRadiusOf r) (1 / 4096)) V.toConfig z)
    (hV' : ∀ z, S.MeanDomain hn (min (meanRadiusOf r) (1 / 4096)) ((S.symmAt n.le_succ hn h).pullback V).toConfig z) :
    (TransportRule.mean S hr hG).gaugeFixingFunction n hn univ ((S.symmAt n.le_succ hn h).pullback V) =
      (TransportRule.mean S hr hG).gaugeFixingFunction n hn univ V := by
  have ht : ∀ z, (TransportRule.mean S hr hG).transport n hn ((S.symmAt n.le_succ hn h).pullback V) z =
      (TransportRule.mean S hr hG).transport n hn V ((S.symmAt n.le_succ hn h).site z) := fun z =>
    TransportRule.mean_transport_pullback hr hG hn h ((min_le_right _ _).trans_lt (by norm_num)) (min_le_left _ _) (fun w _ => hV w) ((hV' z).mono (min_le_left _ _))
  have hs : ∀ z, z ∈ S.offCentrePoints n hn univ ↔ (S.symmAt n.le_succ hn h).siteEquiv z ∈ S.offCentrePoints n hn univ := fun z => by
    have h3 : S.blockCentre n hn ((S.symmAt n.le_succ hn h).siteEquiv z) = (S.symmAt n.le_succ hn h).siteEquiv (S.blockCentre n hn z) :=
      Scales.blockCentre_symmAt_site hn h z
    have h4 : ∀ w, w ∈ S.offCentrePoints n hn univ ↔ S.blockCentre n hn w ≠ w := fun w => by simp only [Scales.offCentrePoints, mem_filter, mem_univ, true_and]
    rw [h4, h4, h3, (S.symmAt n.le_succ hn h).siteEquiv.injective.ne_iff]
  exact Finset.sum_equiv (S.symmAt n.le_succ hn h).siteEquiv hs fun z _ =>
    congrArg (fun U : G.carrier => 1 - (ntr ((U : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)).re) (ht z)

/-! ### The minimal configurations and the reference field -/

theorem Scales.fineSymm_zero (S : Scales) (h : LatticeSymm (S.cellNum 0)) : h.cast S.cellNum_zero = S.fineSymm (Nat.zero_le _) h := by
  have h1 : ∀ {a b : ℕ} (e : a = b) [NeZero a] (x : Site a) (μ : Fin 4), x.cast e μ = ((x μ).val : ZMod b) := fun {a b} e _ x μ => by
    subst e
    exact (ZMod.natCast_zmod_val (x μ)).symm
  ext μ
  · rfl
  · rfl
  · refine (h1 S.cellNum_zero h.shift μ).trans ?_
    change _ = ((S.L ^ 0 * (h.shift μ).val : ℕ) : ZMod S.size)
    rw [pow_zero, one_mul]

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {a₀v a₁v B₃ : ℝ}

/-- **The minimal configurations of the torus are covariant**: `U_p(hW) = ĥU_p(W)`. -/
theorem torusBackground_pullback {p : ℕ} (hp : p ≤ S.k) (H : 1 ≤ p → (DomainSeq.torus S e he R p hp).MinimiserHyp hr univ hG a₀v a₁v B₃) (h : LatticeSymm (S.cellNum p))
    (W : GField G (S.cellNum p)) :
    torusBackground hr hG S e he R a₀v a₁v p hp (h.pullback W) = (S.fineSymm hp h).pullback (torusBackground hr hG S e he R a₀v a₁v p hp W) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [torusBackground_zero, torusBackground_zero, LatticeSymm.cast_pullback, S.fineSymm_zero h]
  · rw [torusBackground_of_ne_zero _ _ _ _ _ _ _ _ _ hp0.ne', torusBackground_of_ne_zero _ _ _ _ _ _ _ _ _ hp0.ne']
    have hΩ : ∀ j, (DomainSeq.torus S e he R p hp).Ω j = if j ≤ p then univ else ∅ := fun _ => rfl
    have HI : DomainSeq.IsImageProblem hp h (DomainSeq.torus S e he R p hp) univ (Data.ofLayer p W) (DomainSeq.torus S e he R p hp) univ
        (Data.ofLayer p (h.pullback W)) :=
      { Ω := fun j x => by
          rw [hΩ]
          split_ifs
          · exact iff_of_true (mem_univ _) (mem_univ _)
          · exact iff_of_false (notMem_empty _) (notMem_empty _)
        sites := fun x => iff_of_true (mem_univ _) (mem_univ _)
        empty := ite_eq_right (by omega)
        data := fun j hj => by
          rcases eq_or_ne j p with rfl | hne
          · rw [Data.ofLayer_same, Data.ofLayer_same]
            exact congrArg (fun s : LatticeSymm (S.cellNum j) => s.pullback W) (refineSymm_self (g := S.cells j hp) h).symm
          · rw [Data.ofLayer_of_ne _ hne, Data.ofLayer_of_ne _ hne]
            exact (LatticeSymm.pullback_trivial _).symm }
    exact HI.axialMinimiser_extend (H hp0) (H hp0)

variable {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **The reference field of a step is covariant**, read on the unit lattice of `T^{(n+1)}`. -/
theorem torusReference_pullback (H : (DomainSeq.torus S e he R (n + 1) hn).MinimiserHyp hr univ hG a₀v a₁v B₃) (h : LatticeSymm (S.cellNum (n + 1)))
    (W : GField G (S.cellNum (n + 1))) :
    torusReference hr hG S e he R a₀v a₁v n hn (h.pullback W) = (h.scale S.L).pullback (torusReference hr hG S e he R a₀v a₁v n hn W) := by
  have e1 : h.scale S.L = (S.symmAt n.le_succ hn h).cast (S.L_mul_cellNum_succ (by omega)).symm := (Scales.cast_refineSymm_cells hn h).symm
  rw [torusReference_eq_fieldAverage, torusReference_eq_fieldAverage, torusBackground_pullback hn (fun _ => H), e1, ← LatticeSymm.cast_pullback]
  exact congrArg (fun X => GField.cast _ X) (fieldAverage_pullback_refineSymm S hr n.le_succ hn h _)

omit [NeZero N] in
/-- The configuration of the data of the form is the reference field. -/
theorem config_torusUnitData_torusBackground (W : GField G (S.cellNum (n + 1))) :
    (torusUnitData hG S e he R r n hn (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).config = (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig := by
  rw [torusReference_eq_fieldAverage, torusUnitData, DomainSeq.config_stepData_toConfig hr]

/-! ### The step -/

variable (hr hG S e he R a₀v a₁v n hn) in
/-- **The conditions at the data `W` of a step** under which the coordinates of the fluctuations with `g ‖A(b)‖ ≤ t` are covariant under the symmetries. -/
structure IsSymmStepData (g t : ℝ) (W : GField G (S.cellNum (n + 1))) : Prop where
  setting : IsCoordinateSetting G r (torusStepSets S e he R n hn) (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
    (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
  avgLoops : (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig.AvgLoopsLtIn r S.L
  meanTransports : (torusUnitData hG S e he R r n hn (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).HasMeanTransports
  norm_lt : ∀ A ∈ fluctDomain hG g t, ‖unitProj r S.L (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig (torusStepSets S e he R n hn).coarse
    (lieForm hG (torusStepSets S e he R n hn).starBonds (g • A))‖ < unitFixedRadius r S.L
  meanDomain : ∀ A ∈ fluctDomain hG g t, ∀ z, S.MeanDomain hn (min (meanRadiusOf r) (1 / 4096)) (torusMovedField hr hG S e he R a₀v a₁v n hn g W A).toConfig z

omit [NeZero R] in
theorem coarse_torusStepSets : (torusStepSets S e he R n hn).coarse = univ := by
  change S.bondsMeeting (n + 1) hn ((DomainSeq.torus S e he R (n + 1) hn).Ω (n + 1)) = univ
  rw [DomainSeq.torus_Ω_of_le le_rfl, Scales.bondsMeeting_univ]

omit [NeZero R] in
theorem fine_torusStepSets : (torusStepSets S e he R n hn).fine = univ := by
  refine eq_univ_of_forall fun b => mem_union_left _ ?_
  rw [DomainSeq.torus_Ω_of_le le_rfl, Scales.bondsMeeting_univ, map_univ_equiv]
  exact mem_univ b

omit [NeZero R] in
/-- **The symmetries preserve the sets of the coordinates of a step on the torus.** -/
theorem imageBond_mem_starBonds_torusStepSets (hL : Odd S.L) (h : LatticeSymm (S.cellNum (n + 1))) (b : Fin 4 × Site (S.L * S.cellNum (n + 1))) :
    (h.scale S.L).imageBond b ∈ (torusStepSets S e he R n hn).starBonds ↔ b ∈ (torusStepSets S e he R n hn).starBonds := by
  have hc : (torusStepSets S e he R n hn).coarse = univ := coarse_torusStepSets
  have hf : (torusStepSets S e he R n hn).fine = univ := fine_torusStepSets
  rw [CoordinateSets.mem_starBonds, CoordinateSets.mem_starBonds, hc, hf]
  refine and_congr (iff_of_true (mem_univ _) (mem_univ _)) ⟨fun h1 c _ h2 => ?_, fun h1 c _ h2 => ?_⟩
  · refine h1 (h.imageBond c) (mem_univ _) ?_
    rw [← h.scale_imageBond_unitCentralBond hL, h2]
  · refine h1 (h.preBond c) (mem_univ _) ((h.scale S.L).bondPerm.injective ?_)
    rw [LatticeSymm.bondPerm_apply, LatticeSymm.bondPerm_apply, h.scale_imageBond_unitCentralBond hL, LatticeSymm.imageBond_preBond, h2]

variable (hr hG S e he R a₀v a₁v n hn) in
/-- **The pull-back of the fluctuations** of a step at the data `W`. -/
def torusFluctPullback (hL : Odd S.L) (h : LatticeSymm (S.cellNum (n + 1))) (W : GField G (S.cellNum (n + 1))) :
    TorusFluct hG S e he R n hn ≃ₗ[ℝ] TorusFluct hG S e he R n hn :=
  (h.scale S.L).lieFormPullback hG (GField.isGField_toConfig (torusReference hr hG S e he R a₀v a₁v n hn W)) _ _ (imageBond_mem_starBonds_torusStepSets hL h)

omit [NeZero N] in
theorem torusFluctPullback_mem_fluctDomain (hL : Odd S.L) (h : LatticeSymm (S.cellNum (n + 1))) (W : GField G (S.cellNum (n + 1))) {g t : ℝ}
    {A : TorusFluct hG S e he R n hn} (hA : A ∈ fluctDomain hG g t) : torusFluctPullback hr hG S e he R a₀v a₁v n hn hL h W A ∈ fluctDomain hG g t := fun b => by
  rw [torusFluctPullback, LatticeSymm.lieFormPullback_apply, LatticeSymm.val_pullbackWeight_eq_formWeight,
    LatticeSymm.norm_formWeight _ (GField.isGField_toConfig (torusReference hr hG S e he R a₀v a₁v n hn W))]
  exact hA _

section Step

variable (H : (DomainSeq.torus S e he R (n + 1) hn).MinimiserHyp hr univ hG a₀v a₁v B₃) (hL : Odd S.L)
  (h : LatticeSymm (S.cellNum (n + 1))) {g t : ℝ} {W : GField G (S.cellNum (n + 1))}
  (hW : IsSymmStepData hr hG S e he R a₀v a₁v n hn g t W) (hW' : IsSymmStepData hr hG S e he R a₀v a₁v n hn g t (h.pullback W))
include H hW hW'

/-- **The form `Γ` of the step is covariant.** -/
theorem torusGaussForm_pullback (A : TorusFluct hG S e he R n hn) :
    torusGaussForm hr hG S e he R a₀v a₁v n hn (h.pullback W) (torusFluctPullback hr hG S e he R a₀v a₁v n hn hL h W A) =
      torusGaussForm hr hG S e he R a₀v a₁v n hn W A := by
  obtain ⟨U, hUd⟩ : ∃ U, U = torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W := ⟨_, rfl⟩
  have hU := GField.isGField_toConfig U
  have hU' : (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (h.pullback W)).toConfig = AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U.toConfig := by
    rw [torusBackground_pullback hn (fun _ => H), hUd]
    rfl
  have hcfg : (torusUnitData hG S e he R r n hn U.toConfig).config = (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig := by
    rw [hUd, config_torusUnitData_torusBackground]
  have hl : (torusUnitData hG S e he R r n hn U.toConfig).config.AvgLoopsLtIn r S.L := by
    rw [hcfg]
    exact hW.avgLoops
  have hF := unitAvgLog_pullback hr (isGField_config_torusUnitData (e := e) (he := he) (R := R) (hn := hn) hG hr hU) hl h
  have hd : (torusUnitData hG S e he R r n hn U.toConfig).HasMeanTransports := hUd ▸ hW.meanTransports
  have hd' := hW'.meanTransports
  rw [hU'] at hd'
  have hc : ∀ c, h.imageBond c ∈ (torusUnitData hG S e he R r n hn U.toConfig).sets.coarse ↔
      c ∈ (torusUnitData hG S e he R r n hn (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U.toConfig)).sets.coarse := fun c => by
    rw [coarse_torusUnitData, coarse_torusUnitData]
    exact iff_of_true (mem_univ _) (mem_univ _)
  have hp := fun B => UnitFormData.proj_formPullback (d := torusUnitData hG S e he R r n hn U.toConfig)
    (d' := torusUnitData hG S e he R r n hn (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U.toConfig)) hL hF rfl
    (config_torusUnitData_act hG hr hU h) hc B
  rw [torusGaussForm_eq_unitRealForm, torusGaussForm_eq_unitRealForm, hU', ← hUd, unitRealForm_apply, unitRealForm_apply, torusFluctPullback,
    LatticeSymm.lieForm_lieFormPullback, ← hcfg,
    hp, unitForm_torusUnitData_act hG hr hU hl hd h hd']

/-- **The moved field of a fluctuation is covariant.** -/
theorem torusMovedField_pullback (hm : 2 ≤ S.cellNum (n + 1)) {A : TorusFluct hG S e he R n hn} (hA : A ∈ fluctDomain hG g t) :
    torusMovedField hr hG S e he R a₀v a₁v n hn g (h.pullback W) (torusFluctPullback hr hG S e he R a₀v a₁v n hn hL h W A) =
      (S.symmAt n.le_succ hn h).pullback (torusMovedField hr hG S e he R a₀v a₁v n hn g W A) := by
  have hF := unitAvgLog_pullback hr (GField.isGField_toConfig (torusReference hr hG S e he R a₀v a₁v n hn W)) hW.avgLoops h
  have hS' := hW'.setting
  rw [torusReference_pullback H h W] at hS'
  have hc : ∀ c, h.imageBond c ∈ (torusStepSets S e he R n hn).coarse ↔ c ∈ (torusStepSets S e he R n hn).coarse := fun c => by
    rw [coarse_torusStepSets]
    exact iff_of_true (mem_univ _) (mem_univ _)
  have hf : ∀ b, (h.scale S.L).imageBond b ∈ (torusStepSets S e he R n hn).fine ↔ b ∈ (torusStepSets S e he R n hn).fine := fun c => by
    rw [fine_torusStepSets]
    exact iff_of_true (mem_univ _) (mem_univ _)
  have h1 := glue_fluctCoord_pullback hr hL hm hF hW.setting hS' hc (imageBond_mem_starBonds_torusStepSets hL h) hf (hW.norm_lt A hA).le
  have e1 : h.scale S.L = (S.symmAt n.le_succ hn h).cast (S.L_mul_cellNum_succ (by omega)).symm := (Scales.cast_refineSymm_cells hn h).symm
  have e2 : ∀ {a b : ℕ} (e : a = b) (k : LatticeSymm a) (X : GField G b), ((k.cast e).pullback X).cast e.symm = k.pullback (X.cast e.symm) := fun {a b} e k X => by
    subst e
    rfl
  rw [torusMovedField, torusReference_pullback H h W, ← map_smul]
  refine (congrArg (fun X => GField.cast _ X) h1).trans ?_
  rw [e1]
  exact e2 _ _ _

/-- **The ratio of the Jacobians is invariant.** -/
theorem torusJacobianRatio_pullback (hm : 2 ≤ S.cellNum (n + 1)) {A : TorusFluct hG S e he R n hn} (hA : A ∈ fluctDomain hG g t) :
    torusJacobianRatio hr hG S e he R a₀v a₁v n hn g (h.pullback W) (torusFluctPullback hr hG S e he R a₀v a₁v n hn hL h W A) =
      torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A := by
  have hF := unitAvgLog_pullback hr (GField.isGField_toConfig (torusReference hr hG S e he R a₀v a₁v n hn W)) hW.avgLoops h
  have hS' := hW'.setting
  rw [torusReference_pullback H h W] at hS'
  have hc : ∀ c, h.imageBond c ∈ (torusStepSets S e he R n hn).coarse ↔ c ∈ (torusStepSets S e he R n hn).coarse := fun c => by
    rw [coarse_torusStepSets]
    exact iff_of_true (mem_univ _) (mem_univ _)
  have hf : ∀ b, (h.scale S.L).imageBond b ∈ (torusStepSets S e he R n hn).fine ↔ b ∈ (torusStepSets S e he R n hn).fine := fun c => by
    rw [fine_torusStepSets]
    exact iff_of_true (mem_univ _) (mem_univ _)
  have h0 : ‖unitProj r S.L (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig (torusStepSets S e he R n hn).coarse
      (lieForm hG (torusStepSets S e he R n hn).starBonds 0)‖ < unitFixedRadius r S.L := by
    rw [map_zero, map_zero, norm_zero]
    exact unitFixedRadius_pos hr.pos hL.pos
  have h1 := fluctJacobian_pullback hr hL hm hF hW.setting hS' hc (imageBond_mem_starBonds_torusStepSets hL h) hf (hW.norm_lt A hA)
  have h2 := fluctJacobian_pullback hr hL hm hF hW.setting hS' hc (imageBond_mem_starBonds_torusStepSets hL h) hf h0
  rw [map_zero] at h2
  rw [torusJacobianRatio, torusJacobianRatio, torusReference_pullback H h W, ← map_smul, ← h1, ← h2]
  rfl

end Step

section Functional

variable (H : ∀ p (hp : p ≤ S.k), 1 ≤ p → p ≤ n + 1 → (DomainSeq.torus S e he R p hp).MinimiserHyp hr univ hG a₀v a₁v B₃) (hL : Odd S.L)
  (h : LatticeSymm (S.cellNum (n + 1))) {g t : ℝ} {W : GField G (S.cellNum (n + 1))}
  (hW : IsSymmStepData hr hG S e he R a₀v a₁v n hn g t W) (hW' : IsSymmStepData hr hG S e he R a₀v a₁v n hn g t (h.pullback W))
include H hL hW hW'

/-- **The terms of the exponent which read the moved field are invariant**, if the old action is at its minimal configuration. -/
theorem torusFieldExponent_pullback (hm : 2 ≤ S.cellNum (n + 1)) {E : GField G S.size → ℝ} {A : TorusFluct hG S e he R n hn} (hA : A ∈ fluctDomain hG g t)
    (hE : E ((S.fineSymm hn h).pullback (torusBackground hr hG S e he R a₀v a₁v n (by omega) (torusMovedField hr hG S e he R a₀v a₁v n hn g W A))) =
      E (torusBackground hr hG S e he R a₀v a₁v n (by omega) (torusMovedField hr hG S e he R a₀v a₁v n hn g W A))) :
    torusFieldExponent hr hG S e he R a₀v a₁v n hn g E ((S.symmAt n.le_succ hn h).pullback (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)) =
      torusFieldExponent hr hG S e he R a₀v a₁v n hn g E (torusMovedField hr hG S e he R a₀v a₁v n hn g W A) := by
  have h1 := hW'.meanDomain _ (torusFluctPullback_mem_fluctDomain (hr := hr) (a₀v := a₀v) (a₁v := a₁v) hL h W hA)
  rw [torusMovedField_pullback (H _ hn (by omega) le_rfl) hL h hW hW' hm hA] at h1
  have h2 : S.fineSymm (n.le_succ.trans hn) (S.symmAt n.le_succ hn h) = S.fineSymm hn h := Scales.liftSymm_symmAt n.le_succ hn h
  rw [torusFieldExponent, torusFieldExponent, torusBackground_pullback _ (fun h0 => H n _ h0 n.le_succ), h2,
    TransportRule.gaugeFixingFunction_pullback hn hr hG h (hW.meanDomain A hA) h1, LatticeSymm.action_pullback, hE]

/-- **The fluctuation integral of a step is invariant under the symmetries of `T^{(n+1)}`**, if the old action is invariant at the background and at the minimal
configurations of the moved fields. -/
theorem torusFluctIntegral_pullback (hm : 2 ≤ S.cellNum (n + 1)) {χ : ℝ → ℝ} (hχ : IsStepCutoff χ t) {E : GField G S.size → ℝ}
    (hE₀ : E ((S.fineSymm hn h).pullback (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)) = E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W))
    (hE : ∀ A ∈ fluctDomain hG g t,
      E ((S.fineSymm hn h).pullback (torusBackground hr hG S e he R a₀v a₁v n (by omega) (torusMovedField hr hG S e he R a₀v a₁v n hn g W A))) =
        E (torusBackground hr hG S e he R a₀v a₁v n (by omega) (torusMovedField hr hG S e he R a₀v a₁v n hn g W A))) :
    torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E (h.pullback W) = torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W := by
  have H1 := H _ hn (by omega) le_rfl
  have hcc : torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g E (h.pullback W) = torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g E W := by
    rw [torusBackgroundExponent, torusBackgroundExponent, torusBackground_pullback hn (fun _ => H1), LatticeSymm.action_pullback, hE₀]
  refine fluctIntegral_eq_of_equiv (torusFluctPullback hr hG S e he R a₀v a₁v n hn hL h W) (LatticeSymm.measurePreserving_lieFormPullback hG _ _ _ _ _)
    (torusGaussForm_pullback H1 hL h hW hW') (fluctCutoff_lieFormPullback _ _ _ χ g) fun A hA => ?_
  have hA' : A ∈ fluctDomain hG g t := support_fluctCutoff_subset hχ hA
  rw [torusExponent_eq_fieldExponent, torusExponent_eq_fieldExponent, torusMovedField_pullback H1 hL h hW hW' hm hA', torusFieldExponent_pullback H hL h hW hW' hm hA' (hE A hA'),
    torusJacobianRatio_pullback H1 hL h hW hW' hm hA', torusGaussForm_pullback H1 hL h hW hW', hcc]

/-- **The step functional is invariant under the symmetries of `T^{(n+1)}`**, if the old action is. -/
theorem torusStepFunctional_pullback (hm : 2 ≤ S.cellNum (n + 1)) {χ : ℝ → ℝ} (hχ : IsStepCutoff χ t) {E : GField G S.size → ℝ}
    (hE₀ : E ((S.fineSymm hn h).pullback (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)) = E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W))
    (hE : ∀ A ∈ fluctDomain hG g t,
      E ((S.fineSymm hn h).pullback (torusBackground hr hG S e he R a₀v a₁v n (by omega) (torusMovedField hr hG S e he R a₀v a₁v n hn g W A))) =
        E (torusBackground hr hG S e he R a₀v a₁v n (by omega) (torusMovedField hr hG S e he R a₀v a₁v n hn g W A))) :
    torusStepFunctional hr hG S e he R a₀v a₁v n hn g χ E (h.pullback W) = torusStepFunctional hr hG S e he R a₀v a₁v n hn g χ E W := by
  have hU := GField.isGField_toConfig (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)
  have hU' : (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (h.pullback W)).toConfig =
      AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig := by
    rw [torusBackground_pullback hn fun h0 => H _ hn h0 le_rfl]
    rfl
  have hl : (torusUnitData hG S e he R r n hn (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).config.AvgLoopsLtIn r S.L := by
    rw [config_torusUnitData_torusBackground]
    exact hW.avgLoops
  have hd' := hW'.meanTransports
  rw [hU'] at hd'
  rw [torusStepFunctional, torusStepFunctional, torusFluctFunctional, torusFluctFunctional, torusFluctIntegral_pullback H hL h hW hW' hm hχ hE₀ hE, hU',
    gaussianNormalisation_latticeSymm hG hr hU hW.meanTransports hl h hd']

end Functional

/-! ### The old action -/

section OldAction

universe u

variable {m : ℕ} {hnk : m ≤ S.k} {g β t : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {𝒰 : ℕ → Set (GField G S.size)} {𝒲 : (i : ℕ) → Set (GField G (S.cellNum i))}
  (h𝒲 : IsOldActionAnalyticChain.{u} hr hG S e he R a₀v a₁v m hnk g t 𝒰 𝒲)
  (hs : ∀ {j : ℕ} (hj : j + 1 ≤ m), ∀ W ∈ 𝒲 (j + 1), IsSymmStepData hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j) (t j) W)
  (H : ∀ p (hp : p ≤ S.k), 1 ≤ p → p ≤ m → (DomainSeq.torus S e he R p hp).MinimiserHyp hr univ hG a₀v a₁v B₃) (hL : Odd S.L)
  (hm : ∀ j ≤ m, 2 ≤ S.cellNum j) (hχ : ∀ j < m, IsStepCutoff (χ j) (t j))
include h𝒲 hs H hL hm hχ

/-- The step functional is invariant at the data of the chain, if the old action is invariant on the configurations of the chain. -/
theorem torusStepFunctional_pullback_of_chain {j : ℕ} (hj : j + 1 ≤ m) (h : LatticeSymm (S.cellNum (j + 1))) {E : GField G S.size → ℝ}
    (hE : ∀ U ∈ 𝒰 j, (S.fineSymm (hj.trans hnk) h).pullback U ∈ 𝒰 j → E ((S.fineSymm (hj.trans hnk) h).pullback U) = E U)
    {W : GField G (S.cellNum (j + 1))} (hW : W ∈ 𝒲 (j + 1)) (hW' : h.pullback W ∈ 𝒲 (j + 1)) :
    torusStepFunctional hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j) (χ j) E (h.pullback W) =
      torusStepFunctional hr hG S e he R a₀v a₁v j (hj.trans hnk) (g j) (χ j) E W := by
  have H' : ∀ p (hp : p ≤ S.k), 1 ≤ p → p ≤ j + 1 → (DomainSeq.torus S e he R p hp).MinimiserHyp hr univ hG a₀v a₁v B₃ := fun p hp h1 h2 => H p hp h1 (h2.trans hj)
  have H1 := H' _ (hj.trans hnk) (by omega) le_rfl
  refine torusStepFunctional_pullback H' hL h (hs hj W hW) (hs hj _ hW') (hm _ hj) (hχ j hj) (hE _ (h𝒲.torusBackground_mem hj hW) ?_) fun A hA =>
    hE _ (h𝒲.movedMinimiser_mem hj hW hA) ?_
  · rw [← torusBackground_pullback (hj.trans hnk) (fun _ => H1)]
    exact h𝒲.torusBackground_mem hj hW'
  · have h2 : S.fineSymm (j.le_succ.trans (hj.trans hnk)) (S.symmAt j.le_succ (hj.trans hnk) h) = S.fineSymm (hj.trans hnk) h :=
      Scales.liftSymm_symmAt j.le_succ (hj.trans hnk) h
    rw [← h2, ← torusBackground_pullback _ (fun h0 => H' j _ h0 j.le_succ), ← torusMovedField_pullback H1 hL h (hs hj W hW) (hs hj _ hW') (hm _ hj) hA]
    exact h𝒲.movedMinimiser_mem hj hW' (torusFluctPullback_mem_fluctDomain hL h W hA)

/-- **The old action is invariant under the symmetries of `T^{(q)}`** at the configurations of the chain, for the steps `j ≤ q`. -/
theorem torusOldAction_pullback {q : ℕ} (hq : q ≤ S.k) (h : LatticeSymm (S.cellNum q)) : ∀ j ≤ m, j ≤ q → ∀ U ∈ 𝒰 j, (S.fineSymm hq h).pullback U ∈ 𝒰 j →
    torusOldAction hr hG S e he R a₀v a₁v g β χ j ((S.fineSymm hq h).pullback U) = torusOldAction hr hG S e he R a₀v a₁v g β χ j U := by
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ j ih =>
    intro hj hjq U hU hU'
    have hjk : j + 1 ≤ S.k := hj.trans hnk
    have h1 := h𝒲.fieldAverage_mem hj hU'
    have h2 : fieldAverage S hr (j + 1) hjk ((S.fineSymm hq h).pullback U) = (S.symmAt hjq hq h).pullback (fieldAverage S hr (j + 1) hjk U) :=
      fieldAverage_pullback_refineSymm S hr hjq hq h U
    have h3 : S.fineSymm hjk (S.symmAt hjq hq h) = S.fineSymm hq h := Scales.liftSymm_symmAt hjq hq h
    rw [h2] at h1
    rw [torusOldAction_succ _ _ _ _ _ _ _ _ _ _ _ hjk, torusOldAction_succ _ _ _ _ _ _ _ _ _ _ _ hjk, LatticeSymm.action_pullback,
      ih (by omega) (by omega) U (h𝒲.succ_subset hj hU) (h𝒲.succ_subset hj hU'), h2, torusLevelFunctional, torusLevelFunctional,
      torusStepFunctional_pullback_of_chain h𝒲 hs H hL hm hχ hj (S.symmAt hjq hq h) (h3 ▸ ih (by omega) (by omega)) (h𝒲.fieldAverage_mem hj hU) h1]

/-- **The step functional of a level is invariant under the symmetries of its lattice** at the data of the chain. -/
theorem torusLevelFunctional_pullback {j : ℕ} (hj : j + 1 ≤ m) (h : LatticeSymm (S.cellNum (j + 1))) {W : GField G (S.cellNum (j + 1))} (hW : W ∈ 𝒲 (j + 1))
    (hW' : h.pullback W ∈ 𝒲 (j + 1)) :
    torusLevelFunctional hr hG S e he R a₀v a₁v j (hj.trans hnk) g β χ (h.pullback W) = torusLevelFunctional hr hG S e he R a₀v a₁v j (hj.trans hnk) g β χ W :=
  torusStepFunctional_pullback_of_chain h𝒲 hs H hL hm hχ hj h (torusOldAction_pullback h𝒲 hs H hL hm hχ (hj.trans hnk) h j (by omega) (by omega)) hW hW'

end OldAction

end Torus

end CoreLean.WilsonLoop

end
