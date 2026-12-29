module

public import CoreLean.WilsonLoop.Core.FieldAverageAnalytic
public import CoreLean.WilsonLoop.Core.GaussianNormalisationCovariance
public import CoreLean.WilsonLoop.Core.GaussianNormalisationReparam

/-!
# Dependence of the Gaussian normalisation on the setting of a torus

The Gaussian normalisation `Z^{(n)}(U)` of [WL] `eq:gaussian-normalisation` is formed with a block
size, a separation and a radius of the logarithm. It does not depend on the first two
(`gaussianNormalisation_congr_params`, `Core/GaussianNormalisationReparam.lean`). Here two radii
are compared, at the fields whose averages have their loops in both balls.

## Main statements

* `gaussianNormalisation_eq_of_avgLoopsLtInBelow` compares two logarithm radii.
* `exists_gaussianNormalisation_gauge_eq_of_mem_regularFields` combines this with the
  independence of the block size and the separation and with the gauge invariance, for
  sufficiently regular fields.

## References

* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family`, `eq:beta-split`.
* Core `def:unit-average`, `eq:unit-form`, `lem:average-domain`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

section Radius

variable {L m : ℕ} [NeZero (L * m)]

/-- **Changing the logarithm radius in the unit integral** ([WL] `eq:gaussian-normalisation`).
Suppose both pairs agree with the holomorphic averages on the layer cones, and the unit
configuration is the same with loops strictly inside both balls. Then the operators of the
pair, the derivatives of the unit average and hence the integral agree. -/
theorem unitGaussianNormalisation_eq_of_changeRadius (hL : Odd L) (d : UnitFormData N L m)
    {r : ℝ} (hd : d.pair.AgreesWithHolomorphic)
    (hd' : ({ d with r := r } : UnitFormData N L m).pair.AgreesWithHolomorphic)
    (hcfg : ({ d with r := r } : UnitFormData N L m).config = d.config)
    (hv : d.config.AvgLoopsLtIn d.r L) (hv' : d.config.AvgLoopsLtIn r L) :
    unitGaussianNormalisation hG { d with r := r } = unitGaussianNormalisation hG d := by
  have hq : unitQ r L d.config = unitQ d.r L d.config := by
    refine ContinuousLinearMap.ext fun B ↦ funext fun μ ↦ funext fun y ↦ ?_
    rw [unitQ_apply_eq_Qpl hL (hv' μ y), unitQ_apply_eq_Qpl hL (hv μ y)]
  have hc : unitC2Bilin r L d.config = unitC2Bilin d.r L d.config := by
    refine LinearMap.ext fun B ↦ LinearMap.ext fun B' ↦ funext fun μ ↦ funext fun y ↦ ?_
    rw [unitC2Bilin_apply_eq_Ct2bil hL (hv' μ y), unitC2Bilin_apply_eq_Ct2bil hL (hv μ y)]
  exact unitGaussianNormalisation_congr_radius hcfg hq (unitForm_congr_radius hcfg
    ((blockOperator_withAverages hG hd').symm.trans (blockOperator_withAverages hG hd))
    ((H1_withAverages hG hd').symm.trans (H1_withAverages hG hd)) hq hc)

end Radius

section Fields

variable [CompactSpace G.carrier] {r r' : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {n : ℕ}

omit [NeZero N] in
/-- **The iterated field average is independent of the logarithm radius** on the common
domain of the averages (Core `def:average`, `lem:average-domain`). Both equal the holomorphic
average on the lattice of the corresponding level. -/
theorem fieldAverage_eq_of_avgLoopsLtInBelow (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r')
    (hn : n ≤ S.k) {U : GField G S.size} (h : U.AvgLoopsLtInBelow S r n)
    (h' : U.AvgLoopsLtInBelow S r' n) :
    fieldAverage S hr n hn U = fieldAverage S hr' n hn U := by
  have eq : ((fieldAverage S hr n hn U).cast (Scales.cellNum_eq_nn hn)).toConfig =
      ((fieldAverage S hr' n hn U).cast (Scales.cellNum_eq_nn hn)).toConfig := by
    rw [toConfig_fieldAverage_cast hr, toConfig_fieldAverage_cast hr']
    exact (Mpow_LogM_of_avgLoopsIn _ hn (fun i hi ↦
      (h i hi (hi.trans_le hn)).avgLoopsIn)).symm.trans
        (Mpow_LogM_of_avgLoopsIn _ hn fun i hi ↦ (h' i hi (hi.trans_le hn)).avgLoopsIn)
  simpa only [GField.cast_cast, GField.cast_rfl] using
    congrArg (GField.cast (Scales.cellNum_eq_nn hn).symm) (GField.toConfig_injective eq)

/-- **The torus integral is independent of the radius for a regular field with small loops**
([WL] `eq:gaussian-normalisation`). Regularity identifies the operators on the old sequence
with the holomorphic ones. The strict bounds on the loops include the last average, whose
first and second derivatives enter the form. -/
theorem gaussianNormalisation_eq_of_avgLoopsLtInBelow (hr : G.IsLogRadius r)
    (hr' : G.IsLogRadius r') (hRM : 2 * S.L ≤ R * S.L ^ e) (hn : n + 1 ≤ S.k)
    {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hc' : α ≤ regAvgSmallConst G r' S.L) {U : GField G S.size}
    (hU : SupportField.restrict Finset.univ U ∈
      regularFields (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG α)
    (h : U.AvgLoopsLtInBelow S r (n + 1)) (h' : U.AvgLoopsLtInBelow S r' (n + 1)) :
    gaussianNormalisation hG S e he R r n hn U.toConfig =
      gaussianNormalisation hG S e he R r' n hn U.toConfig := by
  let D := DomainSeq.torus S e he R (n + 1) hn
  let J := current (S.spacing 0 : ℂ) hG U.toConfig
  have heq := fieldAverage_eq_of_avgLoopsLtInBelow hr hr' (Nat.le_of_succ_le hn)
    (h.mono n.le_succ) (h'.mono n.le_succ)
  refine (unitGaussianNormalisation_eq_of_changeRadius hG S.odd_L
    (D.stepData r n hn U.toConfig J) (r := r')
    (D.stepData_pair_agreesWithHolomorphic_of_mem_regularFields hr hRM hG hα hc hU hn J)
    (D.stepData_pair_agreesWithHolomorphic_of_mem_regularFields hr' hRM hG hα hc' hU hn J)
    ?_ ?_ ?_).symm
  · change (D.stepData r' n hn U.toConfig J).config = _
    rw [D.config_stepData_toConfig hr', D.config_stepData_toConfig hr, heq]
  · rw [D.config_stepData_toConfig hr]
    exact (GField.avgLoopsLtInBelow_iff S hr).1 h n n.lt_succ_self hn
  · rw [D.config_stepData_toConfig hr, heq]
    exact (GField.avgLoopsLtInBelow_iff S hr').1 h' n n.lt_succ_self hn

/-- **On sufficiently regular fields, the normalisation is the same in two settings and
gauges** ([WL] `eq:beta-split`, `eq:gaussian-normalisation`). The regularity bound may depend
on both radii. At this bound all the loops lie inside both balls and the transports used by
the form are means, as required for gauge invariance (Core `thm:unit-lattice`(iv)). -/
theorem exists_gaussianNormalisation_gauge_eq_of_mem_regularFields [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r') (he : e ≤ S.mT)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hn : n + 1 ≤ S.k) :
    ∃ α > (0 : ℝ), ∀ U : GField G S.size, SupportField.restrict Finset.univ U ∈
        regularFields (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG α →
      ∀ {e' : ℕ} (he' : e' ≤ S.mT) (R' : ℕ) [NeZero R'] (u : Site S.size → G.carrier),
        gaussianNormalisation hG S e' he' R' r' n hn (U.gauge u).toConfig =
          gaussianNormalisation hG S e he R r n hn U.toConfig := by
  obtain ⟨a, ha, h⟩ := exists_avgLoopsLtInBelow_of_mem_regularFields hG hr S.L
  obtain ⟨b, hb, h'⟩ := exists_avgLoopsLtInBelow_of_mem_regularFields hG hr' S.L
  let α := min (min a b) (min (regAvgSmallConst G r S.L) (meanTransportConst G r' S.L / 2))
  have hα : 0 < α := lt_min (lt_min ha hb) (lt_min (regAvgSmallConst_pos G hr.pos S.L_pos)
    (half_pos (meanTransportConst_pos G hr'.pos S.L_pos)))
  have htr : 2 * α ≤ meanTransportConst G r' S.L := by
    rw [mul_comm, ← le_div_iff₀ two_pos]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨α, hα, fun U hU e' he' R' _ u ↦ ?_⟩
  let D := DomainSeq.torus S e he R (n + 1) hn
  have ht : (torusUnitData hG S e he R r' n hn U.toConfig).HasMeanTransports :=
    D.stepData_hasMeanTransports_of_hasSmallPlaquettes hr' hRM hn hα.le htr
      (fun i hi ↦ .of_restrict_mem_regularFields_univ hG hα.le hU (by omega)) _
  rw [gaussianNormalisation_congr_params hG S he' he (R' := R), GField.toConfig_gauge,
    gaussianNormalisation_gauge hG ht (fun x ↦ (u x).2)]
  exact (gaussianNormalisation_eq_of_avgLoopsLtInBelow hG hr hr' hRM hn hα.le
    ((min_le_right _ _).trans (min_le_left _ _)) (le_regAvgSmallConst_of_two_mul_le htr) hU
    (h rfl hn hα.le ((min_le_left _ _).trans (min_le_left _ _)) U hU)
    (h' rfl hn hα.le ((min_le_left _ _).trans (min_le_right _ _)) U hU)).symm

end Fields

end CoreLean.WilsonLoop
