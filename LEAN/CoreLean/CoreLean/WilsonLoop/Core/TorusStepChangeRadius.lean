module

public import CoreLean.WilsonLoop.Core.FluctuationChangeRadius
public import CoreLean.WilsonLoop.Core.GaussianNormalisationSetting
public import CoreLean.WilsonLoop.Core.TorusRegularLevel
public import CoreLean.WilsonLoop.Core.TorusSettingRegion
public import CoreLean.WilsonLoop.Core.TorusStepMeasurable
public import CoreLean.WilsonLoop.Core.TorusWeightSymm
public import CoreLean.WilsonLoop.Core.UnitFormChangeRadius

/-!
# Changing the log radius in a step on the torus

The step in Core `eq:step-torus-identity` uses the log radius in the averages,
the coordinates and the mean transports. We compare these operations for the
same background at two radii. This is one step towards strengthening [WL]
`lem:infinite-volume`(iv), where the construction has a single choice of constants.

## Main definitions and results

* `IsTorusStepDomain` collects the domains of the averages, operators and coordinates.
  `exists_common_torusStepThreshold` gives a positive regularity threshold uniform
  in the torus and level for both radii.
* `torusGaussForm_congr_radius` and `gaussianNormalisation_congr_radius` compare
  the Gaussian form and normalisation of [WL] `eq:gaussian-normalisation`.
* `torusMovedField_congr_radius` and `torusExponent_congr_radius` compare the
  moved field and exponent of Core `eq:fluctuation-weight` and `eq:localised-action`.
* `torusFluctIntegral_congr_radius` and `torusStepFunctional_congr_radius` compare the
  fluctuation integral and the step functional of Core `eq:step-torus-identity`.

## Implementation notes

The background comparison is separate from the radius comparison. The old actions
need only agree at the background and at the minimiser of the moved field.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {r r' : ℝ}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {n : ℕ} {hn : n + 1 ≤ S.k}

/-! ### Mean transports -/

/-- The mean transports in Core `def:group-mean`(ii) agree on the common domain. -/
theorem TransportRule.mean_transport_congr_radius (hr : G.IsLogRadius r)
    (hr' : G.IsLogRadius r') (hG : G.LieInput) {V : GField G (S.cellNum n)}
    {z : Site (S.cellNum n)} (h : S.MeanDomain hn (meanRadiusOf r) V.toConfig z)
    (h' : S.MeanDomain hn (meanRadiusOf r') V.toConfig z) :
    (mean S hr hG).transport n hn V z = (mean S hr' hG).transport n hn V z :=
  meanOfRadius_transport_eq (hr.isMeanRadius hG) (hr'.isMeanRadius hG) hn h h'

/-- Core `eq:gauge-fixing-function` agrees for two mean rules wherever the transports
used in the sum are defined for both. -/
theorem TransportRule.gaugeFixingFunction_congr_radius (hr : G.IsLogRadius r)
    (hr' : G.IsLogRadius r') (hG : G.LieInput) {P : Finset (S.cells (n + 1) hn).Idx}
    {V : GField G (S.cellNum n)}
    (h : ∀ z ∈ S.offCentrePoints n hn P, S.MeanDomain hn (meanRadiusOf r) V.toConfig z)
    (h' : ∀ z ∈ S.offCentrePoints n hn P, S.MeanDomain hn (meanRadiusOf r') V.toConfig z) :
    (mean S hr hG).gaugeFixingFunction n hn P V =
      (mean S hr' hG).gaugeFixingFunction n hn P V := by
  refine sum_congr rfl fun z hz ↦ ?_
  rw [mean_transport_congr_radius hr hr' hG (h z hz) (h' z hz)]

/-- The plaquette condition of Core `def:regular-data` puts torus data in the domain
of `def:group-mean`(ii) at every site when the block holonomies are small enough. -/
theorem meanDomain_of_isRegularData [NeZero N] [CompactSpace G.carrier] {s ε : ℝ}
    {hs : G.IsLogRadius s} {V : GField G (S.cellNum n)}
    (hV : IsRegularData hs (DomainSeq.torus S e he R n (Nat.le_of_succ_le hn)) univ
      (Data.ofLayer n V) ε)
    (hε : 0 ≤ ε)
    (hsmall : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * ε) ≤ meanRadiusOf r) :
    ∀ z, S.MeanDomain hn (meanRadiusOf r) V.toConfig z := by
  rw [DomainSeq.torus_isRegularData_univ_iff, Data.ofLayer_same] at hV
  exact Scales.meanDomain_of_forall_plaqDev_le hn hε hV hsmall
    ((meanRadiusOf_le_inv_1024 r).trans (by norm_num))

/-! ### A common domain at the background -/

/-- The conditions at a fine field for using the holomorphic averages and the coordinates
of Core `def:unit-form`, `def:coordinate-setting`. They hold on sufficiently regular fields
by `exists_torusStepDomain`. -/
structure IsTorusStepDomain (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT)
    (R : ℕ) [NeZero R] (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (U : GField G S.size) : Prop where
  /-- Strict loop bounds through the last average, whose derivatives enter the form. -/
  loops : U.AvgLoopsLtInBelow S r (n + 1)
  /-- The operators on the old sequence can be read at the holomorphic averages. -/
  agrees : (torusUnitData hG S e he R r n hn U.toConfig).pair.AgreesWithHolomorphic
  /-- The reference configuration satisfies Core `lem:unit-average-bond` at every bond. -/
  coordinates : IsCoordinateSetting G r (torusStepSets S e he R n hn)
    (torusUnitData hG S e he R r n hn U.toConfig).config
    (torusUnitData hG S e he R r n hn U.toConfig).config

/-- A bound on the regularity parameter for Core `lem:average-domain` and
`prop:unit-linearising`(iv). At fixed block size `S.L = L`, the bound is uniform
in `e`, `R`, the depths `S.k` and `S.mT`, and the level `n`. -/
def IsTorusStepThreshold (hG : G.LieInput) (r : ℝ) (L : ℕ) (β : ℝ) : Prop :=
  ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R],
    2 * S.L ≤ R * S.L ^ e → ∀ {n : ℕ} (hn : n + 1 ≤ S.k) {α : ℝ}, 0 ≤ α → α ≤ β →
    ∀ U : GField G S.size, SupportField.restrict univ U ∈
      regularFields (DomainSeq.torus S e he R (n + 1) hn) univ hG α →
      IsTorusStepDomain hG S e he R r n hn U

/-- Lowering the threshold preserves the domain of Core `prop:unit-linearising`(iv). -/
theorem IsTorusStepThreshold.mono {hG : G.LieInput} {L : ℕ} {β γ : ℝ}
    (h : IsTorusStepThreshold hG r L β) (hle : γ ≤ β) : IsTorusStepThreshold hG r L γ := by
  intro S hS e he R _ hRM n hn α hα hγ
  exact h hS hRM hn hα (hγ.trans hle)

variable [CompactSpace G.carrier]

/-- A uniform neighbourhood of regular fields lies in the domain at each radius
(Core `lem:average-domain`, `prop:unit-linearising`(iv), `def:unit-form`). -/
theorem exists_torusStepDomain [NeZero N] [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL : 0 < L) :
    ∃ β > (0 : ℝ), IsTorusStepThreshold hG r L β := by
  obtain ⟨a, ha, hloops⟩ := exists_avgLoopsLtInBelow_of_mem_regularFields hG hr L
  obtain ⟨b, hb, hnear⟩ := DomainSeq.exists_isNearTrivialWith_stepData hr L
  refine ⟨min a (min b (regAvgSmallConst G r L)),
    lt_min ha (lt_min hb (regAvgSmallConst_pos G hr.pos hL)),
    fun {S} hS e he R _ hRM n hn α hα hβ U hU ↦ ?_⟩
  subst L
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hβ
  obtain ⟨h₃, h₄⟩ := le_min_iff.mp h₂
  let D := DomainSeq.torus S e he R (n + 1) hn
  let J := current (S.spacing 0 : ℂ) hG U.toConfig
  refine ⟨hloops rfl hn hα h₁ U hU,
    D.stepData_pair_agreesWithHolomorphic_of_mem_regularFields hr hRM hG hα h₄ hU hn J, ?_⟩
  rw [torusUnitData_eq_stepData, D.config_stepData_toConfig hr, isCoordinateSetting_self_iff]
  intro c hc
  obtain ⟨u, A, hu, -⟩ := hnear rfl D hRM hn U hα h₃
    (.of_restrict_mem_regularFields_univ hG hα hU (Nat.le_of_succ_le hn)) J c hc
  rw [D.config_stepData_toConfig hr] at hu
  exact ⟨u, A, hu⟩

/-- The two applications of Core `prop:unit-linearising`(iv) in the step
comparison have a common positive regularity threshold. -/
theorem exists_common_torusStepThreshold [NeZero N] [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r') (hG : G.LieInput) {L : ℕ} (hL : 0 < L) :
    ∃ β > (0 : ℝ), IsTorusStepThreshold hG r L β ∧ IsTorusStepThreshold hG r' L β := by
  obtain ⟨a, ha, h⟩ := exists_torusStepDomain hr hG hL
  obtain ⟨b, hb, h'⟩ := exists_torusStepDomain hr' hG hL
  exact ⟨min a b, lt_min ha hb, h.mono (min_le_left _ _), h'.mono (min_le_right _ _)⟩

/-! ### The Gaussian form and normalisation -/

variable [NeZero R] {hG : G.LieInput} {U : GField G S.size}

section Forms

variable [NeZero N] (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r')
  (h : U.AvgLoopsLtInBelow S r (n + 1)) (h' : U.AvgLoopsLtInBelow S r' (n + 1))

include hr h

omit [NeZero N] in
/-- At the unit configuration `M^n U` the last loops are interior (Core `lem:average-domain`). -/
theorem GField.AvgLoopsLtInBelow.avgLoopsLtIn_torusUnitData :
    (torusUnitData hG S e he R r n hn U.toConfig).config.AvgLoopsLtIn r S.L := by
  rw [torusUnitData_eq_stepData, DomainSeq.config_stepData_toConfig hr]
  exact (GField.avgLoopsLtInBelow_iff S hr).1 h n n.lt_succ_self hn

include hr' h'

omit [NeZero N] in
/-- The reference configurations of the unit data agree (Core `eq:evaluation-field`).
The data themselves retain the chosen radius in their `r` field. -/
theorem torusUnitData_config_congr_radius :
    (torusUnitData hG S e he R r n hn U.toConfig).config =
      (torusUnitData hG S e he R r' n hn U.toConfig).config := by
  rw [torusUnitData_eq_stepData, torusUnitData_eq_stepData,
    DomainSeq.config_stepData_toConfig hr, DomainSeq.config_stepData_toConfig hr',
    fieldAverage_eq_of_avgLoopsLtInBelow hr hr' (Nat.le_of_succ_le hn)
      (h.mono n.le_succ) (h'.mono n.le_succ)]

variable (hd : (torusUnitData hG S e he R r n hn U.toConfig).pair.AgreesWithHolomorphic)
  (hd' : (torusUnitData hG S e he R r' n hn U.toConfig).pair.AgreesWithHolomorphic)

include hd hd'

/-- The two torus data give the same bilinear form in Core `eq:unit-form`. -/
theorem unitForm_torusUnitData_congr_radius :
    unitForm hG (torusUnitData hG S e he R r n hn U.toConfig) =
      unitForm hG (torusUnitData hG S e he R r' n hn U.toConfig) := by
  have hc := torusUnitData_config_congr_radius (hG := hG) (he := he) (R := R) (hn := hn)
    hr hr' h h'
  exact unitForm_changeRadius_eq hG S.odd_L (torusUnitData hG S e he R r' n hn U.toConfig)
    (r := r) hd' hd hc (h'.avgLoopsLtIn_torusUnitData hr') (hc ▸ h.avgLoopsLtIn_torusUnitData hr)

/-- The normalisation in [WL] `eq:gaussian-normalisation` agrees under loop bounds
and agreement of the pair operators alone. This compares the normalising constants
of the step functionals in the induction on the old actions for [WL] `lem:infinite-volume`(iv). -/
theorem gaussianNormalisation_congr_radius :
    gaussianNormalisation hG S e he R r n hn U.toConfig =
      gaussianNormalisation hG S e he R r' n hn U.toConfig := by
  have hc := torusUnitData_config_congr_radius (hG := hG) (he := he) (R := R) (hn := hn)
    hr hr' h h'
  exact unitGaussianNormalisation_congr_radius
    (d := torusUnitData hG S e he R r' n hn U.toConfig) (r := r) hc
    (unitQ_congr_radius S.odd_L (hc ▸ h.avgLoopsLtIn_torusUnitData hr)
      (h'.avgLoopsLtIn_torusUnitData hr'))
    (unitForm_torusUnitData_congr_radius hr hr' h h' hd hd')

end Forms

/-! ### The objects of a step at the same two minimal configurations -/

section Background

variable {hr : G.IsLogRadius r} {hr' : G.IsLogRadius r'} {a₀ a₁ a₀' a₁' : ℝ}
  {W : GField G (S.cellNum (n + 1))}

/-- The reference field of Core `eq:evaluation-field` lies in the coordinate setting
at the background. -/
theorem IsTorusStepDomain.isCoordinateSetting_torusReference
    (h : IsTorusStepDomain hG S e he R r n hn
      (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W)) :
    IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀ a₁ n hn W).toConfig
      (torusReference hr hG S e he R a₀ a₁ n hn W).toConfig := by
  rw [torusReference_eq_fieldAverage]
  have hv := h.coordinates
  rw [torusUnitData_eq_stepData, DomainSeq.config_stepData_toConfig hr] at hv
  exact hv

variable [NeZero N] (hW : torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W =
    torusBackground hr' hG S e he R a₀' a₁' (n + 1) hn W)
  (h : IsTorusStepDomain hG S e he R r n hn (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W))
  (h' : IsTorusStepDomain hG S e he R r' n hn (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W))

variable {g : ℝ} {A : TorusFluct hG S e he R n hn} (hg : 0 ≤ g)
  (hmem : A ∈ fluctDomain hG g (min (fluctCoordRadius r S.L) (fluctCoordRadius r' S.L)))

include h h'

section Reference

include hW

omit [NeZero N] in
/-- The two reference fields of Core `eq:evaluation-field` agree. -/
theorem torusReference_congr_radius :
    torusReference hr hG S e he R a₀ a₁ n hn W =
      torusReference hr' hG S e he R a₀' a₁' n hn W := by
  rw [torusReference_eq_fieldAverage, torusReference_eq_fieldAverage, ← hW,
    fieldAverage_eq_of_avgLoopsLtInBelow hr hr' (Nat.le_of_succ_le hn)
      (h.loops.mono n.le_succ) (h'.loops.mono n.le_succ)]

/-- The form `Γ` of Core `thm:small-field-step`(iii) agrees at the two radii. -/
theorem torusGaussForm_congr_radius :
    torusGaussForm hr hG S e he R a₀ a₁ n hn W =
      torusGaussForm hr' hG S e he R a₀' a₁' n hn W := by
  rw [torusGaussForm_eq_unitRealForm, torusGaussForm_eq_unitRealForm, ← hW]
  have hc := torusUnitData_config_congr_radius (hG := hG) (he := he) (R := R) (hn := hn)
    hr hr' h.loops h'.loops
  have hv := h.coordinates
  rw [hc] at hv
  exact unitRealForm_congr_radius (r := r)
    (d := torusUnitData hG S e he R r' n hn
      (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W).toConfig) hc
    (hv.unitProj_congr_radius hr hr' S.odd_L (S.two_le_cellNum _)
      h'.coordinates)
    (unitForm_torusUnitData_congr_radius hr hr' h.loops h'.loops h.agrees h'.agrees) _

omit [NeZero N]

/-- At the common reference in Core `eq:evaluation-field`, the coordinates are
available at both log radii. -/
theorem IsTorusStepDomain.isCoordinateSetting_torusReference_congr_radius :
    IsCoordinateSetting G r (torusStepSets S e he R n hn)
      (torusReference hr' hG S e he R a₀' a₁' n hn W).toConfig
      (torusReference hr' hG S e he R a₀' a₁' n hn W).toConfig ∧
    IsCoordinateSetting G r' (torusStepSets S e he R n hn)
      (torusReference hr' hG S e he R a₀' a₁' n hn W).toConfig
      (torusReference hr' hG S e he R a₀' a₁' n hn W).toConfig := by
  have hs := h.isCoordinateSetting_torusReference
  rw [torusReference_congr_radius hW h h'] at hs
  rw [hW] at h'
  exact ⟨hs, h'.isCoordinateSetting_torusReference⟩

include hg hmem

/-- The moved field in Core `eq:fluctuation-weight` agrees on the common coordinate domain. -/
theorem torusMovedField_congr_radius :
    torusMovedField hr hG S e he R a₀ a₁ n hn g W A =
      torusMovedField hr' hG S e he R a₀' a₁' n hn g W A := by
  obtain ⟨hs, hs'⟩ := h.isCoordinateSetting_torusReference_congr_radius hW h'
  have ht := le_min (fluctCoordRadius_pos hr.pos S.L_pos).le
    (fluctCoordRadius_pos hr'.pos S.L_pos).le
  rw [torusMovedField, torusMovedField, torusReference_congr_radius hW h h',
    fluctCoord_congr_radius hr hr' S.odd_L (S.two_le_cellNum _)
      (norm_lieForm_smul_le_of_mem_fluctDomain hg ht hmem) hs hs']

/-- Both Jacobians in the ratio of Core `eq:fluctuation-weight` agree. -/
theorem torusJacobianRatio_congr_radius :
    torusJacobianRatio hr hG S e he R a₀ a₁ n hn g W A =
      torusJacobianRatio hr' hG S e he R a₀' a₁' n hn g W A := by
  obtain ⟨hs, hs'⟩ := h.isCoordinateSetting_torusReference_congr_radius hW h'
  have ht := le_min (fluctCoordRadius_pos hr.pos S.L_pos).le
    (fluctCoordRadius_pos hr'.pos S.L_pos).le
  have hj (B : TorusFluct hG S e he R n hn) :=
    fluctJacobian_congr_radius hr hr' S.odd_L (S.two_le_cellNum _) hs hs' (B := B)
  rw [torusJacobianRatio, torusJacobianRatio, torusReference_congr_radius hW h h',
    hj _ (norm_lieForm_smul_le_of_mem_fluctDomain hg ht hmem),
    hj 0 (by rw [map_zero, norm_zero]; exact ht)]

end Reference

variable {ε : ℝ} (hε : 0 ≤ ε)
  (hsmall : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * ε) ≤
    min (meanRadiusOf r) (meanRadiusOf r'))
  (hV : IsRegularData hr (DomainSeq.torus S e he R n (Nat.le_of_succ_le hn)) univ
    (Data.ofLayer n (torusMovedField hr hG S e he R a₀ a₁ n hn g W A)) ε)

include hg hmem hε hsmall hV

/-- The remainder of Core `eq:fluctuation-weight` agrees when the minimisers of the
moved field agree and the moved data are regular within both mean radii. -/
theorem torusRemainder_congr_radius
    (hW : torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W =
      torusBackground hr' hG S e he R a₀' a₁' (n + 1) hn W)
    (hA : torusMovedBackground hr hG S e he R a₀ a₁ n hn g W A =
      torusMovedBackground hr' hG S e he R a₀' a₁' n hn g W A) :
    torusRemainder hr hG S e he R a₀ a₁ n hn g W A =
      torusRemainder hr' hG S e he R a₀' a₁' n hn g W A := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hsmall
  have hfix := TransportRule.gaugeFixingFunction_congr_radius hr hr' hG (hn := hn)
    (P := univ)
    (fun z _ ↦ meanDomain_of_isRegularData hV hε h₁ z)
    (fun z _ ↦ meanDomain_of_isRegularData hV hε h₂ z)
  rw [torusRemainder_eq, torusRemainder_eq, ← torusMovedBackground_def,
    ← torusMovedBackground_def, hA, hW, torusGaugeFixing, torusGaugeFixing,
    ← torusMovedField_congr_radius hW h h' hg hmem, hfix,
    torusJacobianRatio_congr_radius hW h h' hg hmem, torusGaussForm_congr_radius hW h h']

/-- The exponents in Core `eq:localised-action` agree for two radii and two old actions
agreeing at the two minimal configurations. As in `torusExponent_congr_background`,
each minimal configuration is compared before the two old actions are evaluated there. -/
theorem torusExponent_congr_radius {E E' : GField G S.size → ℝ}
    (hW : torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W =
      torusBackground hr' hG S e he R a₀' a₁' (n + 1) hn W)
    (hEW : E (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W) =
      E' (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W))
    (hA : torusMovedBackground hr hG S e he R a₀ a₁ n hn g W A =
      torusMovedBackground hr' hG S e he R a₀' a₁' n hn g W A)
    (hEA : E (torusMovedBackground hr hG S e he R a₀ a₁ n hn g W A) =
      E' (torusMovedBackground hr hG S e he R a₀ a₁ n hn g W A)) :
    torusExponent hr hG S e he R a₀ a₁ n hn g E W A =
      torusExponent hr' hG S e he R a₀' a₁' n hn g E' W A := by
  rw [torusExponent_eq, torusExponent_eq, ← torusMovedBackground_def,
    ← torusMovedBackground_def, torusRemainder_congr_radius h h' hg hmem hε hsmall hV hW hA,
    ← hA, ← hW, hEW, hEA]

end Background

/-! ### The fluctuation integral and the step at two radii -/

section Radius

variable [NeZero N] {hr : G.IsLogRadius r} {hr' : G.IsLogRadius r'}
  {a₀ a₁ a₀' a₁' g : ℝ} {χ : ℝ → ℝ} {E E' : GField G S.size → ℝ}
  {W : GField G (S.cellNum (n + 1))}
  (hW : torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W =
    torusBackground hr' hG S e he R a₀' a₁' (n + 1) hn W)
  (h : IsTorusStepDomain hG S e he R r n hn (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W))
  (h' : IsTorusStepDomain hG S e he R r' n hn (torusBackground hr hG S e he R a₀ a₁ (n + 1) hn W))
  (hA : ∀ A, torusCutoff hG S e he R n hn χ g A ≠ 0 →
    torusExponent hr hG S e he R a₀ a₁ n hn g E W A =
      torusExponent hr' hG S e he R a₀' a₁' n hn g E' W A)

include hW h h' hA

/-- The fluctuation integrals at two log radii agree if the backgrounds agree, the background
lies in the step domain `IsTorusStepDomain` at both radii, and the exponents agree on the cut-off
support (Core `eq:step-torus-identity`). -/
theorem torusFluctIntegral_congr_radius :
    torusFluctIntegral hr hG S e he R a₀ a₁ n hn g χ E W =
      torusFluctIntegral hr' hG S e he R a₀' a₁' n hn g χ E' W :=
  (congrArg (fun Q ↦ fluctIntegral Q χ g (torusExponent hr hG S e he R a₀ a₁ n hn g E W))
    (torusGaussForm_congr_radius hW h h')).trans (fluctIntegral_congr _ hA)

/-- Under the same hypotheses (equal backgrounds, the step domain at both radii, equal exponents
on the cut-off support) the step functionals agree, Gaussian normalisation included ([WL]
`eq:beta-split`, Core `eq:step-torus-identity`). -/
theorem torusStepFunctional_congr_radius :
    torusStepFunctional hr hG S e he R a₀ a₁ n hn g χ E W =
      torusStepFunctional hr' hG S e he R a₀' a₁' n hn g χ E' W :=
  congrArg₂ (fun z I ↦ Real.log z + Real.log I)
    ((gaussianNormalisation_congr_radius hr hr' h.loops h'.loops h.agrees h'.agrees).trans
      (congrArg (gaussianNormalisation hG S e he R r' n hn ∘ GField.toConfig) hW))
    (torusFluctIntegral_congr_radius hW h h' hA)

end Radius

end CoreLean.WilsonLoop
