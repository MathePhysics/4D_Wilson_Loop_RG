module

public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.UnitAverageChangeRadius
public import CoreLean.WilsonLoop.Core.UnitCovariance
public import CoreLean.WilsonLoop.Core.UnitFormBridge

/-!
# The field averages and the form of the unit lattice at two log radii

The values of the averages agree on the common closed domain of Core `def:average`.
For `eq:unit-form` we also compare derivatives, so the loops must be interior.
`unitForm_changeRadius_eq` gives the form comparison used both for the projected
form and for the constrained integral of [WL] `eq:gaussian-normalisation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open PairConcrete

variable {N : ℕ} {G : GaugeGroup N} {r r' : ℝ}

section Averages

variable [CompactSpace G.carrier] {S : Scales} {n : ℕ}

/-- For Core `def:average`, equality of the configurations on a common presentation
of the level lattice gives equality of the averaged fields. -/
theorem fieldAverage_eq_of_toConfig_cast_eq {hr : G.IsLogRadius r} {hr' : G.IsLogRadius r'}
    {hj : n ≤ S.k} {U U' : GField G S.size} {m : ℕ} {e : S.cellNum n = m}
    (h : ((fieldAverage S hr n hj U).cast e).toConfig =
      ((fieldAverage S hr' n hj U').cast e).toConfig) :
    fieldAverage S hr n hj U = fieldAverage S hr' n hj U' := by
  cases e; exact GField.toConfig_injective h

/-- The iterated averages in Core `def:average` agree on the common closed domain
`𝒪` of `lem:average-domain`. This compares their values at regular fields in the
induction on the old actions for [WL] `lem:infinite-volume`(iv). -/
theorem fieldAverage_congr_radius (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r')
    (hj : n ≤ S.k) {U : GField G S.size}
    (h : U.cast (S.fineSize_cellNum (hj.trans (Nat.le_add_left _ _))) ∈ avgDomain hr S.L n)
    (h' : U.cast (S.fineSize_cellNum (hj.trans (Nat.le_add_left _ _))) ∈ avgDomain hr' S.L n) :
    fieldAverage S hr n hj U = fieldAverage S hr' n hj U :=
  fieldAverage_eq_of_toConfig_cast_eq ((toConfig_fieldAverage_cast_eq_Mpow_LogM hr S hj U h).trans
    (toConfig_fieldAverage_cast_eq_Mpow_LogM hr' S hj U h').symm)

end Averages

variable [NeZero N] {L m : ℕ} [NeZero (L * m)]

/-- The form in Core `eq:unit-form` agrees at both radii if the two pairs agree
with their holomorphic averages and the common configuration has interior loops. -/
theorem unitForm_changeRadius_eq (hG : G.LieInput) (hL : Odd L) (d : UnitFormData N L m)
    {r : ℝ} (hd : d.pair.AgreesWithHolomorphic)
    (hd' : ({ d with r := r } : UnitFormData N L m).pair.AgreesWithHolomorphic)
    (hc : ({ d with r := r } : UnitFormData N L m).config = d.config)
    (hv : d.config.AvgLoopsLtIn d.r L) (hv' : d.config.AvgLoopsLtIn r L) :
    unitForm hG { d with r := r } = unitForm hG d := by
  refine unitForm_congr_radius hc
    ((blockOperator_withAverages hG hd').symm.trans (blockOperator_withAverages hG hd))
    ((H1_withAverages hG hd').symm.trans (H1_withAverages hG hd))
    (unitQ_congr_radius hL hv' hv) ?_
  refine LinearMap.ext fun B ↦ LinearMap.ext fun B' ↦ funext fun μ ↦ funext fun y ↦ ?_
  rw [unitC2Bilin_apply_eq_Ct2bil hL (hv' μ y), unitC2Bilin_apply_eq_Ct2bil hL (hv μ y)]

/-- Changing the radius in the projected form of Core `def:unit-form`(iii) only
requires agreement of the bilinear form and of the projection on the common configuration. -/
theorem unitRealForm_congr_radius {hG : G.LieInput} {d : UnitFormData N L m}
    (hc : ({ d with r := r } : UnitFormData N L m).config = d.config)
    (hp : unitProj r L d.config d.sets.coarse = unitProj d.r L d.config d.sets.coarse)
    (hf : unitForm hG { d with r := r } = unitForm hG d)
    (T : Finset (Fin 4 × Site (L * m))) :
    unitRealForm hG ({ d with r := r } : UnitFormData N L m) T = unitRealForm hG d T := by
  refine QuadraticMap.ext fun B ↦ ?_
  rw [unitRealForm_apply, unitRealForm_apply, hf, UnitFormData.proj_apply,
    UnitFormData.proj_apply, hc]
  simp only [hp]

end CoreLean.WilsonLoop
