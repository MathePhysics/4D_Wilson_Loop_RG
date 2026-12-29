module

public import CoreLean.WilsonLoop.Core.FluctuationJacobianChange
public import CoreLean.WilsonLoop.Core.FluctuationJacobian

/-!
# The change of variables of the coordinates of the fluctuation, scaled by the coupling

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses `thm:fluctuation-coordinates`(iii) with
`B̃ = g B` for a coupling `g > 0`, in `lem:stage-coordinates`(iii) (`eq:stage-jacobian`) and in the
proof of `thm:step-identity`: the domain of the integral over `B` is `g ‖B‖_∞ ≤ a_8`, and the
Jacobian has the factor `g ^ (dim 𝔤 #𝖻'^*)`.  This file states this form of the theorem.

## Main statements

* `CoreLean.WilsonLoop.isChangeOfVariables_fluctCoord_smul`: `thm:fluctuation-coordinates`(iii)
  with `B̃ = g B`, as a change of variables; the integral form is
  `MeasureTheory.Measure.IsChangeOfVariables.integral_comp`.

## References

* Core, `thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`, `eq:stage-jacobian`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ} {r : ℝ}
  {hr : G.IsLogRadius r} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}
  {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)}
  {Vref : (S.coarse → G.carrier) → GField G (L * m)} {a₈ : ℝ}

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`, with `B̃ = g B`, as a change of
variables**, for `g > 0`: `(W, B) ↦ Ψ(W, g B)` carries `g^{𝖽 #𝖻'^*} 𝒥(W, g B) dB dW` on
`𝒲 × {g ‖B‖_∞ ≤ a_8}` to the product Haar measure on `𝖻'` restricted to the image of `Ψ`,
`𝖽 = dim 𝔤`.  It is `isChangeOfVariables_fluctCoord` composed with the scaling `B ↦ g B`
(`MeasureTheory.Measure.isChangeOfVariables_const_smul`,
`MeasureTheory.Measure.isChangeOfVariables_skewProduct`). -/
theorem isChangeOfVariables_fluctCoord_smul {g : ℝ} (hg : 0 < g) (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    Measure.IsChangeOfVariables (fun p ↦ fluctCoord hG r L S (Vref p.1) (g • p.2))
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict
        (𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds (g • B)‖ ≤ a₈}))
      (fun p ↦ ENNReal.ofReal (g ^ (#S.starBonds * Module.finrank ℝ (LieSpace hG)) *
        fluctJacobian hG r L S (Vref p.1).toConfig (g • p.2)))
      ((Measure.pi fun _ ↦ haar G).restrict ((fun p ↦ fluctCoord hG r L S (Vref p.1) p.2) ''
        𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈})) := by
  have : NeZero m := ⟨by omega⟩
  set 𝔅 := {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈}
  have h𝒲𝔅 : MeasurableSet (𝒲 ×ˢ 𝔅) :=
    hV.measurableSet.prod (isAdaptedChart_fluctCoord (hG := hG) hL hm hV ha₈').measurableSet_fiber
  -- the scaling `(W, B) ↦ (W, g B)`
  have hσ : Measure.IsChangeOfVariables (fun q : (S.coarse → G.carrier) × _ ↦ (q.1, g • q.2))
      ((Measure.pi fun _ ↦ haar G).prod volume)
      (fun _ ↦ ENNReal.ofReal |g ^ Module.finrank ℝ (S.starBonds → LieSpace hG)|)
      ((Measure.pi fun _ ↦ haar G).prod volume) :=
    Measure.isChangeOfVariables_skewProduct (φ := fun _ ↦ (g • ·))
      ((measurable_const_smul g).comp measurable_snd) measurable_const
      (.of_forall fun _ ↦ Measure.isChangeOfVariables_const_smul
        (volume : Measure (S.starBonds → LieSpace hG)) hg.ne')
  have h := (isChangeOfVariables_fluctCoord hL hm hV ha₈').comp (hσ.restrict_preimage h𝒲𝔅)
    aemeasurable_const (aemeasurable_ofReal_fluctJacobian hL hm hV ha₈')
  refine h.congr_density (.of_forall fun p ↦ ?_)
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [ENNReal.ofReal_mul (by positivity), Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, smul_eq_mul, abs_of_pos (by positivity)]

end WilsonLoop

end CoreLean
