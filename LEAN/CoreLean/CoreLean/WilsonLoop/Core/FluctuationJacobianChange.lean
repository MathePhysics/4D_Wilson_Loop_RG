module

public import CoreLean.WilsonLoop.Core.FluctuationJacobian
public import CoreLean.WilsonLoop.GaugeGroup.AdaptedChartVariables

/-!
# The fluctuation coordinates as a change of variables (Core, `eq:fluctuation-jacobian`)
-/


@[expose] public section

open MeasureTheory Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open GaugeGroup

namespace WilsonLoop

section Jacobian

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ)
  [NeZero (L * m)] (S : CoordinateSets L m)

end Jacobian


section LinearisingDet

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} [NeZero m] {r : ℝ} {L : ℕ}
  [NeZero (L * m)] {S : CoordinateSets L m} {F V : Config N (L * m)}

end LinearisingDet


section Theorem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ} {r : ℝ}
  {hr : G.IsLogRadius r} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}
  {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)}
  {Vref : (S.coarse → G.carrier) → GField G (L * m)} {a₈ : ℝ}

namespace IsReferenceFamily

end IsReferenceFamily

/-- On the domain `𝒲 × {‖B‖_∞ ≤ a_8}` the Jacobian of the adapted chart `Ψ` is `𝒥`
(`chartJacobian_eq_fluctJacobian`), as densities. -/
theorem ofReal_chartJacobian_ae_eq_fluctJacobian [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    (fun p ↦ ENNReal.ofReal (chartJacobian hG (S.bondEquiv hL)
        (fun W B ↦ fluctCoord hG r L S (Vref W) B) (averageChartDeriv hG r S F) p.1 p.2)) =ᵐ[
      ((Measure.pi fun _ ↦ haar G).prod volume).restrict
        (𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈})]
      fun p ↦ ENNReal.ofReal (fluctJacobian hG r L S (Vref p.1).toConfig p.2) := by
  have hΨ := isAdaptedChart_fluctCoord (hG := hG) hL hm hV ha₈'
  filter_upwards [ae_restrict_mem (hV.measurableSet.prod hΨ.measurableSet_fiber)] with p hp
  rw [chartJacobian_eq_fluctJacobian hL hm hV ha₈' hp.1 hp.2]

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`, as a change of variables**: the
coordinates `(W, B̃) ↦ Ψ(W, B̃)` carry `𝒥(W, B̃) dB̃ dW` on `𝒲 × {‖B̃‖_∞ ≤ a_8}`, with the product
Haar measure on `𝖼'` and the product Lebesgue measure on the functions on `𝖻'^*` with values in
`𝔤`, to the product Haar measure on `𝖻'` restricted to the image of `Ψ`.  It is the measure form of
`integral_smul_eq_integral_fluctCoord`. -/
theorem isChangeOfVariables_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    Measure.IsChangeOfVariables (fun p ↦ fluctCoord hG r L S (Vref p.1) p.2)
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict
        (𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈}))
      (fun p ↦ ENNReal.ofReal (fluctJacobian hG r L S (Vref p.1).toConfig p.2))
      ((Measure.pi fun _ ↦ haar G).restrict ((fun p ↦ fluctCoord hG r L S (Vref p.1) p.2) ''
        𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈})) :=
  have : NeZero m := ⟨by omega⟩
  (isAdaptedChart_fluctCoord (hG := hG) hL hm hV ha₈').isChangeOfVariables.congr_density
    (ofReal_chartJacobian_ae_eq_fluctJacobian hL hm hV ha₈')

/-- The density `𝒥` of the change of variables `isChangeOfVariables_fluctCoord` is almost
everywhere measurable. -/
theorem aemeasurable_ofReal_fluctJacobian (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    AEMeasurable (fun p ↦ ENNReal.ofReal (fluctJacobian hG r L S (Vref p.1).toConfig p.2))
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict
        (𝒲 ×ˢ {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈})) :=
  have : NeZero m := ⟨by omega⟩
  (isAdaptedChart_fluctCoord (hG := hG) hL hm hV ha₈').aemeasurable_chartJacobian.congr
    (ofReal_chartJacobian_ae_eq_fluctJacobian hL hm hV ha₈')

end Theorem

end WilsonLoop

end CoreLean
