module

public import CoreLean.WilsonLoop.GaugeGroup.AdaptedChart
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ChangeOfVariables
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityIntegral

/-!
# The adapted chart as a change of variables (Core, `thm:fluctuation-coordinates`(iii))
-/


@[expose] public section

open MeasureTheory Metric Set Filter Topology Function

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

open GaugeGroup

namespace WilsonLoop


section AdaptedChart

variable {G : GaugeGroup N} (hG : G.LieInput) {β σ κ : Type*}
  (e : σ ⊕ κ ≃ β)


namespace IsAdaptedChart

variable {hG e} {M : (β → G.carrier) → κ → G.carrier}
  {𝒲 : Set (κ → G.carrier)} {𝔅 : Set (σ → LieSpace hG)}
  {Ψ : (κ → G.carrier) → (σ → LieSpace hG) → β → G.carrier}
  {D : (β → G.carrier) → (β → LieSpace hG) →L[ℝ] (κ → LieSpace hG)}
  (hΨ : IsAdaptedChart hG e M 𝒲 𝔅 Ψ D)
include hΨ

variable [CompactSpace G.carrier]

variable [Fintype β] [Fintype σ] [Fintype κ]

/-- **The adapted chart is a change of variables** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): `Ψ` carries `𝒥(W, B) dB dW` on `𝒲 × 𝔅` to the product of the
Haar measures restricted to the image of `Ψ` (`map_withDensity_chartJacobian`). -/
theorem isChangeOfVariables :
    Measure.IsChangeOfVariables (uncurry Ψ)
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict (𝒲 ×ˢ 𝔅))
      (fun p ↦ ENNReal.ofReal (chartJacobian hG e Ψ D p.1 p.2))
      ((Measure.pi fun _ ↦ haar G).restrict (uncurry Ψ '' 𝒲 ×ˢ 𝔅)) :=
  ⟨(hΨ.continuousOn.aemeasurable (hΨ.measurableSet_base.prod hΨ.measurableSet_fiber)).mono_ac
    (withDensity_absolutelyContinuous _ _), hΨ.map_withDensity_chartJacobian⟩

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability in adapted coordinates** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): a function `g` of the gauge fields on `β`, with values in a
real normed space, is integrable on the image of `Ψ` if and only if
`(W, B) ↦ 𝒥(W, B) g(Ψ(W, B))` is integrable on `𝒲 × 𝔅`. -/
theorem integrableOn_image_iff_integrableOn_chartJacobian_smul (g : (β → G.carrier) → E) :
    IntegrableOn g (uncurry Ψ '' 𝒲 ×ˢ 𝔅) (Measure.pi fun _ ↦ haar G) ↔
      IntegrableOn (fun p ↦ chartJacobian hG e Ψ D p.1 p.2 • g (Ψ p.1 p.2)) (𝒲 ×ˢ 𝔅)
        ((Measure.pi fun _ ↦ haar G).prod volume) :=
  have h𝒲𝔅 := hΨ.measurableSet_base.prod hΨ.measurableSet_fiber
  integrableOn_image_iff_integrableOn_smul_of_map_withDensity h𝒲𝔅
    (hΨ.continuousOn.measurableEmbedding h𝒲𝔅 hΨ.injOn) hΨ.aemeasurable_chartJacobian
    (fun _ _ ↦ chartJacobian_nonneg hG e Ψ D _ _) hΨ.map_withDensity_chartJacobian g

/-- **The Haar measure in adapted coordinates, for vector-valued functions** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): for every function `g` of the gauge fields on `β` with values
in a real normed space, the integral of `g` over the image of `Ψ` is the integral of
`𝒥(W, B) g(Ψ(W, B))` over `𝒲 × 𝔅`.  No integrability is assumed, and no `CompleteSpace`, as in
Mathlib; for a space which is not complete both sides are `0`. -/
theorem integral_image_eq_integral_chartJacobian_smul (g : (β → G.carrier) → E) :
    ∫ V in uncurry Ψ '' 𝒲 ×ˢ 𝔅, g V ∂(Measure.pi fun _ ↦ haar G) =
      ∫ p in 𝒲 ×ˢ 𝔅, chartJacobian hG e Ψ D p.1 p.2 • g (Ψ p.1 p.2)
        ∂((Measure.pi fun _ ↦ haar G).prod volume) :=
  have h𝒲𝔅 := hΨ.measurableSet_base.prod hΨ.measurableSet_fiber
  integral_image_eq_integral_smul_of_map_withDensity h𝒲𝔅
    (hΨ.continuousOn.measurableEmbedding h𝒲𝔅 hΨ.injOn) hΨ.aemeasurable_chartJacobian
    (fun _ _ ↦ chartJacobian_nonneg hG e Ψ D _ _) hΨ.map_withDensity_chartJacobian g

/-- **The Haar measure in adapted coordinates, as an iterated integral** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): for a function `g` of the gauge fields on `β` with values in a
real normed space, integrable on the image of `Ψ`,

`∫_{Ψ(𝒲 × 𝔅)} g dV = ∫_𝒲 ∫_𝔅 𝒥(W, B) g(Ψ(W, B)) dB dW`.

It is the form of `lintegral_eq` for the Bochner integral. -/
theorem integral_image_eq_integral_integral_chartJacobian_smul {g : (β → G.carrier) → E}
    (hg : IntegrableOn g (uncurry Ψ '' 𝒲 ×ˢ 𝔅) (Measure.pi fun _ ↦ haar G)) :
    ∫ V in uncurry Ψ '' 𝒲 ×ˢ 𝔅, g V ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, ∫ B in 𝔅, chartJacobian hG e Ψ D W B • g (Ψ W B)
        ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  rw [hΨ.integral_image_eq_integral_chartJacobian_smul]
  exact setIntegral_prod _ ((hΨ.integrableOn_image_iff_integrableOn_chartJacobian_smul g).1 hg)

end Bochner

end IsAdaptedChart

end AdaptedChart

end WilsonLoop

end CoreLean
