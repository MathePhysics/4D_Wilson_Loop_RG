import CoreLean.WilsonLoop.Core.FluctuationCoordinates
import CoreLean.WilsonLoop.GaugeGroup.HaarDensity

/-!
# The Jacobian of the coordinates of the fluctuation

The change of variables `V_j = Ψ(W, B̃)` of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:fluctuation-field`) carries the Haar measure of
`V_j` to `𝒥(W, B̃) dB̃ dW` (`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`), with the
Jacobian `eq:jacobian` built on the density `σ` of the Haar measure in exponential coordinates
(`lem:haar-density`, `GaugeGroup/HaarDensity.lean`).  The coordinates `Ψ` and parts (i), (ii) of the
theorem are in `Core/FluctuationCoordinates.lean`.

## Main definitions

* `CoreLean.WilsonLoop.linearisingDet`: `det(I - h ∂D̃/∂B (C B̃))`, the determinant of a real
  linear map of the functions on `𝖻'` with values in `𝔤`.
* `CoreLean.WilsonLoop.fluctJacobian`: the Jacobian `𝒥(W, B̃)` (`eq:jacobian`), with the factors
  `centralFactor` (`Core/RealUnitAverage.lean`) and `linearisingDet`.

## Main statements

* `CoreLean.WilsonLoop.integral_eq_integral_fluctCoord`: `thm:fluctuation-coordinates`(iii),
  `eq:fluctuation-jacobian`, sorried.

## Implementation notes

* The determinants of `eq:jacobian`, "of real linear maps of `𝔤`", are those of the compressions
  (`compressForms`, `GaugeGroup.LieSpace.compress`) of the maps `L q_c` and `h ∂D̃/∂B`, which are
  their restrictions where they preserve `𝔤`.

## References

* Core, `lem:haar-density`, `thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`,
  `eq:jacobian`.
-/

open MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

open GaugeGroup

namespace WilsonLoop

section Jacobian

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ)
  [NeZero (L * m)] (S : CoordinateSets L m)

/-- **The determinant of the linearising transformation** (Core, `eq:jacobian`, the last factor):
`det(I - h_W ∂D̃_W/∂B (C_W B̃))`, the determinant of a real linear map of the functions on `𝖻'`
with values in `𝔤`.  `h_W ∂D̃_W/∂B` is the complex derivative of `B ↦ h_W D̃_W(B)`, which reads
`D̃_W(B)` on `𝖼'` only (`unitH_congr`), where it is holomorphic
(`IsCoordinateSetting.differentiableOn_unitD_apply`). -/
def linearisingDet (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) : ℝ :=
  LinearMap.det (LinearMap.id - compressForms hG S.fine S.fine
    ((fderiv ℂ (fun B ↦ unitH r L V S.coarse (unitD r L V B))
      (unitProj r L V S.coarse (lieForm hG S.starBonds B))).toLinearMap.restrictScalars ℝ))

/-- **The Jacobian `𝒥(W, B̃)`** (Core, `eq:jacobian`), at the reference configuration
`V = V^ref_W`:

`𝒥 = ∏_{c ∈ 𝖼'} (σ₀ |det(L q_c)|)⁻¹ ∏_{b ∈ 𝖻'} σ(B'_W(B̃)(b)) det(I - h_W ∂D̃_W/∂B (C_W B̃))`,

the first product being `σ₀^{-#𝖼'}` times the factor of the central bonds (`centralFactor`), with
the determinants of the real linear maps `L q_c` of `𝔤` (`unitQcLie`), the last determinant that
of a real linear map of the functions on `𝖻'` with values in `𝔤` (`linearisingDet`).  The three
factors come from the elimination of the central bonds, from the density of the Haar measure, and
from the linearising transformation. -/
def fluctJacobian [CompactSpace G.carrier] (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) : ℝ :=
  (haarDensityZero hG ^ S.coarse.card)⁻¹ * centralFactor hG r L V S.coarse *
    (∏ b, haarDensity hG (linearisedField hG r L S V B b)) * linearisingDet hG r L S V B

end Jacobian

/-! ### `thm:fluctuation-coordinates`(iii) -/

section Theorem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ} {r : ℝ}
  {hr : G.IsLogRadius r} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}
  {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)}
  {Vref : (S.coarse → G.carrier) → GField G (L * m)} {a₈ : ℝ}

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`**: for a bounded Borel function
`Φ` of the gauge fields on `𝖻'` which vanishes outside the image of `Ψ` and a bounded Borel function
`f` of the gauge fields on `𝖼'`,

`∫ f(M(V_j)) Φ(V_j) dV_j = ∫_𝒲 f(W) ∫_{‖B̃‖_∞ ≤ a_8} Φ(Ψ(W, B̃)) 𝒥(W, B̃) dB̃ dW`,

with the product Haar measures on `𝖻'` and `𝖼'` and the product Lebesgue measure on the functions
on `𝖻'^*` with values in `𝔤`. -/
theorem integral_eq_integral_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref) (ha₈ : 0 < a₈)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {Φ : (S.fine → G.carrier) → ℝ} (hΦ : Measurable Φ) (hΦb : ∃ C, ∀ V, |Φ V| ≤ C)
    (hΦ0 : ∀ V, (∀ W ∈ 𝒲, ∀ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ →
      fluctCoord hG r L S (Vref W) B ≠ V) → Φ V = 0)
    {f : (S.coarse → G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ Vj, f (coarseAverage hr S (GField.glue S.fine Vj F)) * Φ Vj ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, f W * ∫ B in {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈},
        Φ (fluctCoord hG r L S (Vref W) B) * fluctJacobian hG r L S (Vref W).toConfig B
          ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  sorry

end Theorem

end WilsonLoop

end CoreLean
