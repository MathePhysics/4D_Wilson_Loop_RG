module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Prod
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral

@[expose] public section

/-!
# Averaging a weight along the orbits of a measure-preserving family

Let a probability measure `ν` on `K` average a measurable family of maps `T k : X → X`, each of
which preserves a measure `μ` on `X`.  For every function `F` which is invariant under the maps,
a weight `w` may be replaced in `∫ w • F dμ` by its average along the orbits:
`∫ w • F dμ = ∫ (∫ w (T k x) dν(k)) • F dμ`.
The proof is the invariance of `μ` and Fubini's theorem on `ν × μ`:
`∫ w • F dμ = ∫∫ w (T k x) • F (T k x) dν(k) dμ(x) = ∫ (∫ w (T k x) dν(k)) • F x dμ(x)`.
If the average of `w` along the orbits is one, this inserts `w`: `∫ F dμ = ∫ w • F dμ`.
The typical case is the action of a compact group `K` with its normalised Haar measure `ν`.  The
insertion puts a gauge fixing into the integral of a gauge invariant function (Balaban Core,
`thm:step-identity`, proof, the paragraph on the gauge fixing, with `lem:gauge-fixing`); the
averaging replaces the gauge fixings `𝗀_j ψ_j` of the stages by their averages `θ̄_j`
(`lem:r-decomposition`, proof).

## Main statements

* `MeasureTheory.measurePreserving_uncurry_of_ae_map_eq`: the map `(k, x) ↦ T k x` sends
  `ν × μ` to `μ`.
* `MeasureTheory.integral_smul_eq_integral_integral_comp_smul`:
  `∫ w • F dμ = ∫ (∫ w (T k x) dν(k)) • F dμ` for a measurable family of maps preserving `μ`.
* `MeasureTheory.integral_eq_integral_smul_of_integral_comp_eq_one`: `∫ F dμ = ∫ w • F dμ` if the
  average of `w` along the orbits is one.
* `MeasureTheory.integral_eq_integral_smul_of_smulInvariantMeasure`: the same for an action whose
  maps preserve `μ` (`SMulInvariantMeasure`), the averaging over a compact group.

## Implementation notes

The only integrability hypothesis is that of `w • F`; no measurability of `w` or `F` itself is
needed.  The invariance of `F` and the average of `w` are asked almost everywhere, the maps `T k`
need to preserve `μ` for `ν`-almost every `k` only, and no group structure is used: the family need
not come from an action.  The space `E` need not be complete (both integrals then vanish).

A Mathlib candidate, for `Mathlib/MeasureTheory/Group/Action.lean` or next to
`MeasureTheory.MeasurePreserving.skew_product`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `thm:step-identity` (proof),
  `lem:gauge-fixing`, `lem:r-decomposition` (proof).
-/

namespace MeasureTheory

open Measure Function

variable {K X E : Type*} [MeasurableSpace K] [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure X} {ν : Measure K}

/-- **The averaged family preserves `μ`**: if a probability measure `ν` averages a measurable family
of maps `T k`, almost each of which preserves `μ`, then `(k, x) ↦ T k x` sends `ν × μ` to `μ`. -/
theorem measurePreserving_uncurry_of_ae_map_eq [SFinite μ] [IsProbabilityMeasure ν]
    {T : K → X → X} (hT : Measurable (uncurry T)) (hTμ : ∀ᵐ k ∂ν, map (T k) μ = μ) :
    MeasurePreserving (uncurry T) (ν.prod μ) μ :=
  measurePreserving_snd.comp ((MeasurePreserving.id ν).skew_product hT hTμ)

/-- **A weight may be replaced by its average along the orbits.**  Let `ν` be a probability
measure on `K` and `T k : X → X` a measurable family of maps of which almost each preserves `μ`.
If `F` is invariant, `F (T k x) = F x`, then `∫ w • F dμ = ∫ (∫ w (T k x) dν(k)) • F dμ`. -/
theorem integral_smul_eq_integral_integral_comp_smul [SFinite μ] [IsProbabilityMeasure ν]
    {T : K → X → X} (hT : Measurable (uncurry T)) (hTμ : ∀ᵐ k ∂ν, map (T k) μ = μ) {w : X → ℝ}
    {F : X → E} (hF : ∀ᵐ x ∂μ, ∀ᵐ k ∂ν, F (T k x) = F x)
    (hwF : Integrable (fun x ↦ w x • F x) μ) :
    ∫ x, w x • F x ∂μ = ∫ x, (∫ k, w (T k x) ∂ν) • F x ∂μ := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hTp := measurePreserving_uncurry_of_ae_map_eq hT hTμ
  calc ∫ x, w x • F x ∂μ = ∫ p, w (uncurry T p) • F (uncurry T p) ∂ν.prod μ :=
        (hTp.integral_comp_of_aestronglyMeasurable hwF.1).symm
    _ = ∫ x, ∫ k, w (T k x) • F (T k x) ∂ν ∂μ :=
        integral_prod_symm _ (hTp.integrable_comp_of_integrable hwF)
    _ = ∫ x, (∫ k, w (T k x) ∂ν) • F x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hF] with x hFx
        rw [integral_congr_ae (hFx.mono fun k hk ↦ by rw [hk]), integral_smul_const]

/-- **A weight of average one can be inserted into the integral of an invariant function.**
Let `ν` be a probability measure on `K`, `T k : X → X` a measurable family of maps of which almost
each preserves `μ`, and `w` a weight with `∫ w (T k x) dν(k) = 1` for almost every `x`.  If `F` is
invariant, `F (T k x) = F x`, then `∫ F dμ = ∫ w • F dμ`. -/
theorem integral_eq_integral_smul_of_integral_comp_eq_one [SFinite μ] [IsProbabilityMeasure ν]
    {T : K → X → X} (hT : Measurable (uncurry T)) (hTμ : ∀ᵐ k ∂ν, map (T k) μ = μ) {w : X → ℝ}
    (hw : ∀ᵐ x ∂μ, ∫ k, w (T k x) ∂ν = 1) {F : X → E} (hF : ∀ᵐ x ∂μ, ∀ᵐ k ∂ν, F (T k x) = F x)
    (hwF : Integrable (fun x ↦ w x • F x) μ) :
    ∫ x, F x ∂μ = ∫ x, w x • F x ∂μ := by
  rw [integral_smul_eq_integral_integral_comp_smul hT hTμ hF hwF]
  exact integral_congr_ae (hw.mono fun x hx ↦ by simp only [hx, one_smul])

/-- **Averaging over a group action**: if `K` acts measurably on `X`, preserving `μ`, and `ν` is a
probability measure on `K` (the normalised Haar measure of a compact group), then
`∫ F dμ = ∫ w • F dμ` for every almost invariant `F` and every weight `w` with
`∫ w (k • x) dν(k) = 1` for almost every `x`. -/
theorem integral_eq_integral_smul_of_smulInvariantMeasure [SMul K X] [MeasurableSMul₂ K X]
    [SMulInvariantMeasure K X μ] [SFinite μ] [IsProbabilityMeasure ν] {w : X → ℝ}
    (hw : ∀ᵐ x ∂μ, ∫ k, w (k • x) ∂ν = 1) {F : X → E}
    (hF : ∀ᵐ x ∂μ, ∀ᵐ k ∂ν, F (k • x) = F x) (hwF : Integrable (fun x ↦ w x • F x) μ) :
    ∫ x, F x ∂μ = ∫ x, w x • F x ∂μ :=
  integral_eq_integral_smul_of_integral_comp_eq_one (T := (· • ·)) measurable_smul
    (.of_forall fun k ↦ (measurePreserving_smul k μ).map_eq) hw hF hwF

end MeasureTheory
