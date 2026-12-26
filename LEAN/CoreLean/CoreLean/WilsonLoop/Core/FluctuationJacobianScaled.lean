module

public import CoreLean.WilsonLoop.Core.FluctuationJacobian
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.PiSMul

/-!
# The change of variables of the coordinates of the fluctuation, scaled by the coupling

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses `thm:fluctuation-coordinates`(iii) with
`B̃ = g B` for a coupling `g > 0`, in `lem:stage-coordinates`(iii) (`eq:stage-jacobian`) and in the
proof of `thm:step-identity`: the domain of the integral over `B` is `g ‖B‖_∞ ≤ a_8`, and the
Jacobian has the factor `g ^ (dim 𝔤 #𝖻'^*)`.  This file states this form of the theorem.

## Main statements

* `CoreLean.WilsonLoop.integral_smul_eq_integral_fluctCoord_smul`:
  `thm:fluctuation-coordinates`(iii) with `B̃ = g B`.
* `CoreLean.WilsonLoop.isChangeOfVariables_fluctCoord_smul`: the same as a change of variables.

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

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`, with `B̃ = g B`** for `g > 0`:
for an integrable function `Φ` of the gauge fields on `𝖻'`, with values in a real normed space,
which vanishes outside the image of `Ψ`, and a bounded Borel function `f` of the gauge fields on
`𝖼'`,

`∫ f(M(V_j)) Φ(V_j) dV_j = ∫_𝒲 f(W) ∫_{g ‖B‖_∞ ≤ a_8} g^{𝖽 #𝖻'^*} 𝒥(W, g B) Φ(Ψ(W, g B)) dB dW`,

`𝖽 = dim 𝔤`.  It is `integral_smul_eq_integral_fluctCoord` with the substitution
`setIntegral_eq_smul_setIntegral_smul_comp_equiv`. -/
theorem integral_smul_eq_integral_fluctCoord_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ} (hg : 0 < g) (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {Φ : (S.fine → G.carrier) → E} (hΦ : Integrable Φ (Measure.pi fun _ ↦ haar G))
    (hΦ0 : ∀ V, (∀ W ∈ 𝒲, ∀ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ →
      fluctCoord hG r L S (Vref W) B ≠ V) → Φ V = 0)
    {f : (S.coarse → G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ Vj, f (coarseAverage hr S (GField.glue S.fine Vj F)) • Φ Vj ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, f W •
        ∫ B in {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds (g • B)‖ ≤ a₈},
          (g ^ (#S.starBonds * Module.finrank ℝ (LieSpace hG)) *
              fluctJacobian hG r L S (Vref W).toConfig (g • B)) •
            Φ (fluctCoord hG r L S (Vref W) (g • B)) ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  rw [integral_smul_eq_integral_fluctCoord hL hm hV ha₈' hΦ hΦ0 hf hfb]
  refine setIntegral_congr_fun hV.measurableSet fun W _ ↦ congrArg (f W • ·) ?_
  refine (setIntegral_eq_smul_setIntegral_smul_comp_equiv volume (Equiv.refl _) hg _ _).trans ?_
  rw [← integral_smul, Fintype.card_coe]
  simp only [smul_smul]
  rfl

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`, with `B̃ = g B`, as a change of
variables**, for `g > 0`: `(W, B) ↦ Ψ(W, g B)` carries `g^{𝖽 #𝖻'^*} 𝒥(W, g B) dB dW` on
`𝒲 × {g ‖B‖_∞ ≤ a_8}` to the product Haar measure on `𝖻'` restricted to the image of `Ψ`,
`𝖽 = dim 𝔤`.  It is `isChangeOfVariables_fluctCoord` composed with the scaling `B ↦ g B`
(`MeasureTheory.Measure.isChangeOfVariables_const_smul`), the measure form of
`integral_smul_eq_integral_fluctCoord_smul`. -/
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
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict Set.univ) :=
    Measure.isChangeOfVariables_prodMk (φ := fun _ ↦ (g • ·))
      ((measurable_const_smul g).comp measurable_snd) measurable_const MeasurableSet.univ
      (.of_forall fun _ ↦ by
        simpa only [Set.preimage_univ, Measure.restrict_univ] using
          Measure.isChangeOfVariables_const_smul (volume : Measure (S.starBonds → LieSpace hG))
            hg.ne')
  rw [Measure.restrict_univ] at hσ
  have h := (isChangeOfVariables_fluctCoord hL hm hV ha₈').comp (hσ.restrict_preimage h𝒲𝔅)
    aemeasurable_const (aemeasurable_ofReal_fluctJacobian hL hm hV ha₈')
  refine h.congr_density (.of_forall fun p ↦ ?_)
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [ENNReal.ofReal_mul (by positivity), Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, smul_eq_mul, abs_of_pos (by positivity)]

end WilsonLoop

end CoreLean
