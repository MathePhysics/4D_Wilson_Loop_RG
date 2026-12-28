module

public import CoreLean.WilsonLoop.Core.StepPolymerSum
public import CoreLean.WilsonLoop.Core.StepTermWeight

@[expose] public section

/-!
# The exponent of the new term with the polymers `P(X)`

Core, the proof of `thm:step-density`, "The terms at scale `n + 1`": at a field of the new term the constants of the integrand (`CoreTerm.stepTermConstant`) times
the exponential of the exponent of the step (`CoreTerm.stepTermExponentAt`) is the exponential of the old exponent at the new background, of the sum of the
polymers `P(X)`, and of a constant which does not depend on the field.

* `CoreTerm.stepExponentConstant`: the constant `E₀^{(n)}(Ω_{n+1}) + ½ N_S log(2π/γ_r) + ∑_c 3d log L`.
* `CoreTerm.stepTermConstant_smul_exp_eq`: the identity.
-/

open Finset MeasureTheory
open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom SequenceAverages WalkBridge PartitionUnity MultiscaleAverages RetainedGauge RetainedVariational RetainedSmallField DomainSeq

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
  (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD) (hγr : 0 ≤ F.γr)
  (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n) (m : ℕ)

variable (T Ω) in
/-- **The constant of the exponent of a step** (Core, the proof of `thm:step-density`): `E₀^{(n)}(Ω_{n+1}) + ½ N_S log(2π/γ_r) + ∑_c 3d log L`, for the value
`cd` of the second term. -/
def stepExponentConstant (cd : ℝ) : ℝ :=
  stepConstant c.historyTests.cubeTest.hG C.toScales n hk T.g (c.historyTests.ε n).toReal ((C.r (n + 1) hk).unionSites Ω) +
    (cd + 3 * Module.finrank ℝ (LieSpace c.historyTests.cubeTest.hG) * #(t.label.stepCoordinateSets T.hLR Ω).coarse * Real.log C.L)

/-- **The exponent of a step with the polymers `P(X)`** (Core, the proof of `thm:step-density`, "The terms at scale `n + 1`"): at a field where the inner
integral is the exponential of the logarithms of `z_in` and of the Gaussian integral, of the outer potentials, and of the terms `𝖤^ã(X)`. -/
theorem stepTermConstant_smul_exp_eq (hT : T.HasReferenceFamilies) {y : t.stepTermField c f T Ω R Λ}
    (hV : IsRealUnitAverage G c.historyTests.cubeTest.r C.L (fieldStep hT y).stepReference.toConfig (t.label.stepCoordinateSets T.hLR Ω).coarse)
    {Ea Ed : Finset (C.pi (n + 1) hk).Idx → ℂ} {Λ₀ Λ' : Finset (scaleGrid (refStep T Ω R Λ).seqDom (n + 1)).Idx}
    {b V Tl : Finset (scaleGrid (refStep T Ω R Λ).seqDom n).Idx → ℂ} {vR vW : Finset A₀.cubes.Idx → ℂ} (hTl : ∀ Y, ¬ IsConn Y → Tl Y = 0)
    {q cd : ℝ} (hq : (q : ℂ) = cd + ∑ X ∈ domains (C.pi (n + 1) hk).num, Ed X)
    (hR : ((weightRemainder (unitComp T Ω R Λ) ((fieldStep hT y).totalOuterForm Λ)
        (compQuad A₀ hγr hSb m (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y))
        ((fieldStep hT y).change ((fieldStep hT y).outerVariable Λ (stepTermAout y))) : ℝ) : ℂ) =
      ∑ X ∈ domains (C.pi (n + 1) hk).num, A₀.remainderTerm (stepGrid (refStep T Ω R Λ).seqDom hj) vR X)
    (hW : ((weightChange (unitComp T Ω R Λ) (compQuad A₀ hγr hSb m (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y))
        ((fieldStep hT y).outerVariable Λ (stepTermAout y)) ((fieldStep hT y).change ((fieldStep hT y).outerVariable Λ (stepTermAout y))) : ℝ) : ℂ) =
      ∑ X ∈ domains (C.pi (n + 1) hk).num, A₀.remainderTerm (stepGrid (refStep T Ω R Λ).seqDom hj) vW X)
    {𝒥 : ℂ} (h𝒥 : 𝒥 = Real.log ((fieldStep hT y).centralFactorIn Λ) + (q : ℂ) +
      ((∑ Y ∈ univ.filter (fun Y => Meets Λ₀ Y ∧ Disjoint (gset (refStep T Ω R Λ).seqDom n Y) (gset (refStep T Ω R Λ).seqDom (n + 1) Λ')), b Y +
          ∑ Y ∈ (domains (scaleCells (refStep T Ω R Λ).seqDom n)).filter
            (fun Y => Disjoint (gset (refStep T Ω R Λ).seqDom n Y) (gset (refStep T Ω R Λ).seqDom (n + 1) Λ')), V Y) +
        (∑ Y, Tl Y + ∑ X ∈ univ.filter (fun X => (scaleGrid (refStep T Ω R Λ).seqDom (n + 1)).Conn X), Ea X))) :
    stepTermConstant hT y • Complex.exp (stepTermExponentAt A₀ hγr hSb m D hT 𝒥 y) =
      Complex.exp (t.exponentAt c D (f.fibrePoint (stepTermFibre y) 1) (fieldStep hT y).background +
        ∑ X ∈ domains (C.pi (n + 1) hk).num, (fieldStep hT y).stepPolymer Λ A₀ Ea Ed Λ₀ Λ' b V Tl vR vW (stepTermAout y) X +
          (stepExponentConstant T Ω cd : ℝ)) := by
  have hz := hV.centralFactor_pos c.historyTests.cubeTest.hG
  have hz1 : (fieldStep hT y).centralFactorIn Λ * (fieldStep hT y).centralFactorOut Λ ≠ 0 := by
    rw [(fieldStep hT y).centralFactorIn_mul_centralFactorOut]
    exact hz.ne'
  have hz2 : 0 < (fieldStep hT y).centralFactorOut Λ :=
    lt_of_le_of_ne (prod_nonneg fun _ _ => inv_nonneg.2 (abs_nonneg _)) (right_ne_zero_of_mul hz1).symm
  have h1 := HistoryTests.BoundaryChangeStep.sum_stepPolymer (S := fieldStep hT y) (Λ := Λ) A₀ hV (Ea := Ea) (Ed := Ed) (Λ₀ := Λ₀) (Λ' := Λ') (b := b) (V := V)
    (vR := vR) (vW := vW) hTl hq hR hW
  unfold stepTermConstant
  rw [Complex.real_smul, Complex.ofReal_mul, ← Real.exp_log hz2, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  unfold stepTermExponentAt stepExponentConstant
  rw [h𝒥, Complex.ofReal_add]
  have h2 : ((cd + 3 * Module.finrank ℝ (LieSpace c.historyTests.cubeTest.hG) * #(t.label.stepCoordinateSets T.hLR Ω).coarse * Real.log C.L : ℝ) : ℂ) =
      ((cd + 3 * Module.finrank ℝ (LieSpace c.historyTests.cubeTest.hG) *
        #(t.label.stepCoordinateSets T.hLR (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).region).coarse * Real.log C.L : ℝ) : ℂ) := rfl
  linear_combination h1 - h2

end CoreTerm

end WilsonLoop

end CoreLean

end
