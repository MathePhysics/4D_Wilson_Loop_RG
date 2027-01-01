module

import CoreLean.RetainedPotentialFormula
import CoreLean.RetainedTripleSetGradientSource
public import CoreLean.WilsonLoop.Core.ParameterGradientDivergence
import CoreLean.WilsonLoop.Core.StabilizerPotential

/-!
# The gradient of a triple at an ambient one-form

## Main statements

* `ParameterFamilies.gradientForm_eq_of_mem_lieCStabilizer` computes the trace gradient for
  links stabilizing `𝔤ᶜ` at any Lie-valued form where `𝖣` is analytic.
* `ParameterFamilies.isGradientSourceAt_of_mem_lieCStabilizer` gives the divergence
  representation at every bond. Both formulas specialize to links in `Gᶜ`.

## Implementation notes

The potential uses the quadratic correction on ambient forms. Along Lie-valued rays it
agrees with the correction formed after projection to the complex Lie algebra. Using this
extension in the derivative makes both transpose terms Lie-valued. Thus the gradient
identity on Lie-valued directions gives an equality of forms without any support restriction.

## References

* Core `def:operator-triple`, `lem:potential-gradients`, `eq:potential-gradients`,
  `lem:cubic-gradient`.
* Supplement `prop:two-run-gradients`, `eq:gradient-representation`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SequenceAverages WalkLocal WalkFamilies PairConcrete ConcretePairing SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {S : SeqDom} {m n : ℕ} {κ : ℝ} (E : ParameterFamilies S hG m n κ)
  (Yc : Set (Tor (ellT S.L S.mT))) (σ : Finset (Tor (ellT S.L S.mT)))
  (s : Tor (ellT S.L S.mT) → ℂ) (Φ : Quad S N) (X : Form1 N (SequenceAverages.N0 S))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Z" => ZSigma E.hD m n Yc σ
local notation "Rows" => (retainedTripleSetRows (S := S) Z → Mat)
local notation "𝖣" => E.linearise Yc σ s Φ
local notation "𝖣₃" => (fun W ↦ 𝖣 W -
  retainedTripleSetQuadratic (S := S) Z Φ.U
    (Subtype.val (retainedLieProjection hG W)) (Subtype.val (retainedLieProjection hG W)))
local notation "A" => E.unshift Yc σ s Φ X
local notation "Hν" => (Subtype.val (RetainedTripleSetOperators.H (E.operators Yc σ s Φ) (𝖣 X)))
local notation "P" => piF1 hG (Set.univ : Set (Site (SequenceAverages.N0 S)))
local notation "H" => retainedTripleSetLift hG Z (E.operators Yc σ s Φ)
local notation "Lie" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Y" => CoreLean.N0 (aC S) hG Φ.U A
local notation "R" => Y - hessOp (aC S) hG Φ.U Hν -
  E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣 X) (Y + hessOp (aC S) hG Φ.U A) -
  E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣₃ X) Φ.J

/-- In Core `def:operator-triple`, the row projection in the ambient lift fixes the
linearising correction, including its default value when no solution is chosen. -/
private theorem retainedTripleSetLift_linearise : H (𝖣 X) = Hν := by
  have hrow : piFun hG (retainedTripleSetRows (S := S) Z) (𝖣 X) = 𝖣 X := by
    unfold linearise
    split
    next h => exact funext fun c ↦ RelativeAverage.piProj_self hG (h.choose_spec.1 c)
    next => exact map_zero _
  change ((E.operators Yc σ s Φ).H (piFun hG _ (𝖣 X))).val = _
  rw [hrow]

/-- A correction that reads only the Lie projection has a Lie-valued transpose term
in Core `eq:potential-gradients`. -/
private theorem piF1_liftTranspose_fderiv {D : Forms → Rows} (hD : AnalyticAt ℂ D X)
    (hproj : ∀ W, D (P W) = D W) (J : Forms) :
    P (E.liftTranspose Yc σ s Φ (fderiv ℂ D X) J) =
      E.liftTranspose Yc σ s Φ (fderiv ℂ D X) J := by
  refine sub_eq_zero.mp ((pairForm1_nondegenerate (a0_pos S)).2 _ fun B ↦ ?_)
  have hd : fderiv ℂ D X (P B) = fderiv ℂ D X B := by
    refine (retainedPotential_ray_derivative hD (P B)).unique ?_
    refine (retainedPotential_ray_derivative hD B).congr_of_eventuallyEq ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    dsimp only
    rw [← hproj (X + t • P B), ← hproj (X + t • B), map_add, map_add, map_smul,
      map_smul, piF1_idem]
  rw [map_sub, sub_eq_zero, ← CriticalSequence.piF1_symm, liftTranspose_pair,
    liftTranspose_pair, hd]

/-- Differentiate the potential along Lie-valued rays as in Core `lem:potential-gradients`.
These directions determine the Lie projection of the expression on the right. -/
private theorem gradientForm_eq_piF1_stabilizer (hV : ∀ i x, Φ.U i x ∈ G.lieCStabilizer)
    (hX : ∀ μ x, X μ x ∈ G.lieC) (hD : AnalyticAt ℂ 𝖣 X) (hD₃ : AnalyticAt ℂ 𝖣₃ X) :
    E.gradientForm Yc σ s Φ X = P (R) := by
  let a : Lie := ⟨X, hX⟩
  let Ψ (W : Lie) :=
    retainedTripleSetPotential hG Z Φ.U Φ.J (E.operators Yc σ s Φ) 𝖣 W.val
  have hΨ : AnalyticAt ℂ Ψ a :=
    retainedTripleSet_potential_analytic hG Z Φ.U Φ.J (E.operators Yc σ s Φ) 𝖣 a hD
  have hH (ν : Rows) : H ν ∈ Lie :=
    retainedTripleFineSpace_mem_lie hG Z
      ((E.operators Yc σ s Φ).H (piFun hG (retainedTripleSetRows Z) ν))
  have ha : retainedLieProjection hG X = a := retainedLieProjection_self hG a
  rw [gradientForm, ha]
  refine retainedPotentialGradient_of_directions hG hΨ (R) fun B ↦ ?_
  -- The potential itself uses the unprojected quadratic correction.
  let D₃ (W : Forms) := 𝖣 W - retainedTripleSetQuadratic Z Φ.U W W
  have hd₃ : HasDerivAt (fun t : ℂ ↦ D₃ (X + t • B.val)) (fderiv ℂ 𝖣₃ X B.val) 0 := by
    refine (retainedPotential_ray_derivative hD₃ B.val).congr_of_eventuallyEq ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have h : retainedLieProjection hG (X + t • B.val) = a + t • B :=
      retainedLieProjection_self hG (a + t • B)
    dsimp only [D₃]
    rw [h]
    rfl
  have hRay := hasDerivAt_Vpot_hess_of_mem_lieCStabilizer (aC S) hG (aC_ne S) hV Φ.J H hH 𝖣 D₃
    a.property B.property (retainedPotential_ray_derivative hD B.val) hd₃
  refine hRay.congr_deriv ?_
  rw [map_sub, map_sub, liftTranspose_pair, liftTranspose_pair]
  rw [E.retainedTripleSetLift_linearise Yc σ s Φ X]
  rfl

/-- First line of Core `eq:potential-gradients` for an ambient triple (`def:operator-triple`)
with links stabilizing `𝔤ᶜ`. Analyticity at the Lie-valued form is assumed here
(expected from Supplement `lem:two-run-linearising` in `prop:two-run-gradients`). -/
theorem gradientForm_eq_of_mem_lieCStabilizer (hV : ∀ i x, Φ.U i x ∈ G.lieCStabilizer)
    (hX : ∀ μ x, X μ x ∈ G.lieC) (hD : AnalyticAt ℂ 𝖣 X) :
    E.gradientForm Yc σ s Φ X =
      CoreLean.N0 (aC S) hG Φ.U A - hessOp (aC S) hG Φ.U Hν -
        E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣 X)
          (CoreLean.N0 (aC S) hG Φ.U A + hessOp (aC S) hG Φ.U A) -
        E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣₃ X) Φ.J := by
  have hP : AnalyticAt ℂ (fun W : Forms ↦ (retainedLieProjection hG W).val) X :=
    ((lieForms hG).subtypeL.comp (retainedLieProjection hG)).analyticAt X
  have hD₃ : AnalyticAt ℂ 𝖣₃ X := by
    refine hD.sub ?_
    exact ((retainedTripleSetQuadraticL Z Φ.U).analyticAt_bilinear _).comp_of_eq
      (hP.prod hP) rfl
  have hp (W : Forms) : 𝖣 (P W) = 𝖣 W := by
    change 𝖣 (retainedLieProjection hG W).val = 𝖣 W
    unfold linearise
    rw [retainedLieProjection_self]
  have hp₃ (W : Forms) : 𝖣₃ (P W) = 𝖣₃ W := by
    have h : retainedLieProjection hG (P W) = retainedLieProjection hG W :=
      retainedLieProjection_self hG (retainedLieProjection hG W)
    dsimp only
    rw [hp, h]
  have hH : Hν ∈ Lie := retainedTripleFineSpace_mem_lie hG Z _
  have hA : A ∈ Lie := (lieForms hG).sub_mem hX hH
  have hY : Y - hessOp (aC S) hG Φ.U Hν ∈ Lie :=
    (lieForms hG).sub_mem (N0_mem_of_mem_lieCStabilizer (aC S) hG hV hA)
      (hessOp_mem_of_mem_lieCStabilizer (aC S) hG hV hH)
  have hfix : P (Y - hessOp (aC S) hG Φ.U Hν) = Y - hessOp (aC S) hG Φ.U Hν :=
    congrArg Subtype.val (retainedLieProjection_self hG ⟨_, hY⟩)
  rw [E.gradientForm_eq_piF1_stabilizer Yc σ s Φ X hV hX hD hD₃, map_sub, map_sub, hfix,
    E.piF1_liftTranspose_fderiv Yc σ s Φ X hD hp,
    E.piF1_liftTranspose_fderiv Yc σ s Φ X hD₃ hp₃]

/-- Supplement `eq:gradient-representation` at every bond for links stabilizing `𝔤ᶜ`.
Analyticity at the Lie-valued form is assumed here (expected from `lem:two-run-linearising`). -/
theorem isGradientSourceAt_of_mem_lieCStabilizer (hV : ∀ i x, Φ.U i x ∈ G.lieCStabilizer)
    (hX : ∀ μ x, X μ x ∈ G.lieC) (hD : AnalyticAt ℂ 𝖣 X) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : E.IsGradientSourceAt Yc σ s Φ X μ x := by
  apply (E.isGradientSourceAt_iff Yc σ s Φ X μ x).2
  rw [E.gradientForm_eq_of_mem_lieCStabilizer Yc σ s Φ X hV hX hD]

/-- First line of Core `eq:potential-gradients` for the triple of `def:operator-triple`
with links in `Gᶜ`, at any Lie-valued form where the linearising map is analytic. -/
theorem gradientForm_eq_of_analyticAt (hV : ∀ i x, Φ.U i x ∈ G.complexified)
    (hX : ∀ μ x, X μ x ∈ G.lieC) (hD : AnalyticAt ℂ 𝖣 X) :
    E.gradientForm Yc σ s Φ X =
      CoreLean.N0 (aC S) hG Φ.U A - hessOp (aC S) hG Φ.U Hν -
        E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣 X)
          (CoreLean.N0 (aC S) hG Φ.U A + hessOp (aC S) hG Φ.U A) -
        E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣₃ X) Φ.J :=
  E.gradientForm_eq_of_mem_lieCStabilizer Yc σ s Φ X
    (fun i x ↦ GaugeGroup.complexified_le_lieCStabilizer hG (hV i x)) hX hD

/-- Supplement `eq:gradient-representation` at every bond for links in `Gᶜ`, assuming
analyticity of the linearising map at the given Lie-valued form. -/
theorem isGradientSourceAt_of_analyticAt (hV : ∀ i x, Φ.U i x ∈ G.complexified)
    (hX : ∀ μ x, X μ x ∈ G.lieC) (hD : AnalyticAt ℂ 𝖣 X) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : E.IsGradientSourceAt Yc σ s Φ X μ x :=
  E.isGradientSourceAt_of_mem_lieCStabilizer Yc σ s Φ X
    (fun i x ↦ GaugeGroup.complexified_le_lieCStabilizer hG (hV i x)) hX hD μ x

end CoreLean.WilsonLoop.ParameterFamilies
