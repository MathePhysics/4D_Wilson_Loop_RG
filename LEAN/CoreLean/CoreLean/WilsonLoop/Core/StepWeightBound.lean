module

public import CoreLean.WilsonLoop.Core.StepTermWeight

/-!
# The bound of the density of a component of the new term

The density of a component of `Z_{n+1}` in the new term of a step is a product of the densities of
the components of `Z_n`, of tests with values in `[0, 1]`, of the factor of `ζ(Ω^c_{n+1})`, and of
the Gaussian weight of the outer variable.  It is at most the product of the first, the third, and
of the Gaussian `e^{-γ/4 ∑_b |A(b)|²}`, and where it does not vanish neither do the factors of the
old tests and of `𝟏_reg` (Core, the proof of `lem:step-component-factor`, "the measure").

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.stepLocalWeights_val_le`: the bound.
* `CoreLean.WilsonLoop.CoreTerm.factors_ne_zero_of_stepLocalWeights`: the factors do not vanish.

## References

* Core, `lem:step-component-factor`, `eq:step-operation`, `lem:component-weight`(i).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k} {mw : ℕ}
  {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM}
  {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))}
  [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
  (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD) (hγr : 0 ≤ F.γr)
  (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n) (m : ℕ) (γw : ℝ)
  (hM : (C.L + 9) * C.M₂ ≤ C.M) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)
  (hf : f.StateLocal) (t' : ℝ≥0∞) (X : (stepLabel T Ω R Λ).largeComponents)
  (V : GField G (C.cellNum (n + 1))) (φ : f.Fields) (v : t.label.stepOutBonds Ω → G.carrier)
  (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ →
    LieSpace c.historyTests.cubeTest.hG)

/-- **The Gaussian weight of a component** is at most `e^{-γ_w/4 ∑_b |A(b)|²}`. -/
theorem gauss_val_le : (LocalWeights.gauss (f := f) A₀ hγr hSb m γw).val X V φ v A ≤
    (Real.exp (-(γw / 4 * outerMass T Ω R Λ X.1 A))).toNNReal := by
  refine Real.toNNReal_le_toNNReal ?_
  show (if _ then _ else _) ≤ _
  split_ifs with h
  · exact Real.exp_le_exp.2 (by linarith only [h])
  · exact (Real.exp_pos _).le

/-- **The bound of the density of a component of the new term** by the densities of the components of
`Z_n`, the factor of `ζ(Ω^c_{n+1})`, and a Gaussian in the outer variable. -/
theorem stepLocalWeights_val_le :
    (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').val X V φ v A ≤
      (∏ Y with stepComp T Ω R Λ (.inl Y) = X.1, f.weight Y (outAt f Ω φ v) (φ Y)) *
        ((zetaVal T R Λ X.1 V φ v A).toNNReal *
          (Real.exp (-(γw / 4 * outerMass T Ω R Λ X.1 A))).toNNReal) := by
  have key {x : ℝ} (hx : x ≤ 1) (y : ℝ≥0) : x.toNNReal * y ≤ y :=
    mul_le_of_le_one_left' (Real.toNNReal_le_one.2 hx)
  have h1 : (LocalWeights.oldTests (f := f) (T := T) (R := R) (Λ := Λ)).val X V φ v A ≤ 1 := by
    refine Real.toNNReal_le_one.2 ?_
    show (if _ then _ else _) ≤ _
    split_ifs
    · exact le_rfl
    · exact prod_le_one₀ (fun _ _ ↦ softChi_nonneg _ _) fun _ _ ↦ softChi_le_one _ _
  have h2 : (LocalWeights.region (f := f) (T := T) (R := R) hΛ t').val X V φ v A ≤ 1 :=
    Real.toNNReal_le_one.2 CubeSystem.componentIndicator_le_one
  have h3 (s) : (LocalWeights.fluctTests (f := f) (T := T) (R := R) hΛ s).val X V φ v A ≤ 1 :=
    Real.toNNReal_le_one.2 (mul_le_one₀ (sharpProduct_mem_Icc ..).2 (sharpFailProduct_mem_Icc ..).1
      (sharpFailProduct_mem_Icc ..).2)
  have h4 : (LocalWeights.localTests (f := f) (T := T) (R := R) hM hΛ).val X V φ v A ≤ 1 :=
    Real.toNNReal_le_one.2 (softProduct_mem_Icc ..).2
  have h5 (a : ℝ) : (LocalWeights.bound (f := f) (T := T) (Ω := Ω) (R := R) (Λ := Λ) a).val X V φ v A ≤ 1 := by
    refine Real.toNNReal_le_one.2 ?_
    show (if _ then _ else _) ≤ _
    split_ifs
    exacts [le_rfl, zero_le_one]
  have h6 : (LocalWeights.regular (T := T) (Ω := Ω) (R := R) (Λ := Λ) hf).val X V φ v A ≤ 1 := by
    classical
    refine Real.toNNReal_le_one.2 ?_
    show (if IsLowerRegular T φ v ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1) then _ else _) ≤ _
    split_ifs
    exacts [le_rfl, zero_le_one]
  refine le_trans (mul_le_mul' (mul_le_mul' le_rfl ((mul_le_of_le_one_left' h1).trans
    ((mul_le_of_le_one_left' h2).trans ((mul_le_of_le_one_left' (h3 _)).trans
      ((mul_le_of_le_one_left' h4).trans ((mul_le_of_le_one_left' (h5 _)).trans
        (mul_le_of_le_one_right' h6)))))))
    (gauss_val_le A₀ hγr hSb m γw X V φ v A)) (mul_assoc _ _ _).le

/-- **The factors of a density which does not vanish**: the old tests, the factor of `ζ(Ω^c_{n+1})`,
and `𝟏_reg`. -/
theorem factors_ne_zero_of_stepLocalWeights
    (h : (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').val X V φ v A ≠ 0) :
    (LocalWeights.oldTests (f := f) (T := T) (R := R) (Λ := Λ)).val X V φ v A ≠ 0 ∧
      0 < zetaVal T R Λ X.1 V φ v A ∧
        IsLowerRegular T φ v ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1) := by
  have h1 := (mul_ne_zero_iff.1 h).1
  have h2 := (mul_ne_zero_iff.1 h1).2
  have h3 := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 (mul_ne_zero_iff.1
    (mul_ne_zero_iff.1 h2).2).2).2).2).2
  refine ⟨(mul_ne_zero_iff.1 h2).1, ?_, ?_⟩
  · exact Real.toNNReal_pos.1 (pos_iff_ne_zero.2 (mul_ne_zero_iff.1 h3).1)
  · by_contra h4
    exact (mul_ne_zero_iff.1 h3).2
      ((congrArg Real.toNNReal (ite_eq_right h4)).trans Real.toNNReal_zero)

end CoreTerm

end WilsonLoop

end CoreLean

end

end
