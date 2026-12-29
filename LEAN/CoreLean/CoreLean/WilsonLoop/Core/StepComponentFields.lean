module

public import CoreLean.WilsonLoop.Core.StepComponentForm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiWithDensity

/-!
# The fields of one component after a step

The fields of a component `X` of `Z_{n+1}` are the fields of the components of `Z_n` in `X`, the
field `V^{out}_n` on the bonds of `X`, and the outer variable on the bonds of `X`.  Its reference
measure is the product of the measures of these three families, so that the integral over the fields
of `X` can be taken over each of them in turn (Core, the proof of `lem:step-component-factor`, "the
measure").

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.OldIn`, `BondIn`, `OuterIn`: the indices of the three families.
* `CoreLean.WilsonLoop.CoreTerm.stepCompSplit`: the splitting of the fields of `X`.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.measurePreserving_stepCompSplit`: the measure of `X` is the product.
* `CoreLean.WilsonLoop.CoreTerm.lintegral_stepCompMeasure`: the iterated integral, and
  `CoreLean.WilsonLoop.CoreTerm.lintegral_stepCompMeasure_le`: the bound for a product.

## References

* Core, `lem:step-component-factor`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

namespace CoreTerm

open DensityTerm.ComponentForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} (f : t.ComponentForm) {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx)
  (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx)

/-- The components of `Z_n` in the component `X` of `Z_{n+1}`. -/
abbrev OldIn : Type := {Z : t.label.largeComponents // stepComp T Ω R Λ (.inl Z) = X}

/-- The bonds of `V^{out}_n` in the component `X`. -/
abbrev BondIn : Type := {b : t.label.stepOutBonds Ω // stepComp T Ω R Λ (.inr (.inl b)) = X}

/-- The bonds of the outer variable in the component `X`. -/
abbrev OuterIn : Type :=
  {u : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ //
    stepComp T Ω R Λ (.inr (.inr u)) = X}

/-- The indices of the fields of `X` as the three families. -/
def stepIdxIn : OldIn T Ω R Λ X ⊕ (BondIn T Ω R Λ X ⊕ OuterIn T Ω R Λ X) ≃
    {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = X} :=
  ((Equiv.refl _).sumCongr (Equiv.subtypeSum (p := fun i ↦ stepComp T Ω R Λ (.inr i) = X)).symm).trans
    (Equiv.subtypeSum (p := fun i ↦ stepComp T Ω R Λ i = X)).symm

/-- **The splitting of the fields of `X`** into the fields of the components of `Z_n` in `X`, the
field `V^{out}_n`, and the outer variable. -/
def stepCompSplit : StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X ≃ᵐ
    (∀ Z : OldIn T Ω R Λ X, f.Φ Z.1) × ((BondIn T Ω R Λ X → G.carrier) ×
      (OuterIn T Ω R Λ X → LieSpace c.historyTests.cubeTest.hG)) :=
  (MeasurableEquiv.piCongrLeft (fun i : {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = X} ↦
    StepFieldType c f Ω R Λ i.1) (stepIdxIn T Ω R Λ X)).symm.trans
  ((MeasurableEquiv.sumPiEquivProdPi fun s ↦ StepFieldType c f Ω R Λ (stepIdxIn T Ω R Λ X s).1).trans
    ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.sumPiEquivProdPi fun s ↦
      StepFieldType c f Ω R Λ (stepIdxIn T Ω R Λ X (.inr s)).1)))

theorem stepCompSplit_fst (ψ : StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X) (Z : OldIn T Ω R Λ X) :
    (stepCompSplit f T Ω R Λ X ψ).1 Z = ψ ⟨.inl Z.1, Z.2⟩ := rfl

theorem stepCompSplit_snd_fst (ψ : StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X)
    (b : BondIn T Ω R Λ X) : (stepCompSplit f T Ω R Λ X ψ).2.1 b = ψ ⟨.inr (.inl b.1), b.2⟩ := rfl

theorem stepCompSplit_snd_snd (ψ : StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X)
    (u : OuterIn T Ω R Λ X) : (stepCompSplit f T Ω R Λ X ψ).2.2 u = ψ ⟨.inr (.inr u.1), u.2⟩ := rfl

open Classical in
/-- **The reference measure of `X` is the product** of the measures of the components of `Z_n` in
`X`, of the Haar measure of `V^{out}_n`, and of the Lebesgue measure of the outer variable. -/
theorem measurePreserving_stepCompSplit :
    MeasurePreserving (stepCompSplit f T Ω R Λ X) (stepCompMeasure f T (Ω := Ω) (R := R) (Λ := Λ) X)
      ((Measure.pi fun Z : OldIn T Ω R Λ X ↦ f.τ Z.1).prod ((Measure.pi fun _ : BondIn T Ω R Λ X ↦ haar G).prod
        (volume : Measure (OuterIn T Ω R Λ X → LieSpace c.historyTests.cubeTest.hG)))) := by
  have h1 := (measurePreserving_piCongrLeft
    (fun i : {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = X} ↦ stepFieldMeasure c f Ω R Λ i.1)
    (stepIdxIn T Ω R Λ X)).symm
  have h2 := measurePreserving_sumPiEquivProdPi
    fun s ↦ stepFieldMeasure c f Ω R Λ (stepIdxIn T Ω R Λ X s).1
  have h3 := measurePreserving_sumPiEquivProdPi
    fun s ↦ stepFieldMeasure c f Ω R Λ (stepIdxIn T Ω R Λ X (.inr s)).1
  have h4 := (MeasurePreserving.id (Measure.pi fun Z : OldIn T Ω R Λ X ↦ f.τ Z.1)).prod h3
  exact h4.comp (h2.comp h1)

/-- **The integral over the fields of `X`**, first over the outer variable, then over the fields of the
components of `Z_n`, and last over `V^{out}_n`. -/
theorem lintegral_stepCompMeasure
    {F : (∀ Z : OldIn T Ω R Λ X, f.Φ Z.1) → (BondIn T Ω R Λ X → G.carrier) →
      (OuterIn T Ω R Λ X → LieSpace c.historyTests.cubeTest.hG) → ℝ≥0∞}
    (hF : Measurable fun p : (∀ Z : OldIn T Ω R Λ X, f.Φ Z.1) × ((BondIn T Ω R Λ X → G.carrier) ×
      (OuterIn T Ω R Λ X → LieSpace c.historyTests.cubeTest.hG)) ↦ F p.1 p.2.1 p.2.2) :
    ∫⁻ ψ, F (stepCompSplit f T Ω R Λ X ψ).1 (stepCompSplit f T Ω R Λ X ψ).2.1 (stepCompSplit f T Ω R Λ X ψ).2.2
        ∂stepCompMeasure f T (Ω := Ω) (R := R) (Λ := Λ) X =
      ∫⁻ v, ∫⁻ φ, ∫⁻ A, F φ v A ∂volume ∂(Measure.pi fun Z : OldIn T Ω R Λ X ↦ f.τ Z.1)
        ∂(Measure.pi fun _ : BondIn T Ω R Λ X ↦ haar G) := by
  classical
  have h1 := (measurePreserving_stepCompSplit f T Ω R Λ X).lintegral_comp hF
  refine h1.trans ?_
  rw [lintegral_prod _ hF.aemeasurable]
  have h2 : ∀ φ, ∫⁻ q, F φ q.1 q.2 ∂((Measure.pi fun _ : BondIn T Ω R Λ X ↦ haar G).prod
      (volume : Measure (OuterIn T Ω R Λ X → LieSpace c.historyTests.cubeTest.hG))) =
        ∫⁻ v, ∫⁻ A, F φ v A ∂volume ∂(Measure.pi fun _ : BondIn T Ω R Λ X ↦ haar G) := fun φ ↦
    lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable
  refine (lintegral_congr h2).trans (lintegral_lintegral_swap ?_)
  refine Measurable.aemeasurable (Measurable.lintegral_prod_right' (f := fun p :
    ((∀ Z : OldIn T Ω R Λ X, f.Φ Z.1) × (BondIn T Ω R Λ X → G.carrier)) ×
      (OuterIn T Ω R Λ X → LieSpace c.historyTests.cubeTest.hG) ↦ F p.1.1 p.1.2 p.2) ?_)
  exact hF.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- **The integral over the fields of `X` of a product** of bounds `F_Z` of the densities of the
components of `Z_n` in `X`, of a function `H` of `V^{out}_n`, and of a function `W` whose integral over
the outer variable is bounded, is at most the product of the bounds of the integrals. -/
theorem lintegral_stepCompMeasure_le
    {F : ∀ Z : OldIn T Ω R Λ X, (BondIn T Ω R Λ X → G.carrier) → f.Φ Z.1 → ℝ≥0∞}
    (hF : ∀ Z, Measurable (Function.uncurry (F Z)))
    {H : (BondIn T Ω R Λ X → G.carrier) → ℝ≥0∞} (hH : Measurable H)
    {W : (∀ Z : OldIn T Ω R Λ X, f.Φ Z.1) → (BondIn T Ω R Λ X → G.carrier) →
      (OuterIn T Ω R Λ X → LieSpace c.historyTests.cubeTest.hG) → ℝ≥0∞}
    (hW : Measurable fun p : (∀ Z : OldIn T Ω R Λ X, f.Φ Z.1) × ((BondIn T Ω R Λ X → G.carrier) ×
      (OuterIn T Ω R Λ X → LieSpace c.historyTests.cubeTest.hG)) ↦ W p.1 p.2.1 p.2.2)
    {M : OldIn T Ω R Λ X → ℝ≥0∞} {B Q : ℝ≥0∞} (hM : ∀ Z v, ∫⁻ φ, F Z v φ ∂f.τ Z.1 ≤ M Z)
    (hB : ∫⁻ v, H v ∂(Measure.pi fun _ ↦ haar G) ≤ B) (hQ : ∀ φ v, ∫⁻ A, W φ v A ≤ Q) :
    ∫⁻ ψ, (∏ Z, F Z (stepCompSplit f T Ω R Λ X ψ).2.1 ((stepCompSplit f T Ω R Λ X ψ).1 Z)) *
        H (stepCompSplit f T Ω R Λ X ψ).2.1 *
          W (stepCompSplit f T Ω R Λ X ψ).1 (stepCompSplit f T Ω R Λ X ψ).2.1
            (stepCompSplit f T Ω R Λ X ψ).2.2
        ∂stepCompMeasure f T (Ω := Ω) (R := R) (Λ := Λ) X ≤ (∏ Z, M Z) * B * Q := by
  have hv : Measurable fun p : (∀ Z : OldIn T Ω R Λ X, f.Φ Z.1) × ((BondIn T Ω R Λ X → G.carrier) ×
      (OuterIn T Ω R Λ X → LieSpace c.historyTests.cubeTest.hG)) ↦ p.2.1 :=
    measurable_fst.comp measurable_snd
  refine (lintegral_stepCompMeasure f T Ω R Λ X (F := fun φ v A ↦ (∏ Z, F Z v (φ Z)) * H v * W φ v A)
    (((Finset.measurable_prod _ fun Z _ ↦ (hF Z).comp (hv.prodMk ((measurable_pi_apply Z).comp
      measurable_fst))).mul (hH.comp hv)).mul hW)).trans_le ?_
  calc _ ≤ ∫⁻ v, ∫⁻ φ, (∏ Z, F Z v (φ Z)) * (H v * Q) ∂(Measure.pi fun Z : OldIn T Ω R Λ X ↦ f.τ Z.1)
          ∂(Measure.pi fun _ : BondIn T Ω R Λ X ↦ haar G) := by
        refine lintegral_mono fun v ↦ lintegral_mono fun φ ↦ ?_
        have h1 : Measurable (W φ v) := hW.comp (measurable_prodMk_left.comp measurable_prodMk_left)
        show ∫⁻ A, _ * W φ v A ≤ _
        rw [lintegral_const_mul _ h1, ← mul_assoc]
        exact mul_le_mul_right (hQ φ v) _
    _ ≤ ∫⁻ v, (∏ Z, M Z) * (H v * Q) ∂(Measure.pi fun _ : BondIn T Ω R Λ X ↦ haar G) := by
        refine lintegral_mono fun v ↦ ?_
        have h1 : ∀ Z, Measurable (F Z v) := fun Z ↦ (hF Z).comp measurable_prodMk_left
        have h2 : Measurable fun φ : ∀ Z : OldIn T Ω R Λ X, f.Φ Z.1 ↦ ∏ Z, F Z v (φ Z) :=
          Finset.measurable_prod _ fun Z _ ↦ (h1 Z).comp (measurable_pi_apply Z)
        refine (lintegral_mul_const _ h2).trans_le (mul_le_mul_left ?_ _)
        rw [lintegral_fintype_prod_eq_prod h1]
        exact Finset.prod_le_prod' fun Z _ ↦ hM Z v
    _ = (∏ Z, M Z) * (∫⁻ v, H v ∂(Measure.pi fun _ ↦ haar G)) * Q := by
        rw [lintegral_const_mul _ (hH.mul_const _), lintegral_mul_const _ hH, mul_assoc]
    _ ≤ (∏ Z, M Z) * B * Q := mul_le_mul_left (mul_le_mul_right hB _) _

end CoreTerm

end WilsonLoop

end CoreLean

end

end
