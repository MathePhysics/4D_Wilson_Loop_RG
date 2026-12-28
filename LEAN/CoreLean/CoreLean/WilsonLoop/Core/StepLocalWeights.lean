module

public import CoreLean.WilsonLoop.Core.StepComponentForm
public import CoreLean.WilsonLoop.Core.StepComponentCubes

@[expose] public section

/-!
# Densities of the components from local factors

The densities of the components of `Z_{n+1}` for the term after a step are products of factors, each a function of all the fields of the step which reads
the fields of one component only (Core, the proof of `thm:step-density`: "are functions of the fields in one component of `Z_{n+1}`").  This file
collects such factors (`CoreTerm.LocalWeights`), multiplies them, and gives the densities (`CoreTerm.LocalWeights.toStepWeights`), whose total at a field
of the new term is the product of the factors (`CoreTerm.LocalWeights.total_toStepWeights`).
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}

variable (f T Ω R Λ) in
/-- **Local factors of the measure of the term after a step**: for each component `X` of `Z_{n+1}` a function of the new block field `V_{n+1}`, of the
fields `φ` of the components of `Z_n`, of `V^{out}_n`, and of the outer variable, which reads the fields in `X`, and `V_{n+1}` near `X`, only. -/
structure LocalWeights where
  /-- The factor of a component. -/
  val : (stepLabel T Ω R Λ).largeComponents → GField G (C.cellNum (n + 1)) → f.Fields → (t.label.stepOutBonds Ω → G.carrier) →
    ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) → ℝ≥0
  measurable_val : ∀ X, Measurable fun p : GField G (C.cellNum (n + 1)) × f.Fields × (t.label.stepOutBonds Ω → G.carrier) ×
    ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) => val X p.1 p.2.1 p.2.2.1 p.2.2.2
  bounded : ∀ X φ v A, ∃ B : ℝ≥0, ∀ V, val X V φ v A ≤ B
  congr : ∀ X {V V' φ φ' v v' A A'}, (∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X.1), V b.1 b.2 = V' b.1 b.2) →
    (∀ Y, stepComp T Ω R Λ (.inl Y) = X.1 → φ Y = φ' Y) → (∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X.1 → v b = v' b) →
    (∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X.1 → A u = A' u) → val X V φ v A = val X V' φ' v' A'

namespace LocalWeights

/-- The product of two families of local factors. -/
def mul (D D' : LocalWeights f T Ω R Λ) : LocalWeights f T Ω R Λ where
  val X V φ v A := D.val X V φ v A * D'.val X V φ v A
  measurable_val X := (D.measurable_val X).mul (D'.measurable_val X)
  bounded X φ v A := by
    obtain ⟨B, hB⟩ := D.bounded X φ v A
    obtain ⟨B', hB'⟩ := D'.bounded X φ v A
    exact ⟨B * B', fun V => mul_le_mul' (hB V) (hB' V)⟩
  congr X _ _ _ _ _ _ _ _ h1 h2 h3 h4 := congrArg₂ (· * ·) (D.congr X h1 h2 h3 h4) (D'.congr X h1 h2 h3 h4)

variable (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)

/-- The outer variable in the fields of the components of `Z_{n+1}`. -/
def _root_.CoreLean.WilsonLoop.CoreTerm.stepA (ψ : ∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X) :
    (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG :=
  fun u => ψ ⟨_, stepComp_mem T hΛ (.inr (.inr u))⟩ ⟨.inr (.inr u), rfl⟩

theorem _root_.CoreLean.WilsonLoop.CoreTerm.measurable_stepFields : Measurable fun ψ : ∀ X : (stepLabel T Ω R Λ).largeComponents,
    StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X => (stepPhi hΛ ψ, stepV hΛ ψ, stepA hΛ ψ) := by
  have h1 : Measurable (stepPhi (f := f) (T := T) hΛ) := Measurable.of_eval fun X =>
    (measurable_pi_apply (⟨.inl X, rfl⟩ : {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = stepComp T Ω R Λ (.inl X)})).comp (measurable_pi_apply _)
  have h2 : Measurable (stepV (f := f) (T := T) hΛ) := Measurable.of_eval fun b =>
    (measurable_pi_apply (⟨.inr (.inl b), rfl⟩ : {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = stepComp T Ω R Λ (.inr (.inl b))})).comp
      (measurable_pi_apply _)
  have h3 : Measurable (stepA (f := f) (T := T) hΛ) := Measurable.of_eval fun u =>
    (measurable_pi_apply (⟨.inr (.inr u), rfl⟩ : {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = stepComp T Ω R Λ (.inr (.inr u))})).comp
      (measurable_pi_apply _)
  exact h1.prodMk (h2.prodMk h3)

/-- The factor of a component read in the split fields. -/
theorem val_congr_split (D : LocalWeights f T Ω R Λ) (X : (stepLabel T Ω R Λ).largeComponents) {V V' : GField G (C.cellNum (n + 1))}
    (hV : ∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X.1), V b.1 b.2 = V' b.1 b.2)
    {ψ ψ' : ∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X} (h : ψ X = ψ' X) :
    D.val X V (stepPhi hΛ ψ) (stepV hΛ ψ) (stepA hΛ ψ) = D.val X V' (stepPhi hΛ ψ') (stepV hΛ ψ') (stepA hΛ ψ') :=
  D.congr X hV (fun Y hY => stepCompField_congr hΛ (.inl Y) X hY h) (fun b hb => stepCompField_congr hΛ (.inr (.inl b)) X hb h)
    fun u hu => stepCompField_congr hΛ (.inr (.inr u)) X hu h

open Classical in
/-- **The densities of the components from local factors**: the factor of the component at the fields of the component and any fields of the others. -/
def toStepWeights (D : LocalWeights f T Ω R Λ) : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ) where
  weight X V φ := if h : X ∈ (stepLabel T Ω R Λ).largeComponents ∧
      Nonempty (∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X) then
    D.val ⟨X, h.1⟩ V (stepPhi hΛ (Function.update h.2.some ⟨X, h.1⟩ φ)) (stepV hΛ (Function.update h.2.some ⟨X, h.1⟩ φ))
      (stepA hΛ (Function.update h.2.some ⟨X, h.1⟩ φ)) else 1
  measurable_weight X := by
    by_cases h : X ∈ (stepLabel T Ω R Λ).largeComponents ∧
      Nonempty (∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X)
    · simp only [dite_eq_left h]
      exact (D.measurable_val ⟨X, h.1⟩).comp (f := fun p : GField G (C.cellNum (n + 1)) × StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X =>
          (p.1, stepPhi hΛ (Function.update h.2.some ⟨X, h.1⟩ p.2), stepV hΛ (Function.update h.2.some ⟨X, h.1⟩ p.2),
            stepA hΛ (Function.update h.2.some ⟨X, h.1⟩ p.2)))
        (measurable_fst.prodMk ((measurable_stepFields hΛ).comp ((measurable_update h.2.some).comp measurable_snd)))
    · simp only [dite_eq_right h]
      exact measurable_const
  weight_bounded X φ := by
    by_cases h : X ∈ (stepLabel T Ω R Λ).largeComponents ∧
      Nonempty (∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X)
    · simp only [dite_eq_left h]
      exact D.bounded _ _ _ _
    · simp only [dite_eq_right h]
      exact ⟨1, fun _ => le_rfl⟩
  weight_congr X V V' φ hV := by
    by_cases h : X ∈ (stepLabel T Ω R Λ).largeComponents ∧
      Nonempty (∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X)
    · simp only [dite_eq_left h]
      exact D.val_congr_split hΛ ⟨X, h.1⟩ hV rfl
    · simp only [dite_eq_right h]

/-- **The density of the new term with the densities from local factors is the product of the factors.** -/
theorem total_toStepWeights (D : LocalWeights f T Ω R Λ) (y : t.stepTermField c f T Ω R Λ) : (D.toStepWeights hΛ).total hΛ y =
    ∏ X, D.val X (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y) := by
  refine prod_congr rfl fun X _ => ?_
  have h : X.1 ∈ (stepLabel T Ω R Λ).largeComponents ∧
      Nonempty (∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X) := ⟨X.2, ⟨(stepSplit f T hΛ y).2⟩⟩
  refine (dite_eq_left h).trans ?_
  exact D.val_congr_split hΛ X (fun _ _ => rfl) (Function.update_self X ((stepSplit f T hΛ y).2 X) h.2.some)

end LocalWeights

end CoreTerm

end WilsonLoop

end CoreLean

end
