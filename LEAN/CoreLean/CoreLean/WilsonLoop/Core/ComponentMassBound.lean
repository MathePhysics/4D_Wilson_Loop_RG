module

public import CoreLean.WilsonLoop.Core.ComponentMass

/-!
# The factor of a component as a bound

Core (`BALABAN_CORE.tex`), `def:component-factor` with the two paragraphs after it.  The factor `𝔗_n(X)` (`CoreTerm.componentMass`) is the least constant `T` for which the density under the
integral has a measurable majorant `H` with `∫ q(w) H dτ_X ≤ T ∫ q dw` for every nonnegative measurable `q`, where `w` is the field `V_n` on the bonds of the exceptional case.  The constant is
attained: one majorant has this property for all `q` and all fields outside `X`.

* `CoreTerm.leastMass`: the least constant of a density; `CoreTerm.weightedMass`: the factor `𝔗_n(X; P)` with a weight `P`.
* `CoreTerm.exists_majorant_leastMass`: **the full weighted inequality**, for one majorant and every `q`.  If the constant is infinite, the majorant is infinite where the density is positive, and
  the inequality at a function `q` with the integral zero says that the image of the measure under `w` has no mass where Haar measure has none; this is a hypothesis, which `thm:r-operation`(v)
  gives for a relic region of the scale `n`, and which is empty if there are no bonds of the exceptional case (`exists_majorant_of_freeBonds_eq_empty`).
* `CoreTerm.exists_bound_componentMass`: the case `q = 1`.
* `CoreTerm.weightedMass_one`, `weightedMass_mono`, `weightedMass_add_le`, `weightedMass_const_mul_le`: the factor with a weight is monotone, subadditive, and homogeneous.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.CoreTerm

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} [CompactSpace G.carrier] [NeZero N]
  {t : CoreTerm C G n} (c : DensityConstants C G) (Sp : DensitySpaces N C) (f : t.ComponentForm)

/-- The field `V_n` on the bonds of the exceptional case, at the fields `ψ` of the component `X` and the fields of `x` elsewhere. -/
def freeField (P : ROperationParams) (X : t.label.largeComponents) (x : t.Field) (ψ : f.Φ X) : t.freeBonds P X → G.carrier :=
  GField.restrict (t.freeBonds P X) (t.toBlock (f.replace X x ψ))

theorem measurable_freeField (P : ROperationParams) (X : t.label.largeComponents) (x : t.Field) : Measurable (freeField f P X x) := by
  have h := t.measurable_toBlock.comp (f.measurable_replace X x)
  exact measurable_pi_iff.2 fun b => (measurable_pi_apply b.1.2).comp ((measurable_pi_apply b.1.1).comp h)

/-- **The least constant of a density** `d` on the fields of the component `X` (Core, `def:component-factor`): the infimum of the numbers `M` for which `d` has a measurable majorant `H` with
`∫ q(w) H dτ_X ≤ M ∫ q dw` for all fields outside `X` and all nonnegative measurable `q`. -/
def leastMass (P : ROperationParams) (X : t.label.largeComponents) (d : t.Field → f.Φ X → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {M | ∃ F : t.Field → f.Φ X → ℝ≥0∞, Measurable (Function.uncurry F) ∧ (∀ x ψ, d x ψ ≤ F x ψ) ∧
    ∀ (x : t.Field) (q : (t.freeBonds P X → G.carrier) → ℝ≥0∞), Measurable q → ∫⁻ ψ, q (freeField f P X x ψ) * F x ψ ∂f.τ X ≤ M * ∫⁻ v, q v ∂Measure.pi fun _ => haar G}

theorem componentMass_eq_leastMass (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) :
    t.componentMass c Sp f P heM₁ a g X = leastMass f P X (t.massDensity c Sp f heM₁ a g X) := rfl

/-- **The factor `𝔗_n(X; p)` of a component with a weight** `p` (Core, `def:component-factor`). -/
def weightedMass (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) (p : t.Field → f.Φ X → ℝ≥0∞) : ℝ≥0∞ :=
  leastMass f P X fun x ψ => p x ψ * t.massDensity c Sp f heM₁ a g X x ψ

theorem weightedMass_one (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) :
    weightedMass c Sp f P heM₁ a g X (fun _ _ => 1) = t.componentMass c Sp f P heM₁ a g X := by
  simp only [weightedMass, one_mul, componentMass_eq_leastMass]

/-- **The least constant is attained, for every `q`** (Core, the text after `def:component-factor`): the density has one measurable majorant `H` with `∫ q(w) H dτ_X ≤ T ∫ q dw` for all fields
outside `X` and every nonnegative measurable `q`, where `T` is the least constant. If `T` is infinite, this needs that the measure `τ_X`, restricted to a measurable set outside which the density
vanishes, gives no mass to the sets of values of `w` of Haar measure zero. -/
theorem exists_majorant_leastMass (P : ROperationParams) (X : t.label.largeComponents) (d : t.Field → f.Φ X → ℝ≥0∞)
    (h : leastMass f P X d ≠ ∞ ∨ ∃ s : Set (t.Field × f.Φ X), MeasurableSet s ∧ (∀ x ψ, d x ψ ≠ 0 → (x, ψ) ∈ s) ∧
      ∀ (x : t.Field) (q : (t.freeBonds P X → G.carrier) → ℝ≥0∞), Measurable q → ∫⁻ v, q v ∂(Measure.pi fun _ => haar G) = 0 →
        ∫⁻ ψ in {ψ | (x, ψ) ∈ s}, q (freeField f P X x ψ) ∂f.τ X = 0) :
    ∃ F : t.Field → f.Φ X → ℝ≥0∞, Measurable (Function.uncurry F) ∧ (∀ x ψ, d x ψ ≤ F x ψ) ∧
      ∀ (x : t.Field) (q : (t.freeBonds P X → G.carrier) → ℝ≥0∞), Measurable q →
        ∫⁻ ψ, q (freeField f P X x ψ) * F x ψ ∂f.τ X ≤ leastMass f P X d * ∫⁻ v, q v ∂Measure.pi fun _ => haar G := by
  by_cases hT : leastMass f P X d = ∞
  · -- the infinite case
    obtain ⟨s, hs, hds, hnull⟩ := h.resolve_left fun h => h hT
    refine ⟨fun x ψ => s.indicator (fun _ => ∞) (x, ψ), measurable_const.indicator hs, fun x ψ => ?_, fun x q hq => ?_⟩
    · change d x ψ ≤ s.indicator (fun _ => ∞) (x, ψ)
      by_cases h1 : (x, ψ) ∈ s
      · rw [Set.indicator_of_mem h1]; exact le_top
      · rw [not_not.1 fun h2 => h1 (hds x ψ h2)]; exact zero_le
    rw [hT]
    by_cases h0 : ∫⁻ v, q v ∂(Measure.pi fun _ => haar G) = 0
    · have hsx : MeasurableSet {ψ | (x, ψ) ∈ s} := measurable_prodMk_left hs
      have e : (fun ψ => q (freeField f P X x ψ) * s.indicator (fun _ => ∞) (x, ψ)) = {ψ | (x, ψ) ∈ s}.indicator fun ψ => q (freeField f P X x ψ) * ∞ := by
        funext ψ
        by_cases h1 : (x, ψ) ∈ s
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show ψ ∈ {ψ | (x, ψ) ∈ s} from h1)]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show ψ ∉ {ψ | (x, ψ) ∈ s} from h1), mul_zero]
      have hqm : Measurable fun ψ => q (freeField f P X x ψ) := hq.comp (measurable_freeField f P X x)
      rw [e, lintegral_indicator hsx, lintegral_mul_const _ hqm, hnull x q hq h0, zero_mul]
      exact zero_le
    · rw [ENNReal.top_mul h0]; exact le_top
  -- the finite case: the infimum of a sequence of majorants
  have hne : {M | ∃ F : t.Field → f.Φ X → ℝ≥0∞, Measurable (Function.uncurry F) ∧ (∀ x ψ, d x ψ ≤ F x ψ) ∧
      ∀ (x : t.Field) (q : (t.freeBonds P X → G.carrier) → ℝ≥0∞), Measurable q →
        ∫⁻ ψ, q (freeField f P X x ψ) * F x ψ ∂f.τ X ≤ M * ∫⁻ v, q v ∂Measure.pi fun _ => haar G}.Nonempty := by
    by_contra h1
    exact hT ((congrArg sInf (Set.not_nonempty_iff_eq_empty.1 h1)).trans sInf_empty)
  obtain ⟨M, -, hM, hMS⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow _)
  choose F hF h1 h2 using hMS
  have hFm : Measurable (Function.uncurry fun x ψ => ⨅ k, F k x ψ) := Measurable.iInf hF
  refine ⟨fun x ψ => ⨅ k, F k x ψ, hFm, fun x ψ => le_iInf fun k => h1 k x ψ, fun x q hq => ?_⟩
  -- first for the functions `min q m`, whose integrals are finite
  have hbdd (m : ℕ) : ∫⁻ ψ, min (q (freeField f P X x ψ)) m * ⨅ k, F k x ψ ∂f.τ X ≤ leastMass f P X d * ∫⁻ v, q v ∂Measure.pi fun _ => haar G := by
    have hfin : ∫⁻ v, min (q v) m ∂(Measure.pi fun _ : t.freeBonds P X => haar G) ≠ ∞ := by
      refine ((lintegral_mono fun v => min_le_right _ _).trans_lt ?_).ne
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (measure_lt_top _ _)
    have h3 : ∫⁻ ψ, min (q (freeField f P X x ψ)) m * ⨅ k, F k x ψ ∂f.τ X ≤ leastMass f P X d * ∫⁻ v, min (q v) m ∂Measure.pi fun _ => haar G :=
      ge_of_tendsto' (ENNReal.Tendsto.mul_const hM (Or.inr hfin)) fun k =>
        (lintegral_mono fun ψ => mul_le_mul_right (iInf_le _ k) _).trans (h2 k x (fun v => min (q v) m) (hq.min measurable_const))
    exact h3.trans (mul_le_mul_right (lintegral_mono fun v => min_le_left _ _) _)
  have hsup (ψ : f.Φ X) : q (freeField f P X x ψ) * ⨅ k, F k x ψ = ⨆ m : ℕ, min (q (freeField f P X x ψ)) m * ⨅ k, F k x ψ := by
    rw [← ENNReal.iSup_mul]
    congr 1
    refine le_antisymm ?_ (iSup_le fun m => min_le_left _ _)
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  simp_rw [hsup]
  rw [lintegral_iSup]
  · exact iSup_le hbdd
  · intro m
    exact ((hq.comp (measurable_freeField f P X x)).min measurable_const).mul (hFm.comp measurable_prodMk_left)
  · intro m m' hmm ψ
    exact mul_le_mul_left (min_le_min_left _ (by exact_mod_cast hmm)) _

/-- **The full weighted inequality without bonds of the exceptional case**: a function of the field on no bonds is a number. -/
theorem exists_majorant_of_freeBonds_eq_empty (P : ROperationParams) (X : t.label.largeComponents) (d : t.Field → f.Φ X → ℝ≥0∞) (hB : t.freeBonds P X = ∅) :
    ∃ F : t.Field → f.Φ X → ℝ≥0∞, Measurable (Function.uncurry F) ∧ (∀ x ψ, d x ψ ≤ F x ψ) ∧
      ∀ (x : t.Field) (q : (t.freeBonds P X → G.carrier) → ℝ≥0∞), Measurable q →
        ∫⁻ ψ, q (freeField f P X x ψ) * F x ψ ∂f.τ X ≤ leastMass f P X d * ∫⁻ v, q v ∂Measure.pi fun _ => haar G := by
  refine exists_majorant_leastMass f P X d (Or.inr ⟨Set.univ, MeasurableSet.univ, fun _ _ _ => Set.mem_univ _, fun x q _ h0 => ?_⟩)
  have : IsEmpty (t.freeBonds P X) := by rw [hB]; exact Finset.isEmpty_coe_sort.2 rfl
  have hq (v w : t.freeBonds P X → G.carrier) : q v = q w := congrArg q (Subsingleton.elim v w)
  have h1 : q (fun b => isEmptyElim b) = 0 := by
    rw [lintegral_congr fun v => hq v fun b => isEmptyElim b, lintegral_const, measure_univ, mul_one] at h0
    exact h0
  rw [lintegral_congr fun ψ => (hq (freeField f P X x ψ) fun b => isEmptyElim b).trans h1, lintegral_zero]

theorem leastMass_mono (P : ROperationParams) (X : t.label.largeComponents) {d d' : t.Field → f.Φ X → ℝ≥0∞} (h : ∀ x ψ, d x ψ ≤ d' x ψ) : leastMass f P X d ≤ leastMass f P X d' :=
  sInf_le_sInf fun _ ⟨F, h1, h2, h3⟩ => ⟨F, h1, fun x ψ => (h x ψ).trans (h2 x ψ), h3⟩

/-- **The factor with a weight is monotone in the weight.** -/
theorem weightedMass_mono (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) {p p' : t.Field → f.Φ X → ℝ≥0∞} (h : ∀ x ψ, p x ψ ≤ p' x ψ) :
    weightedMass c Sp f P heM₁ a g X p ≤ weightedMass c Sp f P heM₁ a g X p' :=
  leastMass_mono f P X fun x ψ => mul_le_mul_left (h x ψ) _

/-- **The factor with a weight is subadditive in the weight.** -/
theorem weightedMass_add_le (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) (p p' : t.Field → f.Φ X → ℝ≥0∞) :
    weightedMass c Sp f P heM₁ a g X (fun x ψ => p x ψ + p' x ψ) ≤ weightedMass c Sp f P heM₁ a g X p + weightedMass c Sp f P heM₁ a g X p' := by
  by_cases hp : weightedMass c Sp f P heM₁ a g X p = ∞
  · rw [hp, top_add]; exact le_top
  by_cases hp' : weightedMass c Sp f P heM₁ a g X p' = ∞
  · rw [hp', add_top]; exact le_top
  obtain ⟨F, hF, h1, h2⟩ := exists_majorant_leastMass f P X _ (Or.inl hp)
  obtain ⟨F', hF', h1', h2'⟩ := exists_majorant_leastMass f P X _ (Or.inl hp')
  refine sInf_le ⟨fun x ψ => F x ψ + F' x ψ, hF.add hF', fun x ψ => ?_, fun x q hq => ?_⟩
  · exact (add_mul _ _ _).trans_le (add_le_add (h1 x ψ) (h1' x ψ))
  · have hm : Measurable fun ψ => q (freeField f P X x ψ) * F x ψ := (hq.comp (measurable_freeField f P X x)).mul (hF.comp measurable_prodMk_left)
    simp_rw [mul_add]
    rw [lintegral_add_left hm, add_mul]
    exact add_le_add (h2 x q hq) (h2' x q hq)

/-- **The factor with a weight is homogeneous in the weight**: a constant can be taken out. -/
theorem weightedMass_const_mul_le (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) (r : ℝ≥0) (p : t.Field → f.Φ X → ℝ≥0∞) :
    weightedMass c Sp f P heM₁ a g X (fun x ψ => r * p x ψ) ≤ r * weightedMass c Sp f P heM₁ a g X p := by
  by_cases hr : r = 0
  · have h0 : weightedMass c Sp f P heM₁ a g X (fun x ψ => r * p x ψ) ≤ 0 := by
      refine sInf_le ⟨fun _ _ => 0, measurable_const, fun x ψ => ?_, fun x q hq => ?_⟩
      · simp only [hr, ENNReal.coe_zero, zero_mul, le_refl]
      · simp only [mul_zero, lintegral_zero]; exact zero_le
    exact h0.trans zero_le
  by_cases hp : weightedMass c Sp f P heM₁ a g X p = ∞
  · rw [hp, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hr)]; exact le_top
  obtain ⟨F, hF, h1, h2⟩ := exists_majorant_leastMass f P X _ (Or.inl hp)
  refine sInf_le ⟨fun x ψ => r * F x ψ, hF.const_mul _, fun x ψ => ?_, fun x q hq => ?_⟩
  · exact (mul_assoc _ _ _).trans_le (mul_le_mul_right (h1 x ψ) _)
  · have hm : Measurable fun ψ => q (freeField f P X x ψ) * F x ψ := (hq.comp (measurable_freeField f P X x)).mul (hF.comp measurable_prodMk_left)
    simp_rw [mul_left_comm _ (r : ℝ≥0∞)]
    rw [lintegral_const_mul _ hm, mul_assoc]
    exact mul_le_mul_right (h2 x q hq) _

/-- **The factor `𝔗_n(X)` is attained**: the density under the integral has a measurable bound `F`
whose integral over the fields of `X`, at any fields outside `X`, is at most `𝔗_n(X)`. -/
theorem exists_bound_componentMass (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k)
    (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) :
    ∃ F : t.Field → f.Φ X → ℝ≥0∞, Measurable (Function.uncurry F) ∧
      (∀ x ψ, t.massDensity c Sp f heM₁ a g X x ψ ≤ F x ψ) ∧
      ∀ x, ∫⁻ ψ, F x ψ ∂f.τ X ≤ t.componentMass c Sp f P heM₁ a g X := by
  by_cases h : t.componentMass c Sp f P heM₁ a g X = ∞
  · exact ⟨fun _ _ ↦ ∞, measurable_const, fun _ _ ↦ le_top, fun _ ↦ le_top.trans_eq h.symm⟩
  obtain ⟨F, hF, h1, h2⟩ := exists_majorant_leastMass f P X (t.massDensity c Sp f heM₁ a g X) (Or.inl h)
  refine ⟨F, hF, h1, fun x ↦ ?_⟩
  rw [componentMass_eq_leastMass]
  simpa using h2 x (fun _ ↦ 1) measurable_const

end CoreLean.WilsonLoop.CoreTerm

end

end
