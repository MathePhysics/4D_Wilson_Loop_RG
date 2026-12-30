module

public import CoreLean.WilsonLoop.Core.StepComponentBound

/-!
# The density of a component without its action, and a step

The factor `𝔗_n(X)` is the least constant of the density `e^{-a_X} w_X e^{Σ Ĉ}` of a component (Core, `def:component-factor`).  In `lem:untreated-factor` the actions of all the steps from the order
`h` to the order `n` are compared at once, so that the densities of the orders between are needed without the factor `e^{-a_X}`, with a weight `p` which is a function of the fields.

* `CoreTerm.bareDensity`: the density without `e^{-a_X}`; `CoreTerm.massDensity_eq`.
* `CoreTerm.leastMass_bareDensity_stepNewTerm_le`: **one step**.  Let the component `X` of the new term contain one component `Z` of the old one, and let the weight `p₁` of the new term times the
  factor of `ζ(Ω^c_{n+1})` and half of the exponent of the Gaussian weight be at most `κ p` at the old point.  Then the least constant of `p₁` is at most that of `p` times `κ` and a Gaussian
  integral.  The hypothesis is a bound at every field, so that the estimates of several steps can be collected in the weight.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

namespace CoreTerm

open DensityTerm.ComponentForm Label WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages

section Bare

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G) (Sp : DensitySpaces N C) (f : t.ComponentForm)

open Classical in
/-- **The density of a component without the factor `e^{-a_X}`** (Core, `def:component-factor`), at the fields `ψ` of `X` and the fields of `x` elsewhere. -/
def bareDensity (X : t.label.largeComponents) (x : t.Field) (ψ : f.Φ X) : ℝ≥0∞ :=
  if c.historyTests.regionTest n t.label.ord_le (t.label.densityTestRegion ∩ t.label.testNbhd X) (t.toBlock (f.replace X x ψ)) = 0 then 0 else
    f.weight X (t.toBlock (f.replace X x ψ)) ψ * ∏ r ∈ t.relicsIn X, t.relicSup Sp f X r ψ

open Classical in
/-- **The factor of the measure of a component with the tests of its density** (Core, `def:component-factor`), at the field `x`: `w_X`, where the tests near `X` do not vanish. -/
def testedWeight (X : t.label.largeComponents) (x : t.Field) : ℝ≥0∞ :=
  if c.historyTests.regionTest n t.label.ord_le (t.label.densityTestRegion ∩ t.label.testNbhd X) (t.toBlock x) = 0 then 0 else f.weight X (t.toBlock x) ((f.split x).2 X)

/-- The density of a component at a field, as its weight times the numbers of its relic regions. -/
theorem bareDensity_split (X : t.label.largeComponents) (x : t.Field) : t.bareDensity c Sp f X x ((f.split x).2 X) = t.testedWeight c f X x * ∏ r ∈ t.relicsIn X, t.relicSup Sp f X r ((f.split x).2 X) := by
  unfold bareDensity testedWeight
  rw [f.replace_self X x]
  split_ifs
  · rw [zero_mul]
  · rfl

/-- The density of a component is `e^{-a_X}` times the density without this factor. -/
theorem massDensity_eq (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) (x : t.Field) (ψ : f.Φ X) :
    t.massDensity c Sp f heM₁ a g X x ψ =
      EReal.exp (-(ENNReal.toEReal (t.label.componentFactorExponent X c heM₁ a (invCouplingSq g t.action.cutoff n) (t.data (f.replace X x ψ))))) * t.bareDensity c Sp f X x ψ := by
  unfold massDensity bareDensity
  dsimp only
  split_ifs
  · rw [mul_zero]
  · rw [mul_assoc]

end Bare

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ}
  {F : t.stepTermField c f T Ω R Λ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C t.Pending}
  {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S} {D : DensityCouplings N C} {Sp : DensitySpaces N C}
  {rM : ℝ} {Fn : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM}
  {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
  {A₀ : ActStep (refStep T Ω R Λ).P.hG rM Fn hj hmw hC ΩD γ CD} {hγr : 0 ≤ Fn.γr}
  {hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n} {m : ℕ} {γw : ℝ} {hM : (C.L + 9) * C.M₂ ≤ C.M} {hf : f.StateLocal} {t' : ℝ≥0∞}

/-- **The factor of the measure of a component after a step** (Core, the proofs of `lem:step-component-factor` and `lem:second-class-factor`): at most the product of those of the components `Z` of `Z_n` in `𝒳` with the tests of their densities, the factor of
`ζ(Ω^c_{n+1})`, and the Gaussian weight. -/
theorem weight_stepNewTerm_le (hL : 28 ≤ C.L) (X : (stepLabel T Ω R Λ).largeComponents) (y : t.stepTermField c f T Ω R Λ) :
    (((stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ).weight X.1 (t.stepTermToBlock c f T Ω R Λ y) ((stepSplit f T hΛ y).2 X) : ℝ≥0∞) ≤
      (∏ Z : OldIn T Ω R Λ X.1, t.testedWeight c f Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y))) *
        (ENNReal.ofReal (zetaVal T R Λ X.1 (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y)) *
          ENNReal.ofReal (Real.exp (-(γw / 4 * outerMass T Ω R Λ X.1 (stepTermAout y))))) := by
  have hwD : ((stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ).weight X.1 (t.stepTermToBlock c f T Ω R Λ y) ((stepSplit f T hΛ y).2 X) = (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').val X
      (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y) := toStepWeights_weight_split _ X _ y
  rw [hwD]
  rcases eq_or_ne ((stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').val X (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y)) 0 with hw0 | hw0
  · rw [hw0, ENNReal.coe_zero]
    exact zero_le
  obtain ⟨htest, -, -⟩ := factors_ne_zero_of_stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t' X _ _ _ _ hw0
  -- the weights of the old components
  have hold : ∀ Z : OldIn T Ω R Λ X.1, t.testedWeight c f Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) = f.weight Z.1 (outAt f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) := fun Z ↦ by
    have h2 : (f.split (oldPoint f Ω (stepTermFibre y) (stepTermVout y))).2 Z.1 = stepTermFibre y Z.1 := by rw [oldPoint, split_fibrePoint]
    unfold testedWeight
    rw [ite_eq_right (regionTest_oldPoint_ne_zero hL X Z.2 htest), h2, weight_oldPoint]
  simp only [hold]
  refine (ENNReal.coe_le_coe.2 (stepLocalWeights_val_le A₀ hγr hSb m γw hM hΛ hf t' X _ _ _ _)).trans (le_of_eq ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_mul, show ∀ (s : Finset t.label.largeComponents) (h : t.label.largeComponents → ℝ≥0), ((∏ Z ∈ s, h Z : ℝ≥0) : ℝ≥0∞) = ∏ Z ∈ s, (h Z : ℝ≥0∞) from
    fun s h ↦ map_prod ENNReal.ofNNRealHom h s]
  refine congrArg (· * _) (Finset.prod_subtype (p := fun Z ↦ stepComp T Ω R Λ (.inl Z) = X.1) _ (fun Z ↦ by simp) _)

/-- **The density of a component after a step** (Core, the proof of `lem:step-component-factor`), without its action: at most the product of those of the components `Z` of `Z_n` in `𝒳`, the factor of
`ζ(Ω^c_{n+1})`, and the Gaussian weight. -/
theorem bareDensity_stepNewTerm_le (hL : 28 ≤ C.L) (ht : t.IsDensityTerm c D Sp) (h𝒜 : 𝒜.relic = t.action.relic)
    (hold : ∀ y ∈ S, ∃ x ∈ t.history, (f.split x).2 = stepTermFibre y) (X : (stepLabel T Ω R Λ).largeComponents) (y : t.stepTermField c f T Ω R Λ) :
    (stepNewTerm hΛ ((stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ) F hF 𝒜 S hS).bareDensity c Sp (stepNewForm hΛ) X y ((stepSplit f T hΛ y).2 X) ≤
      (∏ Z : OldIn T Ω R Λ X.1, t.bareDensity c Sp f Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1)) *
        (ENNReal.ofReal (zetaVal T R Λ X.1 (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y)) *
          ENNReal.ofReal (Real.exp (-(γw / 4 * outerMass T Ω R Λ X.1 (stepTermAout y))))) := by
  obtain ⟨w, hw⟩ : ∃ w, w = (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ := ⟨_, rfl⟩
  rw [← hw]
  have h0 : (stepNewTerm hΛ w F hF 𝒜 S hS).bareDensity c Sp (stepNewForm hΛ) X y ((stepSplit f T hΛ y).2 X) ≤
      w.weight X.1 (t.stepTermToBlock c f T Ω R Λ y) ((stepSplit f T hΛ y).2 X) *
        ∏ q ∈ (stepNewTerm hΛ w F hF 𝒜 S hS).relicsIn X.1, (stepNewTerm hΛ w F hF 𝒜 S hS).relicSup Sp (stepNewForm hΛ) X q ((stepSplit f T hΛ y).2 X) := by
    have hy : (stepNewForm (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ).replace X y ((stepSplit f T hΛ y).2 X) = y :=
      (stepNewForm (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ).replace_self X y
    unfold bareDensity
    rw [hy]
    split_ifs
    exacts [zero_le, le_rfl]
  refine h0.trans ?_
  -- the relic regions
  have hrel : ∏ q ∈ (stepNewTerm hΛ w F hF 𝒜 S hS).relicsIn X.1, (stepNewTerm hΛ w F hF 𝒜 S hS).relicSup Sp (stepNewForm hΛ) X q ((stepSplit f T hΛ y).2 X) ≤
      ∏ Z : OldIn T Ω R Λ X.1, ∏ q ∈ t.relicsIn Z.1.1, t.relicSup Sp f Z.1 q (stepTermFibre y Z.1) := by
    refine (prod_relicsIn_eq X fun q ↦ (stepNewTerm hΛ w F hF 𝒜 S hS).relicSup Sp (stepNewForm hΛ) X q ((stepSplit f T hΛ y).2 X)).trans_le
      (prod_le_prod fun Z _ ↦ prod_le_prod fun q _ ↦ ?_)
    rw [← stepSplit_inl (hΛ := hΛ) y X Z.1 Z.2]
    exact relicSup_stepNewTerm_le ht hf h𝒜 hold X Z.1 Z.2 q _
  have hold' : ∀ Z : OldIn T Ω R Λ X.1, t.bareDensity c Sp f Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) =
      t.testedWeight c f Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) * ∏ q ∈ t.relicsIn Z.1.1, t.relicSup Sp f Z.1 q (stepTermFibre y Z.1) := fun Z ↦ by
    have h2 : (f.split (oldPoint f Ω (stepTermFibre y) (stepTermVout y))).2 Z.1 = stepTermFibre y Z.1 := by rw [oldPoint, split_fibrePoint]
    rw [← h2]
    exact bareDensity_split t c Sp f Z.1 _
  simp only [hold', prod_mul_distrib]
  rw [hw]
  refine (mul_le_mul' (weight_stepNewTerm_le hL X y) (hw ▸ hrel)).trans (le_of_eq ?_)
  ring

/-- **One step with a density which bounds the densities** (Core, the proof of `lem:untreated-factor`, the integral).  Let `Z` be the only component of `Z_n` in the component `X` of the new term, and let the density `d` of `X` be at most
`κ d₀ e^{-(γ/8) ∑ ‖A'‖²}`, with a density `d₀` of `Z` at the old point.  Then the least constant of `d` is at most that of `d₀` times `κ (8π/γ)^{dN_X/2}`, for all weights of the new term. -/
theorem leastMass_stepNewForm_le {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)} (X : (stepLabel T Ω R Λ).largeComponents) (Z : OldIn T Ω R Λ X.1) (hZ : ∀ Z' : OldIn T Ω R Λ X.1, Z' = Z)
    (hγw : 0 < γw) (P P' : ROperationParams) {d : t.stepTermField c f T Ω R Λ → StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X.1 → ℝ≥0∞} {d₀ : t.Field → f.Φ Z.1 → ℝ≥0∞} {κ : ℝ≥0∞} (hκ : κ ≠ 0)
    (hd₀ : ∀ x x' φ, f.replace Z.1 x φ = f.replace Z.1 x' φ → d₀ x φ = d₀ x' φ)
    (hd : ∀ (x y : t.stepTermField c f T Ω R Λ) ψ, y = (stepNewForm (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ).replace X x ψ → (stepSplit f T hΛ y).2 X = ψ →
      d x ψ ≤ κ * (d₀ (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) * ENNReal.ofReal (Real.exp (-(γw / 8) * ∑ u : OuterIn T Ω R Λ X.1, ‖stepTermAout y u.1‖ ^ 2)))) :
    leastMass (stepNewForm (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ) P X d ≤
      κ * ENNReal.ofReal (Real.sqrt (8 * Real.pi / γw) ^
          (Module.finrank ℝ (GaugeGroup.LieSpace c.historyTests.cubeTest.hG) * Fintype.card (OuterIn T Ω R Λ X.1))) *
        leastMass f P' Z.1 d₀ := by
  classical
  have hG0 : ENNReal.ofReal (Real.sqrt (8 * Real.pi / γw) ^ (Module.finrank ℝ (GaugeGroup.LieSpace c.historyTests.cubeTest.hG) * Fintype.card (OuterIn T Ω R Λ X.1))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (pow_pos (Real.sqrt_pos.2 (div_pos (mul_pos (by norm_num) Real.pi_pos) hγw)) _)).ne'
  by_cases hfin : leastMass f P' Z.1 d₀ = ∞
  · rw [hfin, ENNReal.mul_top (mul_ne_zero hκ hG0)]
    exact le_top
  obtain ⟨dz, hdz⟩ : ∃ dz : ∀ Z' : OldIn T Ω R Λ X.1, t.Field → f.Φ Z'.1 → ℝ≥0∞, dz Z = d₀ := ⟨fun Z' ↦ hZ Z' ▸ d₀, rfl⟩
  have hfin' : ∀ Z' : OldIn T Ω R Λ X.1, leastMass f P' Z'.1 (dz Z') ≠ ∞ := fun Z' ↦ by
    rw [hZ Z', hdz]
    exact hfin
  choose Fz hFm hFle hFint using fun Z' ↦ exists_majorant_leastMass f P' Z'.1 _ (Or.inl (hfin' Z'))
  have hFint1 : ∀ Z' x, ∫⁻ φ, Fz Z' x φ ∂f.τ Z'.1 ≤ leastMass f P' Z'.1 (dz Z') := fun Z' x ↦ by
    simpa using hFint Z' x (fun _ ↦ 1) measurable_const
  have hone : ∀ (h : OldIn T Ω R Λ X.1 → ℝ≥0∞), ∏ Z', h Z' = h Z := fun h ↦ Fintype.prod_eq_single Z fun Z' h' ↦ absurd (hZ Z') h'
  obtain ⟨W, hW⟩ : ∃ W : (OuterIn T Ω R Λ X.1 → GaugeGroup.LieSpace c.historyTests.cubeTest.hG) → ℝ≥0∞, W = fun A ↦ ENNReal.ofReal (Real.exp (-(γw / 8) * ∑ u, ‖A u‖ ^ 2)) := ⟨_, rfl⟩
  have hWm : Measurable W := by
    rw [hW]
    exact ((((Finset.measurable_sum _ fun u _ ↦ ((measurable_pi_apply u).norm).pow_const 2).const_mul _).exp)).ennreal_ofReal
  obtain ⟨B, hB⟩ : ∃ B : t.stepTermField c f T Ω R Λ → StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X.1 → ℝ≥0∞, B = fun x ψ ↦
      κ * ((∏ Z', Fz Z' (oldPoint f Ω (stepTermFibre x) (mixedOut f T Ω R Λ X.1 x (stepCompSplit f T Ω R Λ X.1 ψ).2.1)) ((stepCompSplit f T Ω R Λ X.1 ψ).1 Z')) * 1 *
        W (stepCompSplit f T Ω R Λ X.1 ψ).2.2) := ⟨_, rfl⟩
  have hBm : Measurable (Function.uncurry B) := by
    have hsp : Measurable fun p : t.stepTermField c f T Ω R Λ × StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X.1 ↦ stepCompSplit f T Ω R Λ X.1 p.2 :=
      (stepCompSplit f T Ω R Λ X.1).measurable.comp measurable_snd
    have hv := measurable_fst.comp (measurable_snd.comp hsp)
    have hA := measurable_snd.comp (measurable_snd.comp hsp)
    have hx := measurable_oldPoint.comp ((measurable_stepTermFibre.comp measurable_fst).prodMk ((measurable_mixedOut (f := f) X.1).comp (measurable_fst.prodMk hv)))
    have hZm : ∀ Z', Measurable fun p : t.stepTermField c f T Ω R Λ × StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X.1 ↦
        Fz Z' (oldPoint f Ω (stepTermFibre p.1) (mixedOut f T Ω R Λ X.1 p.1 (stepCompSplit f T Ω R Λ X.1 p.2).2.1)) ((stepCompSplit f T Ω R Λ X.1 p.2).1 Z') :=
      fun Z' ↦ (hFm Z').comp (hx.prodMk ((measurable_pi_apply Z').comp (measurable_fst.comp hsp)))
    rw [hB]
    exact (((Finset.measurable_prod _ fun Z' _ ↦ hZm Z').mul measurable_const).mul (hWm.comp hA)).const_mul _
  refine sInf_le ⟨B, hBm, fun (x : t.stepTermField c f T Ω R Λ) ψ ↦ ?_, fun (x : t.stepTermField c f T Ω R Λ) q hq ↦ ?_⟩
  · -- the bound of the density
    obtain ⟨y, hy⟩ : ∃ y : t.stepTermField c f T Ω R Λ, y = (stepNewForm (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ).replace X x ψ := ⟨_, rfl⟩
    have h1 : (stepSplit f T hΛ y).2 = Function.update (stepSplit f T hΛ x).2 X ψ := by
      rw [hy]
      exact congrArg Prod.snd ((stepNewForm (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ).split_replace X x ψ)
    have h2 : (stepSplit f T hΛ y).2 X = ψ := (congrFun h1 X).trans (Function.update_self ..)
    have hA : (fun u : OuterIn T Ω R Λ X.1 ↦ stepTermAout y u.1) = (stepCompSplit f T Ω R Λ X.1 ψ).2.2 := funext fun u ↦ by
      rw [← stepSplit_outer (hΛ := hΛ) y X u.1 u.2, h2]
      rfl
    have hφ : (stepCompSplit f T Ω R Λ X.1 ψ).1 Z = stepTermFibre y Z.1 := by
      rw [← stepSplit_inl (hΛ := hΛ) y X Z.1 Z.2, h2]
      rfl
    have hfib : Function.update (stepTermFibre (T := T) x) Z.1 (stepTermFibre (T := T) y Z.1) = stepTermFibre (T := T) y := by
      funext Z'
      rcases eq_or_ne Z' Z.1 with rfl | hne
      · exact Function.update_self ..
      rw [Function.update_of_ne hne]
      have hX' : (⟨_, stepComp_mem T hΛ (.inl Z')⟩ : (stepLabel T Ω R Λ).largeComponents) ≠ X := fun h ↦ hne (congrArg Subtype.val (hZ ⟨Z', congrArg Subtype.val h⟩))
      have h5 : (stepSplit f T hΛ y).2 ⟨_, stepComp_mem T hΛ (.inl Z')⟩ = (stepSplit f T hΛ x).2 ⟨_, stepComp_mem T hΛ (.inl Z')⟩ :=
        (congrFun h1 _).trans (Function.update_of_ne hX' _ _)
      exact (stepSplit_inl (hΛ := hΛ) x ⟨_, stepComp_mem T hΛ (.inl Z')⟩ Z' rfl).symm.trans
        ((congrFun h5.symm ⟨.inl Z', rfl⟩).trans (stepSplit_inl (hΛ := hΛ) y ⟨_, stepComp_mem T hΛ (.inl Z')⟩ Z' rfl))
    have hrep : f.replace Z.1 (oldPoint f Ω (stepTermFibre x) (stepTermVout y)) (stepTermFibre y Z.1) = oldPoint f Ω (stepTermFibre y) (stepTermVout y) := by
      rw [DensityTerm.ComponentForm.replace, oldPoint, split_fibrePoint, hfib]
      rfl
    have hrep' : f.replace Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) = oldPoint f Ω (stepTermFibre y) (stepTermVout y) := by
      rw [DensityTerm.ComponentForm.replace, oldPoint, split_fibrePoint, Function.update_eq_self]
      rfl
    have hFz : d₀ (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) ≤ Fz Z (oldPoint f Ω (stepTermFibre x) (stepTermVout y)) (stepTermFibre y Z.1) := by
      refine (le_of_eq ?_).trans (hFle Z _ _)
      rw [hdz]
      exact hd₀ _ _ _ (hrep'.trans hrep.symm)
    refine (hd x y ψ hy h2).trans ?_
    rw [hB]
    dsimp only
    rw [hone, mul_one, ← stepTermVout_eq_mixedOut (hΛ := hΛ) X h1, hφ, ← hA, hW]
    exact mul_le_mul' le_rfl (mul_le_mul' hFz le_rfl)
  · -- the integral
    have : IsEmpty ((stepNewTerm hΛ w F hF 𝒜 S hS).freeBonds P X.1) := Finset.isEmpty_coe_sort.2 (freeBonds_stepNewTerm P X.1)
    have hq1 : ∀ z, q z = q default := fun z ↦ congrArg q (Subsingleton.elim _ _)
    have hq2 : ∫⁻ v, q v ∂(Measure.pi fun _ ↦ haar G) = q default := by
      rw [lintegral_congr hq1, lintegral_const, measure_univ, mul_one]
    have hW2 : ∫⁻ A, W A = ENNReal.ofReal (Real.sqrt (8 * Real.pi / γw) ^
        (Module.finrank ℝ (GaugeGroup.LieSpace c.historyTests.cubeTest.hG) * Fintype.card (OuterIn T Ω R Λ X.1))) := by
      rw [hW]
      exact GaugeGroup.LieSpace.lintegral_exp_neg_sum_sq hγw
    have hx : ∀ Z', Measurable (Function.uncurry fun (v : BondIn T Ω R Λ X.1 → G.carrier) (φ : f.Φ Z'.1) ↦
        Fz Z' (oldPoint f Ω (stepTermFibre x) (mixedOut f T Ω R Λ X.1 x v)) φ) := fun Z' ↦ by
      have h1 : Measurable fun p : (BondIn T Ω R Λ X.1 → G.carrier) × f.Φ Z'.1 ↦ (x, p.1) := measurable_const.prodMk measurable_fst
      have h2 : Measurable fun p : (BondIn T Ω R Λ X.1 → G.carrier) × f.Φ Z'.1 ↦ (stepTermFibre x, mixedOut f T Ω R Λ X.1 x p.1) :=
        measurable_const.prodMk ((measurable_mixedOut (f := f) X.1).comp h1)
      exact (hFm Z').comp ((measurable_oldPoint.comp h2).prodMk measurable_snd)
    have hI := lintegral_stepCompMeasure_le f T Ω R Λ X.1 hx (H := fun _ ↦ 1) measurable_const (W := fun _ _ A ↦ W A) (hWm.comp (measurable_snd.comp measurable_snd))
      (fun Z' v ↦ hFint1 Z' _) (B := 1) (by rw [lintegral_const, measure_univ, mul_one]) fun _ _ ↦ hW2.le
    rw [hone, mul_one, hdz] at hI
    have hq3 : ∀ z b, q z * b = q default * b := fun z b ↦ by rw [hq1 z]
    refine (lintegral_congr fun ψ ↦ hq3 _ _).trans_le ?_
    rw [hq2]
    refine (lintegral_const_mul (μ := stepCompMeasure f T (Ω := Ω) (R := R) (Λ := Λ) X.1) _ (hBm.comp measurable_prodMk_left)).trans_le ?_
    rw [mul_comm]
    refine mul_le_mul' ?_ le_rfl
    rw [hB, mul_assoc, mul_comm (ENNReal.ofReal _)]
    have hB1 : Measurable fun ψ ↦ (∏ Z', Fz Z' (oldPoint f Ω (stepTermFibre x) (mixedOut f T Ω R Λ X.1 x (stepCompSplit f T Ω R Λ X.1 ψ).2.1)) ((stepCompSplit f T Ω R Λ X.1 ψ).1 Z')) * 1 *
        W (stepCompSplit f T Ω R Λ X.1 ψ).2.2 := by
      have hsp := (stepCompSplit f T Ω R Λ X.1).measurable
      exact ((Finset.measurable_prod _ fun Z' _ ↦ (hx Z').comp ((measurable_fst.comp (measurable_snd.comp hsp)).prodMk ((measurable_pi_apply Z').comp (measurable_fst.comp hsp)))).mul
        measurable_const).mul (hWm.comp (measurable_snd.comp (measurable_snd.comp hsp)))
    exact (lintegral_const_mul κ hB1).trans_le (mul_le_mul' le_rfl hI)

/-- **One step with a weight** (Core, the proof of `lem:untreated-factor`, the integral).  Let `Z` be the only component of `Z_n` in the component `X` of the new term, and let the weights satisfy
`p₁ ζ e^{-(γ/8) ∑ ‖A'‖²} ≤ κ p` at the fields at which the density of `X` does not vanish, `p` at the old point.  Then the least constant of `p₁` is at most that of `p` times `κ (8π/γ)^{dN_X/2}`. -/
theorem leastMass_bareDensity_stepNewTerm_le (hL : 28 ≤ C.L) (ht : t.IsDensityTerm c D Sp) (h𝒜 : 𝒜.relic = t.action.relic)
    (hold : ∀ y ∈ S, ∃ x ∈ t.history, (f.split x).2 = stepTermFibre y) (X : (stepLabel T Ω R Λ).largeComponents) (Z : OldIn T Ω R Λ X.1) (hZ : ∀ Z' : OldIn T Ω R Λ X.1, Z' = Z)
    (hγw : 0 < γw) (P P' : ROperationParams) {p₁ : t.stepTermField c f T Ω R Λ → ℝ≥0∞} {p : t.Field → ℝ≥0∞} {κ : ℝ≥0∞} (hκ : κ ≠ 0)
    (hp : ∀ y : t.stepTermField c f T Ω R Λ,
      (stepNewTerm hΛ ((stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ) F hF 𝒜 S hS).bareDensity c Sp (stepNewForm hΛ) X y ((stepSplit f T hΛ y).2 X) ≠ 0 →
      p₁ y * (ENNReal.ofReal (zetaVal T R Λ X.1 (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y)) *
        ENNReal.ofReal (Real.exp (-(γw / 8) * ∑ u : OuterIn T Ω R Λ X.1, ‖stepTermAout y u.1‖ ^ 2))) ≤ κ * p (oldPoint f Ω (stepTermFibre y) (stepTermVout y))) :
    leastMass (stepNewForm (w := (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ) P X
        (fun x ψ ↦ p₁ ((stepNewForm (w := (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ).replace X x ψ) *
          (stepNewTerm hΛ ((stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ) F hF 𝒜 S hS).bareDensity c Sp (stepNewForm hΛ) X x ψ) ≤
      κ * ENNReal.ofReal (Real.sqrt (8 * Real.pi / γw) ^
          (Module.finrank ℝ (GaugeGroup.LieSpace c.historyTests.cubeTest.hG) * Fintype.card (OuterIn T Ω R Λ X.1))) *
        leastMass f P' Z.1 (fun x φ ↦ p (f.replace Z.1 x φ) * t.bareDensity c Sp f Z.1 x φ) := by
  obtain ⟨w, hw⟩ : ∃ w, w = (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ := ⟨_, rfl⟩
  have hbd := fun y ↦ bareDensity_stepNewTerm_le (F := F) (hF := hF) (hS := hS) (A₀ := A₀) (hγr := hγr) (hSb := hSb) (m := m) (γw := γw) (hM := hM) (hΛ := hΛ) (hf := hf) (t' := t')
    hL ht h𝒜 hold X y
  rw [← hw] at hp hbd ⊢
  have hone : ∀ (h : OldIn T Ω R Λ X.1 → ℝ≥0∞), ∏ Z', h Z' = h Z := fun h ↦ Fintype.prod_eq_single Z fun Z' h' ↦ absurd (hZ Z') h'
  refine leastMass_stepNewForm_le X Z hZ hγw P P' hκ (fun x x' φ h ↦ ?_) fun x y ψ hy h2 ↦ ?_
  · simp only [bareDensity, h]
  have h3 : (stepNewForm (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ).replace X y ψ = y := (congrArg ((stepNewForm (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ).replace X y) h2.symm).trans ((stepNewForm (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hΛ).replace_self X y)
  have h4 : (stepNewTerm hΛ w F hF 𝒜 S hS).bareDensity c Sp (stepNewForm hΛ) X x ψ = (stepNewTerm hΛ w F hF 𝒜 S hS).bareDensity c Sp (stepNewForm hΛ) X y ((stepSplit f T hΛ y).2 X) := by
    rw [h2]
    unfold bareDensity
    rw [h3, ← hy]
  have h9 : f.replace Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) = oldPoint f Ω (stepTermFibre y) (stepTermVout y) := by
    rw [DensityTerm.ComponentForm.replace, oldPoint, split_fibrePoint, Function.update_eq_self]
    rfl
  refine (congrArg₂ (· * ·) (congrArg p₁ hy.symm) h4).trans_le ?_
  rw [h9]
  by_cases h0 : (stepNewTerm hΛ w F hF 𝒜 S hS).bareDensity c Sp (stepNewForm hΛ) X y ((stepSplit f T hΛ y).2 X) = 0
  · rw [h0, mul_zero]
    exact zero_le
  obtain ⟨W, hW⟩ : ∃ W, W = ENNReal.ofReal (Real.exp (-(γw / 8) * ∑ u : OuterIn T Ω R Λ X.1, ‖stepTermAout y u.1‖ ^ 2)) := ⟨_, rfl⟩
  have h5 := hbd y
  rw [hone] at h5
  have h6 : ENNReal.ofReal (Real.exp (-(γw / 4 * outerMass T Ω R Λ X.1 (stepTermAout y)))) = W * W := by
    have h7 : outerMass T Ω R Λ X.1 (stepTermAout y) = ∑ u : OuterIn T Ω R Λ X.1, ‖stepTermAout y u.1‖ ^ 2 :=
      Finset.sum_subtype (p := fun u ↦ stepComp T Ω R Λ (.inr (.inr u)) = X.1) _ (fun u ↦ by simp) _
    rw [hW, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, h7]
    congr 2
    ring
  rw [h6] at h5
  have h8 := hp y h0
  rw [← hW] at h8 ⊢
  refine (mul_le_mul' le_rfl h5).trans ?_
  calc _ = (p₁ y * (ENNReal.ofReal (zetaVal T R Λ X.1 (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y)) * W)) *
        (t.bareDensity c Sp f Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) * W) := by ring
    _ ≤ κ * p (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) * (t.bareDensity c Sp f Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) * W) := mul_le_mul' h8 le_rfl
    _ = _ := by ring

end CoreTerm

end CoreLean.WilsonLoop

end

end
