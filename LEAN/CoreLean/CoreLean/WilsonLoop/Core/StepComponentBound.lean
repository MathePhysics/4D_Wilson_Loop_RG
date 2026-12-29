module

public import CoreLean.WilsonLoop.Core.ComponentMassBound
public import CoreLean.WilsonLoop.Core.StepOldDensity
public import CoreLean.WilsonLoop.Core.StepPairBound
public import CoreLean.WilsonLoop.Core.StepRelicFactor

/-!
# The factor of a component after a step

For a component `𝒳` of the region of large fields of a new term of a step the factor `𝔗_{n+1}(𝒳)` is at most the
product of the factors `𝔗_n(Z)` of the components `Z` of `Z_n` in `𝒳`, of a Gaussian integral in the outer variable, of
a number of pairs, and of `e^{-gf m}`, where `m` is a lower bound of the number of the cubes of `𝒳` with a failed
test (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-component-factor`).

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.freeBonds_stepNewTerm`: no bond of the new term lies in a relic region of its order.
* `CoreLean.WilsonLoop.CoreTerm.massDensity_stepNewTerm_le`: the bound of the function under the integral.
* `CoreLean.WilsonLoop.CoreTerm.componentMass_stepNewTerm_le`: the bound of the factor.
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

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ}

/-! ### The fields of a component in the split fields -/

theorem stepSplit_inl (y : t.stepTermField c f T Ω R Λ) (X : (stepLabel T Ω R Λ).largeComponents) (Z : t.label.largeComponents)
    (hZ : stepComp T Ω R Λ (.inl Z) = X.1) : (stepSplit f T hΛ y).2 X ⟨.inl Z, hZ⟩ = stepTermFibre y Z := by
  obtain ⟨X, hX⟩ := X
  obtain rfl : stepComp T Ω R Λ (.inl Z) = X := hZ
  rfl

theorem stepSplit_out (y : t.stepTermField c f T Ω R Λ) (X : (stepLabel T Ω R Λ).largeComponents) (b : t.label.stepOutBonds Ω)
    (hb : stepComp T Ω R Λ (.inr (.inl b)) = X.1) : (stepSplit f T hΛ y).2 X ⟨.inr (.inl b), hb⟩ = stepTermVout y b := by
  obtain ⟨X, hX⟩ := X
  obtain rfl : stepComp T Ω R Λ (.inr (.inl b)) = X := hb
  rfl

theorem stepSplit_outer (y : t.stepTermField c f T Ω R Λ) (X : (stepLabel T Ω R Λ).largeComponents)
    (u : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) (hu : stepComp T Ω R Λ (.inr (.inr u)) = X.1) :
    (stepSplit f T hΛ y).2 X ⟨.inr (.inr u), hu⟩ = stepTermAout y u := by
  obtain ⟨X, hX⟩ := X
  obtain rfl : stepComp T Ω R Λ (.inr (.inr u)) = X := hu
  rfl

/-- The density of a component from local factors at the fields of a field of the new term. -/
theorem toStepWeights_weight_split (D : LocalWeights f T Ω R Λ) (X : (stepLabel T Ω R Λ).largeComponents) (V : GField G (C.cellNum (n + 1)))
    (y : t.stepTermField c f T Ω R Λ) :
    (D.toStepWeights hΛ).weight X V ((stepSplit f T hΛ y).2 X) = D.val X V (stepTermFibre y) (stepTermVout y) (stepTermAout y) := by
  have h : X.1 ∈ (stepLabel T Ω R Λ).largeComponents ∧
      Nonempty (∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X) := ⟨X.2, ⟨(stepSplit f T hΛ y).2⟩⟩
  refine (dite_eq_left h).trans ?_
  exact D.val_congr_split hΛ X (fun _ _ => rfl) (Function.update_self X ((stepSplit f T hΛ y).2 X) h.2.some)

variable (f T Ω R Λ) in
open Classical in
/-- **The field `V^{out}_n` with given values on the bonds of a component** and the values of a field `x` elsewhere. -/
def mixedOut (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (x : t.stepTermField c f T Ω R Λ) (v : BondIn T Ω R Λ X → G.carrier) :
    t.label.stepOutBonds Ω → G.carrier :=
  fun b ↦ if h : stepComp T Ω R Λ (.inr (.inl b)) = X then v ⟨b, h⟩ else stepTermVout x b

theorem measurable_mixedOut (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) :
    Measurable fun p : t.stepTermField c f T Ω R Λ × (BondIn T Ω R Λ X → G.carrier) ↦ mixedOut f T Ω R Λ X p.1 p.2 := by
  classical
  have key : ∀ b : t.label.stepOutBonds Ω, Measurable fun p : t.stepTermField c f T Ω R Λ × (BondIn T Ω R Λ X → G.carrier) ↦
      if h : stepComp T Ω R Λ (.inr (.inl b)) = X then p.2 ⟨b, h⟩ else stepTermVout p.1 b := fun b ↦ by
    by_cases h : stepComp T Ω R Λ (.inr (.inl b)) = X
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply b).comp (measurable_stepTermVout.comp measurable_fst)
  exact Measurable.of_eval key

section NewTerm

variable {F : t.stepTermField c f T Ω R Λ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C t.Pending}
  {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S} {D : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- **The field `V^{out}_n` of a field of the new term with new values in a component.** -/
theorem stepTermVout_eq_mixedOut (X : (stepLabel T Ω R Λ).largeComponents) {x y : t.stepTermField c f T Ω R Λ}
    {ψ : StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X} (h1 : (stepSplit f T hΛ y).2 = Function.update (stepSplit f T hΛ x).2 X ψ) :
    stepTermVout y = mixedOut f T Ω R Λ X x (stepCompSplit f T Ω R Λ X ψ).2.1 := by
  funext b
  by_cases h : stepComp T Ω R Λ (.inr (.inl b)) = X
  · rw [← stepSplit_out (hΛ := hΛ) y X b h, h1, Function.update_self]
    unfold mixedOut
    rw [dite_eq_left h]
    rfl
  · rw [← stepSplit_out (hΛ := hΛ) y ⟨_, stepComp_mem T hΛ (.inr (.inl b))⟩ b rfl, h1,
      Function.update_of_ne fun h' ↦ h (congrArg Subtype.val h')]
    unfold mixedOut
    rw [dite_eq_right h]
    exact stepSplit_out (hΛ := hΛ) x ⟨_, stepComp_mem T hΛ (.inr (.inl b))⟩ b rfl

/-- **No bond of the new term lies in a relic region of its order**: the exceptional case of `def:component-factor` does not occur after a step. -/
theorem freeBonds_stepNewTerm {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)} (P : ROperationParams)
    (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) : (stepNewTerm hΛ w F hF 𝒜 S hS).freeBonds P X = ∅ := by
  refine eq_empty_of_forall_notMem fun b hb ↦ ?_
  obtain ⟨h1, h2⟩ := mem_inter.1 (mem_sdiff.1 hb).1
  refine (mem_componentBonds.1 h1).2 ?_
  exact (Finset.ext_iff.1 (Label.haarBonds_eq_innerBonds (stepLabel T Ω R Λ) (relicsAt_step (.ofCascade Ω R Λ) T.hLR)) b).2
    (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 h2).1)

variable {rM : ℝ} {Fn : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM}
  {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
  {A₀ : ActStep (refStep T Ω R Λ).P.hG rM Fn hj hmw hC ΩD γ CD} {hγr : 0 ≤ Fn.γr}
  {hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n} {m : ℕ} {γw : ℝ} {hM : (C.L + 9) * C.M₂ ≤ C.M} {hf : f.StateLocal} {t' : ℝ≥0∞}
  {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} {g : ℕ → ℝ}

variable (T Ω R Λ) in
/-- The points of the gauge fixing of a set `𝖯` in a component. -/
def pairPoints (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (P : Finset (C.s (n + 1) hk).Idx) : Finset (C.cells (n + 1) hk).Idx :=
  (t.label.gaugePointsOff hk P (Ω : Finset _)).filter (cellCube hk · ∈ compCubes (.ofCascade Ω R Λ) T.hLR X)

open Classical in
/-- **The bound of the function under the integral `𝔗_{n+1}(𝒳)`** (Core, the proof of `lem:step-component-factor`): at a field `y` of the new term it is at most the
product of the functions under the integrals of the components `Z` of `Z_n` in `𝒳`, of the sum over the pairs of the factors of the gauge fixing, of a
Gaussian in the outer variable, and of `e^{-gf m}`. -/
theorem massDensity_stepNewTerm_le (hL : 28 ≤ C.L) (ht : t.IsDensityTerm c D Sp) (h𝒜 : 𝒜.relic = t.action.relic)
    (hold : ∀ y ∈ S, ∃ x ∈ t.history, (f.split x).2 = stepTermFibre y) (X : (stepLabel T Ω R Λ).largeComponents) {cP gf s : ℝ} (hγw : 0 ≤ γw) (hs : 0 ≤ s)
    (hgf : 0 ≤ gf) (hgB : gf ≤ γw * s ^ 2 / (16 * N)) {fl : ℕ} {P₀ : Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx → Finset (C.cells (n + 1) hk).Idx}
    {k : Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx → ℕ}
    (hP₀ : ∀ q ∈ t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X.1), P₀ q ⊆ pairPoints T Ω R Λ X.1 q.1)
    {y : t.stepTermField c f T Ω R Λ}
    (hact : ∀ q ∈ t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X.1),
      ((stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ).weight X.1 (t.stepTermToBlock c f T Ω R Λ y) ((stepSplit f T hΛ y).2 X) ≠ 0 →
      t.label.zetaPart hk Ω c.historyTests.κs (c.historyTests.ε (n + 1)) (2 * c.historyTests.ϑ n)
        (fun d ↦ c.historyTests.cubeTest.test (n + 1) hk d (t.stepTermToBlock c f T Ω R Λ y))
        (compDeviation T R Λ X.1 (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y))
        (c.historyTests.gaugeFactor hk T.g (outAt f Ω (stepTermFibre y) (stepTermVout y))) (compCubes (.ofCascade Ω R Λ) T.hLR X.1) q.1 q.2 ≠ 0 →
      ∑ Z : OldIn T Ω R Λ X.1, t.label.componentFactorExponent Z.1.1 c heM₁ a (invCouplingSq g t.action.cutoff n)
          (t.data (oldPoint f Ω (stepTermFibre y) (stepTermVout y))) +
        ENNReal.ofReal (cP * k q - 1 / T.g ^ 2 * c.𝔱.gaugeFixingFunction n hk (P₀ q) (outAt f Ω (stepTermFibre y) (stepTermVout y))) ≤
          (stepLabel T Ω R Λ).componentFactorExponent X.1 c heM₁ a (invCouplingSq g 𝒜.cutoff (n + 1)) (t.stepTermData c f T Ω R Λ y) ∧
        fl ≤ k q + #(outerCubes T Ω R Λ s X.1 (stepTermAout y))) :
    (stepNewTerm hΛ ((stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ) F hF 𝒜 S hS).massDensity c Sp (stepNewForm hΛ) heM₁ a g X y
        ((stepSplit f T hΛ y).2 X) ≤
      (∏ Z : OldIn T Ω R Λ X.1, t.massDensity c Sp f heM₁ a g Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1)) *
        (∑ q ∈ t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X.1), ENNReal.ofReal (Real.exp (-((cP - gf) * k q))) *
          gaugePart T Ω R Λ X.1 T.g (pairPoints T Ω R Λ X.1 q.1) (P₀ q) fun b ↦ stepTermVout y b.1) *
        ENNReal.ofReal (Real.exp (-(γw / 8) * ∑ u : OuterIn T Ω R Λ X.1, ‖stepTermAout y u.1‖ ^ 2)) * ENNReal.ofReal (Real.exp (-(gf * fl))) := by
  set w := (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ with hw
  set t₁ := stepNewTerm hΛ w F hF 𝒜 S hS with ht₁
  set f₁ : t₁.ComponentForm := stepNewForm hΛ with hf₁
  set ψ := (stepSplit f T hΛ y).2 X with hψ
  have hy : f₁.replace X y ψ = y := f₁.replace_self X y
  set aX := (stepLabel T Ω R Λ).componentFactorExponent X.1 c heM₁ a (invCouplingSq g 𝒜.cutoff (n + 1)) (t.stepTermData c f T Ω R Λ y) with haX
  set V := t.stepTermToBlock c f T Ω R Λ y with hV
  -- the density without its test
  have h0 : t₁.massDensity c Sp f₁ heM₁ a g X y ψ ≤ EReal.exp (-(ENNReal.toEReal aX)) * w.weight X.1 V ψ * ∏ q ∈ t₁.relicsIn X.1, t₁.relicSup Sp f₁ X q ψ := by
    unfold massDensity
    simp only [hy]
    split_ifs
    exacts [zero_le, le_rfl]
  refine h0.trans ?_
  rcases eq_or_ne (w.weight X.1 V ψ) 0 with hw0 | hw0
  · rw [hw0, ENNReal.coe_zero, mul_zero, zero_mul]
    exact zero_le
  have hwD : w.weight X.1 V ψ = (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').val X V (stepTermFibre y) (stepTermVout y) (stepTermAout y) :=
    toStepWeights_weight_split _ X V y
  obtain ⟨htest, -, -⟩ := factors_ne_zero_of_stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t' X V _ _ _ (hwD ▸ hw0)
  -- the relic regions
  have hrel : ∏ q ∈ t₁.relicsIn X.1, t₁.relicSup Sp f₁ X q ψ ≤ ∏ Z : OldIn T Ω R Λ X.1, ∏ q ∈ t.relicsIn Z.1.1, t.relicSup Sp f Z.1 q (stepTermFibre y Z.1) := by
    refine (prod_relicsIn_eq X fun q ↦ t₁.relicSup Sp f₁ X q ψ).trans_le (prod_le_prod fun Z _ ↦ prod_le_prod fun q _ ↦ ?_)
    rw [← stepSplit_inl (hΛ := hΛ) y X Z.1 Z.2]
    exact relicSup_stepNewTerm_le ht hf h𝒜 hold X Z.1 Z.2 q ψ
  -- the weight
  have hwt : (w.weight X.1 V ψ : ℝ≥0∞) ≤ (∏ Z : OldIn T Ω R Λ X.1, (f.weight Z.1 (outAt f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) : ℝ≥0∞)) *
      (ENNReal.ofReal (zetaVal T R Λ X.1 V (stepTermFibre y) (stepTermVout y) (stepTermAout y)) *
        ENNReal.ofReal (Real.exp (-(γw / 4 * outerMass T Ω R Λ X.1 (stepTermAout y))))) := by
    rw [hwD]
    refine (ENNReal.coe_le_coe.2 (stepLocalWeights_val_le A₀ hγr hSb m γw hM hΛ hf t' X V _ _ _)).trans (le_of_eq ?_)
    rw [ENNReal.coe_mul, ENNReal.coe_mul, show ∀ (s : Finset t.label.largeComponents) (h : t.label.largeComponents → ℝ≥0), ((∏ Z ∈ s, h Z : ℝ≥0) : ℝ≥0∞) = ∏ Z ∈ s, (h Z : ℝ≥0∞) from
      fun s h ↦ map_prod ENNReal.ofNNRealHom h s]
    refine congrArg (· * _) (Finset.prod_subtype (p := fun Z ↦ stepComp T Ω R Λ (.inl Z) = X.1) _ (fun Z ↦ by simp) _)
  -- the sum over the pairs
  have hsum : EReal.exp (-(ENNReal.toEReal aX)) * ENNReal.ofReal (zetaVal T R Λ X.1 V (stepTermFibre y) (stepTermVout y) (stepTermAout y)) *
        ENNReal.ofReal (Real.exp (-(γw / 4 * outerMass T Ω R Λ X.1 (stepTermAout y)))) ≤
      (∏ Z : OldIn T Ω R Λ X.1, EReal.exp (-(ENNReal.toEReal (t.label.componentFactorExponent Z.1.1 c heM₁ a (invCouplingSq g t.action.cutoff n)
          (t.data (oldPoint f Ω (stepTermFibre y) (stepTermVout y))))))) *
        (∑ q ∈ t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X.1), ENNReal.ofReal (Real.exp (-((cP - gf) * k q))) *
          gaugePart T Ω R Λ X.1 T.g (pairPoints T Ω R Λ X.1 q.1) (P₀ q) fun b ↦ stepTermVout y b.1) *
        ENNReal.ofReal (Real.exp (-(γw / 8) * ∑ u : OuterIn T Ω R Λ X.1, ‖stepTermAout y u.1‖ ^ 2)) * ENNReal.ofReal (Real.exp (-(gf * fl))) := by
    have h1 : ∀ q ∈ t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X.1), 0 ≤ t.label.zetaPart hk Ω c.historyTests.κs (c.historyTests.ε (n + 1))
        (2 * c.historyTests.ϑ n) (fun d ↦ c.historyTests.cubeTest.test (n + 1) hk d V)
        (compDeviation T R Λ X.1 V (stepTermFibre y) (stepTermVout y) (stepTermAout y))
        (c.historyTests.gaugeFactor hk T.g (outAt f Ω (stepTermFibre y) (stepTermVout y))) (compCubes (.ofCascade Ω R Λ) T.hLR X.1) q.1 q.2 :=
      fun q _ ↦ mul_nonneg (mul_nonneg (softTerm_nonneg ..) (softTerm_nonneg ..)) (prod_nonneg fun y _ ↦ gaugeFactor_nonneg ..)
    unfold zetaVal
    rw [ENNReal.ofReal_sum_of_nonneg h1, mul_sum, sum_mul, mul_sum, sum_mul, sum_mul]
    exact sum_le_sum fun q hq ↦ exp_mul_zetaPart_le X.2 hΛ hγw hs hgf hgB (hP₀ q hq) (hact q hq hw0)
  -- the densities of the old components
  have hold' : ∀ Z : OldIn T Ω R Λ X.1, t.massDensity c Sp f heM₁ a g Z.1 (oldPoint f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) = _ :=
    fun Z ↦ massDensity_oldPoint hL X Z.2 htest
  simp only [hold', prod_mul_distrib]
  refine (mul_le_mul' (mul_le_mul' le_rfl hwt) hrel).trans ?_
  calc _ = (∏ Z : OldIn T Ω R Λ X.1, (f.weight Z.1 (outAt f Ω (stepTermFibre y) (stepTermVout y)) (stepTermFibre y Z.1) : ℝ≥0∞)) *
        (∏ Z : OldIn T Ω R Λ X.1, ∏ q ∈ t.relicsIn Z.1.1, t.relicSup Sp f Z.1 q (stepTermFibre y Z.1)) *
        (EReal.exp (-(ENNReal.toEReal aX)) * ENNReal.ofReal (zetaVal T R Λ X.1 V (stepTermFibre y) (stepTermVout y) (stepTermAout y)) *
          ENNReal.ofReal (Real.exp (-(γw / 4 * outerMass T Ω R Λ X.1 (stepTermAout y))))) := by ring
    _ ≤ _ := mul_le_mul' le_rfl hsum
    _ = _ := by ring

/-- The old point is measurable in the fields of the components of `Z_n` and in the field `V^{out}_n`. -/
theorem measurable_oldPoint : Measurable fun p : f.Fields × (t.label.stepOutBonds Ω → G.carrier) ↦ oldPoint f Ω p.1 p.2 := by
  classical
  have key : ∀ b : t.haarBonds, Measurable fun p : f.Fields × (t.label.stepOutBonds Ω → G.carrier) ↦
      if h : b.1 ∈ t.label.stepOutBonds Ω then p.2 ⟨b.1, h⟩ else 1 := fun b ↦ by
    by_cases h : b.1 ∈ t.label.stepOutBonds Ω
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dite_eq_right h]
      exact measurable_const
  exact f.measurable_fibrePoint.comp (measurable_fst.prodMk (Measurable.of_eval key))

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The number of the pairs of a component** is at most `4^S`, with the number `S` of the cubes of `𝗌_{n+1}` in it. -/
theorem card_zetaPairs_le {ℓ : Label C n} (Ω Y : Finset (C.r (n + 1) hk).Idx) :
    #(ℓ.zetaPairs hk Ω Y) ≤ 4 ^ #(univ.filter fun d : (C.s (n + 1) hk).Idx ↦ sCube hk d ∈ Y) := by
  classical
  set Sc := univ.filter fun d : (C.s (n + 1) hk).Idx ↦ sCube hk d ∈ Y with hSc
  have h1 : ℓ.zetaPairs hk Ω Y ⊆ Sc.powerset ×ˢ Sc.powerset := fun q hq ↦ by
    obtain ⟨h1, h2, -⟩ := mem_zetaPairs.1 hq
    exact mem_product.2 ⟨mem_powerset.2 fun d hd ↦ mem_filter.2 ⟨mem_univ _, (h1 d hd).1⟩, mem_powerset.2 fun d hd ↦ mem_filter.2 ⟨mem_univ _, (h2 d hd).1⟩⟩
  refine (card_le_card h1).trans (le_of_eq ?_)
  rw [card_product, card_powerset, ← mul_pow]
  norm_num

/-- **The cost `C_v (ε/g)^d` of a point at which the gauge is not fixed** (Core, `lem:gauge-fixing-weight`(i)). -/
def gaugeCost (hG : G.LieInput) (g ε : ℝ) : ℝ :=
  4 * Real.exp (1 / 2) * (Real.pi * Real.sqrt N / 2) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) * (ε / g) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG)

omit [CompactSpace G.carrier] in
theorem one_le_gaugeCost {hG : G.LieInput} {g ε : ℝ} (hg : 0 < g) (h : g ≤ ε) : 1 ≤ gaugeCost hG g ε := by
  have h1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (NeZero.one_le))
  have h2 : (1 : ℝ) ≤ Real.pi * Real.sqrt N / 2 := by
    have h3 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    linarith only [h3, Real.two_le_pi]
  have h3 : (1 : ℝ) ≤ 4 * Real.exp (1 / 2) := by
    have h4 : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
    linarith only [h4]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 (one_le_pow₀ h2)) (one_le_pow₀ ((one_le_div hg).2 h))

variable {Q : LocalisedBackgroundConstants} {c₀ Cα δ γ₀ C₄ η : ℝ} {φ' : Site C.size → ℝ}

open Classical in
/-- **The factor of a component after a step** (Core, `lem:step-component-factor`): `𝔗_{n+1}(𝒳)` is at most the product of the factors `𝔗_n(Z)` of the components `Z`
of `Z_n` in `𝒳`, of `(8π/γ)^{dN_𝒳/2}`, of `4^{S_𝒳}`, and of `e^{-gf m}`, for each number `m` which is at most the number of the cubes of `𝒳` with a failed test at
each field and each pair at which the density does not vanish. -/
theorem componentMass_stepNewTerm_le [ConnectedSpace G.carrier] (num : FailedTestNumbers c Q c₀ Cα δ γ₀ C₄ a η n) (hγ₀ : 0 ≤ γ₀)
    (hη : c.historyTests.newDataConstant T.ε ≤ η) (hg : ∀ j < n + 1, (g (j + 1) ^ 2)⁻¹ ≤ (g j ^ 2)⁻¹) (hφ' : (stepLabel T Ω R Λ).IsCutoff (n + 1) hk φ')
    (hL : 28 ≤ C.L) (ht : t.IsDensityTerm c D Sp) (h𝒜 : 𝒜.relic = t.action.relic) (hc𝒜 : 𝒜.cutoff = Function.update t.action.cutoff (n + 1) φ')
    (hold : ∀ y ∈ S, ∃ x ∈ t.history, (f.split x).2 = stepTermFibre y) (X : (stepLabel T Ω R Λ).largeComponents) {rσ gf s : ℝ}
    (hrσ : IsHaarDensityRadius c.historyTests.cubeTest.hG rσ) (hTg : T.g = g n) (hg0 : 0 < g n) (hgε : g n ≤ (c.ε n).toReal)
    (hε : (c.ε n).toReal ≤ min c.r (2 * rσ / Real.pi)) (hγw : 0 < γw) (hs : 0 ≤ s) (hgf : 0 ≤ gf) (hgB : gf ≤ γw * s ^ 2 / (16 * N))
    (hgP : gf + ((C.L ^ 4 - 1 : ℕ) : ℝ) * ((3 * (C.M * C.R (n + 1))) ^ 4 : ℕ) * Real.log (gaugeCost c.historyTests.cubeTest.hG (g n) (c.ε n).toReal) ≤
      (g n ^ 2)⁻¹ * (failedTestAction c γ₀ n / 9 ^ 4)) {fl : ℕ}
    (hfl : ∀ (y : t.stepTermField c f T Ω R Λ), ∀ q ∈ t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X.1),
      ((stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ).weight X.1 (t.stepTermToBlock c f T Ω R Λ y) ((stepSplit f T hΛ y).2 X) ≠ 0 →
      t.label.zetaPart hk Ω c.historyTests.κs (c.historyTests.ε (n + 1)) (2 * c.historyTests.ϑ n)
        (fun d ↦ c.historyTests.cubeTest.test (n + 1) hk d (t.stepTermToBlock c f T Ω R Λ y))
        (compDeviation T R Λ X.1 (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y))
        (c.historyTests.gaugeFactor hk T.g (stepTermOutField y)) (compCubes (.ofCascade Ω R Λ) T.hLR X.1) q.1 q.2 ≠ 0 →
      fl ≤ #((q.1 ∪ q.2).image (sCube hk)) + #(outerCubes T Ω R Λ s X.1 (stepTermAout y))) (P P' : ROperationParams) :
    (stepNewTerm hΛ ((stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ) F hF 𝒜 S hS).componentMass c Sp (stepNewForm hΛ) P heM₁ (2 * a) g X ≤
      (∏ Z : OldIn T Ω R Λ X.1, t.componentMass c Sp f P' heM₁ (2 * a) g Z.1) *
        4 ^ #(univ.filter fun d : (C.s (n + 1) hk).Idx ↦ sCube hk d ∈ compCubes (.ofCascade Ω R Λ) T.hLR X.1) *
        ENNReal.ofReal (Real.sqrt (8 * Real.pi / γw) ^
          (Module.finrank ℝ (GaugeGroup.LieSpace c.historyTests.cubeTest.hG) * Fintype.card (OuterIn T Ω R Λ X.1))) *
        ENNReal.ofReal (Real.exp (-(gf * fl))) := by
  set w := (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t').toStepWeights hΛ with hw
  set t₁ := stepNewTerm hΛ w F hF 𝒜 S hS with ht₁
  set f₁ : t₁.ComponentForm := stepNewForm hΛ with hf₁
  set prs := t.label.zetaPairs hk Ω (compCubes (.ofCascade Ω R Λ) T.hLR X.1) with hprs
  set cP := (g n ^ 2)⁻¹ * (failedTestAction c γ₀ n / 9 ^ 4) with hcP
  set Kv := gaugeCost c.historyTests.cubeTest.hG (g n) (c.ε n).toReal with hKv
  set k : Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx → ℕ := fun q ↦ #((q.1 ∪ q.2).image (sCube hk)) with hk'
  have hKv1 : 1 ≤ Kv := one_le_gaugeCost hg0 hgε
  choose! P₀ hP₀ hcard hact using fun q (hq : q ∈ prs) ↦ exists_gaugePoints_componentAction (heM₁ := heM₁) (g := g) num hγ₀ hη hf hg ht.cutoff hφ' X.2 hq
  choose Fz hFm hFle hFint using fun Z : OldIn T Ω R Λ X.1 ↦ exists_bound_componentMass (t := t) (c := c) (Sp := Sp) (f := f) P' heM₁ (2 * a) g Z.1
  set H : (BondIn T Ω R Λ X.1 → G.carrier) → ℝ≥0∞ := fun v ↦
    ∑ q ∈ prs, ENNReal.ofReal (Real.exp (-((cP - gf) * k q))) * gaugePart T Ω R Λ X.1 T.g (pairPoints T Ω R Λ X.1 q.1) (P₀ q) v with hH
  set W : (OuterIn T Ω R Λ X.1 → GaugeGroup.LieSpace c.historyTests.cubeTest.hG) → ℝ≥0∞ := fun A ↦
    ENNReal.ofReal (Real.exp (-(γw / 8) * ∑ u, ‖A u‖ ^ 2)) with hW
  have hHm : Measurable H := Finset.measurable_sum _ fun q _ ↦ (measurable_gaugePart ..).const_mul _
  have hWm : Measurable W := ((((Finset.measurable_sum _ fun u _ ↦ ((measurable_pi_apply u).norm).pow_const 2).const_mul _).exp)).ennreal_ofReal
  set B : t.stepTermField c f T Ω R Λ → StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X.1 → ℝ≥0∞ := fun x ψ ↦
    (∏ Z, Fz Z (oldPoint f Ω (stepTermFibre x) (mixedOut f T Ω R Λ X.1 x (stepCompSplit f T Ω R Λ X.1 ψ).2.1)) ((stepCompSplit f T Ω R Λ X.1 ψ).1 Z)) *
      H (stepCompSplit f T Ω R Λ X.1 ψ).2.1 * W (stepCompSplit f T Ω R Λ X.1 ψ).2.2 * ENNReal.ofReal (Real.exp (-(gf * fl))) with hB
  -- the integral of the factors of the gauge fixing
  have hHint : ∫⁻ v, H v ∂(Measure.pi fun _ ↦ haar G) ≤ 4 ^ #(univ.filter fun d : (C.s (n + 1) hk).Idx ↦ sCube hk d ∈ compCubes (.ofCascade Ω R Λ) T.hLR X.1) := by
    rw [hH, lintegral_finsetSum _ fun q _ ↦ (measurable_gaugePart ..).const_mul _]
    refine (sum_le_card_nsmul prs _ 1 fun q hq ↦ ?_).trans ?_
    · rw [lintegral_const_mul _ (measurable_gaugePart ..)]
      refine (mul_le_mul' le_rfl (lintegral_gaugePart_le hrσ (hTg ▸ hg0) (hTg ▸ hgε) hε X.2 Subset.rfl (hP₀ q hq))).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_one, hTg]
      change Real.exp _ * Kv ^ _ ≤ 1
      have h1 : (((C.L ^ 4 - 1) * #(P₀ q) : ℕ) : ℝ) ≤ ((C.L ^ 4 - 1 : ℕ) : ℝ) * ((3 * (C.M * C.R (n + 1))) ^ 4 : ℕ) * k q := by
        rw [mul_assoc]
        exact_mod_cast Nat.mul_le_mul_left _ (hcard q hq)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hKv1)
      have h3 := mul_le_mul_of_nonneg_right hgP (Nat.cast_nonneg (α := ℝ) (k q))
      rw [← Real.exp_log (zero_lt_one.trans_le hKv1), ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
      linarith only [h2, h3]
    · rw [nsmul_one]
      exact_mod_cast card_zetaPairs_le (ℓ := t.label) (hk := hk) (Ω : Finset (C.r (n + 1) hk).Idx) (compCubes (.ofCascade Ω R Λ) T.hLR X.1)
  have hBm : Measurable (Function.uncurry B) := by
    have hsp : Measurable fun p : t.stepTermField c f T Ω R Λ × StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X.1 ↦ stepCompSplit f T Ω R Λ X.1 p.2 :=
      (stepCompSplit f T Ω R Λ X.1).measurable.comp measurable_snd
    have hv := measurable_fst.comp (measurable_snd.comp hsp)
    have hA := measurable_snd.comp (measurable_snd.comp hsp)
    have hx := measurable_oldPoint.comp ((measurable_stepTermFibre.comp measurable_fst).prodMk ((measurable_mixedOut (f := f) X.1).comp (measurable_fst.prodMk hv)))
    have hZ : ∀ Z, Measurable fun p : t.stepTermField c f T Ω R Λ × StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X.1 ↦
        Fz Z (oldPoint f Ω (stepTermFibre p.1) (mixedOut f T Ω R Λ X.1 p.1 (stepCompSplit f T Ω R Λ X.1 p.2).2.1)) ((stepCompSplit f T Ω R Λ X.1 p.2).1 Z) :=
      fun Z ↦ (hFm Z).comp (hx.prodMk ((measurable_pi_apply Z).comp (measurable_fst.comp hsp)))
    exact (((Finset.measurable_prod _ fun Z _ ↦ hZ Z).mul (hHm.comp hv)).mul (hWm.comp hA)).mul_const _
  refine sInf_le ⟨B, hBm, fun x ψ ↦ ?_, fun (x : t.stepTermField c f T Ω R Λ) q hq ↦ ?_⟩
  · -- the bound of the density
    set y : t.stepTermField c f T Ω R Λ := f₁.replace X x ψ with hy
    have h1 : (stepSplit f T hΛ y).2 = Function.update (stepSplit f T hΛ x).2 X ψ := congrArg Prod.snd (f₁.split_replace X x ψ)
    have h2 : (stepSplit f T hΛ y).2 X = ψ := (congrFun h1 X).trans (Function.update_self ..)
    have h3 : f₁.replace X y ψ = f₁.replace X x ψ := (congrArg (f₁.replace X y) h2.symm).trans (f₁.replace_self X y)
    have h4 : t₁.massDensity c Sp f₁ heM₁ (2 * a) g X x ψ = t₁.massDensity c Sp f₁ heM₁ (2 * a) g X y ((stepSplit f T hΛ y).2 X) := by
      rw [h2]
      unfold massDensity
      rw [h3]
    have hvo := stepTermVout_eq_mixedOut (hΛ := hΛ) X h1
    have hvb : (fun b : BondIn T Ω R Λ X.1 ↦ stepTermVout y b.1) = (stepCompSplit f T Ω R Λ X.1 ψ).2.1 := funext fun b ↦ by
      rw [← stepSplit_out (hΛ := hΛ) y X b.1 b.2, h2]
      rfl
    have hA : ∀ u : OuterIn T Ω R Λ X.1, stepTermAout y u.1 = (stepCompSplit f T Ω R Λ X.1 ψ).2.2 u := fun u ↦ by
      rw [← stepSplit_outer (hΛ := hΛ) y X u.1 u.2, h2]
      rfl
    have hφ : ∀ Z : OldIn T Ω R Λ X.1, stepTermFibre y Z.1 = (stepCompSplit f T Ω R Λ X.1 ψ).1 Z := fun Z ↦ by
      rw [← stepSplit_inl (hΛ := hΛ) y X Z.1 Z.2, h2]
      rfl
    rw [h4]
    refine (massDensity_stepNewTerm_le (P₀ := P₀) (k := k) (cP := cP) (fl := fl) hL ht h𝒜 hold X hγw.le hs hgf hgB hP₀ fun q hq hw0 hz ↦ ⟨?_, hfl y q hq hw0 hz⟩).trans ?_
    · have hwD := toStepWeights_weight_split (hΛ := hΛ) (stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t') X (t.stepTermToBlock c f T Ω R Λ y) y
      obtain ⟨-, -, hreg⟩ := factors_ne_zero_of_stepLocalWeights A₀ hγr hSb m γw hM hΛ hf t' X _ _ _ _ (hwD ▸ hw0)
      have h5 := hact q hq y hreg hz
      rw [hc𝒜]
      refine le_trans (le_of_eq (congrArg (fun z ↦ _ + ENNReal.ofReal z) ?_)) h5
      rw [hTg, hcP, one_div, mul_assoc]
    · rw [hB]
      dsimp only
      refine mul_le_mul' (mul_le_mul' (mul_le_mul' (prod_le_prod fun Z _ ↦ ?_) (le_of_eq ?_)) (le_of_eq ?_)) le_rfl
      · rw [← hvo, ← hφ Z]
        refine (le_of_eq (massDensity_congr hL hf Z.1 ?_ _)).trans (hFle Z _ _)
        rw [oldPoint, oldPoint, split_fibrePoint, split_fibrePoint]
      · rw [hvb]
      · rw [hW]
        simp only [hA]
  · -- the integral
    have hfb : t₁.freeBonds P X.1 = ∅ := freeBonds_stepNewTerm P X.1
    haveI : IsEmpty (t₁.freeBonds P X.1) := Finset.isEmpty_coe_sort.2 hfb
    have hq1 : ∀ z, q z = q default := fun z ↦ congrArg q (Subsingleton.elim _ _)
    have hq2 : ∫⁻ v, q v ∂(Measure.pi fun _ ↦ haar G) = q default := by
      rw [lintegral_congr hq1, lintegral_const, measure_univ, mul_one]
    have hW2 : ∫⁻ A, W A = ENNReal.ofReal (Real.sqrt (8 * Real.pi / γw) ^
        (Module.finrank ℝ (GaugeGroup.LieSpace c.historyTests.cubeTest.hG) * Fintype.card (OuterIn T Ω R Λ X.1))) :=
      GaugeGroup.LieSpace.lintegral_exp_neg_sum_sq hγw
    have hx : ∀ Z, Measurable (Function.uncurry fun (v : BondIn T Ω R Λ X.1 → G.carrier) (φ : f.Φ Z.1) ↦
        Fz Z (oldPoint f Ω (stepTermFibre x) (mixedOut f T Ω R Λ X.1 x v)) φ) := fun Z ↦ by
      have h1 : Measurable fun p : (BondIn T Ω R Λ X.1 → G.carrier) × f.Φ Z.1 ↦ (x, p.1) := measurable_const.prodMk measurable_fst
      have h2 : Measurable fun p : (BondIn T Ω R Λ X.1 → G.carrier) × f.Φ Z.1 ↦ (stepTermFibre x, mixedOut f T Ω R Λ X.1 x p.1) :=
        measurable_const.prodMk ((measurable_mixedOut (f := f) X.1).comp h1)
      exact (hFm Z).comp ((measurable_oldPoint.comp h2).prodMk measurable_snd)
    have hI : ∫⁻ ψ, B x ψ ∂stepCompMeasure f T (Ω := Ω) (R := R) (Λ := Λ) X.1 ≤ _ := (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).trans_le
      (mul_le_mul' (lintegral_stepCompMeasure_le f T Ω R Λ X.1 hx hHm
        (W := fun _ _ A ↦ W A) (hWm.comp (measurable_snd.comp measurable_snd)) (fun Z v ↦ hFint Z _) hHint fun _ _ ↦ hW2.le) le_rfl)
    have hq3 : ∀ z b, q z * b = q default * b := fun z b ↦ by rw [hq1 z]
    refine (lintegral_congr fun ψ ↦ hq3 _ _).trans_le ?_
    rw [hq2]
    refine (lintegral_const_mul (μ := stepCompMeasure f T (Ω := Ω) (R := R) (Λ := Λ) X.1) _ (hBm.comp measurable_prodMk_left)).trans_le ?_
    exact (mul_le_mul' le_rfl hI).trans (mul_comm _ _).le

end NewTerm

end CoreTerm

end CoreLean.WilsonLoop

end

end
