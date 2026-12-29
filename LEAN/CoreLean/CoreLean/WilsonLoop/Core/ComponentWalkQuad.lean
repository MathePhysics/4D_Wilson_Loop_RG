module

public import CoreLean.WilsonLoop.Core.StepWeightFactor

@[expose] public section

/-!
# The quadratic forms of the components on the functions on the unit bonds

The identity `e^{-½⟨A, SA⟩} = ∏_𝒳 e^{-½⟨A_𝒳, 𝔨_𝒳A_𝒳⟩} e^{ℜ(A)}` (Core, `eq:component-weight`) is used for quadratic forms `𝔨_𝒳` on the functions on the
bonds of the components, and the local factors of the measure contain the value of the form at the outer variable. This file relates the two.

* `ActStep.blockData`: a function on the bonds of a component as a function on the bonds of the layers, a linear map.
* `ActStep.blockQuad`: the quadratic form of a component, and `ActStep.blockQuad_domRestrict` its value at an outer variable extended by zero.
* `ActStep.walkValue_eq_zero`: the value vanishes if the function vanishes on the bonds of the component.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GaugeGroup
open CoreLean.WilsonLoop (lieForm extendFluct extendFluct_apply_of_mem extendFluct_apply_of_notMem GField)

namespace ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {L m : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m)
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {T T' : Finset (Fin 4 × Site (L * m))}
  {κc : Type*} (c₀ : T → κc)

/-- **A function on the bonds of a component as a function on the bonds of the layers.** -/
def blockData (X : κc) : (c₀ ⁻¹' {X} → LieSpace hG) →ₗ[ℝ] (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) where
  toFun B b := if h : ∃ u : c₀ ⁻¹' {X}, key S n (u.1.1.1, u.1.1.2.cast e.symm) = b.1 then LieSpace.val (B h.choose) else 0
  map_add' B B' := funext fun b => by
    by_cases h : ∃ u : c₀ ⁻¹' {X}, key S n (u.1.1.1, u.1.1.2.cast e.symm) = b.1
    · simp only [dite_eq_left h, Pi.add_apply, map_add]
    · simp only [dite_eq_right h, Pi.add_apply, add_zero]
  map_smul' a B := funext fun b => by
    by_cases h : ∃ u : c₀ ⁻¹' {X}, key S n (u.1.1.1, u.1.1.2.cast e.symm) = b.1
    · simp only [dite_eq_left h, Pi.smul_apply, map_smul, RingHom.id_apply]
    · simp only [dite_eq_right h, Pi.smul_apply, smul_zero, RingHom.id_apply]

/-- A unit bond is determined by its bond of the layers. -/
theorem eq_of_key (hn : n ≤ S.k) {u u' : Fin 4 × Site (L * m)} (h : key S n (u.1, u.2.cast e.symm) = key S n (u'.1, u'.2.cast e.symm)) : u = u' := by
  have h2 := key_injective hn h
  have h4 : u.1 = u'.1 := (congrArg Prod.fst h2 :)
  refine Prod.ext h4 ?_
  have h3 := congrArg (fun q : Bd S n => q.2.cast e) h2
  simpa only [Site.cast_cast_symm] using h3

variable {c₀} in
theorem blockData_of_key (hn : n ≤ S.k) {X : κc} (B : c₀ ⁻¹' {X} → LieSpace hG) {u : c₀ ⁻¹' {X}} {b : LBond (walkSeq S n mw hmw hC)}
    (hu : key S n (u.1.1.1, u.1.1.2.cast e.symm) = b.1) : blockData (hG := hG) e c₀ X B b = LieSpace.val (B u) := by
  have h : ∃ u : c₀ ⁻¹' {X}, key S n (u.1.1.1, u.1.1.2.cast e.symm) = b.1 := ⟨u, hu⟩
  have h1 : h.choose = u := Subtype.ext (Subtype.ext (eq_of_key e hn (h.choose_spec.trans hu.symm)))
  show (if h : ∃ u : c₀ ⁻¹' {X}, key S n (u.1.1.1, u.1.1.2.cast e.symm) = b.1 then LieSpace.val (B h.choose) else 0) = _
  rw [dite_eq_left h, h1]

variable {Sb : Set (Bd S n)} (comp : LBond (walkSeq S n mw hmw hC) → κc) (Yc : κc → Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
  (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)

/-- **The quadratic form `𝔨_𝒳` of a component** (Core, `def:component-weight`(iv)) on the functions on its unit bonds. -/
def blockQuad (X : κc) (V : A.outerI Sb → GField G (SequenceAverages.N0 (walkSeq S n mw hmw hC))) : QuadraticForm ℝ (c₀ ⁻¹' {X} → LieSpace hG) :=
  (LinearMap.BilinMap.toQuadraticMap (A.walkForm comp Yc hγr hSb X V)).comp (blockData e c₀ X)

variable {comp Yc}

/-- The value of the form vanishes at a function which vanishes on the bonds of the component. -/
theorem walkValue_eq_zero {X : κc} {V : A.outerI Sb → GField G (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
    {f : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ c, comp c = X → f c = 0) : A.walkValue comp Yc hγr hSb X V f = 0 := by
  rw [A.walkValue_congr hγr hSb (V' := V) (f' := 0) (fun _ _ => rfl) hf]
  exact LinearMap.map_zero (A.walkForm comp Yc hγr hSb X V 0)

/-- **The form of a component at an outer variable extended by zero** is the value of the form at the outer variable. -/
theorem blockQuad_domRestrict (hT : T' ⊆ T) {X : κc} (V : A.outerI Sb → GField G (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (hc : ∀ (b : LBond (walkSeq S n mw hmw hC)) (u : T'), key S n (u.1.1, u.1.2.cast e.symm) = b.1 → comp b = c₀ ⟨u.1, hT u.2⟩) (B : T' → LieSpace hG) :
    A.blockQuad e c₀ comp Yc hγr hSb X V ((c₀ ⁻¹' {X}).domRestrict (extendFluct hG hT B)) = A.walkValue comp Yc hγr hSb X V (A.dataOf e T' B) := by
  have hn : n ≤ S.k := Nat.le_of_succ_le hj
  refine A.walkValue_congr hγr hSb (fun _ _ => rfl) fun b hb => ?_
  by_cases h : ∃ u : T', key S n (u.1.1, u.1.2.cast e.symm) = b.1
  · obtain ⟨u, hu⟩ := h
    have h1 : c₀ ⟨u.1, hT u.2⟩ = X := (hc b u hu).symm.trans hb
    rw [A.dataOf_of_key e B hu]
    refine (blockData_of_key e hn _ (u := ⟨⟨u.1, hT u.2⟩, h1⟩) hu).trans (congrArg LieSpace.val ?_)
    exact extendFluct_apply_of_mem hT B u.2
  · rw [A.dataOf_of_forall_ne e B fun u hu => h ⟨u, hu⟩]
    by_cases h2 : ∃ u : c₀ ⁻¹' {X}, key S n (u.1.1.1, u.1.1.2.cast e.symm) = b.1
    · obtain ⟨u, hu⟩ := h2
      refine (blockData_of_key e hn _ hu).trans ?_
      rw [show (c₀ ⁻¹' {X}).domRestrict (extendFluct hG hT B) u = 0 from extendFluct_apply_of_notMem hT B fun hu' => h ⟨⟨_, hu'⟩, hu⟩, map_zero]
    · exact dite_eq_right h2

end ActStep

end WalkFamilies

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]

variable (T Ω R Λ) in
/-- **The component of a unit bond of the step**: that of the outer bond, and the empty set at an inner bond. -/
def unitComp (u : t.label.stepUnitBonds (.ofCascade Ω R Λ)) : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx :=
  if h : u.1 ∈ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ then stepComp T Ω R Λ (.inr (.inr ⟨u.1, h⟩)) else ∅

variable (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD) (hγr : 0 ≤ F.γr)
  (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n) (m : ℕ)

/-- **The quadratic forms `𝔨_𝒳` of the components of `Z_{n+1}`** at the fields of the term. -/
def compQuad (V : GField G (C.cellNum (n + 1))) (φ : f.Fields) (v : t.label.stepOutBonds Ω → G.carrier)
    (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) : QuadraticForm ℝ (unitComp T Ω R Λ ⁻¹' {X} → LieSpace c.historyTests.cubeTest.hG) :=
  A₀.blockQuad (refStep_size_eq T Ω R Λ) (unitComp T Ω R Λ) (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) hγr hSb X (compWalkFields A₀ X V φ v)

/-- **The form of a component at the outer variable of the step.** -/
theorem compQuad_domRestrict (V : GField G (C.cellNum (n + 1))) (φ : f.Fields) (v : t.label.stepOutBonds Ω → G.carrier)
    (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) :
    compQuad A₀ hγr hSb m V φ v X ((unitComp T Ω R Λ ⁻¹' {X}).domRestrict
      (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A)) =
        compWeightForm A₀ hγr hSb m X V φ v A := by
  refine A₀.blockQuad_domRestrict (refStep_size_eq T Ω R Λ) (unitComp T Ω R Λ) hγr hSb
    ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) (compWalkFields A₀ X V φ v) (fun b u hu => ?_) A
  rw [outerComp_of_key hu]
  unfold unitComp
  rw [dite_eq_left u.2]

/-- The form vanishes at a set of cubes which is not a component. -/
theorem compWeightForm_of_notMem (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx}
    (hX : X ∉ (stepLabel T Ω R Λ).largeComponents) (V : GField G (C.cellNum (n + 1))) (φ : f.Fields) (v : t.label.stepOutBonds Ω → G.carrier)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) :
    compWeightForm A₀ hγr hSb m X V φ v A = 0 := by
  refine A₀.walkValue_eq_zero hγr hSb fun b hb => A₀.dataOf_of_forall_ne _ A fun u hu => hX ?_
  rw [← hb, outerComp_of_key hu]
  exact stepComp_mem T hΛ (.inr (.inr u))

/-- The product of `e^{-½𝔨_𝒳}` at the outer variable, over the components. -/
theorem prod_exp_compQuad (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {V : GField G (C.cellNum (n + 1))} {φ : f.Fields}
    {v : t.label.stepOutBonds Ω → G.carrier} {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG} :
    ∏ X, Real.exp (-2⁻¹ * compQuad A₀ hγr hSb m V φ v X ((unitComp T Ω R Λ ⁻¹' {X}).domRestrict
        (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A))) =
      ∏ X : (stepLabel T Ω R Λ).largeComponents, Real.exp (-(1 / 2) * compWeightForm A₀ hγr hSb m X.1 V φ v A) := by
  have h1 : ∀ X, compQuad A₀ hγr hSb m V φ v X ((unitComp T Ω R Λ ⁻¹' {X}).domRestrict
      (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A)) =
        compWeightForm A₀ hγr hSb m X V φ v A := fun X => compQuad_domRestrict A₀ hγr hSb m V φ v X A
  simp only [h1, one_div]
  have h2 : ∏ X, Real.exp (-2⁻¹ * compWeightForm A₀ hγr hSb m X V φ v A) =
      ∏ X ∈ (stepLabel T Ω R Λ).largeComponents, Real.exp (-2⁻¹ * compWeightForm A₀ hγr hSb m X V φ v A) :=
    (Finset.prod_subset (Finset.subset_univ _) fun X _ hX => by
      rw [compWeightForm_of_notMem A₀ hγr hSb m hΛ hX, mul_zero, Real.exp_zero]).symm
  exact h2.trans (Finset.prod_coe_sort (stepLabel T Ω R Λ).largeComponents fun X => Real.exp (-2⁻¹ * compWeightForm A₀ hγr hSb m X V φ v A)).symm

/-- **The product of the Gaussian weights of the components** is the product of `e^{-½𝔨_𝒳}` at the outer variable (Core, `eq:component-weight`), at a field at
which the forms are at least `½γ_w ∑_b |A(b)|²`. -/
theorem LocalWeights.prod_gauss {γw : ℝ} (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {V : GField G (C.cellNum (n + 1))} {φ : f.Fields}
    {v : t.label.stepOutBonds Ω → G.carrier} {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}
    (hlow : ∀ X, 1 / 2 * γw * outerMass T Ω R Λ X A ≤ compWeightForm A₀ hγr hSb m X V φ v A) :
    ((∏ X, (gauss A₀ hγr hSb m γw : LocalWeights f T Ω R Λ).val X V φ v A : NNReal) : ℝ) =
      ∏ X, Real.exp (-2⁻¹ * compQuad A₀ hγr hSb m V φ v X ((unitComp T Ω R Λ ⁻¹' {X}).domRestrict
        (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A))) := by
  rw [prod_exp_compQuad A₀ hγr hSb m hΛ, NNReal.coe_prod]
  refine Finset.prod_congr rfl fun X _ => ?_
  refine (congrArg (fun q : ℝ => ((Real.toNNReal q : NNReal) : ℝ)) (ite_eq_left (hlow X.1))).trans (Real.coe_toNNReal _ (Real.exp_pos _).le)

end CoreTerm

end WilsonLoop

end CoreLean

end
