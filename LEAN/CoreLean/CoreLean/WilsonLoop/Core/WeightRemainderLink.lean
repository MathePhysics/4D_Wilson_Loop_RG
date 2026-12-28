module

public import CoreLean.WilsonLoop.Core.InnerIntegral
public import CoreLean.WilsonLoop.Core.WalkFieldBackground
public import CoreLean.WilsonLoop.Core.StepTermWeight

@[expose] public section

/-!
# The remainder of the Gaussian weight in the coordinates of the walks

Core, `eq:weight-remainder`, `lem:component-weight`(iv): the remainder `ℜ(A) = ½ ∑_𝒳 ⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩ − ½ ⟨A, S A⟩` of the outer variable is the sum of the local
terms `ℜ(X)`. The form `S` of the step is a Schur complement (`unitOuterForm`); in the coordinates of the walks it is `⟨φ, Γφ − Γa⟩` with the mean `a` of the
inner field.

* `ActStep.unitOuterForm_eq_sum`: the outer form in the coordinates of the walks.
* `CoreTerm.sum_compWeightForm`: the sum of the forms of the components is the form of the walks which stay, at the background.
* `CoreTerm.weightRemainder_eq_re`: the remainder at the outer variable.
-/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GaugeGroup ComplexGauss
open CoreLean.WilsonLoop (StepForms unitRealForm unitInnerMean unitOuterForm unitRealForm_extendFluct_add lieForm extendFluct)

namespace ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {L m : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m) {d : StepForms hG (L * m)} {Φ : Quad (walkSeq S n mw hmw hC) N}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {T T' : Finset (Fin 4 × Site (L * m))}

/-- The data of an inner field, as a function on all the bonds of the step. -/
theorem dataOf_extendFluct (hTT : T' ⊆ T) (B : T' → LieSpace hG) : A.dataOf e T (extendFluct hG hTT B) = A.dataOf e T' B := by
  unfold dataOf formOf
  rw [WilsonLoop.lieForm_extendFluct]

/-- **The outer form in the coordinates of the walks** (Core, `eq:outer-form`, `lem:gaussian-splitting`): `⟨B, S B⟩ = ⟨φ, Γφ − Γa⟩` for the data `φ` of `B` and
the data `a` of the mean of the inner field. -/
theorem unitOuterForm_eq_sum (hL : IsFormLink hG e ΩD d Φ.U Φ.J σ) (hTT : T' ⊆ T) (hT : bondsOf (S := S) e T = bStarO S n)
    (h : A.Bg (bondsOf e T') Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (B : T → LieSpace hG) :
    ((unitOuterForm hG d hTT B : ℝ) : ℂ) = ∑ c, ntr (A.dataOf e T B c * (GB hG ΩD Φ σ (bStarO S n) (A.dataOf e T B) -
      GB hG ΩD Φ σ (bStarO S n) (A.dataOf e T' (unitInnerMean hG d hTT B))) c) := by
  have hsub : bondsOf (S := S) e T' ⊆ bStarO S n := fun b hb => hT ▸ (hTT hb : b ∈ bondsOf (S := S) e T)
  have hQ : (unitRealForm hG d T').PosDef := A.posDef_unitRealForm e hL hsub h
  set a := unitInnerMean hG d hTT B with ha
  -- the splitting at the inner fields `A - a`
  have h1 : ∀ X : T' → LieSpace hG, unitRealForm hG d T (extendFluct hG hTT X + (extendFluct hG hTT (-a) + B)) =
      unitRealForm hG d T (extendFluct hG hTT X) + unitOuterForm hG d hTT B := fun X => by
    rw [← add_assoc, ← map_add, unitRealForm_extendFluct_add hTT hQ, ← ha, neg_add_cancel_right,
      ← WilsonLoop.unitRealForm_comp_extendFluct d hTT, QuadraticMap.comp_apply]
  have h2 : unitRealForm hG d T (extendFluct hG hTT (-a) + B) = unitOuterForm hG d hTT B := by
    have h3 := h1 0
    rwa [map_zero, zero_add, map_zero, zero_add] at h3
  have h3 : ∀ X : T' → LieSpace hG, QuadraticMap.associated (unitRealForm hG d T) (extendFluct hG hTT X) (extendFluct hG hTT (-a) + B) = 0 := fun X => by
    rw [QuadraticMap.associated_apply, h1, h2, add_sub_cancel_left, sub_self, smul_zero]
  have h4 : unitOuterForm hG d hTT B = QuadraticMap.associated (unitRealForm hG d T) B (extendFluct hG hTT (-a) + B) := by
    have h5 : ∀ Y, QuadraticMap.associated (unitRealForm hG d T) (extendFluct hG hTT (-a) + B) Y =
        QuadraticMap.associated (unitRealForm hG d T) (extendFluct hG hTT (-a)) Y + QuadraticMap.associated (unitRealForm hG d T) B Y := fun Y => by
      rw [map_add, LinearMap.add_apply]
    rw [← h2, ← QuadraticMap.associated_eq_self_apply ℝ, h5, h3, zero_add]
  have hdata : A.dataOf e T (extendFluct hG hTT (-a) + B) = A.dataOf e T B - A.dataOf e T' a := by
    have h5 := A.dataOf_add e (T := T) (extendFluct hG hTT a) (extendFluct hG hTT (-a) + B)
    rw [← add_assoc, ← map_add, add_neg_cancel, map_zero, zero_add, A.dataOf_extendFluct] at h5
    exact eq_sub_of_add_eq' h5.symm
  have h6 := A.dataOf_mem e (T := T) (extendFluct hG hTT (-a) + B)
  have h'' : A.Bg (bondsOf e T) Φ σ := hT ▸ h'
  rw [h4, A.associated_unitRealForm e hL hT.subset h'', ← sum_ntr_eq_formB ((mem_realOn hG).1 (A.dataOf_mem e B)).2 (h''.real _ h6), hT, hdata, map_sub]

end ActStep

end WalkFamilies

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

/-- The configuration of a walk at a gauge field (`DomainSeq.walkField`), as a gauge field. -/
def DomainSeq.walkGField {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R) {n : ℕ} (hn : n + 1 ≤ S.k) (hg : e + n ≤ S.mT + S.k) (F : GField G S.size)
    (X : Set (Site (SequenceAverages.N0 D.toSeqDom))) : GField G (SequenceAverages.N0 D.toSeqDom) :=
  ((D.transportedMinimiser P (D.walkSupport hg X) n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)).extend 1).cast
    D.size_eq_N0

theorem DomainSeq.toConfig_walkGField {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R) {n : ℕ} (hn : n + 1 ≤ S.k) (hg : e + n ≤ S.mT + S.k) (F : GField G S.size)
    (X : Set (Site (SequenceAverages.N0 D.toSeqDom))) : (D.walkGField P hn hg F X).toConfig = D.walkField P hn hg F X :=
  GField.toConfig_cast _ _

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
  (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD) (hγr : 0 ≤ F.γr)
  (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n)

/-- The quadruples `(U_ι(F), 0, 0, J(U_ι(F)))` of the walks at a gauge field `F` (Core, `def:component-weight`(iii), (v)). -/
def walkQuads (V : GField G C.size) (ι : A₀.outerI ((refStep T Ω R Λ).innerSet Λ)) : Quad (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) N :=
  ⟨(stepLabel T Ω R Λ).toDomainSeq.walkField T.minimiserSetting.boundaryParams.toBoundaryNumbers hk (C.eM_add_le hk) V (A₀.outerω ((refStep T Ω R Λ).innerSet Λ) ι).X,
    0, 0, current (PairConcrete.aC (refStep T Ω R Λ).seqDom) (refStep T Ω R Λ).P.hG
      ((stepLabel T Ω R Λ).toDomainSeq.walkField T.minimiserSetting.boundaryParams.toBoundaryNumbers hk (C.eM_add_le hk) V (A₀.outerω ((refStep T Ω R Λ).innerSet Λ) ι).X)⟩

/-- The configurations `U_ι(F)` of the walks as gauge fields. -/
def walkGFields (V : GField G C.size) (ι : A₀.outerI ((refStep T Ω R Λ).innerSet Λ)) :
    GField G (SequenceAverages.N0 (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)) :=
  (stepLabel T Ω R Λ).toDomainSeq.walkGField T.minimiserSetting.boundaryParams.toBoundaryNumbers hk (C.eM_add_le hk) V (A₀.outerX _ ι)

theorem walkQuads_eq_fieldQuad (V : GField G C.size) (ι : A₀.outerI ((refStep T Ω R Λ).innerSet Λ)) :
    walkQuads A₀ V ι = fieldQuad (refStep T Ω R Λ).P.hG (walkGFields A₀ V ι) := by
  have h : ∀ W : Config N (SequenceAverages.N0 (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)), (walkGFields A₀ V ι).toConfig = W →
      (⟨W, 0, 0, current (PairConcrete.aC (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)) (refStep T Ω R Λ).P.hG W⟩ :
        Quad (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) N) = fieldQuad (refStep T Ω R Λ).P.hG (walkGFields A₀ V ι) := by
    rintro _ rfl
    rfl
  exact h _ (DomainSeq.toConfig_walkGField _ _ _ _ _ _)

/-- The fields of a component at the walks which stay near it are those of the background. -/
theorem compWalkFields_eq_walkGFields (hT : T.HasReferenceFamilies) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
    {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ (T.componentFibre hT f φ).regularSet Ω v) {B : BoundaryChangeConstants}
    (hB : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂) (hS : (fibreStepAt R Λ hT φ v w).Hyp B O) {Fb : GField G C.size}
    (hF : ∀ μ x, x ∈ (fibreStepAt R Λ hT φ v w).W.sites → x + unit _ μ ∈ (fibreStepAt R Λ hT φ v w).W.sites → Fb μ x = (fibreStepAt R Λ hT φ v w).background μ x)
    {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) {m : ℕ} (hm : 2 * (m + 2) ≤ C.R (n + 1))
    {ι : A₀.outerI ((refStep T Ω R Λ).innerSet Λ)} (hι : A₀.outerX _ ι ⊆ outerRegion T Ω R Λ m X) :
    compWalkFields A₀ X (newFieldAt T φ v w) φ v ι = walkGFields A₀ Fb ι :=
  GField.toConfig_injective ((compWalkField_eq_walkField hT hw hB hS hF hX hm hι).trans (DomainSeq.toConfig_walkGField _ _ _ _ _ _).symm)

/-- **The sum of the forms of the components at the outer variable is the form of the walks which stay, at the background** (Core,
`def:component-weight`(v): "At the background … `𝔨_𝒳(U_{n+1}) = 𝔨_𝒳`"), if the walks are admissible for the quadruples of the background. -/
theorem sum_compWeightForm (hT : T.HasReferenceFamilies) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
    {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ (T.componentFibre hT f φ).regularSet Ω v) {B : BoundaryChangeConstants}
    (hB : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂) (hS : (fibreStepAt R Λ hT φ v w).Hyp B O) {Fb : GField G C.size}
    (hF : ∀ μ x, x ∈ (fibreStepAt R Λ hT φ v w).W.sites → x + unit _ μ ∈ (fibreStepAt R Λ hT φ v w).W.sites → Fb μ x = (fibreStepAt R Λ hT φ v w).background μ x)
    (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {m : ℕ} (hm : 2 * (m + 2) ≤ C.R (n + 1))
    (hadm : ∀ ι X, (A₀.outerω ((refStep T Ω R Λ).innerSet Λ) ι).X ⊆ outerRegion T Ω R Λ m X →
      WalkFamilies.Admissible A₀.hD F.RW (F.dom G γ (T := walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) n (hM := A₀.hM) (hR := A₀.hR))
        (A₀.outerω ((refStep T Ω R Λ).innerSet Λ) ι).X (walkQuads A₀ Fb ι))
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) :
    ∑ X, compWeightForm A₀ hγr hSb m X (newFieldAt T φ v w) φ v A =
      (A₀.weightForm ((refStep T Ω R Λ).innerSet Λ) (outerComp T Ω R Λ) (outerRegion T Ω R Λ m)
        (walkQuads A₀ Fb) (outerData A₀ A)).re := by
  have h1 := A₀.sum_walkValue (comp := outerComp T Ω R Λ) (Yc := outerRegion T Ω R Λ m) hγr hSb
    (V := fun _ => walkGFields A₀ Fb) (Ψ := walkQuads A₀ Fb)
    (fun ι X hX => ⟨walkQuads_eq_fieldQuad A₀ _ ι, hadm ι X hX⟩) (outerData A₀ A)
  refine Eq.trans (Finset.sum_congr rfl fun X _ => ?_) h1
  by_cases hX : X ∈ (stepLabel T Ω R Λ).largeComponents
  · exact A₀.walkValue_congr hγr hSb (fun ι hι => compWalkFields_eq_walkGFields A₀ hT hw hB hS hF hX hm hι) fun _ _ => rfl
  · rw [compWeightForm_of_notMem A₀ hγr hSb m hΛ hX]
    refine (A₀.walkValue_eq_zero hγr hSb fun b hb => A₀.dataOf_of_forall_ne _ A fun u hu => hX ?_).symm
    rw [← hb, outerComp_of_key hu]
    exact stepComp_mem T hΛ (.inr (.inr u))

/-- **The remainder of the Gaussian weight at the outer variable in the coordinates of the walks** (Core, `eq:weight-remainder`): the real part of
`½ ⟨φ, 𝔨φ⟩ − ½ ⟨φ, Γφ − Γa⟩`, the value which the local terms `ℜ(X)` sum up to (`MinimiserConstants.exists_sum_remainderTerm`). -/
theorem weightRemainder_eq_re (hT : T.HasReferenceFamilies) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
    {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ (T.componentFibre hT f φ).regularSet Ω v) {B : BoundaryChangeConstants}
    (hB : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂) (hS : (fibreStepAt R Λ hT φ v w).Hyp B O) {Fb : GField G C.size}
    (hF : ∀ μ x, x ∈ (fibreStepAt R Λ hT φ v w).W.sites → x + unit _ μ ∈ (fibreStepAt R Λ hT φ v w).W.sites → Fb μ x = (fibreStepAt R Λ hT φ v w).background μ x)
    (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {m : ℕ} (hm : 2 * (m + 2) ≤ C.R (n + 1))
    (hadm : ∀ ι X, (A₀.outerω ((refStep T Ω R Λ).innerSet Λ) ι).X ⊆ outerRegion T Ω R Λ m X →
      WalkFamilies.Admissible A₀.hD F.RW (F.dom G γ (T := walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) n (hM := A₀.hM) (hR := A₀.hR))
        (A₀.outerω ((refStep T Ω R Λ).innerSet Λ) ι).X (walkQuads A₀ Fb ι))
    {Φ : Quad (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) N}
    {σ : CoordSetting G (r0 (SequenceAverages.hS (refStep T Ω R Λ).seqDom) rM) (SequenceAverages.hS (refStep T Ω R Λ).seqDom) (refStep T Ω R Λ).seqDom.mT
      (refStep T Ω R Λ).seqDom.k n}
    (hL : IsFormLink (refStep T Ω R Λ).P.hG (refStep_size_eq T Ω R Λ) ΩD (fibreStepAt R Λ hT φ v w).unitForms Φ.U Φ.J σ)
    (h : A₀.Bg ((refStep T Ω R Λ).innerSet Λ) Φ σ) (h' : A₀.Bg (bStarO (refStep T Ω R Λ).seqDom n) Φ σ)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) :
    weightRemainder (unitComp T Ω R Λ) ((fibreStepAt R Λ hT φ v w).totalOuterForm Λ) (compQuad A₀ hγr hSb m (newFieldAt T φ v w) φ v)
        (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A) =
      (1 / 2 * A₀.weightForm ((refStep T Ω R Λ).innerSet Λ) (outerComp T Ω R Λ) (outerRegion T Ω R Λ m)
          (walkQuads A₀ Fb) (outerData A₀ A) -
        1 / 2 * ∑ c', ntr (outerData A₀ A c' * (GB (refStep T Ω R Λ).P.hG ΩD Φ σ (bStarO (refStep T Ω R Λ).seqDom n) (outerData A₀ A) -
          GB (refStep T Ω R Λ).P.hG ΩD Φ σ (bStarO (refStep T Ω R Λ).seqDom n)
            (A₀.dataOf (refStep_size_eq T Ω R Λ) ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ)
              ((fibreStepAt R Λ hT φ v w).innerMean Λ A))) c')).re := by
  have h1 := A₀.unitOuterForm_eq_sum (refStep_size_eq T Ω R Λ) hL ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds_subset_stepUnitBonds Λ) (refStep T Ω R Λ).bondsOf_unitBonds
    h h' (extendFluct c.historyTests.cubeTest.hG ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ) A)
  rw [A₀.dataOf_extendFluct] at h1
  have h2 := sum_compWeightForm A₀ hγr hSb hT hw hB hS hF hΛ hm hadm A
  rw [weightRemainder_apply]
  simp only [compQuad_domRestrict]
  have h3 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h3
  have e : ∀ {a b : ℝ} {x y : ℂ}, a = x.re → b = y.re → 2⁻¹ * a - 2⁻¹ * b = (1 / 2 * x - 1 / 2 * y).re := fun {a b x y} ha hb => by
    have h5 : (1 / 2 * x - 1 / 2 * y) = ((2⁻¹ : ℝ) : ℂ) * x - ((2⁻¹ : ℝ) : ℂ) * y := by push_cast; ring
    rw [h5, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ha, hb]
  rw [(fibreStepAt R Λ hT φ v w).innerMean_apply]
  unfold outerData at h2 ⊢
  unfold BoundaryChangeStep.totalOuterForm
  rw [h2, h3]
  exact e rfl rfl

end CoreTerm

end WilsonLoop

end CoreLean

end
