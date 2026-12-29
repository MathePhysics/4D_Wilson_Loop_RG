module

public import CoreLean.WilsonLoop.Core.ComponentMatch
public import CoreLean.WilsonLoop.Core.ComponentWalkQuad
public import CoreLean.WilsonLoop.Core.StepOuterSmall
public import CoreLean.WilsonLoop.Core.WeightRemainderLink

/-!
# The weight of one component is positive

`ActStep.weightForm_lower` bounds the sum of the forms of all components below, at functions on all
outer bonds.  Here it is read at a function on the outer bonds of one component, where the sum is
the form `𝔨_𝒳` of this component (Core, `lem:component-weight`(i)).

## Main statements

* `CoreLean.WalkFamilies.ActStep.sum_hs2_dataOf`: the squares of a function on the unit bonds and of
  its data have the same sum.
* `CoreLean.WilsonLoop.CoreTerm.mul_sum_norm_sq_le_compWeightForm`:
  `⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩ ≥ ½γ₀ ∑_b |A(b)|²`.

## References

* Core, `def:component-weight`, `lem:component-weight`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies.ActStep

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GaugeGroup ComplexGauss
open CoreLean.WilsonLoop (StepForms unitRealForm unitInnerMean lieForm extendFluct piOrthonormalCoords)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ}
  {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {L m : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m)
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)
  {T : Finset (Fin 4 × Site (L * m))}

open Classical in
/-- **The sum of the squares of the data of a function** on unit bonds is that of the function. -/
theorem sum_hs2_dataOf (hSb : bondsOf (S := S) e T ⊆ bStarO S n) (B : T → LieSpace hG) :
    ∑ c, hs2 (A.dataOf e T B c) = ∑ b, ‖B b‖ ^ 2 := by
  have h0 : hs2 (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [hs2, ntr]
  have h1 := sum_hs2_formOfData S n (Nat.lt_of_succ_le hj) (bondsOf e T) hSb (A.dataOf e T B)
  rw [A.formOfDataL_dataOf e (fun b hb ↦ (hSb hb).1) B] at h1
  rw [← WilsonLoop.fluctPairing_self_eq_sum_norm_sq, WilsonLoop.fluctPairing_self_eq_sum_hs2_lieForm]
  refine (Finset.sum_subset (Finset.filter_subset (· ∈ sBondSet S n (bondsOf e T)) Finset.univ) fun c _ h ↦ ?_).symm.trans ?_
  rotate_left
  · refine h1.symm.trans ((Finset.sum_subset (Finset.filter_subset _ _) fun b _ h ↦ ?_).trans ?_)
    · rw [formOf_of_notMem e B fun h2 ↦ h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hSb h2⟩), h0]
    · refine Finset.sum_bij' (fun b _ ↦ (b.1, b.2.cast e)) (fun b _ ↦ (b.1, b.2.cast e.symm))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
        (fun b _ ↦ Prod.ext rfl (by simp)) (fun b _ ↦ Prod.ext rfl (by simp))
        fun b _ ↦ by rw [formOf_apply]
  · have h2 := congrFun ((mem_realOn hG).1 (A.dataOf_mem e (T := T) B)).1 c
    have h3 : A.dataOf e T B c = 0 := h2.symm.trans ((restr_apply _ _ _).trans
      (ite_eq_right fun h3 ↦ h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)))
    rw [h3, h0]

end WalkFamilies.ActStep

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n}
  {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw}
  {γ CD : ℝ} {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))}
  [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)] (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD) (hγr : 0 ≤ F.γr)
  (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n)

include hγr hSb in
/-- **The weight of a component is positive** (Core, `lem:component-weight`(i)): at the background of
the step, `⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩ ≥ ½γ₀ ∑_b |A(b)|²`, the sum over the outer bonds of the component. -/
theorem mul_sum_norm_sq_le_compWeightForm (hT : T.HasReferenceFamilies) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
    {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ (T.componentFibre hT f φ).regularSet Ω v)
    {B : BoundaryChangeConstants} (hB : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂)
    (hHyp : (fibreStepAt R Λ hT φ v w).Hyp B O) {Fb : GField G C.size}
    (hF : ∀ μ x, x ∈ (fibreStepAt R Λ hT φ v w).W.sites → x + unit _ μ ∈ (fibreStepAt R Λ hT φ v w).W.sites →
      Fb μ x = (fibreStepAt R Λ hT φ v w).background μ x)
    (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hΛ1 : Λ ⊆ Cubes.shrink 1 (Ω : Finset _)) {m : ℕ}
    (hm : 2 * (m + 2) ≤ C.R (n + 1))
    (hadm : ∀ ι X, (A₀.outerω ((refStep T Ω R Λ).innerSet Λ) ι).X ⊆ outerRegion T Ω R Λ m X →
      WalkFamilies.Admissible A₀.hD F.RW (F.dom G γ (T := walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) n (hM := A₀.hM) (hR := A₀.hR))
        (A₀.outerω ((refStep T Ω R Λ).innerSet Λ) ι).X (walkQuads A₀ Fb ι))
    {Φ : Quad (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) N}
    {σ : CoordSetting G (r0 (SequenceAverages.hS (refStep T Ω R Λ).seqDom) rM) (SequenceAverages.hS (refStep T Ω R Λ).seqDom) (refStep T Ω R Λ).seqDom.mT
      (refStep T Ω R Λ).seqDom.k n}
    (h : A₀.Bg ((refStep T Ω R Λ).innerSet Λ) Φ σ) (h' : A₀.Bg (bStarO (refStep T Ω R Λ).seqDom n) Φ σ)
    (hcx : G.carrier ≤ G.complexified) {ε : ℝ} (hε : 0 ≤ ε)
    (hΨ : A₀.IsStayMove ((refStep T Ω R Λ).innerSet Λ) (outerRegion T Ω R Λ m) Φ (walkQuads A₀ Fb) ε)
    {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀)
    (hco : ∀ μ ∈ realOn (refStep T Ω R Λ).P.hG (ulpS (refStep T Ω R Λ).seqDom mw hmw hC (bStarO (refStep T Ω R Λ).seqDom n)),
      γ₀ * ∑ c, hs2 (μ c) ≤ formB (GB (refStep T Ω R Λ).P.hG ΩD Φ σ (bStarO (refStep T Ω R Λ).seqDom n) μ) μ)
    {q : ℕ} (hq : q + 2 ≤ C.M * C.R (n + 1) * C.L) (hqm : q + 1 ≤ m * (C.M * C.L))
    (hsm : N * ((Real.exp (-(F.δI / 8 * (q - 2 * diamC (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) F.RW))) + ε) *
      (countND F.RW * F.outerC (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) CD) *
        (8 * (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC).toContSeq.c1 (1 / 2) (F.δI / 8))) ≤ 1 / 2 * γ₀)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG)
    (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) :
    1 / 2 * γ₀ * outerMass T Ω R Λ X A ≤ compWeightForm A₀ hγr hSb m X (newFieldAt T φ v w) φ v A := by
  classical
  set A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG :=
    fun u ↦ if stepComp T Ω R Λ (.inr (.inr u)) = X then A u else 0 with hA'
  have hAX : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u := fun u hu ↦ (ite_eq_left hu).symm
  have hAY : ∀ Y ≠ X, ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = Y → A' u = 0 := fun Y hY u hu ↦
    ite_eq_right fun h1 ↦ hY (hu.symm.trans h1)
  -- the sum of the forms at the function on the bonds of `X` is the form of `X`
  have h1 : ∑ Y, compWeightForm A₀ hγr hSb m Y (newFieldAt T φ v w) φ v A' =
      compWeightForm A₀ hγr hSb m X (newFieldAt T φ v w) φ v A := by
    refine (Finset.sum_eq_single X (fun Y _ hY ↦ ?_) fun h2 ↦ absurd (Finset.mem_univ X) h2).trans ?_
    · refine A₀.walkValue_eq_zero hγr hSb fun b hb ↦ ?_
      by_cases h3 : ∃ u, key (refStep T Ω R Λ).seqDom n (outerBd T Ω R Λ u) = b.1
      · obtain ⟨u, hu⟩ := h3
        refine (A₀.dataOf_of_key _ A' hu).trans ?_
        rw [hAY Y hY u ((outerComp_of_key hu).symm.trans hb), map_zero]
      · exact A₀.dataOf_of_forall_ne _ A' fun u hu ↦ h3 ⟨u, hu⟩
    · exact A₀.walkValue_congr hγr hSb (fun _ _ ↦ rfl) (outerData_congr A₀ fun u hu ↦ (hAX u hu).symm)
  rw [← h1, sum_compWeightForm A₀ hγr hSb hT hw hB hHyp hF hΛ hm hadm A']
  -- the squares
  have hbO := HistoryTests.BoundaryChangeStep.bondsOf_outerBonds (S := refStep T Ω R Λ) (Λ := Λ)
  have h2 : ∑ b, hs2 (outerData A₀ A' b) = outerMass T Ω R Λ X A := by
    refine (A₀.sum_hs2_dataOf (refStep_size_eq T Ω R Λ) (hbO.subset.trans Set.sdiff_subset) A').trans ?_
    rw [outerMass, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : stepComp T Ω R Λ (.inr (.inr u)) = X
    · rw [ite_eq_left hu, hAX u hu]
    · rw [ite_eq_right hu, hA']
      simp only [ite_eq_right hu, norm_zero]
      norm_num
  rw [← h2]
  have h3 := (mem_realOn (refStep T Ω R Λ).P.hG).1 (A₀.dataOf_mem (refStep_size_eq T Ω R Λ) A')
  have h4 : restrBonds (A₀.outerSet ((refStep T Ω R Λ).innerSet Λ)) (outerData A₀ A') = outerData A₀ A' := by
    have h5 := h3.1
    rw [hbO] at h5
    exact h5
  refine A₀.weightForm_lower h h' hγr hSb hcx hε hΨ (ℓ₀ := q) (fun b hb b' hb' hne ↦ ?_) (fun b hb x hx ↦ ?_) hγ₀ hco hsm
    h3.2 h4
  · exact (refStep T Ω R Λ).lt_dF_of_bondComp_ne hΛ1 hb hb' (fun h5 ↦ hne ((outerComp_eq_iff hΛ hΛ1 hb hb').2 h5)) hq
  · refine (refStep T Ω R Λ).lt_dF_of_notMem_compRegion hΛ1 hb (m := m) ?_ hqm
    rw [← compCubes_outerComp hΛ hΛ1 hb]
    exact hx

end CoreTerm

end WilsonLoop

end CoreLean

end

end
