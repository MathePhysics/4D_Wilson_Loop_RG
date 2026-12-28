/-
`lem:fluctuation-identity`(i), (ii), (iv) of BALABAN_CORE.tex at the step: the fluctuation integral at the background is
the sum of the activities of all the sets of cubes.

* `ActStep.bgInt`: the integral `∫∏_bχ_b·e^{Σ_Y𝐕(Y)}∏_G𝒳_G dμ_C`, `C = Γ_S⁻¹`;
* `bgInt_eq`: `= 1_{𝔊' = ∅} + Σ_Z𝖧_{𝔊'}(Z)`.
-/
module

public import CoreLean.StepActBg
public import CoreLean.StepActExpand
public import CoreLean.StepActParam

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

/-- **The fluctuation integral** with the marked factors of `𝔊'`, for the Gaussian measure with the covariance `Γ_S⁻¹` of
the quadruple `Φ`. -/
def ActStep.bgInt (𝔊' : Finset Gm) (Φ : Quad (TT) N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (l : Pr) : 𝔸 :=
  ∫ x, d.full 𝔊' l (fldR hG (A.uS Sb) (WithLp.ofLp x)) ∂(bgM hG ΩD Φ σ Sb)

lemma fldR_measurable (R : Set (LBond (TT))) : Measurable (fldR hG R : (Cix hG R → ℝ) → Fd N S n) := by
  refine measurable_pi_iff.2 fun μ => measurable_pi_iff.2 fun y => Matrix.measurable_iff.2 fun a b => ?_
  have e : ∀ x : Cix hG R → ℝ, fldR hG R x μ y a b =
      ∑ c : LBond (TT), if key S n (μ, y) = c.1 then
        (if h : c ∈ R then ∑ e, (x (⟨c, h⟩, e) : ℂ) * eb hG e a b else 0) else 0 := fun x => by
    unfold fldR cvec
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [Matrix.sum_apply]; rfl
    · rfl
    · rfl
  simp only [e]
  refine Finset.measurable_sum _ fun c _ => ?_
  split_ifs
  · exact Finset.measurable_sum _ fun e _ => (Complex.measurable_ofReal.comp (measurable_pi_apply _)).mul_const _
  · exact measurable_const
  · exact measurable_const

instance (ΩD : Set (Tor (ellT S.L S.mT))) (Φ : Quad (TT) N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Sb : Set (Bd S n)) :
    IsProbabilityMeasure (bgM hG ΩD Φ σ Sb) := by unfold bgM; infer_instance

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ}
  (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
  (hcond : ActCond F S cA CA κ εV t) {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier)
  (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛) {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
  (hadm : ∀ l ∈ 𝓛, A.AdmT Finset.univ CA U (w l)) {l : Pr} (hl : l ∈ 𝓛)
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}

include hc hcond hU hSb h𝓛 hw hadm hl in
/-- **`lem:fluctuation-identity`(i), (ii), (iv)**: the fluctuation integral at the background is the sum of the activities. -/
theorem bgInt_eq (h : A.Bg Sb (pt hG U (w l)) σ) (𝔊' : Finset Gm) :
    A.bgInt d 𝔊' (pt hG U (w l)) σ l = (if 𝔊' = ∅ then 1 else 0) + ∑ Z, A.actH d 𝔊' Z (pt hG U (w l)) l := by
  have hn : n ≤ S.k := Nat.le_of_succ_le hj
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have hmem : ∀ p ∈ d.allp 𝔊', (∀ Y ∈ p.1, Meets Λ Y) ∧ ∀ b ∈ p.2, b ∈ Sb ∧ b ∉ S₀ S n Sb (d.Y0 𝔊' p.1) := fun p hp =>
    (Finset.mem_filter.1 hp).2
  have hmeas := fun (p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)) (hp : p ∈ d.allp 𝔊') =>
    d.actTerm_meas hcond.t0 𝔊' hl (hmem p hp).1 (d.cutF_factor hcond.t0 hg₂ 𝔊' p.1 p.2)
  -- the integral of a pair
  have hint : ∀ p ∈ d.allp 𝔊', Integrable (fun x : EuclideanSpace ℝ (Cix hG (A.uS Sb)) =>
      d.actTerm 𝔊' l p.1 (d.cutF 𝔊' p.1 p.2) (fldR hG (A.uS Sb) (WithLp.ofLp x))) (bgM hG ΩD (pt hG U (w l)) σ Sb) := fun p hp => by
    obtain ⟨Φ', h1, h2⟩ := hmeas p hp
    obtain ⟨K, hK⟩ := d.actTerm_bdd hcond.t0 𝔊' hl (hmem p hp).1 p.2
    refine Integrable.of_bound ?_ K (Eventually.of_forall fun x => hK _ (fldR_lie _))
    have e : (fun x : EuclideanSpace ℝ (Cix hG (A.uS Sb)) =>
        d.actTerm 𝔊' l p.1 (d.cutF 𝔊' p.1 p.2) (fldR hG (A.uS Sb) (WithLp.ofLp x))) =
        fun x => Φ' (fldR hG (A.uS Sb) (WithLp.ofLp x)) := funext fun x => h2 _ (fldR_lie _)
    rw [e]
    exact (h1.comp_measurable ((fldR_measurable (A.uS Sb)).comp (PiLp.continuous_ofLp 2 _).measurable)).aestronglyMeasurable
  have hval : ∀ p ∈ d.allp 𝔊', ∫ x, d.actTerm 𝔊' l p.1 (d.cutF 𝔊' p.1 p.2) (fldR hG (A.uS Sb) (WithLp.ofLp x))
      ∂(bgM hG ΩD (pt hG U (w l)) σ Sb) = ∑ Z ∈ Finset.univ.filter fun Z => Covers hj (d.Z0 𝔊' p.1 p.2) Z,
        ParamExp.term Finset.univ.toList (Z \ coarseSet S hj (d.Z0 𝔊' p.1 p.2))
          (A.fPair d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l p.1 p.2) 0 := fun p hp => by
    have hP := fun b hb => ((hmem p hp).2 b hb).1
    obtain ⟨K, hK⟩ := d.actTerm_bdd hcond.t0 𝔊' hl (hmem p hp).1 p.2
    have h1 := bg_integral A hc hcond hU hSb (hadm l hl) h (d.Z0 𝔊' p.1 p.2) (hmeas p hp) hK
    have h2 := pair_expand A d hc hcond hU hSb h𝓛 hw hadm hl (𝔊' := 𝔊') (hmem p hp).1 hP
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (h1.trans h2)
    exact (d.actTerm_cut hn 𝔊' l p.1 hP _).symm
  unfold ActStep.bgInt
  simp only [d.full_eq]
  have hint' : ∀ p ∈ d.allp 𝔊', Integrable (fun x : EuclideanSpace ℝ (Cix hG (A.uS Sb)) => (-1 : ℂ) ^ p.2.card •
      d.actTerm 𝔊' l p.1 (d.cutF 𝔊' p.1 p.2) (fldR hG (A.uS Sb) (WithLp.ofLp x))) (bgM hG ΩD (pt hG U (w l)) σ Sb) := fun p hp =>
    (hint p hp).smul ((-1 : ℂ) ^ p.2.card)
  refine (integral_finsetSum _ hint').trans ?_
  simp only [integral_smul]
  rw [← Finset.sum_filter_add_sum_filter_not _ fun p => d.Z0 𝔊' p.1 p.2 = ∅]
  congr 1
  · -- the pair with an empty centre
    have hE : ∀ p ∈ d.allp 𝔊', d.Z0 𝔊' p.1 p.2 = ∅ → 𝔊' = ∅ ∧ p = (∅, ∅) := fun p hp h0 => by
      have h1 : ∀ c, c ∉ (p.1.biUnion id ∪ 𝔊'.biUnion d.D) ∪ p.2.biUnion endB := fun c hc' => by
        rw [← Z0_eq, h0] at hc'
        exact absurd hc' (Finset.notMem_empty c)
      refine ⟨Finset.eq_empty_of_forall_notMem fun g hg => ?_, Prod.ext ?_ ?_⟩
      · obtain ⟨c, hc'⟩ := d.D_ne g
        exact h1 c (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, hc'⟩)))
      · refine Finset.eq_empty_of_forall_notMem fun Y hY => ?_
        obtain ⟨c, hc'⟩ := Conn.nonempty ((hmem p hp).1 Y hY).1
        exact h1 c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc'⟩)))
      · refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
        obtain ⟨c, hc'⟩ := endB_nonempty hn b
        exact h1 c (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb, hc'⟩))
    split_ifs with hG0
    · subst hG0
      have e : (d.allp ∅).filter (fun p => d.Z0 ∅ p.1 p.2 = ∅) = {(∅, ∅)} := by
        ext p
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h1 => (hE p h1.1 h1.2).2
        · rintro rfl
          refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun Y hY => absurd hY (Finset.notMem_empty Y), fun b hb =>
            absurd hb (Finset.notMem_empty b)⟩, ?_⟩
          rw [Z0_eq]; simp
      rw [e, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul]
      have h1 : ∀ B : Fd N S n, d.actTerm ∅ l ∅ (d.cutF ∅ ∅ ∅) B = 1 := fun B => by
        have h2 : (Finset.univ.filter fun b => b ∈ S₀ S n Sb (d.Y0 ∅ ∅)) = ∅ := Finset.eq_empty_of_forall_notMem fun b hb => by
          obtain ⟨c, hc', -⟩ := mem_iUnion₂.1 (Finset.mem_filter.1 hb).2.2.1
          simp [FluctData.Y0] at hc'
        unfold FluctData.actTerm FluctData.cutF FluctData.mayer
        rw [h2]; simp
      simp only [h1]
      rw [integral_const, probReal_univ, one_smul]
    · exact Finset.sum_eq_zero fun p hp => absurd (hE p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2).1 hG0
  · -- the other pairs
    rw [Finset.sum_congr rfl fun p hp => by rw [hval p (Finset.mem_filter.1 hp).1, Finset.smul_sum]]
    unfold ActStep.actH ActStep.actHc FluctData.actSum
    refine Finset.sum_comm' fun p Z => ?_
    rw [Finset.mem_filter, Finset.mem_filter, pairs_mem]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩
      exact ⟨⟨(hmem p h1).1, (hmem p h1).2, Finset.nonempty_iff_ne_empty.2 h2, h3⟩, Finset.mem_univ _⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, -⟩
      exact ⟨⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, h3.ne_empty⟩, Finset.mem_univ _, h4⟩

end WalkFamilies
end CoreLean

end
