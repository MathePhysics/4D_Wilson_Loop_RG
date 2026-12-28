/-
The expansion of the integral of a pair `(𝐃, P)` in the parameters of the cubes (the second step of the proof of
`lem:fluctuation-identity` of BALABAN_CORE.tex, at the step).

* `fI_empty`: with an empty centre the integral does not depend on the parameters;
* `term_noncover`: the term of `Z` vanishes unless every component of `Z` meets `Z'_0`;
* `pair_expand`: the integral at `s = 1` is the sum of the terms of the `Z` which `Z_0` covers.
-/
module

public import CoreLean.StepActPairs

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
  [NormOneClass 𝔸] [CompleteSpace 𝔸] {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

omit [NeZero N] in
lemma coarse_empty (C : (scaleGrid S (n + 1)).Idx) : C ∉ coarseSet S hj (∅ : Finset (scaleGrid S n).Idx) := fun h => by
  obtain ⟨c, hc', -⟩ := Finset.mem_image.1 h
  obtain ⟨-, c', hc'', -⟩ := Finset.mem_filter.1 hc'
  obtain ⟨-, c'', h3, -⟩ := Finset.mem_filter.1 hc''
  obtain ⟨-, c₃, h4, -⟩ := Finset.mem_filter.1 h3
  exact absurd h4 (Finset.notMem_empty _)

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- With an empty centre the integral does not depend on the parameters. -/
lemma fI_empty {Z : Finset (scaleGrid S n).Idx} (hZ : Z = ∅) (s s' : (scaleGrid S (n + 1)).Idx → ℂ) (q : Quad (TT) N)
    (r r' : Cix hG (A.u₀ Sb Z) → ℂ) (Φ : Fd N S n → 𝔸) : A.fI Sb Z s q r Φ = A.fI Sb Z s' q r' Φ := by
  have hE : IsEmpty (Cix hG (A.u₀ Sb Z)) := ⟨fun i => by
    obtain ⟨b, hb, -⟩ := i.1.2
    obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hb.2.1
    rw [hZ] at hc
    exact absurd hc (Finset.notMem_empty c)⟩
  unfold ActStep.fI
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  show condI (A.Qs Sb Z s q) (A.Bs Sb Z s q *ᵥ cV X + r) _ = condI (A.Qs Sb Z s' q) (A.Bs Sb Z s' q *ᵥ cV X + r') _
  rw [Subsingleton.elim (A.Qs Sb Z s q) (A.Qs Sb Z s' q),
    Subsingleton.elim (A.Bs Sb Z s q *ᵥ cV X + r) (A.Bs Sb Z s' q *ᵥ cV X + r')]

variable [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
  (hcond : ActCond F S cA CA κ εV t) {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier)
  (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛) {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
  (hadm : ∀ l ∈ 𝓛, A.AdmT Finset.univ CA U (w l)) {l : Pr} (hl : l ∈ 𝓛)
  {𝔊' : Finset Gm} {D : Finset (Finset (scaleGrid S n).Idx)} {P : Finset (Bd S n)} (hD : ∀ X ∈ D, Meets Λ X)

include hc hcond hU hSb h𝓛 hw hadm hl hD in
/-- The holomorphy and the boundedness in the parameters. -/
lemma fPair_holo {Z : Finset (scaleGrid S (n + 1)).Idx} (hsub : coarseSet S hj (d.Z0 𝔊' D P) ⊆ Z) :
    (∀ p : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, ‖p C‖ < Real.exp (4 * κ + 1)) →
      AnalyticAt ℂ (A.fPair d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) p) ∧
    ∃ K, ∀ p : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, ‖p C‖ < Real.exp (4 * κ + 1)) →
      ‖A.fPair d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P p‖ ≤ K := by
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have h0 : nsq (reV (0 : Cix hG (A.u₀ Sb (d.Z0 𝔊' D P)) → ℂ)) + nsq (imV (0 : Cix hG (A.u₀ Sb (d.Z0 𝔊' D P)) → ℂ)) = 0 := by
    simp [nsq, reV, imV]
  obtain ⟨h1, h2⟩ := actHc_term A d hc hcond hU hSb h𝓛 hw (fun l hl => (hadm l hl).mono (Finset.subset_univ Z)) hD (𝔠 := d.cutF 𝔊')
    (r := fun _ _ _ => 0) (d.cutF_factor hcond.t0 hg₂ 𝔊' D P) hsub (ϱ := 0) (fun _ _ => h0.le) fun _ => analyticOnNhd_const
  refine ⟨fun p hp => ?_, _, fun p hp => h1 (p, l) ⟨fun C _ _ => hp C, hl⟩⟩
  exact AnalyticAt.comp (g := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr =>
    A.fPair d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w p.2)) p.2 D P p.1)
    (f := fun s : (scaleGrid S (n + 1)).Idx → ℂ => (s, l)) (h2 (p, l) ⟨fun C _ _ => hp C, hl⟩) (analyticAt_id.prod analyticAt_const)

include hc hcond hU hSb h𝓛 hw hadm hl hD in
/-- **The term of `Z` vanishes** unless every component of `Z` meets `Z'_0`. -/
theorem term_noncover (hP : ∀ b ∈ P, b ∈ Sb) {Z : Finset (scaleGrid S (n + 1)).Idx}
    (hsub : coarseSet S hj (d.Z0 𝔊' D P) ⊆ Z) (hZ : ¬ Covers hj (d.Z0 𝔊' D P) Z) :
    ParamExp.term Finset.univ.toList (Z \ coarseSet S hj (d.Z0 𝔊' D P))
      (A.fPair d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) 0 = 0 := by
  have hκ1 := kap_ge hcond.κ10
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁ : Finset (scaleGrid S (n + 1)).Idx, Z₁ = Z.filter fun C => ∃ C' ∈ coarseSet S hj (d.Z0 𝔊' D P),
    Relation.ReflTransGen (fun u v => (wallGraph (ZMod (scaleGrid S (n + 1)).n)).Adj u v ∧ u ∈ Z ∧ v ∈ Z) C C' := ⟨_, rfl⟩
  have hE : d.Z0 ∅ ∅ ∅ = ∅ := by rw [Z0_eq]; simp
  have hsep : Sep hj (d.Z0 𝔊' D P) (d.Z0 ∅ ∅ ∅) (d.Z0 𝔊' D P) Z₁ (Z \ Z₁) Z := by
    refine ⟨by rw [hE, Finset.union_empty], ?_, ?_, fun C hC' => ?_, ?_⟩
    · rw [hZ₁]; exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    · rintro ⟨C, hC1, C', hC2, h⟩
      rw [hZ₁] at hC1 hC2
      obtain ⟨h1, C'', h2, h3⟩ := Finset.mem_filter.1 hC1
      obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 hC2
      refine h5 (Finset.mem_filter.2 ⟨h4, C'', h2, ?_⟩)
      rcases h with rfl | h
      · exact h3
      · exact Relation.ReflTransGen.head ⟨h.symm, h4, h1⟩ h3
    · rw [hZ₁]; exact Finset.mem_filter.2 ⟨hsub hC', C, hC', Relation.ReflTransGen.refl⟩
    · rw [hE]
      exact fun C hC' => absurd hC' (coarse_empty C)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ ∈ Z \ Z₁ := by
    by_contra h
    push Not at h
    refine hZ ⟨hsub, fun C hC' => ?_⟩
    by_contra h2
    refine h C (Finset.mem_sdiff.2 ⟨hC', fun h3 => h2 ?_⟩)
    rw [hZ₁] at h3
    exact (Finset.mem_filter.1 h3).2
  have h := fPair_term_mul A d hc hcond hU hSb hsep (Finset.disjoint_empty_right 𝔊') hD (fun X hX => absurd hX (Finset.notMem_empty X))
    hP (fun b hb => absurd hb (Finset.notMem_empty b)) h𝓛 hw (fun l hl => (hadm l hl).mono (Finset.subset_univ Z))
    (by simp only [Finset.union_empty]) hl
  simp only [Finset.union_empty] at h
  rw [h]
  have hcE : coarseSet S hj (d.Z0 ∅ ∅ ∅) ⊆ Z \ Z₁ := hsep.h₂
  have hcΔ : Δ ∉ coarseSet S hj (d.Z0 ∅ ∅ ∅) := by
    rw [hE]; exact coarse_empty Δ
  have h2 : ParamExp.term Finset.univ.toList ((Z \ Z₁) \ coarseSet S hj (d.Z0 ∅ ∅ ∅))
      (A.fPair d ∅ (Z \ Z₁) (d.cutF ∅) (fun _ _ _ => 0) (pt hG U (w l)) l ∅ ∅) 0 = 0 := by
    refine ParamExp.term_eq_zero _ (fun C _ => by simp) (R := Real.exp 1) (Real.one_lt_exp_iff.2 one_pos) _ (fun p hp => ?_)
      (Finset.mem_sdiff.2 ⟨hΔ, hcΔ⟩) fun p _ _ => fI_empty A hE _ _ _ _ _ _
    exact (fPair_holo A d hc hcond hU hSb h𝓛 hw hadm hl (𝔊' := ∅) (P := ∅) (fun X hX => absurd hX (Finset.notMem_empty X)) hcE).1 p
      fun C => (hp C).trans_lt (Real.exp_lt_exp.2 (by linarith only [hκ1]))
  rw [h2, mul_zero]

include hc hcond hU hSb h𝓛 hw hadm hl hD in
/-- **The expansion of the integral of a pair in the parameters.** -/
theorem pair_expand (hP : ∀ b ∈ P, b ∈ Sb) :
    A.fPair d 𝔊' Finset.univ (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P (fun _ => 1) =
      ∑ Z ∈ Finset.univ.filter fun Z => Covers hj (d.Z0 𝔊' D P) Z,
        ParamExp.term Finset.univ.toList (Z \ coarseSet S hj (d.Z0 𝔊' D P))
          (A.fPair d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) 0 := by
  have hκ1 := kap_ge hcond.κ10
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Finset (scaleGrid S (n + 1)).Idx, Z' = coarseSet S hj (d.Z0 𝔊' D P) := ⟨_, rfl⟩
  have hH := fun {Z : Finset (scaleGrid S (n + 1)).Idx} (h : coarseSet S hj (d.Z0 𝔊' D P) ⊆ Z) =>
    fPair_holo A d hc hcond hU hSb h𝓛 hw hadm hl hD h
  obtain ⟨ha, K, hK⟩ := hH (Finset.subset_univ _)
  rw [(ParamExp.parameter_expansion_open Finset.univ.toList (Finset.nodup_toList _) (fun i => by simp) (κ₁ := 4 * κ + 1)
    (by linarith only [hκ1]) _ ha hK).1]
  -- the sets which meet `Z'_0`
  have h0 : ∀ σ : Finset (scaleGrid S (n + 1)).Idx, ¬ Disjoint σ Z' → ParamExp.term Finset.univ.toList σ
      (A.fPair d 𝔊' Finset.univ (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) 0 = 0 := fun σ hσ => by
    obtain ⟨Δ, h1, h2⟩ := Finset.not_disjoint_iff.1 hσ
    refine ParamExp.term_eq_zero _ (fun C _ => by simp) (R := Real.exp 1) (Real.one_lt_exp_iff.2 one_pos) _ (fun p hp => ha p
      fun C => (hp C).trans_lt (Real.exp_lt_exp.2 (by linarith only [hκ1]))) h1 fun p _ _ => ?_
    have e : A.ext0 (d.Z0 𝔊' D P) Finset.univ p = A.ext0 (d.Z0 𝔊' D P) Finset.univ (Function.update p Δ 0) := by
      funext C
      unfold ActStep.ext0
      split_ifs with h3
      · rw [Function.update_of_ne fun h4 : C = Δ => h3.2 (by rw [h4, ← hZ']; exact h2)]
      · rfl
    unfold ActStep.fPair
    rw [e]
  -- the change of the region
  have h1 : ∀ Z : Finset (scaleGrid S (n + 1)).Idx, coarseSet S hj (d.Z0 𝔊' D P) ⊆ Z →
      ParamExp.term Finset.univ.toList (Z \ Z')
        (A.fPair d 𝔊' Finset.univ (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) 0 =
      ParamExp.term Finset.univ.toList (Z \ Z')
        (A.fPair d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) 0 := fun Z hZ => by
    refine ParamExp.term_congr_on _ _ (R := Real.exp (4 * κ + 1)) (Real.one_lt_exp_iff.2 (by linarith only [hκ1])) ha (hH hZ).1
      fun p _ hp0 => ?_
    have e : A.ext0 (d.Z0 𝔊' D P) Finset.univ p = A.ext0 (d.Z0 𝔊' D P) Z p := by
      funext C
      unfold ActStep.ext0
      by_cases hC' : C ∈ coarseSet S hj (d.Z0 𝔊' D P)
      · rw [ite_eq_right fun h => h.2 hC', ite_eq_right fun h => h.2 hC']
      · rw [ite_eq_left ⟨Finset.mem_univ C, hC'⟩]
        split_ifs with h3
        · rfl
        · exact hp0 C fun h4 => h3 ⟨(Finset.mem_sdiff.1 h4).1, hC'⟩
    unfold ActStep.fPair
    rw [e]
  rw [← hZ']
  calc _ = ∑ σ ∈ (Finset.univ : Finset (Finset (scaleGrid S (n + 1)).Idx)).filter fun σ => Disjoint σ Z',
        ParamExp.term Finset.univ.toList σ
          (A.fPair d 𝔊' Finset.univ (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) 0 := by
        rw [Finset.powerset_univ]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ h2 =>
          h0 σ fun h3 => h2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)).symm
    _ = ∑ Z ∈ (Finset.univ : Finset (Finset (scaleGrid S (n + 1)).Idx)).filter fun Z => Z' ⊆ Z,
        ParamExp.term Finset.univ.toList (Z \ Z')
          (A.fPair d 𝔊' Finset.univ (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) 0 := by
        refine Finset.sum_nbij' (fun σ => σ ∪ Z') (fun Z => Z \ Z') (fun σ _ => ?_) (fun Z _ => ?_) (fun σ hσ => ?_)
          (fun Z hZ => ?_) fun σ hσ => ?_
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_union_right⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩
        · exact Finset.union_sdiff_cancel_right (Finset.mem_filter.1 hσ).2
        · exact Finset.sdiff_union_of_subset (Finset.mem_filter.1 hZ).2
        · rw [Finset.union_sdiff_cancel_right (Finset.mem_filter.1 hσ).2]
    _ = ∑ Z ∈ (Finset.univ : Finset (Finset (scaleGrid S (n + 1)).Idx)).filter fun Z => Z' ⊆ Z,
        ParamExp.term Finset.univ.toList (Z \ Z')
          (A.fPair d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) (pt hG U (w l)) l D P) 0 :=
        Finset.sum_congr rfl fun Z hZ => h1 Z (hZ' ▸ (Finset.mem_filter.1 hZ).2)
    _ = _ := by
        refine (Finset.sum_subset (fun Z hZ => ?_) fun Z h2 h3 => ?_).symm
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hZ' ▸ (Finset.mem_filter.1 hZ).2.1⟩
        · have h4 := term_noncover A d hc hcond hU hSb h𝓛 hw hadm hl hD hP (hZ' ▸ (Finset.mem_filter.1 h2).2)
            fun h5 => h3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩)
          rw [← hZ'] at h4
          exact h4

end WalkFamilies
end CoreLean

end
