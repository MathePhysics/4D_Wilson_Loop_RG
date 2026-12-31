module

public import CoreLean.WilsonLoop.Core.CreatedDomain
public import CoreLean.WilsonLoop.Core.CreatedOpen

@[expose] public section

/-!
# The pairs of the new terms, given by local conditions

`thm:step-density`(iii) (Core, `BALABAN_CORE.tex`): the families `𝐑^{(n+1)}` do not depend on the torus. The set of the pairs at which a new term is formed is
therefore given by conditions on the pair alone, on the union of the cubes of `Z`: it has a representative `(U, A')` with radii less than `c₀`, `c₁`, the moved pairs over the
representative lie in the domains of the old terms, and the restrictions lie in the classes of the old regular terms. No operator of the step enters, whose walks are
formed on one torus.

* `FluctStep.localDom`: the set.
* `FluctStep.CreatedInput.MovesOver.eventually`: the condition on the moved pairs holds for the pairs near the given one, over the same gauge field.
* `FluctStep.exists_localDom`: the set lies in the domain of the new term, it is open in the set of the complex pairs, and it is invariant under the gauge transformations
  with values in `G`.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage
open CoreLean.WilsonLoop (BaseForms MovesInto FinerIdx)

variable {N : ℕ} [NeZero N]

namespace FluctStep

section Local

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}
  {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- **The pairs at which a new term is formed**: the interior part has a representative with radii less than `c₀`, `c₁`, over which the moved pairs lie in the domains of the old
terms, and its restrictions lie in the classes of the old regular terms. -/
def localDom (I : X.CreatedInput O) {Br : ℝ} (hBr : 1 ≤ Br) (c₀ c₁ : ℝ) (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) : Set (PairOn (N := N) 𝒢.S (X.gs Z)) :=
  {q | ∃ (a₀ a₁ : ℝ) (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N) (A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ),
    (0 < a₀ ∧ 0 < a₁ ∧ a₀ < c₀ ∧ a₁ < c₁) ∧ PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs Z) a₀ a₁ a₀ (innerPair q) U A' ∧
      I.MovesOver Z (innerPair q) U A' ∧ PairArgs 𝒢.OD 𝒞.T (X.gs Z) (innerPair q) U}

/-- The set depends only on the second entries at the interior bonds. -/
theorem mem_localDom_congr {I : X.CreatedInput O} {Br : ℝ} {hBr : 1 ≤ Br} {c₀ c₁ : ℝ} {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {q q' : PairOn (N := N) 𝒢.S (X.gs Z)}
    (h : innerPair q = innerPair q') : q ∈ localDom I hBr c₀ c₁ Z ↔ q' ∈ localDom I hBr c₀ c₁ Z := by
  unfold localDom
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, h]

/-- The radii can be decreased. -/
theorem SpaceRadii.mono {Br c₀ c₁ a₀ a₁ : ℝ} (hR : X.SpaceRadii Br c₀ c₁) (hBr : 1 ≤ Br) (h : 0 < a₀ ∧ 0 < a₁ ∧ a₀ < c₀ ∧ a₁ < c₁) : X.SpaceRadii Br a₀ a₁ where
  pos₀ := h.1
  pos₁ := h.2.1
  sum := (add_le_add (mul_le_mul_of_nonneg_left h.2.2.1.le (zero_le_one.trans hBr)) h.2.2.2.le).trans hR.sum
  seven := by linarith only [h.2.2.1, hR.seven]
  three := by linarith only [h.2.2.2, hR.three]
  five := by
    rcases le_total 0 (5 * 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM) with h5 | h5
    · exact (mul_le_mul_of_nonneg_left h.2.2.1.le h5).trans hR.five
    · refine (mul_nonpos_of_nonpos_of_nonneg h5 h.1.le).trans ?_
      have h6 := (mul_pos (by norm_num : (0 : ℝ) < 3) hR.pos₁).trans_le hR.three
      exact (pos_of_mul_pos_right h6 (Nat.cast_nonneg _)).le

/-- The condition on the moved pairs over the interior part of a pair. -/
theorem CreatedInput.MovesOver.innerPair {I : X.CreatedInput O} {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {q : PairOn (N := N) 𝒢.S (X.gs Z)}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N} {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} (hm : I.MovesOver Z q U A') :
    I.MovesOver Z (WalkFamilies.innerPair q) U A' := fun i hi => by
  obtain ⟨P, hA, hs2, hP⟩ := hm i hi
  have hs : RetainedSmallField.fineSet 𝒢.S i.dom ⊆ RetainedSmallField.fineSet 𝒢.S (X.gs Z) := preimage_mono (CreatedInput.dom_subset (CreatedInput.mem_on.1 hi).2)
  refine ⟨P, hA, fun μ x hx => (hs2 μ x hx).trans ?_, hP⟩
  have hb : (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) := ⟨hs hx.1.1, hs hx.1.2⟩
  exact (formValue_on 𝒢.S q.2 hb).trans (Eq.trans (ite_eq_left (isInteriorBond_mono hs hx)).symm (formValue_on 𝒢.S (WalkFamilies.innerPair q).2 hb).symm)

/-- **The condition on the moved pairs holds for the pairs near the given one**, over the same gauge field. -/
theorem CreatedInput.MovesOver.eventually {I : X.CreatedInput O} (hI : I.IsReady) {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ} {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} (h : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs Z) a₀ a₁ a₀ q U A') (hm : I.MovesOver Z q U A') :
    ∀ᶠ c in 𝓝 h.coord, I.MovesOver Z (PairTerms.mkPair hG 𝒢.S U c) U (PairTerms.coordA hG 𝒢.S (X.gs Z) c) := by
  have hN : 2 * (𝒢.S.L ^ n + 2) < SequenceAverages.N0 𝒢.S := by
    have h3 : 𝒢.S.L ^ n ≤ 𝒢.S.L ^ (n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ n)
    have := X.two_lt
    omega
  have hAc : Continuous fun c : PairTerms.PCX hG 𝒢.S (X.gs Z) => formValue 𝒢.S (X.gs Z) (PairTerms.coordA hG 𝒢.S (X.gs Z) c) :=
    ((PairTerms.formValueL 𝒢.S (X.gs Z)).comp (PairTerms.coordA hG 𝒢.S (X.gs Z))).continuous
  have hJc : Continuous fun c : PairTerms.PCX hG 𝒢.S (X.gs Z) => formValue 𝒢.S (X.gs Z) (PairTerms.coordJ hG 𝒢.S (X.gs Z) c) :=
    ((PairTerms.formValueL 𝒢.S (X.gs Z)).comp (PairTerms.coordJ hG 𝒢.S (X.gs Z))).continuous
  have hAm : ∀ (c : PairTerms.PCX hG 𝒢.S (X.gs Z)) b, PairTerms.coordA hG 𝒢.S (X.gs Z) c b ∈ G.lieC := fun c b => (GaugeGroup.mem_lieCSubmodule hG).1 (c.1 b).2
  have hJm : ∀ (c : PairTerms.PCX hG 𝒢.S (X.gs Z)) b, PairTerms.coordJ hG 𝒢.S (X.gs Z) c b ∈ G.lieC := fun c b => (GaugeGroup.mem_lieCSubmodule hG).1 (c.2 b).2
  refine (Filter.eventually_all_finset _).2 fun i hi => ?_
  obtain ⟨P, hA, hs2, hP⟩ := hm i hi
  have hPl : P.IsLieC G := by
    obtain ⟨t₁, ε, Pf, -, hB, -⟩ := id hP
    exact hB.at_I ▸ (hB.nums _ (WilsonLoop.I_mem_segNhd hB.pos)).isLieC
  -- the forms with the first and the last one changed by the differences of the pairs
  obtain ⟨Af, hAf⟩ : ∃ Af : PairTerms.PCX hG 𝒢.S (X.gs Z) → Form1 N (SequenceAverages.N0 𝒢.S), Af = fun c =>
    P.A + (formValue 𝒢.S (X.gs Z) (PairTerms.coordA hG 𝒢.S (X.gs Z) c) - formValue 𝒢.S (X.gs Z) A') := ⟨_, rfl⟩
  obtain ⟨pf, hpf⟩ : ∃ pf : PairTerms.PCX hG 𝒢.S (X.gs Z) → Form1 N (SequenceAverages.N0 𝒢.S), pf = fun c =>
    P.p + (formValue 𝒢.S (X.gs Z) (PairTerms.coordJ hG 𝒢.S (X.gs Z) c) - formValue 𝒢.S (X.gs Z) q.2) := ⟨_, rfl⟩
  have hA0 : Af h.coord = P.A := by
    rw [hAf]
    exact (congrArg (P.A + ·) (sub_self _)).trans (add_zero P.A)
  have hp0 : pf h.coord = P.p := by
    rw [hpf]
    exact (congrArg (P.p + ·) (sub_self _)).trans (add_zero P.p)
  have hlie : ∀ c, (⟨Af c, P.K, P.ψ, pf c, P.base⟩ : BaseForms N 𝒢.S).IsLieC G := fun c => by
    refine ⟨fun μ x => ?_, hPl.K, hPl.ψ, fun μ x => ?_⟩
    · rw [hAf]
      exact (GaugeGroup.lieCSubmodule hG).add_mem (hPl.A μ x)
        ((GaugeGroup.lieCSubmodule hG).sub_mem (PairTerms.formValue_mem (hAm c) μ x) (PairTerms.formValue_mem (hAm h.coord) μ x))
    · rw [hpf]
      exact (GaugeGroup.lieCSubmodule hG).add_mem (hPl.p μ x)
        ((GaugeGroup.lieCSubmodule hG).sub_mem (PairTerms.formValue_mem (hJm c) μ x) (PairTerms.formValue_mem h.second_mem μ x))
  have h0 : MovesInto hG i.dom n F.β I.m.ts ((i.1 : ℕ) < n) (I.m.tJ / 4) (X.Ur U) (I.𝔇 i) ⟨Af h.coord, P.K, P.ψ, pf h.coord, P.base⟩ := by
    rw [hA0, hp0]
    exact hP
  have hAf' : Continuous Af := by
    rw [hAf]
    exact continuous_const.add (hAc.sub continuous_const)
  have hpf' : Continuous pf := by
    rw [hpf]
    exact continuous_const.add (hJc.sub continuous_const)
  refine ((hI.old i (CreatedInput.mem_on.1 hi).1).eventually_movesInto X.lieC (X.Ur_mem h.real_mem) hN hAf'.continuousAt hpf'.continuousAt hlie h0).mono fun c hc =>
    ⟨_, fun μ x hx => ?_, fun μ x hx => ?_, hc⟩
  · rw [hAf]
    show P.A μ x + (formValue 𝒢.S (X.gs Z) (PairTerms.coordA hG 𝒢.S (X.gs Z) c) μ x - formValue 𝒢.S (X.gs Z) A' μ x) = _
    rw [hA μ x hx, add_sub_cancel]
  · rw [hpf]
    refine (add_assoc _ (P.p μ x) (formValue 𝒢.S (X.gs Z) (PairTerms.coordJ hG 𝒢.S (X.gs Z) c) μ x - formValue 𝒢.S (X.gs Z) q.2 μ x)).symm.trans ?_
    exact (congrArg (· + _) (hs2 μ x hx)).trans (add_sub_cancel _ _)

end Local

/-- **The set of the pairs at which a new term is formed** lies in the domain of the new term, contains the complex pairs near each of its pairs, and is invariant under the gauge
transformations with values in `G`, if the conditions on the radii hold for `c₀`, `c₁`. The constants do not depend on the step. -/
theorem exists_localDom (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r γ₀ : ℝ, G.IsLogRadius r ∧ 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)}
      {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {I : X.CreatedInput O}, I.IsReady → I.GaugeStable → (∀ j, 1 ≤ j → j ≤ n → WilsonLoop.IsPairClass G fun X => (𝒞.T j).dom.arg X) → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb →
      2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM → ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {c₀ c₁ : ℝ}, X.SpaceRadii Br c₀ c₁ →
      I.RadiiLe Br (2 * c₀) (2 * c₁) → Real.exp I.m.tA - 1 ≤ r → ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx},
      (Z ⊆ X.ΛF → ∀ q ∈ localDom I hBr c₀ c₁ Z, q ∈ createdDom I Z) ∧
      (∀ q ∈ localDom I hBr c₀ c₁ Z, ∀ᶠ a in 𝓝 (pairCoords 𝒢.S q), ∀ q' : PairOn (N := N) 𝒢.S (X.gs Z), pairCoords 𝒢.S q' = a → q' ∈ PairManifold 𝒢.S G (X.gs Z) →
        q' ∈ localDom I hBr c₀ c₁ Z) ∧
      ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) → ∀ q ∈ localDom I hBr c₀ c₁ Z, gaugePair 𝒢.S w q ∈ localDom I hBr c₀ c₁ Z := by
  have := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨a, ha, Hd⟩ := derived_near G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c, hc, Hg⟩ := pairSpaceRep_gauge G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r, γ₁, hr, hγ₁, Hc⟩ := exists_gauge_mem_createdDom G hG hGc hconn R₀ P₀ hP₀
  have hr0 : 0 < r := hr.pos
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  have hL0 : (0 : ℝ) < R₀.L := zero_lt_one.trans_le hL1
  refine ⟨r, min (min a γ₁) (min (min (Real.log (1 + r) / 3) (1 / 1024)) (c / (R₀.L : ℝ) ^ 2)), hr, lt_min (lt_min ha hγ₁)
    (lt_min (lt_min (div_pos (Real.log_pos (by linarith only [hr0])) (by norm_num)) (by norm_num)) (by positivity)), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X F Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ O I hI hst hcl hγ hϱ hM Br hBr hQ c₀ c₁ hR hrI htA Z
  have hγa : 𝔫.γ ≤ a := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ1 : 𝔫.γ ≤ γ₁ := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγr : 𝔫.γ ≤ Real.log (1 + r) / 3 := hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγs : 𝔫.γ ≤ 1 / 1024 := hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hγc : 𝔫.γ * (R₀.L : ℝ) ^ 2 ≤ c := (le_div_iff₀ (by positivity)).1 (hγ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBr0 : 0 ≤ Br := zero_le_one.trans hBr
  -- the smaller radii satisfy the conditions
  have hRa : ∀ {a₀ a₁ : ℝ}, 0 < a₀ ∧ 0 < a₁ ∧ a₀ < c₀ ∧ a₁ < c₁ → X.SpaceRadii Br a₀ a₁ := fun h => hR.mono hBr h
  have hrIa : ∀ {a₀ a₁ : ℝ}, 0 < a₀ ∧ 0 < a₁ ∧ a₀ < c₀ ∧ a₁ < c₁ → I.RadiiLe Br (2 * a₀) (2 * a₁) := fun {a₀ a₁} h => by
    have e0 : 2 * a₀ ≤ 2 * c₀ := by linarith only [h.2.2.1]
    have e1 : 2 * a₁ ≤ 2 * c₁ := by linarith only [h.2.2.2]
    have hc : 0 ≤ 6 * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * Br := by positivity
    exact ⟨e0.trans hrI.tJ₀, e1.trans hrI.tJ₁, e0.trans hrI.α₀, e1.trans hrI.α₁, e0.trans hrI.b₀, e1.trans hrI.b₁, (mul_le_mul_of_nonneg_left e0 hc).trans hrI.tA⟩
  have hsum : ∀ {a₀ a₁ : ℝ}, 0 < a₀ ∧ 0 < a₁ ∧ a₀ < c₀ ∧ a₁ < c₁ → 8 * a₀ ≤ 𝔫.γ ∧ 8 * a₁ ≤ 𝔫.γ := fun {a₀ a₁} h => by
    have h1 := ((hRa h).le_gamma hBr).2
    have h2 : a₀ ≤ Br * a₀ := le_mul_of_one_le_left h.1.le hBr
    exact ⟨by linarith only [h1, h2, h.2.1], by linarith only [h1, h2, h.1]⟩
  have hL := 𝒢.L_eq
  have hmM := 𝒢.mM_eq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, e_ϱ, -⟩ := id 𝒢.numbers.P_eq
  have hP1 : (𝒢.Q.withBr Br hBr).P.ϱ ≤ (𝒢.Q.withBr Br hBr).layer.ϱb := by
    show 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb
    rw [𝒢.numbers.layer_eq, e_ϱ]
    exact hϱ
  have hP2 : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ (𝒢.Q.withBr Br hBr).mc ≤ 𝒢.S.L ^ 𝒢.S.mM := by
    show 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM
    rw [hL, hmM, 𝒢.numbers.mc_eq]
    exact hM
  refine ⟨?_, ?_, ?_⟩
  · -- in the domain of the new term
    rintro hZ q ⟨a₀, a₁, U, A', hr', h, hm, harg⟩
    have h1 := Hc hI hst hcl hγ1 hϱ hM hBr hQ (hRa hr') (hrIa hr') htA hZ h hm harg (fun _ => 1) fun _ => G.carrier.one_mem
    rw [gaugePair_one] at h1
    exact (mem_createdDom_congr (innerPair_innerPair q)).1 h1
  · -- the pairs near a pair of the set
    rintro q ⟨a₀, a₁, U, A', hr', h, hm, harg⟩
    obtain ⟨g0, g1⟩ := hsum hr'
    obtain ⟨ε, hεd⟩ : ∃ ε, ε = min ((c₀ - a₀) / 2) ((c₁ - a₁) / 2) := ⟨_, rfl⟩
    have hε : 0 < ε := hεd ▸ lt_min (by linarith only [hr'.2.2.1]) (by linarith only [hr'.2.2.2])
    have hε0 : a₀ + ε < c₀ := by
      have h1 : ε ≤ (c₀ - a₀) / 2 := hεd ▸ min_le_left _ _
      linarith only [h1, hr'.2.2.1]
    have hε1 : a₁ + ε < c₁ := by
      have h1 : ε ≤ (c₁ - a₁) / 2 := hεd ▸ min_le_right _ _
      linarith only [h1, hr'.2.2.2]
    obtain ⟨K, ψ, p, h'⟩ := (hRa hr').exists_stepRep hBr hr hγr h
    have E1 := StepGeometry.stepRep_eventually h' hε
      (Hd 𝒢.S (𝒢.Q.withBr Br hBr) hL 𝒢.numbers.P_eq hP1 hP2 h (by linarith only [g0, hγa, ha, hr'.1]) (by linarith only [g1, hγa, ha, hr'.2.1]) ε hε)
    have E2 := hm.eventually hI h
    have E3 : ∀ᶠ c in 𝓝 h.coord, PairArgs 𝒢.OD 𝒞.T (X.gs Z) (PairTerms.mkPair hG 𝒢.S U c) U :=
      WilsonLoop.pairArgs_mkPair_nhds hcl 𝒢.step.lt_k.le Set.Subset.rfl (AverageHolo.carrier_le_complexified G hGc hconn) h.real_mem (by rw [h.mkPair_coord]; exact harg)
    obtain ⟨e, he, he₀, hev⟩ := exists_coords_nhds hGc h.real_mem (q₀ := innerPair q) (z₀ := h.coord)
      (fun b => (h'.norm_form_le b).trans (by linarith only [g1, hγs, hr'.2.1])) h.mkPair_coord
    have hin : Tendsto (innerCoords (N := N) 𝒢.S (X.gs Z)) (𝓝 (pairCoords 𝒢.S q)) (𝓝 (pairCoords 𝒢.S (innerPair q))) :=
      continuous_innerCoords.tendsto (pairCoords 𝒢.S q)
    have het : Tendsto (fun a => e (innerCoords 𝒢.S (X.gs Z) a)) (𝓝 (pairCoords 𝒢.S q)) (𝓝 h.coord) := he₀ ▸ he.tendsto.comp hin
    filter_upwards [het.eventually (E1.and (E2.and E3)), hin.eventually hev] with a h1 h2 q' hq' hq'm
    have h3 : PairTerms.mkPair hG 𝒢.S U (e (innerCoords 𝒢.S (X.gs Z) a)) = innerPair q' :=
      h2 (innerPair q') (by rw [← hq']; rfl) (innerPair_mem_manifold hG hq'm)
    rw [h3] at h1
    exact ⟨a₀ + ε, a₁ + ε, U, _, ⟨add_pos hr'.1 hε, add_pos hr'.2.1 hε, hε0, hε1⟩, h1.1.rep, h1.2.1, h1.2.2⟩
  · -- the transforms
    rintro w hw q ⟨a₀, a₁, U, A', hr', h, hm, harg⟩
    obtain ⟨g0, g1⟩ := hsum hr'
    have e : (𝒢.S.L : ℝ) = R₀.L := by exact_mod_cast hL
    have hLL : (R₀.L : ℝ) ≤ (R₀.L : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hL0.le hL1
    refine ⟨a₀, a₁, supportGauge U w, adK 𝒢.S w A', hr', ?_⟩
    rw [innerPair_gauge]
    refine ⟨Hg 𝒢.S (𝒢.Q.withBr Br hBr) hL 𝒢.numbers.P_eq hP1 hP2 𝒢.step.lt_k hr'.1.le hr'.2.1 ?_ ?_ h w hw, hst.movesOver hI hw hm,
      WilsonLoop.pairArgs_transform hcl Set.Subset.rfl harg hw⟩
    · rw [e]
      exact (mul_le_mul_of_nonneg_left (by linarith only [g0, hr'.1] : a₀ ≤ 𝔫.γ) (by positivity)).trans ((mul_comm _ _).trans_le hγc)
    · rw [e]
      exact (mul_le_mul hLL (by linarith only [g1, hr'.2.1] : a₁ ≤ 𝔫.γ) hr'.2.1.le (by positivity)).trans ((mul_comm _ _).trans_le hγc)

end FluctStep

end WalkFamilies
end CoreLean

end
