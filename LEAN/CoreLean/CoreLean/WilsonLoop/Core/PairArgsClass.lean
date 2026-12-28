module

public import CoreLean.WilsonLoop.Core.PairClass
public import CoreLean.WilsonLoop.Core.CreatedFunction
public import CoreLean.WilsonLoop.Core.FinerSecondOrder

@[expose] public section

/-!
# The Condition That the Restrictions of a Pair Are Arguments of Open Classes

A step reads the terms of the second family at the restrictions of its pair to the domains of the old terms (Core, `cor:second-family-pairs`, hypothesis (d′)).
If the classes of the arguments are open classes of pairs with a gauge field, then the condition `PairArgs` holds at the pairs near a pair with the property, at
its transforms by `G`, and it reads the second entry at the interior bonds only.

* `pairArgs_nhds`, `pairArgs_mkPair_nhds`: the condition holds near a pair, and in the coordinates `(A', 𝐉)` over a gauge field.
* `pairArgs_transform`: the condition at the transforms.
* `pairArgs_innerPair`: the condition at the pair with the second entry `0` at the bonds which are not interior.
-/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  RetainedSmallField SequenceIndex WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {α₀ α₁ E₀ κ : ℝ} {OD : OldTermData S n}
  {T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ} {Y Z : Set (Tor (ellT S.L S.mT))}

/-- **The condition holds near a pair with the property**, for the same gauge field. -/
theorem pairArgs_nhds (hcl : ∀ j, 1 ≤ j → j ≤ n → IsPairClass G fun X => (T j).dom.arg X) (hn : n ≤ S.k) (hY : Y ⊆ Z)
    {q : RetainedSmallField.PairOn (N := N) S Z} {U : SupportedConfig S (fineSet S Z) N} (h : PairArgs OD T Y q U) (hq : q ∈ PairManifold S G Z) :
    ∀ᶠ q' in 𝓝 q, q' ∈ PairManifold S G Z → PairArgs OD T Y q' U := by
  have c1 : ∀ j ∈ Set.Iic n, ∀ᶠ q' in 𝓝 q, ∀ X ∈ {X : Set (Tor (ellT S.L S.mT)) | IsLocDomain S j X}, q' ∈ PairManifold S G Z →
      ∀ z, (OldTerm.triple j X z).Mem OD → X ⊆ Y → (restrictPairTo S Z X q', restrictRealTo S Z X U) ∈ (T j).dom.arg X := fun j hj => by
    refine (Set.Finite.eventually_all (locDomains_finite S (le_trans hj hn))).2 fun X _ => ?_
    by_cases hX : ∃ z, (OldTerm.triple j X z).Mem OD ∧ X ⊆ Y
    · obtain ⟨z, hz, hXY⟩ := hX
      filter_upwards [((continuous_restrictPairTo (hXY.trans hY)).continuousAt (x := q)).eventually
        ((hcl j hz.1 hz.2.1).nhds X _ _ (h j X z hz hXY) (restrictPairTo_mem_pairManifold (hXY.trans hY) hq))] with q' h3 h4 _ _ _
      exact h3 (restrictPairTo_mem_pairManifold (hXY.trans hY) h4)
    · exact Eventually.of_forall fun _ _ z hz hXY => absurd ⟨z, hz, hXY⟩ hX
  exact ((Set.Finite.eventually_all (Set.finite_Iic n)).2 c1).mono fun q' h2 h3 j X z hz hXY => h2 j hz.2.1 X hz.2.2.2.1 h3 z hz hXY

/-- The condition at the transforms of a pair by `G`. -/
theorem pairArgs_transform (hcl : ∀ j, 1 ≤ j → j ≤ n → IsPairClass G fun X => (T j).dom.arg X) (hY : Y ⊆ Z)
    {q : RetainedSmallField.PairOn (N := N) S Z} {U : SupportedConfig S (fineSet S Z) N} (h : PairArgs OD T Y q U)
    {w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) : PairArgs OD T Y (gaugePair S w q) (supportGauge U w) :=
  fun j X z hz hXY => by
    rw [restrictPairTo_gaugePair (hXY.trans hY), restrictRealTo_supportGauge (hXY.trans hY)]
    exact (hcl j hz.1 hz.2.1).gauge X _ _ (h j X z hz hXY) w hw

/-- The condition reads the second entry at the interior bonds only. -/
theorem pairArgs_innerPair (hcl : ∀ j, 1 ≤ j → j ≤ n → IsPairClass G fun X => (T j).dom.arg X) (hY : Y ⊆ Z)
    {q : RetainedSmallField.PairOn (N := N) S Z} {U : SupportedConfig S (fineSet S Z) N} (h : PairArgs OD T Y q U) : PairArgs OD T Y (innerPair q) U :=
  fun j X z hz hXY => by
    refine (hcl j hz.1 hz.2.1).interior X _ _ (h j X z hz hXY) _ rfl fun b hb => ?_
    have hb' := bond_mem_of_subset S (hXY.trans hY) b
    exact (formValue_on S (innerPair q).2 hb').trans ((ite_eq_left (isInteriorBond_mono (preimage_mono (hXY.trans hY)) hb)).trans (formValue_on S q.2 hb').symm)

omit [NeZero N] in
/-- The pair of the coordinates depends continuously on them. -/
theorem continuous_mkPair_coord (U : SupportedConfig S (fineSet S Z) N) : Continuous fun c : PairTerms.PCX hG S Z => PairTerms.mkPair hG S U c := by
  refine Continuous.prodMk (continuous_pi fun b => ?_) (continuous_pi fun b => ?_)
  · exact (continuous_expU.comp ((continuous_subtype_val.comp ((continuous_apply b).comp continuous_fst)).const_smul (Complex.I * aC S))).mul continuous_const
  · exact continuous_subtype_val.comp ((continuous_apply b).comp continuous_snd)

/-- **The condition holds near a pair in the coordinates** `(A', 𝐉)` over its gauge field. -/
theorem pairArgs_mkPair_nhds (hcl : ∀ j, 1 ≤ j → j ≤ n → IsPairClass G fun X => (T j).dom.arg X) (hn : n ≤ S.k) (hY : Y ⊆ Z) (hle : G.carrier ≤ G.complexified)
    {U U' : SupportedConfig S (fineSet S Z) N} (hU : ∀ b, U b ∈ G.carrier) {c₀ : PairTerms.PCX hG S Z} (h : PairArgs OD T Y (PairTerms.mkPair hG S U c₀) U') :
    ∀ᶠ c in 𝓝 c₀, PairArgs OD T Y (PairTerms.mkPair hG S U c) U' := by
  have hm : ∀ c : PairTerms.PCX hG S Z, PairTerms.mkPair hG S U c ∈ PairManifold S G Z := fun c b =>
    ⟨G.complexified.mul_mem (Set.mem_of_eq_of_mem (congrArg expU (mul_smul _ _ _)) (expU_mem_complexified hG ((G.lieCSubmodule hG).smul_mem (aC S) (c.1 b).2))) (hle (hU b)), (GaugeGroup.mem_lieCSubmodule hG).1 (c.2 b).2⟩
  exact ((continuous_mkPair_coord U).continuousAt.eventually (pairArgs_nhds hcl hn hY h (hm c₀))).mono fun c hc => hc (hm c)

end CoreLean.WilsonLoop

end
