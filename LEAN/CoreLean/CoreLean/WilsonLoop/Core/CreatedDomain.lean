module

public import CoreLean.WilsonLoop.Core.CreatedInputOf
public import CoreLean.PairSpaceGauge
public import CoreLean.PairNear

@[expose] public section

/-!
# The pairs of the domain of the new term

`thm:step-density`(iii) (Core, `BALABAN_CORE.tex`): the domain of the new term `𝐑^{(n+1)}(Z, ·)` contains every real pair of the space whose moved pairs
lie in the domains of the old terms, and all its transforms by the gauge transformations with values in `G`. With `lem:step-pairs` these are the pairs of the
background of a step and the pairs in the orbit of the trivial pair.

* `FluctStep.CreatedInput.GaugeStable`: the domains of the old terms are invariant under the gauge transformations with values in `G`.
* `FluctStep.exists_gauge_mem_createdDom`: the statement, for small numbers of the walks.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage

variable {N : ℕ} [NeZero N]

namespace FluctStep

section Stable

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}
  {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- The domains of the old terms are invariant under the gauge transformations with values in `G`. -/
def CreatedInput.GaugeStable (I : X.CreatedInput O) : Prop :=
  ∀ i ∈ I.T, ∀ q ∈ I.𝔇 i, ∀ u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) → (q.1.gauge u, AdF1 u q.2) ∈ I.𝔇 i

/-- The input which consists of `𝐑`-terms has this property. -/
theorem createdInput_gaugeStable {m : WilsonLoop.MoveNums} {Bb cΓ t : ℝ} {ϱ : Fin (n + 1) → ℝ} (P : OldRTerms hG 𝒢.S 𝒢.step.lt_k.le F.β κ m.Λ ϱ)
    (hs : X.StepSource O t Bb cΓ) (ν' : X.CreatedNums F κp c₁₂ C₁₉ P.T m Bb t ϱ) : (createdInput P hs ν').GaugeStable := fun i hi q hq u hu => by
  obtain ⟨𝔘, r, h, -⟩ := P.bounded i hi
  exact h.gauge_mem i.2 (P.mem i hi).1 _ hq u hu

/-- **The condition on the moved pairs over the transform of a pair** by a gauge transformation with values in `G`. -/
theorem CreatedInput.GaugeStable.movesOver {I : X.CreatedInput O} (hst : I.GaugeStable) (hI : I.IsReady) {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) (hm : I.MovesOver Z q U A') : I.MovesOver Z (gaugePair 𝒢.S w q) (supportGauge U w) (adK 𝒢.S w A') := by
  intro i hi
  obtain ⟨P, hA, hs2, hP⟩ := hm i hi
  obtain ⟨hiT, hiZ⟩ := CreatedInput.mem_on.1 hi
  have hs : RetainedSmallField.fineSet 𝒢.S i.dom ⊆ RetainedSmallField.fineSet 𝒢.S (X.gs Z) := preimage_mono (CreatedInput.dom_subset hiZ)
  have hN : 2 * (𝒢.S.L ^ n + 2) < SequenceAverages.N0 𝒢.S := by
    have h3 : 𝒢.S.L ^ n ≤ 𝒢.S.L ^ (n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ n)
    have := X.two_lt
    omega
  have hV : ∀ μ y, y ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S i.dom) μ → X.Ur (supportGauge U w) μ y = (X.Ur U).gauge w μ y := fun μ y hy =>
    support_config_value_on 𝒢.S _ _ μ y ⟨hs hy.1, hs hy.2⟩
  refine ⟨P.gauge w, fun μ x hx => ?_, fun μ x hx => ?_, hP.gauge (hI.old i hiT) X.lieC hw 𝒢.step.lt_k.le hN (fun q hq => hst i hiT q hq w hw) hV⟩
  · have hb : (μ, x) ∈ supportBondSet 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) := ⟨hs hx.1, hs hx.2⟩
    show Ad (w x) (P.A μ x) = _
    rw [hA μ x hx, formValue_on 𝒢.S A' hb, formValue_on 𝒢.S (adK 𝒢.S w A') hb]
    rfl
  · rw [(P.gauge_pair hV).2 μ x hx, hs2 μ x hx,
      formValue_on 𝒢.S (gaugePair 𝒢.S w q).2 (show (μ, x) ∈ supportBondSet 𝒢.S _ from ⟨hs hx.1.1, hs hx.1.2⟩)]
    rfl

end Stable

/-- **The domain of the new term** contains the transforms of the pairs of the space over which the moved pairs lie in the domains of the old terms. The
constants do not depend on the step. -/
theorem exists_gauge_mem_createdDom (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r γ₀ : ℝ, G.IsLogRadius r ∧ 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)}
      {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {I : X.CreatedInput O}, I.IsReady → I.GaugeStable → (∀ j, 1 ≤ j → j ≤ n → WilsonLoop.IsPairClass G fun X => (𝒞.T j).dom.arg X) → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb →
      2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM → ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      I.RadiiLe Br (2 * a₀) (2 * a₁) → Real.exp I.m.tA - 1 ≤ r → ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, Z ⊆ X.ΛF →
      ∀ {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
        {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ}, PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs Z) a₀ a₁ a₀ q U A' → I.MovesOver Z q U A' → PairArgs 𝒢.OD 𝒞.T (X.gs Z) q U →
      ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) → gaugePair 𝒢.S w q ∈ createdDom I Z := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨a, ha, Hd⟩ := derived_near G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c, hc, Hg⟩ := pairSpaceRep_gauge G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius G
  have hr0 : 0 < r := hr.pos
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  have hL0 : (0 : ℝ) < R₀.L := zero_lt_one.trans_le hL1
  refine ⟨r, min (min a (1 / 256)) (min (Real.log (1 + r) / 3) (c / (R₀.L : ℝ) ^ 2)), hr, lt_min (lt_min ha (by norm_num))
    (lt_min (div_pos (Real.log_pos (by linarith only [hr0])) (by norm_num)) (by positivity)), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X F Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ O I hI hst hcl hγ hϱ hM Br hBr hQ a₀ a₁ hR hrI htA Z hZ
    q U A' h hm harg w hw
  have hγa : 𝔫.γ ≤ a := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ1 : 𝔫.γ ≤ 1 / 256 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγr : 𝔫.γ ≤ Real.log (1 + r) / 3 := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγc : 𝔫.γ * (R₀.L : ℝ) ^ 2 ≤ c := (le_div_iff₀ (by positivity)).1 (hγ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h0 := hR.pos₀
  have h1 := hR.pos₁
  have hBa : a₀ ≤ Br * a₀ := le_mul_of_one_le_left h0.le hBr
  have hs1 := (hR.le_gamma hBr).2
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
  -- the representative of the transform
  have hg : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs Z) a₀ a₁ a₀ (gaugePair 𝒢.S w q) (supportGauge U w) (adK 𝒢.S w A') := by
    have e : (𝒢.S.L : ℝ) = R₀.L := by exact_mod_cast hL
    have hLL : (R₀.L : ℝ) ≤ (R₀.L : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hL0.le hL1
    refine Hg 𝒢.S (𝒢.Q.withBr Br hBr) hL 𝒢.numbers.P_eq hP1 hP2 𝒢.step.lt_k h0.le h1 ?_ ?_ h w hw
    · rw [e]
      exact (mul_le_mul_of_nonneg_left (by linarith only [hs1, hBa, h1, h0] : a₀ ≤ 𝔫.γ) (by positivity)).trans ((mul_comm _ _).trans_le hγc)
    · rw [e]
      exact (mul_le_mul hLL (by linarith only [hs1, hBa, h1, h0] : a₁ ≤ 𝔫.γ) h1.le (by positivity)).trans ((mul_comm _ _).trans_le hγc)
  obtain ⟨K, ψ, p, h'⟩ := hR.exists_stepRep hBr hr hγr hg
  have h8 : 2 * a₁ ≤ Real.log (1 + r) := by linarith only [hs1, hBa, h1, h0, hγr]
  have hr1 : Real.exp (2 * a₁) - 1 ≤ r := by
    have h5 := (Real.exp_le_exp.2 h8).trans_eq (Real.exp_log (by linarith only [hr0]))
    linarith only [h5]
  refine mem_createdDom_of_movesOver hI hcl (AverageHolo.carrier_le_complexified G hGc hconn) hGc hBr hQ hR hrI hr htA hr1 (by linarith only [hs1, hBa, h1, h0, hγ1]) hZ h' (WilsonLoop.pairArgs_transform hcl Set.Subset.rfl harg hw) ?_ (hst.movesOver hI hw hm)
  intro δ hδ
  refine Hd 𝒢.S (𝒢.Q.withBr Br hBr) hL 𝒢.numbers.P_eq hP1 hP2 h'.rep ?_ ?_ δ hδ
  · linarith only [hs1, hγa, hBa, h1, h0]
  · linarith only [hs1, hγa, hBa, h1, h0]

end FluctStep

end WalkFamilies
end CoreLean

end
