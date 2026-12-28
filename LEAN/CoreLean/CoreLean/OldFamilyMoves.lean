/-
The terms of an old family at the configurations `e^{ia₀𝐀}U₁` over a gauge field `U₁` whose pair is an argument (`prop:pairs-machinery` of
BALABAN_CORE.tex, (i) and (ii)).

* `config_move_facts`: for a `𝔤^c`-valued form `𝐀` with the numbers of `eq:direct-field` at most `c₁₅min{α₀, α₁}`, the pair of `e^{ia₀𝐀}U₁` on `X` is in the
  class of the family, the term at it is the term at the moved pair, and it is holomorphic along the holomorphic families of forms.
* `currentPair_real`: the pair of a gauge field with values in `G` has values in `G` and `𝔤`.
-/
module

public import CoreLean.SS7c
public import CoreLean.DT4a
public import CoreLean.DT4c
public import CoreLean.LAIVReal

@[expose] public section

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete SpaceStability MovedPlaquette
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The pair of a gauge field with values in `G` is real. -/
theorem currentPair_real {G : GaugeGroup N} {S : SeqDom} (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.carrier) : (∀ b, (currentPair S hG X U).1 b ∈ G.carrier) ∧ ∀ b, (currentPair S hG X U).2 b ∈ G.lie :=
  ⟨fun _ => hU _ _, fun _ => current_mem_lie hG (a0 S) hU _ _⟩

/-- `e^{ia₀H}U` has values in `G` for a real form `H` and a gauge field `U`. -/
theorem expMul_mem_carrier' {G : GaugeGroup N} {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier)
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ μ x, H μ x ∈ G.lie) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    expMul (aC S) H U μ x ∈ G.carrier := by
  change expU ((Complex.I * aC S) • H μ x) * U μ x ∈ G.carrier
  rw [mul_smul]
  exact G.carrier.mul_mem (expU_mem_of_lie (G.smul_mem_lie (hH μ x) (a0 S))) (hU μ x)

/-- **The terms at the configurations `e^{ia₀𝐀}U₁`** (see the module documentation). -/
theorem config_move_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {U₁ : Config N (SequenceAverages.N0 S)}, (∀ μ x, U₁ μ x ∈ G.complexified) →
    ∀ {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}, T.dom.ArgRep X (currentPair S hG X U₁) U A' →
      (∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lieC) →
        FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (c₁₅ * min α₀ α₁) A →
        currentPair S hG X (expMul (aC S) A U₁) ∈ T.dom.set X ∧
          movedPair S hG (currentPair S hG X U₁) A 0 ∈ T.dom.set X ∧
          T.E X (currentPair S hG X (expMul (aC S) A U₁)) z = T.E X (movedPair S hG (currentPair S hG X U₁) A 0) z) ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {O : Set V}, IsOpen O →
        ∀ Af : V → Form1 N (SequenceAverages.N0 S), DifferentiableOn ℂ Af O →
        (∀ v ∈ O, (∀ μ x, Af v μ x ∈ G.lieC) ∧
          FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (c₁₅ * min α₀ α₁) (Af v)) →
        DifferentiableOn ℂ (fun v => T.E X (currentPair S hG X (expMul (aC S) (Af v) U₁)) z) O := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz U₁ hU₁ U A' hq
  obtain ⟨hB, hH, -⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz
  have hα₂ : 0 ≤ c₁₅ * min α₀ α₁ := mul_nonneg hc₁₅.le (le_min hα₀ hα₁)
  have hquad : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lieC) →
      FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (c₁₅ * min α₀ α₁) A →
      (currentPair S hG X U₁, A, (0 : Form0 N (SequenceAverages.N0 S))) ∈ shiftQuadsAt T.dom X U (c₁₅ * min α₀ α₁) := fun A hA hF =>
    ⟨A', hq, hA, fun _ => (G.lieCSubmodule hG).zero_mem, _, le_rfl, hF.sup, hF.grad, hF.holder, by rw [sup0On_zero, mul_zero]; exact hα₂,
      by rw [holder0On_zero, mul_zero]; exact hα₂⟩
  -- the moved pair and the pair of the moved configuration
  have hagree : ∀ A : Form1 N (SequenceAverages.N0 S),
      (currentPair S hG X (expMul (aC S) A U₁)).1 = (movedPair S hG (currentPair S hG X U₁) A 0).1 ∧
      ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 →
        (currentPair S hG X (expMul (aC S) A U₁)).2 b = (movedPair S hG (currentPair S hG X U₁) A 0).2 b := by
    intro A
    refine ⟨funext fun b => ?_, fun b hb => ?_⟩
    · obtain ⟨⟨μ, x⟩, hb⟩ := b
      show expU ((Complex.I * aC S) • A μ x) * U₁ μ x =
        expU (Complex.I • (((a0 S : ℝ) : ℂ) • A μ x)) * supportedConfigValue S (fineSet S X)
          (restrictSupport S (fineSet S X) U₁) μ x
      rw [configValue_on S _ hb, smul_smul]
      rfl
    · obtain ⟨⟨μ, x⟩, hb'⟩ := b
      exact (moved_second_current S hG U₁ A μ x hb).symm
  have hfacts : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lieC) →
      FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (c₁₅ * min α₀ α₁) A →
      currentPair S hG X (expMul (aC S) A U₁) ∈ T.dom.set X ∧ movedPair S hG (currentPair S hG X U₁) A 0 ∈ T.dom.set X ∧
        T.E X (currentPair S hG X (expMul (aC S) A U₁)) z = T.E X (movedPair S hG (currentPair S hG X U₁) A 0) z := fun A hA hF => by
    have h1 := (hB _ ⟨U, hquad A hA hF⟩).1
    have h2 := T.dom.interior_mem X _ h1 _ (pairSpace₂_of_interior S (T.dom.set_sub X h1) (hagree A).1 (hagree A).2
      fun b => current_mem (aC S) hG (expMul_mem (aC S) hG hU₁ hA) b.val.1 b.val.2) (hagree A).1 (hagree A).2
    exact ⟨h2, h1, T.interior_local X hX z hz _ h2 _ h1 (hagree A).1 (hagree A).2⟩
  refine ⟨hfacts, fun {V} _ _ _ {O} hO Af hAf hm => ?_⟩
  exact (hH hO (fun _ => currentPair S hG X U₁) Af (fun _ => 0) (differentiableOn_const _) hAf (differentiableOn_const _) U
    fun v hv => hquad _ (hm v hv).1 (hm v hv).2).congr fun v hv => (hfacts _ (hm v hv).1 (hm v hv).2).2.2

end RetainedSmallField
end CoreLean

end
