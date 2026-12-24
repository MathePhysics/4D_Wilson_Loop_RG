module

public import CoreLean.LAOldConstituents
public import CoreLean.LAKActionU

@[expose] public section

/-! # The functions of the constituents at the restriction of the background

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the background: "let the restriction of the background to `Z`,
with the real part `U_{n+1}` and the form `A' = 0`, be a representative of the space. The quadruples `q₁` and `q_b` on
`Y` have the same pair, so that the first three terms of `eq:potential-pair` are those of `eq:potential-background`."
For the third term: the functions `𝖪_𝔠` of the constituents of the first two kinds at the pair `(U|_Z, J(U)|_Z)` are
those at the background `U` (`consKf`). The restriction of this pair to the domain `X ⊂ Z` of an old term is the pair
of `U` on `X` (`restrictPairTo_currentPair`), and the configuration of the pair is `U` on the bonds of `Z`, so that a
function of the second kind, which reads the configuration on the bonds starting in `X'`, agrees when these bonds lie in
`Z` (`consKfP_bg`).
* `restrictPairTo_currentPair`, `consKfP_bg`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The restriction to `X ⊂ Z` of the pair of `U` on `Z` is the pair of `U` on `X`.** -/
theorem restrictPairTo_currentPair {S : SeqDom} (hG : G.LieInput) {X Z : Set (Tor (ellT S.L S.mT))} (hXZ : X ⊆ Z)
    (U : Config N (SequenceAverages.N0 S)) :
    restrictPairTo S Z X (currentPair S hG Z U) = currentPair S hG X U := by
  have hb : ∀ b : XBonds S X, b.val ∈ supportBondSet S (fineSet S Z) := fun b => bond_mem_of_subset (S := S) hXZ b
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · show supportedConfigValue S (fineSet S Z) (restrictSupport S (fineSet S Z) U) b.val.1 b.val.2 = U b.val.1 b.val.2
    unfold supportedConfigValue
    rw [dif_pos (hb b)]
    rfl
  · show formValue S Z (restrictForm S Z (current (aC S) hG U)) b.val.1 b.val.2 = current (aC S) hG U b.val.1 b.val.2
    unfold formValue
    simp only [dif_pos (hb b)]
    rfl

/-- **The functions of the constituents of the first two kinds at the restriction of the background** (see the module
documentation). -/
theorem consKfP_bg {S : SeqDom} {n : ℕ} (hG : G.LieInput) (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    {Z : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (hc hc' : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      Form1 N (SequenceAverages.N0 S))
    (Θc Θc' : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (i : ConsIdx S n)
    (hnc : ∀ m kk, i ≠ .inr ⟨m, kk⟩)
    (hX : ∀ j X z ii, i = .inl (.triple j X z, ii) → X ⊆ Z)
    (hU : ∀ j z ii, i = .inl (.pair j z, ii) → ∀ μ y, y ∈ DirectAction.cubeX S.L j z → y ∈ bondsOf (fineSet S Z) μ) :
    consKfP hG Q OD E β cZ (fun X => restrictPairTo S Z X (currentPair S hG Z U)) (pairConfig S (currentPair S hG Z U))
      hc Θc i = consKf hG Q OD E β cZ U hc' Θc' i := by
  rcases i with ⟨⟨j, X, z⟩ | ⟨j, z⟩, ii⟩ | ⟨m, kk⟩
  · funext H
    show KDirect (n := n) hG (E j) z ii (restrictPairTo S Z X (currentPair S hG Z U)) (formProj hG H) =
      KDirect (n := n) hG (E j) z ii (currentPair S hG X U) (formProj hG H)
    rw [restrictPairTo_currentPair hG (hX j X z ii rfl) U]
  · funext H
    refine KAction_congr_U (β j) (OD.φ j) j z ii (fun μ y hy => ?_) H
    exact support_config_value_on S (fineSet S Z) U μ y (hU j z ii rfl μ y hy)
  · exact absurd rfl (hnc m kk)

end RetainedSmallField
end CoreLean
