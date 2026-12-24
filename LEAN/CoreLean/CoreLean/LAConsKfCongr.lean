module

public import CoreLean.LAOldConstituents
public import CoreLean.LAKActionU

@[expose] public section

/-! # The functions of the constituents at two pairs with one restriction to `Y`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the third term of `eq:potential-pair` is formed with the
functions `𝖪_𝔠` of the constituents of the first two kinds at the pair, and these depend on the restriction of the pair to
`Y` only when their centres lie in `Y`. The restriction of a pair to `X ⊂ Y ⊂ Z` is the restriction of its restriction to
`Y` (`restrictPairTo_trans`): two pairs with one restriction to `Y` have one restriction to `X`, so the functions of the
first kind (`KDirect` at the restriction to `X`) agree; those of the second kind read the configuration at the bonds
starting in `X'` (`KAction_congr_U`); those of the cubes do not read the pair (`consKfP_congr`).
* `restrictPairTo_trans`, `consKfP_congr`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The restriction to `X ⊂ Y` of a pair on `Z ⊃ Y` is that of its restriction to `Y`.** -/
theorem restrictPairTo_trans {S : SeqDom} {X Y Z : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    (q : PairOn (N := N) S Z) : restrictPairTo S Z X q = restrictPairTo S Y X (restrictPairTo S Z Y q) := by
  have hb : ∀ b : XBonds S X, b.val ∈ supportBondSet S (fineSet S Y) := fun b => bond_mem_of_subset (S := S) hXY b
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · show supportedConfigValue S (fineSet S Z) q.1 b.val.1 b.val.2 =
      supportedConfigValue S (fineSet S Y) (restrictSupport S (fineSet S Y)
        (supportedConfigValue S (fineSet S Z) q.1)) b.val.1 b.val.2
    unfold supportedConfigValue
    rw [dif_pos (hb b)]
    rfl
  · show formValue S Z q.2 b.val.1 b.val.2 =
      formValue S Y (restrictForm S Y (formValue S Z q.2)) b.val.1 b.val.2
    unfold formValue
    simp only [dif_pos (hb b)]
    rfl

/-- **The functions of the constituents at two pairs** (see the module documentation). -/
theorem consKfP_congr {S : SeqDom} {n : ℕ} (hG : G.LieInput) (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (qX qX' : ∀ X : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S X) (Uc Uc' : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (i : ConsIdx S n)
    (hX : ∀ j X z ii, i = .inl (.triple j X z, ii) → qX' X = qX X)
    (hU : ∀ j z ii, i = .inl (.pair j z, ii) → ∀ μ y, y ∈ DirectAction.cubeX S.L j z → Uc' μ y = Uc μ y) :
    consKfP hG Q OD E β cZ qX' Uc' hc Θc i = consKfP hG Q OD E β cZ qX Uc hc Θc i := by
  rcases i with ⟨⟨j, X, z⟩ | ⟨j, z⟩, ii⟩ | ⟨m, k⟩
  · funext H
    show KDirect (n := n) hG (E j) z ii (qX' X) (formProj hG H) = KDirect (n := n) hG (E j) z ii (qX X) (formProj hG H)
    rw [hX j X z ii rfl]
  · funext H
    exact KAction_congr_U (β j) (OD.φ j) j z ii (hU j z ii rfl) H
  · rfl

end RetainedSmallField
end CoreLean
