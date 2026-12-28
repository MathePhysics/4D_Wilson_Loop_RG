/-
The families of old terms on the whole spaces (`prop:pairs-machinery` of BALABAN_CORE.tex, for the statements which concern the first family only).

* `OldFamily.IsFull`: the class of the pairs is the whole space, every pair is an argument, and the terms are invariant at every pair of the space; a
  family of regular terms is such a family (`RegularTerms.isFull`), and the restriction to smaller constants keeps the property (`OldFamily.IsFull.mono`).
* `BgArgs`: the pairs of a gauge field on the domains of the old terms are arguments of the classes, with the gauge field as the real part;
  `PairArgs`: the same for the restrictions of a pair with its real part to the domains in `Y`.
-/
module

public import CoreLean.RegularTermsMono
public import CoreLean.OldTerms

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
variable {S : SeqDom} {hG : G.LieInput}

/-- The old terms are given on the whole spaces. -/
structure OldFamily.IsFull {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) : Prop where
  set_eq : ∀ X, T.dom.set X = pairSpace₂ Q j X α₀ α₁
  arg : ∀ X p, p ∈ T.dom.arg X
  inv : T.IsInvariant

theorem RegularTerms.isFull {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) : T.toOldFamily.IsFull :=
  ⟨fun _ => rfl, fun _ _ => mem_univ _, T.isInvariant⟩

theorem OldFamily.IsInvariant.mono {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ α₀' α₁' E₀ κ : ℝ} {T : OldFamily Q j α₀ α₁ E₀ κ}
    (h : T.IsInvariant) (h0 : α₀' ≤ α₀) (h1 : α₁' ≤ α₁) : (T.mono h0 h1).IsInvariant :=
  fun X hX z hz q hq w hw => h X hX z hz q hq.1 w hw

theorem OldFamily.IsFull.mono {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ α₀' α₁' E₀ κ : ℝ} {T : OldFamily Q j α₀ α₁ E₀ κ}
    (h : T.IsFull) (h0 : α₀' ≤ α₀) (h1 : α₁' ≤ α₁) : (T.mono h0 h1).IsFull :=
  ⟨fun X => by
    show T.dom.set X ∩ pairSpace₂ Q j X α₀' α₁' = _
    rw [h.set_eq X]
    exact inter_eq_right.2 (pairSpace_mono h0 h1), h.arg, h.inv.mono h0 h1⟩

/-- The restrictions of a gauge field `U` to the domains of the old terms are arguments of the classes, with `U` as the real part. -/
def BgArgs {Q : PairSetting hG S} {n : ℕ} {α₀ α₁ E₀ κ : ℝ} (OD : OldTermData S n) (T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ)
    (U : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ j X z, (OldTerm.triple j X z).Mem OD → (currentPair S hG X U, restrictSupport S (fineSet S X) U) ∈ (T j).dom.arg X

/-- The restrictions of a pair `q` with the real part `U` to the domains `X ⊆ Y` of the old terms are arguments of the classes. -/
def PairArgs {Q : PairSetting hG S} {n : ℕ} {α₀ α₁ E₀ κ : ℝ} (OD : OldTermData S n) (T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ)
    (Y : Set (Tor (ellT S.L S.mT))) {Z : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S Z) (U : SupportedConfig S (fineSet S Z) N) : Prop :=
  ∀ j X z, (OldTerm.triple j X z).Mem OD → X ⊆ Y → (restrictPairTo S Z X q, restrictRealTo S Z X U) ∈ (T j).dom.arg X

theorem pairArgs_of_isFull {Q : PairSetting hG S} {n : ℕ} {α₀ α₁ E₀ κ : ℝ} (OD : OldTermData S n)
    {T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ} (hT : ∀ j, (T j).IsFull) (Y : Set (Tor (ellT S.L S.mT)))
    {Z : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S Z) (U : SupportedConfig S (fineSet S Z) N) : PairArgs OD T Y q U :=
  fun j X _ _ _ => (hT j).arg X _

theorem bgArgs_of_isFull {Q : PairSetting hG S} {n : ℕ} {α₀ α₁ E₀ κ : ℝ} (OD : OldTermData S n)
    {T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ} (hT : ∀ j, (T j).IsFull) (U : Config N (SequenceAverages.N0 S)) : BgArgs OD T U :=
  fun j X _ _ => (hT j).arg X _

end RetainedSmallField
end CoreLean

end
