module

public import CoreLean.LATermMap

@[expose] public section

/-! # The constituents `𝖪_□` of corresponding cubes: the sum over the old terms

BALABAN_CORE.tex, `eq:cube-constituent` and the proof of `prop:localised-action`(ii): `𝖪_□ = Σ_τ w_τ𝖼^{Z_τ}_τ` over the
terms of `𝒯` treated by their boxes, of a scale at most `k`, at whose box `ζ_□` does not vanish at some site
(`KCond`). The sums of corresponding cubes agree when a map of the terms is a bijection of the contributing terms and
the summands of corresponding terms agree (`KCube_transport`: `finsum_mem_eq_of_bijOn`). The summand of a contributing
term is `w_τ𝖼^{Z_τ}_τ` (`cubeTermSummand_of`), and the weights of a term and of its image (`termMap`) agree for equal
numbers `β` (`termWeight_termMap`).
* `KCond`, `cubeTermSummand_of`, `cubeTermSummand_of_not`, `KCube_transport`, `termWeight_termMap`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes

variable {N : ℕ} [NeZero N] {Gg : GaugeGroup N} {S : SeqDom} {n : ℕ}

/-- **The contributing terms of `𝖪_□`**: in `𝒯`, treated by their boxes, of a scale at most `k`, and with `ζ_□ ≠ 0` at a
site of the box. -/
abbrev KCond (OD : OldTermData S n) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (τ : OldTerm S) : Prop :=
  τ.Mem OD ∧ TreatedByBox S OD τ ∧ τ.scale ≤ S.k ∧
    ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ box S n τ ∧ zetaSite (some ⟨m, k⟩) x ≠ 0

/-- **The summand of a contributing term.** -/
lemma cubeTermSummand_of {hG : Gg.LieInput} (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) {τ : OldTerm S} (hτ : KCond OD m k τ) :
    cubeTermSummand Q OD E β m k cZ h Θ H τ =
      termWeight β τ * boxInt Q (box S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h
        (cubeAp S m k.1 Θ H) (cubeFieldA S Θ (zetaSite (some ⟨m, k⟩)) H) := by
  unfold cubeTermSummand
  rw [dif_pos hτ]

/-- **The summand of a term which does not contribute vanishes.** -/
lemma cubeTermSummand_of_not {hG : Gg.LieInput} (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) {τ : OldTerm S} (hτ : ¬ KCond OD m k τ) :
    cubeTermSummand Q OD E β m k cZ h Θ H τ = 0 := by
  unfold cubeTermSummand
  rw [dif_neg hτ]

/-- **The constituents `𝖪_□` of corresponding cubes agree** when a map of the terms is a bijection of the contributing
terms and the summands of corresponding terms agree (see the module documentation). -/
theorem KCube_transport {hG : Gg.LieInput} {S' : SeqDom} (Q : PairSetting hG S) (Q' : PairSetting hG S')
    (OD : OldTermData S n) (OD' : OldTermData S' n) (E : ℕ → TermFamily (N := N) S)
    (E' : ℕ → TermFamily (N := N) S') (β β' : ℕ → ℝ) (m : Fin (n + 1))
    (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) (k' : {k : Fin 4 → Fin (stepQ S' m) // IsGood S' m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm S') (hj : τ.scale ≤ S'.k), ZoneChart S' Q' (box S' n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) (h' : Form1 N (SequenceAverages.N0 S'))
    (Θ' : Site (SequenceAverages.N0 S') → (Matrix (Fin N) (Fin N) ℂ)ˣ) (H' : Form1 N (SequenceAverages.N0 S'))
    (φ : OldTerm S → OldTerm S')
    (hfwd : ∀ τ, KCond OD m k τ → KCond OD' m k' (φ τ))
    (hinj : ∀ τ₁ τ₂, KCond OD m k τ₁ → KCond OD m k τ₂ → φ τ₁ = φ τ₂ → τ₁ = τ₂)
    (hsurj : ∀ τ', KCond OD' m k' τ' → ∃ τ, KCond OD m k τ ∧ φ τ = τ')
    (hval : ∀ τ, KCond OD m k τ →
      cubeTermSummand Q' OD' E' β' m k' cZ' h' Θ' H' (φ τ) = cubeTermSummand Q OD E β m k cZ h Θ H τ) :
    KCube Q' OD' E' β' m k' cZ' h' Θ' H' = KCube Q OD E β m k cZ h Θ H := by
  rw [KCube_eq_finsum, KCube_eq_finsum]
  have hs : Function.support (cubeTermSummand Q OD E β m k cZ h Θ H) ⊆ {τ | KCond OD m k τ} :=
    fun τ hτ => by
      by_contra hc
      exact hτ (cubeTermSummand_of_not Q OD E β m k cZ h Θ H hc)
  have hs' : Function.support (cubeTermSummand Q' OD' E' β' m k' cZ' h' Θ' H') ⊆ {τ | KCond OD' m k' τ} :=
    fun τ hτ => by
      by_contra hc
      exact hτ (cubeTermSummand_of_not Q' OD' E' β' m k' cZ' h' Θ' H' hc)
  have e1 : (∑ᶠ τ, cubeTermSummand Q OD E β m k cZ h Θ H τ) =
      ∑ᶠ τ ∈ {τ | KCond OD m k τ}, cubeTermSummand Q OD E β m k cZ h Θ H τ := by
    rw [finsum_mem_def, Set.indicator_eq_self.2 hs]
  have e2 : (∑ᶠ τ, cubeTermSummand Q' OD' E' β' m k' cZ' h' Θ' H' τ) =
      ∑ᶠ τ ∈ {τ | KCond OD' m k' τ}, cubeTermSummand Q' OD' E' β' m k' cZ' h' Θ' H' τ := by
    rw [finsum_mem_def, Set.indicator_eq_self.2 hs']
  rw [e1, e2]
  symm
  exact finsum_mem_eq_of_bijOn φ ⟨fun τ hτ => hfwd τ hτ, fun a ha b hb e => hinj a b ha hb e,
    fun τ' hτ' => by obtain ⟨τ, hτ, e⟩ := hsurj τ' hτ'; exact ⟨τ, hτ, e⟩⟩ fun τ hτ => (hval τ hτ).symm

end RetainedSmallField

namespace GridMaps
namespace WGrid

open RetainedSmallField

/-- **The weights of a term and of its image agree** for equal numbers `β`. -/
lemma termWeight_termMap (G : WGrid) {β β' : ℕ → ℝ} (hβ : ∀ j, β' j = β j) (τ : OldTerm G.S) :
    termWeight β' (G.termMap τ) = termWeight β τ := by
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · rfl
  · show -(β' j : ℂ) = -(β j : ℂ)
    rw [hβ]

end WGrid
end GridMaps
end CoreLean
