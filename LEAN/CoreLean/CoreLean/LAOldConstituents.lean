module

public import CoreLean.LAOldDiv
public import CoreLean.LAConsKinds

@[expose] public section

/-! # The constituents of the old terms as one family

`def:constituents` and the proof of `prop:localised-action`(i): "the difference of the old terms is the sum of `𝖪_𝔠` at
`q_b` and `𝓗_n` over all the constituents". The constituents are indexed by `ConsIdx`: a pair `(τ, □)` of a term and an
index of the partition (the first two kinds, for the terms treated directly) or a good cube `□` (the third kind); their
functions `consKf`, of a field `𝓗`, are `𝖪_𝔠(P𝓗)` with the projection `P` onto the `𝔤^c`-valued forms (`formProj`; for
the second kind `𝖪_𝔠` itself, which is holomorphic everywhere), formed at the background `U₀` and, for the cubes, with given
gauges `(𝔥_□, Θ_□)`. `consK12` are the pairs `(τ, □)` with `τ ∈ 𝒯` treated directly, `consK3` the good cubes of the
sets `𝒢_l`, `l ⩾ 2`, whose functions do not vanish identically. `old_div_cons`: at a `𝔤^c`-valued field the right side of
`old_terms_division_bg` is `Σ_{𝔠 ∈ consK12} + Σ_{𝔠 ∈ consK3}` of the functions (the other cubes contribute nothing,
`KCube_eq_zero`).
* `ConsIdx`, `consKf`, `consK12`, `consK3`, `old_div_cons`, `consKfP` (at a general pair), `consKf_eq_consKfP`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The indices of the constituents**: pairs of a term and an index of the partition, and good cubes. -/
abbrev ConsIdx (S : SeqDom) (n : ℕ) : Type :=
  (OldTerm S × GIdx S n) ⊕ (Σ m : Fin (n + 1), {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})

/-- **The functions of the constituents** (see the module documentation). -/
def consKf {S : SeqDom} {n : ℕ} (hG : G.LieInput) (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (U₀ : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    ConsIdx S n → Form1 N (SequenceAverages.N0 S) → ℂ
  | .inl (.triple j X z, i) => fun H => KDirect (n := n) hG (E j) z i (currentPair S hG X U₀) (formProj hG H)
  | .inl (.pair j z, i) => fun H => KAction (β j) (OD.φ j) j z i U₀ H
  | .inr ⟨m, k⟩ => fun H => KCube Q OD E β m k cZ (hc m k) (Θc m k) (formProj hG H)

open Classical in
/-- **The constituents of the first two kinds**: the pairs `(τ, □)` of the terms `τ ∈ T` treated directly. -/
def consK12 {S : SeqDom} {n : ℕ} (OD : OldTermData S n) (T : Finset (OldTerm S)) : Finset (ConsIdx S n) :=
  ((T.filter fun τ => ¬ TreatedByBox S OD τ) ×ˢ (Finset.univ : Finset (GIdx S n))).map Function.Embedding.inl

open Classical in
/-- **The constituents of the third kind**: the good cubes of `𝒢_l`, `l ⩾ 2`, whose functions do not vanish. -/
def consK3 (S : SeqDom) (n : ℕ) : Finset (ConsIdx S n) :=
  (Finset.univ.filter fun x : (Σ m : Fin (n + 1), {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) =>
    1 ≤ (x.1 : ℕ) ∧ ∃ y, zetaSite (S := S) (n := n) (some ⟨x.1, x.2⟩) y ≠ 0).map Function.Embedding.inr

open Classical in
/-- **The right side of `old_terms_division_bg` as the sum over the constituents** (see the module documentation). -/
theorem old_div_cons {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hL : 15 ≤ S.L) (hG : G.LieInput) (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (U₀ : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (T : Finset (OldTerm S)) (H : Form1 N (SequenceAverages.N0 S)) (hH : ∀ μ x, H μ x ∈ G.lieC) :
    ∑ τ ∈ T, (if TreatedByBox S OD τ then 0 else directSum hG OD E β U₀ H τ) +
        ∑ m : Fin (n + 1), ∑ k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k},
          KCube Q OD E β m k cZ (hc m k) (Θc m k) H =
      ∑ i ∈ consK12 OD T, consKf hG Q OD E β cZ U₀ hc Θc i H +
        ∑ i ∈ consK3 S n, consKf hG Q OD E β cZ U₀ hc Θc i H := by
  have hP : formProj hG H = H := formProj_of_mem hG hH
  congr 1
  · unfold consK12
    rw [Finset.sum_map, Finset.sum_product, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hb : TreatedByBox S OD τ
    · rw [if_pos hb, if_neg (not_not.2 hb)]
    · rw [if_neg hb, if_pos hb]
      rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
      · show ∑ i : GIdx S n, KDirect (n := n) hG (E j) z i (currentPair S hG X U₀) H =
          ∑ i : GIdx S n, KDirect (n := n) hG (E j) z i (currentPair S hG X U₀) (formProj hG H)
        rw [hP]
      · rfl
  · unfold consK3
    rw [Finset.sum_map, ← Fintype.sum_sigma (fun x : (Σ m : Fin (n + 1), {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) =>
      KCube Q OD E β x.1 x.2 cZ (hc x.1 x.2) (Θc x.1 x.2) H),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : (Σ m : Fin (n + 1), {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) =>
          1 ≤ (x.1 : ℕ) ∧ ∃ y, zetaSite (S := S) (n := n) (some ⟨x.1, x.2⟩) y ≠ 0)]
    have hz : ∑ x ∈ Finset.univ.filter (fun x : (Σ m : Fin (n + 1), {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) =>
        ¬ (1 ≤ (x.1 : ℕ) ∧ ∃ y, zetaSite (S := S) (n := n) (some ⟨x.1, x.2⟩) y ≠ 0)),
        KCube Q OD E β x.1 x.2 cZ (hc x.1 x.2) (Θc x.1 x.2) H = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := (Finset.mem_filter.1 hx).2
      refine KCube_eq_zero hn hR hΩ hL Q OD E β x.1 x.2 cZ _ _ ?_ H
      by_cases hm : (x.1 : ℕ) = 0
      · exact Or.inl hm
      · refine Or.inr fun y => ?_
        by_contra hy
        exact hx' ⟨by omega, y, hy⟩
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    show _ = KCube Q OD E β x.1 x.2 cZ (hc x.1 x.2) (Θc x.1 x.2) (formProj hG H)
    rw [hP]

/-- **The functions of the constituents at a pair**: as `consKf`, with the restrictions `qX X` of the pair to the domains
`X` (first kind), the configuration `Uc` of the pair (second kind), and the gauges `(𝔥_□, Θ_□)` of the cubes at the
pair (third kind). -/
def consKfP {S : SeqDom} {n : ℕ} (hG : G.LieInput) (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (qX : ∀ X : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S X) (Uc : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    ConsIdx S n → Form1 N (SequenceAverages.N0 S) → ℂ
  | .inl (.triple j X z, i) => fun H => KDirect (n := n) hG (E j) z i (qX X) (formProj hG H)
  | .inl (.pair j z, i) => fun H => KAction (β j) (OD.φ j) j z i Uc H
  | .inr ⟨m, k⟩ => fun H => KCube Q OD E β m k cZ (hc m k) (Θc m k) (formProj hG H)

/-- **At the background the functions at the pair are those of `consKf`.** -/
theorem consKf_eq_consKfP {S : SeqDom} {n : ℕ} (hG : G.LieInput) (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (U₀ : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    consKf hG Q OD E β cZ U₀ hc Θc = consKfP hG Q OD E β cZ (fun X => currentPair S hG X U₀) U₀ hc Θc := by
  funext i
  rcases i with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | ⟨m, k⟩ <;> rfl

end RetainedSmallField
end CoreLean
