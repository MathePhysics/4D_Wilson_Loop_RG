module

public import CoreLean.LAKActionSum
public import CoreLean.LAKDirectFull
public import CoreLean.LABoxTermBg
public import CoreLean.LAOldSum

@[expose] public section

/-! # The difference of the old terms at the background as the sum of the constituents

BALABAN_CORE.tex, proof of `prop:localised-action`(i): "Let `τ ∈ 𝒯`. If `τ = (j, X, z)` is treated directly, the last
statement of Corollary `cor:direct-terms` […] gives `𝐄_τ(U_n) − 𝐄_τ(U_{n+1}) = Σ_□𝖪_{(τ,□)}` at `𝓗_n` […]. If `τ = (j, z)` is
treated directly, Lemma `lem:direct-division` […] gives the same identity with the constituents of the second kind. If `τ`
is treated by its box, […]. Summing over `τ`, and exchanging the finite sums, we find that the difference of the old terms
is the sum of `𝖪_𝔠` at `q_b` and `𝓗_n` over all the constituents".

* `directSum`: `Σ_□𝖪_{(τ,□)}` over the indices of the partition, for a term treated directly (first and second kind).
* `old_terms_division_bg`: `Σ_{τ ∈ 𝒯}(𝐄_τ(U_n) − 𝐄_τ(U_{n+1})) = Σ_{τ ∈ 𝒯, direct} Σ_□𝖪_{(τ,□)} + Σ_□𝖪_□`, from
  `old_terms_sum_split`, `box_term_identity_triple`/`_pair` for the terms treated by their boxes, `KAction_division` for the
  action terms treated directly, and the identity of the terms `(j, X, z)` treated directly (`KDirect_division`, whose
  hypotheses at the background are verified separately) as a hypothesis. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

open RetainedUnit (oldSeq critical_oldSeq)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

/-- **`Σ_□𝖪_{(τ,□)}` for a term treated directly**: the constituents of the first kind of `(j, X, z)` at the current pair
of `U` on `X`, and those of the second kind of `(j, z)` at `U`. -/
def directSum (hG : G.LieInput) {n : ℕ} (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (U : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) : OldTerm S → ℂ
  | .triple j X z => ∑ i : GIdx S n, KDirect (n := n) hG (E j) z i (currentPair S hG X U) H
  | .pair j z => ∑ i : GIdx S n, KAction (β j) (OD.φ j) j z i U H

open Classical in
/-- **The difference of the old terms at the background** (see the module documentation). -/
theorem old_terms_division_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cg ρ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cg ∧ 0 < ρ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
      (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM), 10 * S.L ^ S.mM < S.L ^ S.mT →
      Q.βd ≤ Q.P.βb → 6 ≤ S.L ^ S.mM → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k), 27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L →
      4 * (S.L ^ n + 2) < SequenceAverages.N0 S →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (OD : OldTermData S n) (U₀ U₁ : Config N (SequenceAverages.N0 S)),
      RegularOn S hG W U₀ Q.P.aV0 → CriticalField S hG U₀ →
      RegularOn (oldSeq S n) hG W U₁ Q.P.aV0 → CriticalField (oldSeq S n) hG U₁ →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, u x ∈ G.carrier) → (∀ μ x, H μ x ∈ G.lie) → U₁ = (expMul (aC S) H U₀).gauge u →
    ∀ (αb C₁₇ η : ℝ), 0 < αb → 0 ≤ C₁₇ → 0 < η →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1 →
    ∀ (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        CubeChart Q m (Nat.lt_of_lt_of_le m.2 hn) k.1)
      (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        CubeGauge Q m (Nat.lt_of_lt_of_le m.2 hn) k.1 αb αb (baseSite S m k.1)),
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), 1 ≤ (m : ℕ) →
        BgCube Q U₀ αb C₁₇ m (Nat.lt_of_lt_of_le m.2 hn) k.1 (cc m k) (gg m k)) →
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), 1 ≤ (m : ℕ) →
        FieldBounds S (cube4 S m k.1) m U₀ Q.βd η H) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ) (E : ℕ → TermFamily (N := N) S), (∀ j, E j = (T j).E) →
    ∀ (β : ℕ → ℝ) (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj),
      Cg * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) < ρ * min α₀ α₁ →
      (∀ j X z, (OldTerm.triple j X z).Mem OD → ¬ TreatedByBox S OD (.triple j X z) →
        OldTerm.value hG OD E β (.triple j X z) U₁ - OldTerm.value hG OD E β (.triple j X z) U₀ =
          directSum hG OD E β U₀ H (.triple j X z)) →
      ∑ τ ∈ (oldTerms_finite (Nat.le_of_succ_le hn) OD).toFinset,
          (OldTerm.value hG OD E β τ U₁ - OldTerm.value hG OD E β τ U₀) =
        ∑ τ ∈ (oldTerms_finite (Nat.le_of_succ_le hn) OD).toFinset,
            (if TreatedByBox S OD τ then 0 else directSum hG OD E β U₀ H τ) +
          ∑ m : Fin (n + 1), ∑ k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k},
            KCube Q OD E β m k cZ
              ((gg m k).h (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
                (restrictForm S (cube0 S m k.1) (current (aC S) hG U₀)))
                (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) 0)
              (cubeTheta (gg m k) (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
                (restrictForm S (cube0 S m k.1) (current (aC S) hG U₀)))
                (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) 0)
              H := by
  classical
  obtain ⟨c₀₁, a₁, Cg₁, ρ₁, hc₀₁, ha₁, hCg₁, hρ₁, hT⟩ := box_term_identity_triple G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, Cg₂, ρ₂, hc₀₂, ha₂, hCg₂, hρ₂, hP⟩ := box_term_identity_pair G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨min c₀₁ c₀₂, min a₁ a₂, max Cg₁ Cg₂, min ρ₁ ρ₂, lt_min hc₀₁ hc₀₂, lt_min ha₁ ha₂,
    lt_max_of_lt_left hCg₁, lt_min hρ₁ hρ₂, ?_⟩
  intro S Q hSL hSame hϱ hM h10 hβd hM6 hRMS n hn hR hΩ hL hN4 W hcolW OD U₀ U₁ hreg₀ hcrit₀ hreg₁ hcrit₁ H u hu hHr hU₁
    αb C₁₇ η hαb hC₁₇ hη hsm h16 cc gg hBg hF α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T E hET β cZ hsmall hdirT
  have hηγ : 0 ≤ η + C₁₇ * (S.L : ℝ) ^ S.mM * αb := by have := S.Lpos; positivity
  have hmα : 0 ≤ min α₀ α₁ := (lt_min hα₀ hα₁).le
  have hs₁ : Cg₁ * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) < ρ₁ * min α₀ α₁ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hηγ)
      (hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hmα))
  have hs₂ : Cg₂ * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) < ρ₂ * min α₀ α₁ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hηγ)
      (hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hmα))
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  -- the cubes as one index type
  set ι := Σ m : Fin (n + 1), {k : Fin 4 → Fin (stepQ S m) // IsGood S m k} with hιdef
  set s : ι → OldTerm S → ℂ := fun p τ => cubeTermSummand Q OD E β p.1 p.2 cZ
    ((gg p.1 p.2).h (cubeMkPair p.1 p.2.1 0 (restrictSupport S (fineSet S (cube0 S p.1 p.2.1)) U₀)
      (restrictForm S (cube0 S p.1 p.2.1) (current (aC S) hG U₀)))
      (restrictSupport S (fineSet S (cube0 S p.1 p.2.1)) U₀) 0)
    (cubeTheta (gg p.1 p.2) (cubeMkPair p.1 p.2.1 0 (restrictSupport S (fineSet S (cube0 S p.1 p.2.1)) U₀)
      (restrictForm S (cube0 S p.1 p.2.1) (current (aC S) hG U₀)))
      (restrictSupport S (fineSet S (cube0 S p.1 p.2.1)) U₀) 0) H τ with hsdef
  have hs : ∀ p τ, s p τ ≠ 0 → τ ∈ (oldTerms_finite hnk OD).toFinset ∧ TreatedByBox S OD τ := fun p τ h => by
    simp only [hsdef, cubeTermSummand] at h
    split_ifs at h with hc
    · exact ⟨(Set.Finite.mem_toFinset _).2 hc.1, hc.2.1⟩
    · exact absurd rfl h
  have key := old_terms_sum_split (oldTerms_finite hnk OD).toFinset (TreatedByBox S OD)
    (fun τ => OldTerm.value hG OD E β τ U₁ - OldTerm.value hG OD E β τ U₀) (directSum hG OD E β U₀ H) s hs
    (fun τ hτm hnb => by
      have hτ : τ.Mem OD := (Set.Finite.mem_toFinset _).1 hτm
      cases τ with
      | triple j X z => exact hdirT j X z hτ hnb
      | pair j z =>
        have hζ : ∀ y, ∑ i : GIdx S n, zetaSite i y = 1 := fun y => (scale_partition_i (S := S) hnk (S.ef y)).2.2
        have h := KAction_division (n := n) (β j) (OD.φ j) j z U₀ H hζ ⟨u, hU₁⟩
        show -(β j : ℂ) * actionW (fun x => OD.φ j x * hBase S.L j z x) U₁ -
          -(β j : ℂ) * actionW (fun x => OD.φ j x * hBase S.L j z x) U₀ =
            ∑ i : GIdx S n, KAction (β j) (OD.φ j) j z i U₀ H
        rw [h]; ring)
    (fun τ hτm hb => by
      have hτ : τ.Mem OD := (Set.Finite.mem_toFinset _).1 hτm
      rw [Fintype.sum_sigma]
      cases τ with
      | triple j X z =>
        exact hT S Q hSL hSame hϱ hM h10 hβd hM6 hRMS hn hR hΩ hL hN4 hcolW OD U₀ U₁ hreg₀ hcrit₀ hreg₁ hcrit₁ H u hu hHr
          hU₁ αb C₁₇ η hαb hC₁₇ hη (hsm.trans (min_le_left _ _)) h16 cc gg hBg hF hα₀ hα₁
          (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T E hET β cZ hs₁ j X z hτ hb
      | pair j z =>
        exact hP S Q hSL hSame hϱ hM h10 hβd hM6 hRMS hn hR hΩ hL hN4 hcolW OD U₀ U₁ hreg₀ hcrit₀ hreg₁ hcrit₁ H u hu hHr
          hU₁ αb C₁₇ η hαb hC₁₇ hη (hsm.trans (min_le_right _ _)) h16 cc gg hBg hF hα₀ hα₁
          (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) E β cZ hs₂ j z hτ hb)
  rw [key, Fintype.sum_sigma]
  rfl

end RetainedSmallField
end CoreLean
