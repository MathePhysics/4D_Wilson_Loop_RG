module

public import CoreLean.LAOldConstituents
public import CoreLean.LADirectBgHolo

@[expose] public section

/-! # The constituents of the first kind at the background: `eq:constituent-direct`

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds": for a term
`τ = (j, X, z)` treated directly and an index `□` of the partition, the function of the constituent `(τ, □)` at a field
`𝓗` with the bounds `eq:direct-field` of a size `0 < η ⩽ c₁₅min{α₀, α₁}/3` with respect to the background is at most
`3(1 + 3c_ζ)(E₀/(c₁₅min{α₀, α₁}))·η·e^{−κd_j(X)}` (`eq:constituent-direct`).

`triple_bound_bg`: the second and third statements of `direct_term_bg` (the holomorphy at the fields of a size
`η < c₁₅min{α₀, α₁}/3` with the continuity in a parameter of the terms, `prop:localised-action`(iv), and the bound), read for the function `consKf` of the constituent, with the field of the step
there taken to be `0` (neither refers to it); `fieldBounds_zero`: the field `0` has the bounds
`eq:direct-field` of every size `η ⩾ 0`.
* `fieldBounds_zero`, `triple_bound_bg`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **The field `0` has the bounds `eq:direct-field` of every size `η ⩾ 0`.** -/
theorem fieldBounds_zero (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (U : Config N (SequenceAverages.N0 S))
    (βd : ℝ) {η : ℝ} (hη : 0 ≤ η) : FieldBounds S X j U βd η 0 := by
  have hD : ∀ q : Fin 4 × Fin 4, gradU (aC S) U (0 : Form1 N (SequenceAverages.N0 S)) q = 0 := by
    intro q; funext x
    simp [gradU, Dfw, Ad]
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  refine ⟨?_, ?_, ?_⟩
  · have h0 : sup1On S X (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun a _ => by simp
    exact (mul_nonpos_of_nonneg_of_nonpos hsp.le h0).trans hη
  · have h0 : supGradOn S X U (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun a _ => by simp [hD]
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hsp.le 2) h0).trans hη
  · have h0 : holderGradOn S X j U βd (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
      (holderNormOn_le_iff le_rfl).2 fun i x x' γ _ _ _ _ => by simp [hD, Ad]
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hsp.le 2) h0).trans hη

open Classical in
/-- **`eq:constituent-direct` at the background** (see the module documentation). -/
theorem triple_bound_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ B₂ cbt a₆ c₁₅ cζ : ℝ, 0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < cbt ∧ 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cζ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.Good → 2 * S.L ≤ S.R * S.L ^ S.mM → 0 ≤ Q.βd →
      m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM → 27 ≤ S.R → S.L ^ 2 ≤ S.L ^ S.mM →
    ∀ {n : ℕ}, n + 1 ≤ S.k → S.Ω (n + 2) = ∅ → 4 * (S.L ^ n + 2) < SequenceAverages.N0 S →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportNear S W →
    ∀ (OD : OldTermData S n) (U₀ : Config N (SequenceAverages.N0 S)),
      RegularOn S hG W U₀ Q.P.aV0 → CriticalField S hG U₀ →
    ∀ αb : ℝ, 0 < αb → RegularOn S hG W U₀ αb →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * αb ≤ c₅ →
      max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ cbt → (S.L : ℝ) ^ 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ cbt →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb))) ≤ cbt →
      Q.P.C_d' * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb)) ≤ Q.P.aV1' →
      2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ Q.P.aV1 →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → 0 ≤ E₀ →
      max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ α₀ / 2 →
    ∀ (T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ) (E : ℕ → TermFamily (N := N) S), (∀ j, E j = (T j).E) →
    ∀ (β : ℕ → ℝ) (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
      (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (z : Tor (ellT S.L S.mT)), (OldTerm.triple j X z).Mem OD →
      (currentPair S hG X U₀, restrictSupport S (fineSet S X) U₀) ∈ (T j).dom.arg X →
    (∀ (i : GIdx S n) (H₀ : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 ≤ η → η < c₁₅ * min α₀ α₁ / 3 →
      (∀ μ x, H₀ μ x ∈ G.lieC) → FieldBounds S X j U₀ Q.βd η H₀ →
      AnalyticAt ℂ (consKf hG Q OD E β cZ U₀ hc Θc (Sum.inl (OldTerm.triple j X z, i))) H₀ ∧
      ParamCont (fun j => (T j).dom) E₀ κ (fun E' β' => consKf hG Q OD E' β' cZ U₀ hc Θc (Sum.inl (OldTerm.triple j X z, i))) H₀) ∧
    ∀ (i : GIdx S n) (H₀ : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → η ≤ c₁₅ * min α₀ α₁ / 3 →
      (∀ μ x, H₀ μ x ∈ G.lieC) → FieldBounds S X j U₀ Q.βd η H₀ →
      ‖consKf hG Q OD E β cZ U₀ hc Θc (Sum.inl (OldTerm.triple j X z, i)) H₀‖ ≤
        3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * η * Real.exp (-(κ * linearSize S j X)) := by
  obtain ⟨c₅, B₂, cbt, a₆, c₁₅, cζ, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ, hDB⟩ :=
    direct_term_bg G hG hGc hconn R₀ P₀ hP₀ hSize hBox
  refine ⟨c₅, B₂, cbt, a₆, c₁₅, cζ, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ, ?_⟩
  intro S Q hSL hSame hϱ hMQ hPg hRMS hβd0 hm₁ hRM₁ hRS hML n hn hΩ hN4 W hWn OD U₀ hreg₀ hcrit₀ αb hαb hregα h20 hαc
    hαLc hαBc hadmB haV1 α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE₀ hαbα T E hET β cZ hc Θc j X z hmem harg
  -- the scale of the term is at most `n`, so the torus is large enough at scale `j`
  have hjn : j ≤ n := hmem.2.1
  have hNj : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S := by
    have : S.L ^ j ≤ S.L ^ n := Nat.pow_le_pow_right S.Lpos hjn
    omega
  have hm : 0 < c₁₅ * min α₀ α₁ := mul_pos hc₁₅ (lt_min hα₀ hα₁)
  have hm3 : 0 < c₁₅ * min α₀ α₁ / 3 := by positivity
  -- `direct_term_bg` with the field of the step `0` and the trivial gauge transformation
  have hDB' := hDB S Q hSL hSame hϱ hMQ hPg hRMS hβd0 hm₁ hRM₁ hRS hML hn hΩ hWn OD U₀
    ((expMul (aC S) 0 U₀).gauge (fun _ => 1)) hreg₀ hcrit₀ αb hαb hregα h20 hαc hαLc hαBc hadmB haV1 0 (fun _ => 1)
    (fun _ => G.carrier.one_mem) (fun _ _ => G.zero_mem_lie) rfl hα₀ hα₁ hα₀a hα₁a hαbα T E hET β j X z hmem harg
    (c₁₅ * min α₀ α₁ / 3) hm3 le_rfl (fieldBounds_zero S X j U₀ Q.βd hm3.le) hNj
  refine ⟨fun i H₀ η hη hηc hH₀ hFB => hDB'.2.1 i H₀ η hη hηc hH₀ hFB, fun i H₀ η hη hηc hH₀ hFB => ?_⟩
  have hb := hDB'.2.2 i H₀ η hη hηc hE₀ hH₀ hFB
  calc ‖consKf hG Q OD E β cZ U₀ hc Θc (Sum.inl (OldTerm.triple j X z, i)) H₀‖
      = ‖KDirect (n := n) hG (E j) z i (currentPair S hG X U₀) (formProj hG H₀)‖ := rfl
    _ ≤ 3 * (1 + 3 * cζ) * (η / (c₁₅ * min α₀ α₁)) * (E₀ * Real.exp (-κ * linearSize S j X)) := hb
    _ = 3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * η * Real.exp (-(κ * linearSize S j X)) := by
      rw [neg_mul]; field_simp

end RetainedSmallField
end CoreLean

end
