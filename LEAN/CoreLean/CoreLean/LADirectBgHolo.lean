module

public import CoreLean.LADirectBg
public import CoreLean.OldFamilyFull
public import CoreLean.LAIVDirectP

@[expose] public section

/-! # A term treated directly at the background: the identity and the holomorphy

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds" and "(i)". For a term
`(j, X, z)` treated directly, `direct_term_bg` gives, with one set of constants, the identity of
`direct_term_identity_bg` (`𝐄_τ(U_n) − 𝐄_τ(U_{n+1}) = Σ_□𝖪_{(τ,□)}(𝓗_n)`) and the holomorphy of each constituent
`𝓗 ↦ 𝖪_{(τ,□)}(P𝓗)` at every `𝔤^c`-valued field with the bounds `eq:direct-field` of a size `η < c₁₅min{α₀, α₁}/3`
w.r.t. the background (`KDirectP_analyticAt`, at the representative `(U|_X, 0)` of the current pair of `lem:background-terms`,
with the bounds of `ζ_□` of `lem:term-geometry`(v), or those of a function vanishing on `X`), and its continuity at such
a field in a parameter of the terms (`prop:localised-action`(iv), `KDirect_paramCont` at the current pair, which is
real).
At such fields of a size `0 < η ⩽ c₁₅min{α₀, α₁}/3` the constituent has the bound `eq:constituent-direct`,
`|𝖪_{(τ,□)}| ⩽ 3(1 + 3c_ζ)(η/(c₁₅min{α₀, α₁}))E₀e^{−κd_j(X)}` (`KDirect_bound`).
* `direct_term_bg`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

open Classical in
/-- **A term treated directly at the background: the identity and the holomorphy** (see the module documentation). -/
theorem direct_term_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ B₂ cbt a₆ c₁₅ cζ : ℝ, 0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < cbt ∧ 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cζ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.Good → 2 * S.L ≤ S.R * S.L ^ S.mM → 0 ≤ Q.βd →
      m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM → 27 ≤ S.R → S.L ^ 2 ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k), S.Ω (n + 2) = ∅ →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportNear S W →
    ∀ (OD : OldTermData S n) (U₀ U₁ : Config N (SequenceAverages.N0 S)),
      RegularOn S hG W U₀ Q.P.aV0 → CriticalField S hG U₀ →
    ∀ αb : ℝ, 0 < αb → RegularOn S hG W U₀ αb →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * αb ≤ c₅ →
      max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ cbt → (S.L : ℝ) ^ 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ cbt →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb))) ≤ cbt →
      Q.P.C_d' * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb)) ≤ Q.P.aV1' →
      2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ Q.P.aV1 →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, u x ∈ G.carrier) → (∀ μ x, H μ x ∈ G.lie) → U₁ = (expMul (aC S) H U₀).gauge u →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ α₀ / 2 →
    ∀ (T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ) (E : ℕ → TermFamily (N := N) S), (∀ j, E j = (T j).E) →
    ∀ (β : ℕ → ℝ) (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (z : Tor (ellT S.L S.mT)),
      (OldTerm.triple j X z).Mem OD → (currentPair S hG X U₀, restrictSupport S (fineSet S X) U₀) ∈ (T j).dom.arg X →
    ∀ η' : ℝ, 0 < η' → η' ≤ c₁₅ * min α₀ α₁ / 3 → FieldBounds S X j U₀ Q.βd η' H →
      4 * (S.L ^ j + 2) < SequenceAverages.N0 S →
      (OldTerm.value hG OD E β (.triple j X z) U₁ - OldTerm.value hG OD E β (.triple j X z) U₀ =
        directSum hG OD E β U₀ H (.triple j X z)) ∧ (
      ∀ (i : GIdx S n) (H₀ : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 ≤ η → η < c₁₅ * min α₀ α₁ / 3 →
        (∀ μ x, H₀ μ x ∈ G.lieC) → FieldBounds S X j U₀ Q.βd η H₀ →
        AnalyticAt ℂ (fun H' => KDirect (n := n) hG (E j) z i (currentPair S hG X U₀) (formProj hG H')) H₀ ∧
        ParamCont (fun j => (T j).dom) E₀ κ (fun E' _ H' => KDirect (n := n) hG (E' j) z i (currentPair S hG X U₀) (formProj hG H'))
          H₀) ∧
      ∀ (i : GIdx S n) (H₀ : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → η ≤ c₁₅ * min α₀ α₁ / 3 → 0 ≤ E₀ →
        (∀ μ x, H₀ μ x ∈ G.lieC) → FieldBounds S X j U₀ Q.βd η H₀ →
        ‖KDirect (n := n) hG (E j) z i (currentPair S hG X U₀) (formProj hG H₀)‖ ≤
          3 * (1 + 3 * cζ) * (η / (c₁₅ * min α₀ α₁)) * (E₀ * Real.exp (-κ * linearSize S j X)) := by
  classical
  obtain ⟨c₅, B₂, cbt, hc₅, hB₂, hcbt, hBT⟩ := background_terms_rep G hG hGc hconn R₀ hSize hBox
  obtain ⟨a₆₁, c₁₅₁, ha₆₁, hc₁₅₁, hKD⟩ := KDirect_division G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆₂, c₁₅₂, ha₆₂, hc₁₅₂, hDT, -⟩ := cor_direct_terms G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆₃, c₁₅₃, ha₆₃, hc₁₅₃, hPC⟩ := KDirect_paramCont G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cζ, hcζ, hTG⟩ := term_geometry_v
  refine ⟨c₅, B₂, cbt, min a₆₁ (min a₆₂ a₆₃), min c₁₅₁ (min c₁₅₂ c₁₅₃), cζ, hc₅, hB₂, hcbt,
    lt_min ha₆₁ (lt_min ha₆₂ ha₆₃), lt_min hc₁₅₁ (lt_min hc₁₅₂ hc₁₅₃), hcζ, ?_⟩
  intro S Q hSL hSame hϱ hM hPg hRMS hβd hm₁ hRM hR hML n hn hΩ W hWn OD U₀ U₁ hreg₀ hcrit₀ αb hαb hregα h20 hαc hαLc
    hαBc hadm haV1 H u hu hHr hU₁ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hαbα T E hET β j X z hτ harg η' hη' hηc hF hN
  have hτ' := hτ
  obtain ⟨hj1, hjn, hzZ, hXl, hzX, hXΛ⟩ := hτ
  have hjk : j ≤ S.k := by omega
  have hnk : n ≤ S.k := by omega
  have hXΩ : X ⊆ S.Ω j := fun w hw => (OD.Λ_sub j hj1 hjn).2 (hXΛ hw)
  have hrep := hBT S Q hSL hPg hM hϱ hRMS hm₁ hRM hWn U₀ hreg₀ hcrit₀ αb hαb hregα h20 hαc hαLc hαBc hadm haV1 j hj1 hjk X
    hXΩ (α₀ / 2) (α₁ / 2) hαbα (by positivity)
  have hζB : ∀ i : GIdx S n, ZetaBounds S X j cζ (zetaSite i) := fun i => by
    by_cases hi : ∃ x, S.ef x ∈ OD.Λ j ∧ seqZeta S n i (S.ef x) ≠ 0
    · exact (hTG S n hn hR hΩ hML OD (.triple j X z) hτ' i hi).2 X
    · push Not at hi
      exact ZetaBounds.of_vanish hcζ.le fun x hx => hi x (hXΛ hx)
  have hm : 0 ≤ min α₀ α₁ := le_min hα₀.le hα₁.le
  have hmc₁ : min c₁₅₁ (min c₁₅₂ c₁₅₃) * min α₀ α₁ / 3 ≤ c₁₅₁ * min α₀ α₁ / 3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hm) (by norm_num)
  have hmc₂ : min c₁₅₁ (min c₁₅₂ c₁₅₃) * min α₀ α₁ / 3 ≤ c₁₅₂ * min α₀ α₁ / 3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hm)
      (by norm_num)
  have hmc₃ : min c₁₅₁ (min c₁₅₂ c₁₅₃) * min α₀ α₁ ≤ c₁₅₃ * min α₀ α₁ :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hm
  refine ⟨?_, fun i H₀ η hη0 hηlt hH₀l hF₀ => ?_, fun i H₀ η hη0 hηle hE₀ hH₀l hF₀ => ?_⟩
  · have hFr : FieldBounds S X j (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U₀)) Q.βd η'
        H := hF.congr_config hN fun μ x hx => (configValue_on S (restrictSupport S (fineSet S X) U₀) hx).symm
    have hζ1 : ∀ y, ∑ i : GIdx S n, zetaSite i y = 1 := fun y => (scale_partition_i (S := S) hnk (S.ef y)).2.2
    have hid := hKD S Q hSL hSame hϱ hM hjk hα₀.le hα₁.le ((hα₀a.trans (min_le_left _ _)))
      ((hα₁a.trans (min_le_left _ _))) (T j) hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩
      (fun μ x => hreg₀.1 μ x) ⟨hrep, harg⟩ hHr hη' hcζ.le (hηc.trans hmc₁) hFr (by omega) ⟨u, hu, hU₁⟩ hζB hζ1
    show E j X (restrictPair S X U₁ (current (aC S) hG U₁)) z - E j X (restrictPair S X U₀ (current (aC S) hG U₀)) z =
      ∑ i : GIdx S n, KDirect (n := n) hG (E j) z i (currentPair S hG X U₀) H
    rw [hET j]
    exact hid.symm
  · have hh : 0 < min c₁₅₁ (min c₁₅₂ c₁₅₃) * min α₀ α₁ / 3 := by linarith only [hη0, hηlt]
    refine ⟨?_, ?_⟩
    · rw [hET j]
      exact KDirectP_analyticAt hDT Q hSL hSame hϱ hM hjk hα₀.le hα₁.le
        (hα₀a.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hα₁a.trans ((min_le_right _ _).trans (min_le_left _ _))) (T j) hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩ hh hcζ.le hmc₂ i
        (hζB i) ⟨hrep, harg⟩ (by omega) hN hβd (fun μ x => hreg₀.1 μ x)
        (fun μ x hx => (configValue_on S (restrictSupport S (fineSet S X) U₀) hx).symm) hη0 hηlt hH₀l hF₀
    · -- the current pair of the background is real, and `η < c₁₅ min{α₀, α₁}/3 ⩽ c₁₅₃ min{α₀, α₁}`
      have hm0 : 0 ≤ min c₁₅₁ (min c₁₅₂ c₁₅₃) * min α₀ α₁ := mul_nonneg (le_min hc₁₅₁.le (le_min hc₁₅₂.le hc₁₅₃.le)) hm
      exact (hPC S Q hSL hSame hϱ hM hjk hα₀ hα₁ (hα₀a.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (hα₁a.trans ((min_le_right _ _).trans (min_le_right _ _))) (fun j => (T j).dom) hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩ i ⟨hrep, harg⟩
        hβd (by omega) hN
        (fun μ x hx => (configValue_on S (restrictSupport S (fineSet S X) U₀) hx).symm)
        (by linarith only [hηlt, hmc₃, hm0]) hH₀l hF₀).1 (fun b => hreg₀.1 _ _)
        (fun b => current_mem_lie hG (a0 S) (fun μ x => hreg₀.1 μ x) _ _)
  · -- the bound of `eq:constituent-direct` (`KDirect_bound` at `c₁₅₂ ⩾ min{c₁₅₁, c₁₅₂}`)
    have hFr : FieldBounds S X j (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U₀)) Q.βd η
        H₀ := hF₀.congr_config hN fun μ x hx => (configValue_on S (restrictSupport S (fineSet S X) U₀) hx).symm
    rw [formProj_of_mem hG hH₀l, hET j]
    refine (KDirect_bound hDT Q hSL hSame hϱ hM hjk hα₀.le hα₁.le
      (hα₀a.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hα₁a.trans ((min_le_right _ _).trans (min_le_left _ _))) (T j) hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩ hη0 hcζ.le (hηle.trans hmc₂) i (hζB i)
      ⟨hrep, harg⟩ hH₀l hFr (by omega)).trans ?_
    have hmpos : 0 < min α₀ α₁ := lt_min hα₀ hα₁
    have hd : η / (c₁₅₂ * min α₀ α₁) ≤ η / (min c₁₅₁ (min c₁₅₂ c₁₅₃) * min α₀ α₁) :=
      div_le_div_of_nonneg_left hη0.le (mul_pos (lt_min hc₁₅₁ (lt_min hc₁₅₂ hc₁₅₃)) hmpos)
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hm)
    have hc0 : 0 ≤ 3 * (1 + 3 * cζ) := by linarith only [hcζ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc0)
      (mul_nonneg hE₀ (Real.exp_pos _).le)

end RetainedSmallField
end CoreLean
