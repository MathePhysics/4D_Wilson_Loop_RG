module

public import CoreLean.LAFieldConfig
public import CoreLean.BGT1
public import CoreLean.TermGeometry2
public import CoreLean.LAOldDiv

@[expose] public section

/-! # The division of a term treated directly, at the background

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds": "The pair of `q`, restricted
to `X`, is a representative of `𝔘^c_j(X; ½α₀, ½α₁)`: at the background by Lemma `lem:background-terms`, which applies since
`X ⊂ Λ_j ⊂ Ω_j` […]. […] the field `𝓗` satisfies the first three bounds of `eq:direct-field` […]; and `ζ_□` satisfies the
last three with `c_ζ = 2^{14}` (Lemma `lem:term-geometry`(v))", and (i): "If `τ = (j, X, z)` is treated directly, the last
statement of Corollary `cor:direct-terms`, for the partition of the sequence, gives `𝐄_τ(U_n) − 𝐄_τ(U_{n+1}) =
Σ_□𝖪_{(τ,□)}` at `𝓗_n`, the indices whose functions vanish on `X` contributing nothing."

`direct_term_identity_bg`: the representative of the current pair of the background `U` on `X` is `(U|_X, A' = 0)`
(`background_terms_rep`), so the bounds `eq:direct-field` of `𝓗` with respect to `U` on `X` are those with respect to its
real part (`FieldBounds.congr_config`); the function of an index satisfies the last three bounds by
`term_geometry_v` if it does not vanish on `Λ_j`, and trivially otherwise, `ZetaBounds` reading it at the sites of
`X ⊂ Λ_j` only; `KDirect_division` gives the identity. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **The bounds `ZetaBounds` of a function which vanishes on `X`.** -/
theorem ZetaBounds.of_vanish {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {ζ : Site (SequenceAverages.N0 S) → ℝ} (h0 : ∀ x ∈ fineSet S X, ζ x = 0) : ZetaBounds S X j c ζ := by
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  refine ⟨fun x hx => by rw [h0 x hx]; norm_num, fun x hx x' hx' => ?_, fun μ x x' hx hxμ hx' hx'μ => ?_,
    fun μ x hx hxμ => ?_⟩
  · rw [h0 x hx, h0 x' hx', sub_self, abs_zero]; positivity
  · simp only [dZeta, h0 x hx, h0 _ hxμ, h0 x' hx', h0 _ hx'μ, sub_self, zero_div, abs_zero]; positivity
  · simp only [dZeta, h0 x hx, h0 _ hxμ, sub_self, zero_div, abs_zero]; positivity

/-- **The division of a term `(j, X, z)` treated directly, at the background** (see the module documentation). -/
theorem direct_term_identity_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ B₂ cbt a₆ c₁₅ cζ : ℝ, 0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < cbt ∧ 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cζ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.Good → 2 * S.L ≤ S.R * S.L ^ S.mM →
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
      OldTerm.value hG OD E β (.triple j X z) U₁ - OldTerm.value hG OD E β (.triple j X z) U₀ =
        directSum hG OD E β U₀ H (.triple j X z) := by
  classical
  obtain ⟨c₅, B₂, cbt, hc₅, hB₂, hcbt, hBT⟩ := background_terms_rep G hG hGc hconn R₀ hSize hBox
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hKD⟩ := KDirect_division G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cζ, hcζ, hTG⟩ := term_geometry_v
  refine ⟨c₅, B₂, cbt, a₆, c₁₅, cζ, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ, ?_⟩
  intro S Q hSL hSame hϱ hM hPg hRMS hm₁ hRM hR hML n hn hΩ W hWn OD U₀ U₁ hreg₀ hcrit₀ αb hαb hregα h20 hαc hαLc hαBc
    hadm haV1 H u hu hHr hU₁ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hαbα T E hET β j X z hτ harg η' hη' hηc hF hN
  have hτ' := hτ
  obtain ⟨hj1, hjn, hzZ, hXl, hzX, hXΛ⟩ := hτ
  have hjk : j ≤ S.k := by omega
  have hnk : n ≤ S.k := by omega
  have hXΩ : X ⊆ S.Ω j := fun w hw => (OD.Λ_sub j hj1 hjn).2 (hXΛ hw)
  have hrep := hBT S Q hSL hPg hM hϱ hRMS hm₁ hRM hWn U₀ hreg₀ hcrit₀ αb hαb hregα h20 hαc hαLc hαBc hadm haV1 j hj1 hjk X
    hXΩ (α₀ / 2) (α₁ / 2) hαbα (by positivity)
  have hFr : FieldBounds S X j (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U₀)) Q.βd η' H :=
    hF.congr_config hN fun μ x hx => (configValue_on S (restrictSupport S (fineSet S X) U₀) hx).symm
  have hζB : ∀ i : GIdx S n, ZetaBounds S X j cζ (zetaSite i) := fun i => by
    by_cases hi : ∃ x, S.ef x ∈ OD.Λ j ∧ seqZeta S n i (S.ef x) ≠ 0
    · exact (hTG S n hn hR hΩ hML OD (.triple j X z) hτ' i hi).2 X
    · push Not at hi
      exact ZetaBounds.of_vanish hcζ.le fun x hx => hi x (hXΛ hx)
  have hζ1 : ∀ y, ∑ i : GIdx S n, zetaSite i y = 1 := fun y => (scale_partition_i (S := S) hnk (S.ef y)).2.2
  have hid := hKD S Q hSL hSame hϱ hM hjk hα₀.le hα₁.le hα₀a hα₁a (T j) hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩
    (fun μ x => hreg₀.1 μ x) ⟨hrep, harg⟩ hHr hη' hcζ.le hηc hFr (by omega) ⟨u, hu, hU₁⟩ hζB hζ1
  show E j X (restrictPair S X U₁ (current (aC S) hG U₁)) z - E j X (restrictPair S X U₀ (current (aC S) hG U₀)) z =
    ∑ i : GIdx S n, KDirect (n := n) hG (E j) z i (currentPair S hG X U₀) H
  rw [hET j]
  exact hid.symm

end RetainedSmallField
end CoreLean
