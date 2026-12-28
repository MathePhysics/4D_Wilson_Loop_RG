module

public import CoreLean.DomainPair1
public import CoreLean.DomainPair3
public import CoreLean.DomainPair7

@[expose] public section

/-! # `lem:domain-pair`(iii)

BALABAN_CORE.tex (`959793639893`), `lem:domain-pair`(iii) (quoted in `DomainPair7`), with the proof: "Here `A' = 0`,
`B = 0`, and `𝐔^Y = U₀ = U_{n+1,Y}(U; U)` … The domains of `𝖲` lie in `Y ⊂ Ω_{n+1} ⊂ Ω_i` for `i ⩽ n + 1` …".

For `Y ⊂ Ω_{n+1}` the sequence localised to `Y` of the given sequence is the minimal sequence of `Y`, that of
`univSeq S n` (`localisedSeq_of_subset`: the cubes of `Ω_i(Y) ⊂ Y ⊂ Ω_{n+1} ⊂ Ω_i` are cubes of `Ω_i`). A chart of the
minimal sequence of `Y` is therefore a chart of the localised sequence of the given one, with the same `𝐔^Y` and the
same transports (`supportChart_transport`, `chart_heq_critical`, `chart_heq_transport`), and `layerPair_iii_Y` applies.
* `localisedSeq_of_subset`, `chart_heq_transport`, `domainPair_iii`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **For `Y ⊂ Ω_{n+1}` the sequence localised to `Y` is the minimal sequence of `Y`.** -/
theorem localisedSeq_of_subset (S : SeqDom) (n : ℕ) (hn : n + 1 ≤ S.k) (m₁ mc : ℕ) (Y : Set (Tor (ellT S.L S.mT)))
    (hmc : mc ≤ S.mM) (h27 : 27 ≤ S.R) (hYΩ : Y ⊆ S.Ω (n + 1)) :
    localisedSeq S m₁ mc (n + 1) Y hn hmc h27 = localisedSeq (univSeq S n hn) m₁ mc (n + 1) Y hn hmc h27 := by
  unfold localisedSeq
  congr 1
  funext i
  unfold localisedDomain
  by_cases h0 : i = 0
  · subst h0; rfl
  · by_cases h : i ≤ n + 1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h)]
      have hu : (univSeq S n hn).Ω i = univ := ite_eq_left_of_eq_true _ _ (eq_true h)
      rw [hu, minimalDomain_univSeq S n hn m₁ mc Y i]
      congr 1
      ext c
      refine ⟨fun hc => ⟨⟨hc.1.1, subset_univ _⟩, hc.2⟩, fun hc => ⟨⟨hc.1.1, fun z hz => ?_⟩, hc.2⟩⟩
      exact S.Ω_anti h (hYΩ (CoreLean.RetainedSmallField.minimalDomain_subset_X S m₁ mc Y i (by omega) (hc.2.2 hz)))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h)]
      rfl

/-- **`HEq` charts have `HEq` transports.** -/
theorem chart_heq_transport {hG : G.LieInput} {T₁ T₂ : SeqDom} (h : T₁ = T₂)
    {P₁ : DerivedConstants hG T₁.L} {P₂ : DerivedConstants hG T₂.L} (hP : HEq P₁ P₂)
    {hm₁ : P₁.m₁ ≤ T₁.mM} {hm₂ : P₂.m₁ ≤ T₂.mM}
    {Y₁ : Set (Tor (ellT T₁.L T₁.mT))} {Y₂ : Set (Tor (ellT T₂.L T₂.mT))} (hY : HEq Y₁ Y₂)
    {U₁ V₁ : SupportedConfig (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁))
      (SeqDom.ef (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Y₁) N}
    {U₂ V₂ : SupportedConfig (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂))
      (SeqDom.ef (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) ⁻¹' Y₂) N}
    (hU : HEq U₁ U₂) (hV : HEq V₁ V₂) (c₁ : SupportChart hG T₁ P₁ hm₁ Y₁ U₁ V₁)
    (c₂ : SupportChart hG T₂ P₂ hm₂ Y₂ U₂ V₂) (hc : HEq c₂ c₁) : HEq c₂.transport c₁.transport := by
  subst h
  cases eq_of_heq hP
  cases eq_of_heq hY
  cases eq_of_heq hU
  cases eq_of_heq hV
  cases eq_of_heq hc
  exact HEq.rfl

/-- **`lem:domain-pair`(iii)** (see the module documentation and `DomainPair7`). -/
theorem domainPair_iii (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₃ : ℝ, 0 < c₃ ∧
    ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      (hn : n + 1 ≤ S.k) → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y → Y ⊆ S.Ω (n + 1) →
      Y ∩ S.Ω (n + 2) = ∅ →
    let SY := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₃ →
    ∀ U' : Config N (SequenceAverages.N0 S), RetainedGauge.RegularField S hG U' Q.P.aV0 → CriticalField S hG U' →
      IsAxialGauge S U' → (∀ b : supportBondSet TY Yf, U' b.val.1 b.val.2 ∈ G.carrier) →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf (restrictSupport TY Yf U')) μ ν x : Mat) - 1) ≤
          α₀ * (a0 S / sp S.L S.k i) ^ 2) →
    ∀ d : SupportChart hG SY Q.P Q.m₁_le Y (restrictSupport TY Yf U') (restrictSupport TY Yf U'),
      (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y)) μ → d.critical μ x = U' μ x) ∧
      ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y → d.transport x = 1 := by
  obtain ⟨c₃, hc₃, hIII⟩ := layerPair_iii_Y G hG hGc hconn R₀ P₀ hP₀
  refine ⟨c₃, hc₃, ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM Y hY hYΩ hY2 SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U' hReg hCrit hAx hUG hPl d
  have hS := (localisedSeq_of_subset S n hn Q.P.m₁ Q.mc Y hmc h27 hYΩ).symm
  have hRU := restrict_heq hS (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Y) (Y₂ := Y) HEq.rfl (hm₁ := Q.m₁_le) (hm₂ := Q.m₁_le)
    (C₁ := U') (C₂ := U') HEq.rfl
  obtain ⟨d', hd'⟩ := supportChart_transport hS HEq.rfl HEq.rfl hRU hRU d
  obtain ⟨h1, -, -⟩ := chart_heq_critical hS HEq.rfl HEq.rfl hRU hRU d d' hd'
  have h2 := chart_heq_transport hS HEq.rfl HEq.rfl hRU hRU d d' hd'
  have hA0b : ∀ i ≤ n + 1, ∀ b : supportBondSet (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27)
      Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le))
      (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27)
        Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le)) ⁻¹' Y),
      b.val ∈ supportBondSet _ (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27)
        Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le)) ⁻¹'
          (Y ∩ S.Ω i)) →
      sp S.L S.k i * ‖(fun _ => (0 : Mat)) b‖ ≤ α₁ := fun i _ b _ => by
    simp only [norm_zero, mul_zero]; exact hα₁.le
  have hIII' := hIII c₃ le_rfl S n Q hSL hSame hϱ hn h27 hmc hM Y hY hY2 α₀ α₁ hα₀ hα₁ hsmall _ _ (fun _ => 0)
    hUG (fun _ => G.lie_subset_lieC G.zero_mem_lie) (supportMove_zero _).symm hPl hA0b U' hReg hCrit hAx rfl
    (fun _ => rfl) d'
  obtain ⟨hc, ht⟩ := hIII'
  refine ⟨fun μ x hx => ?_, fun x hx => ?_⟩
  · rw [← eq_of_heq h1]; exact hc μ x hx
  · rw [← eq_of_heq h2]; exact ht x hx

end RetainedSmallField
end CoreLean

end
