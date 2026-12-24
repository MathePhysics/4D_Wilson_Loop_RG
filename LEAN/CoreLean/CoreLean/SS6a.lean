module

public import CoreLean.SS5

@[expose] public section

/-! # `prop:space-stability`(ii), SS6a: the conditions (i)–(iii) of the moved pair

Proof of (ii), "The conditions (i)–(iii)": "The pair satisfies the conditions (i)–(iii) with the constants
`(½α₀, ½α₁, ½α₀)`, where `½(α₀ + α₁) ≤ a₆ ≤ ½c₁₃` and `ρ ≤ α₀ ≤ c₁₃`. By (i) the moved pair satisfies, with the real part
`U`, the condition (i) with `½α₀ ≤ α₀`, the condition (ii) with `½α₁ + 2ρ ≤ α₁`, and the condition (iii) with
`½α₀ + C₂₂ρ ≤ α₀` for the plaquettes and for the second entry, because `ρ ≤ c₁₅α₁ ≤ ¼α₁` and
`C₂₂ρ ≤ C₂₂c₁₅α₀ ≤ ½α₀`." The conditions grow with the constants (`BoxGauge.mono`, `PairConditions.mono`).
* `BoxGauge.mono`, `moved_conditions`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem BoxGauge.mono {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {B : CoverGridBox} {K K' : ℝ}
    (h : BoxGauge (G := G) S U j B K) (hK : K ≤ K') : BoxGauge (G := G) S U j B K' := by
  obtain ⟨v, A, hv, hrel, hA, hDA⟩ := h
  exact ⟨v, A, hv, hrel, fun μ x h1 h2 => (hA μ x h1 h2).trans hK,
    fun μ ν x h1 h2 h3 h4 => (hDA μ ν x h1 h2 h3 h4).trans hK⟩

variable (S : SeqDom)

/-- **The conditions (i)–(iii) of the moved pair** of a pair with the constants `(½α₀, ½α₁, ½α₀)`, with the
constants `(α₀, α₁, α₀)`, for `ρ ≤ ¼α₁` and `C₂₂ρ ≤ ½α₀`. -/
theorem moved_conditions (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) {Q : PairSetting hG S}
    {j : ℕ} (hjk : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ} {q : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (hq : PairConditions Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A') (hα₀ : 0 ≤ α₀)
    (hαc : α₀ / 2 + α₁ / 2 ≤ min (1 / (48 * Real.sqrt N)) (1 / (512 * Real.sqrt N)))
    (A : Form1 N (SequenceAverages.N0 S)) (hAl : ∀ μ x, A μ x ∈ G.lieC) (ψ' : Form0 N (SequenceAverages.N0 S))
    (hψl : ∀ y, ψ' y ∈ G.lieC) {ρ : ℝ} (hρc : ρ ≤ min (1 / (48 * Real.sqrt N)) (1 / (512 * Real.sqrt N)))
    (hρ1 : 4 * ρ ≤ α₁) (hρ0 : 2 * ((13 + 3 * (1024 * N)) * ρ) ≤ α₀)
    (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ)
    (hA2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ)
    (hA3 : sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd A ≤ ρ)
    (hψ1 : sp S.L S.k j ^ 2 * sup0On S X ψ' ≤ ρ)
    (hψ2 : sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ' ≤ ρ) :
    PairConditions Q j X α₀ α₁ α₀ (movedPair S hG q A ψ') U (movedRepForm S A' A) := by
  obtain ⟨hrep, h2, hfm, hfs, hfg, hpl, hsz⟩ := space_stability_i S hG hComplex hjk hq (by linarith only [hα₀])
    hαc A hAl ψ' hψl hρc hA1 hA2 hA3 hψ1 hψ2
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hBr : 0 ≤ Q.Br := by linarith only [Q.one_le_Br]
  refine ⟨h2, hrep, hq.real_mem, fun μ ν x hne hP => ?_, fun B hB => ?_, hfm, ?_, ?_, fun μ ν x hne hP => ?_,
    isOfSize_mono hsz (by linarith only [hρ0])⟩
  · exact (hq.real_plaq μ ν x hne hP).trans (mul_le_mul_of_nonneg_right (by linarith only [hα₀]) (sq_nonneg _))
  · refine (hq.real_boxes B hB).mono ?_
    have h0 : 0 ≤ boxSide S j B / sp S.L S.k j * Q.Br :=
      mul_nonneg (div_nonneg (le_trans (gridSide_pos S S.mM j).le (boxSide_bounds S hB).1) hsj.le) hBr
    exact mul_le_mul_of_nonneg_left (by linarith only [hα₀]) h0
  · linarith only [hfs, hρ1]
  · linarith only [hfg, hρ1]
  · exact (hpl μ ν x hne hP).trans (mul_le_mul_of_nonneg_right (by linarith only [hρ0]) (sq_nonneg _))

end RetainedSmallField
end CoreLean

end
