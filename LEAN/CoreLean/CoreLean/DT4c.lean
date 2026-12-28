module

public import CoreLean.SS5
public import CoreLean.DT3
public import CoreLean.FT1

@[expose] public section

/-! # `cor:direct-terms`(i): the term `D_{X,ζ}(t)` and the hypotheses of `prop:far-terms`

`D_{X,ζ}(t) ≔ ∂_τ𝐄(X, (e^{ia₀𝐀}𝐔, 𝐉 + D^*_𝐔D_𝐔𝐀 + 𝐅(𝐔, 𝐀)), z)|_{τ = 0}`, `𝐀 = (t + τζ)𝓗 = t𝓗 + τζ𝓗`, with the moved pair
`eq:moved-pair` at `ψ' = 0` (`directTerm`). Proof of (i), "The bound": "The field `𝐀₀ ≔ t𝓗`, `|t| ≤ 1`, satisfies
`eq:shift-domain` on `X` at scale `j`, with the function `ψ'₀ ≔ 0`, with `ρ = h ≤ ⅓α₂`; and by the preceding step the field
`rδ𝐀`, `δ𝐀 ≔ ζ𝓗`, with the function `0`, satisfies it with `ρ = (1 + 3c_ζ)rh = ⅓α₂` for `r ≔ α₂/(3(1 + 3c_ζ)h)`." The
bounds of `s𝓗` with `‖s‖ ≤ ρ` (`FieldBounds.smul`), of the zero function (`sup0On_zero`, `holder0On_zero`), and the ten
inequalities of `prop:far-terms` for these fields (`direct_hyps`).
* `directTerm`, `sup0On_zero`, `holder0On_zero`, `FieldBounds.smul`, `direct_hyps`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- **`D_{X,ζ}(t)`**: the derivative at `τ = 0` of the term at the moved pair of `𝐀 = t𝓗 + τζ𝓗`, `ψ' = 0`. -/
def directTerm (hG : G.LieInput) (E : TermFamily (N := N) S) {X : Set (Tor (ellT S.L S.mT))}
    (z : Tor (ellT S.L S.mT)) (q : PairOn (N := N) S X) (H : Form1 N (SequenceAverages.N0 S))
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (t : ℂ) : ℂ :=
  deriv (fun τ : ℂ => E X (movedPair S hG q (t • H + τ • zetaField S ζ H) 0) z) 0

omit [NeZero N] in
theorem sup0On_zero (X : Set (Tor (ellT S.L S.mT))) : sup0On S X (0 : Form0 N (SequenceAverages.N0 S)) = 0 :=
  le_antisymm ((supOn_le_iff le_rfl).2 fun _ _ => by simp) (supOn_nonneg fun _ => norm_nonneg _)

omit [NeZero N] in
theorem holder0On_zero (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (β : ℝ) :
    holder0On S X j U β (0 : Form0 N (SequenceAverages.N0 S)) = 0 :=
  le_antisymm ((holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [Ad]) holderNormOn_nonneg

variable {S}

omit [NeZero N] in
/-- **The bounds of `s𝓗` with `‖s‖ ≤ ρ`.** -/
theorem FieldBounds.smul {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {βd h : ℝ} {H : Form1 N (SequenceAverages.N0 S)} (hF : FieldBounds S X j U βd h H) {s : ℂ} {ρ : ℝ}
    (hs : ‖s‖ ≤ ρ) : FieldBounds S X j U βd (ρ * h) (s • H) := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hh0 : 0 ≤ h := (mul_nonneg hsj.le (supOn_nonneg fun _ => norm_nonneg _)).trans hF.sup
  have hfin : ∀ {a : ℝ}, 0 ≤ a → a ≤ h → ‖s‖ * a ≤ ρ * h := fun ha hab =>
    (mul_le_mul_of_nonneg_left hab (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hs hh0)
  have hg : Transports.gradU (aC S) U (s • H) = fun i y => s • Transports.gradU (aC S) U H i y :=
    funext fun i => funext fun y => gradU_smul _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · have hle : sup1On S X (s • H) ≤ ‖s‖ * sup1On S X H := supOn_smul_le s (fun q : Fin 4 × _ => H q.1 q.2)
    calc sp S.L S.k j * sup1On S X (s • H) ≤ sp S.L S.k j * (‖s‖ * sup1On S X H) :=
          mul_le_mul_of_nonneg_left hle hsj.le
      _ = ‖s‖ * (sp S.L S.k j * sup1On S X H) := by ring
      _ ≤ ρ * h := hfin (mul_nonneg hsj.le (supOn_nonneg fun _ => norm_nonneg _)) hF.sup
  · have hle : supGradOn S X U (s • H) ≤ ‖s‖ * supGradOn S X U H := by
      unfold supGradOn
      rw [hg]
      exact supOn_smul_le s (fun q : Fin 4 × Fin 4 × _ => Transports.gradU (aC S) U H (q.1, q.2.1) q.2.2)
    calc sp S.L S.k j ^ 2 * supGradOn S X U (s • H) ≤ sp S.L S.k j ^ 2 * (‖s‖ * supGradOn S X U H) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = ‖s‖ * (sp S.L S.k j ^ 2 * supGradOn S X U H) := by ring
      _ ≤ ρ * h := hfin (mul_nonneg (sq_nonneg _) (supOn_nonneg fun _ => norm_nonneg _)) hF.grad
  · have hle : holderGradOn S X j U βd (s • H) ≤ ‖s‖ * holderGradOn S X j U βd H := by
      unfold holderGradOn
      rw [hg]
      exact holderNormOn_smul_le s
    calc sp S.L S.k j ^ 2 * holderGradOn S X j U βd (s • H) ≤
          sp S.L S.k j ^ 2 * (‖s‖ * holderGradOn S X j U βd H) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = ‖s‖ * (sp S.L S.k j ^ 2 * holderGradOn S X j U βd H) := by ring
      _ ≤ ρ * h := hfin (mul_nonneg (sq_nonneg _) holderNormOn_nonneg) hF.holder

/-- **`FieldBounds` add.** -/
theorem FieldBounds.add {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {βd h₁ h₂ : ℝ} {H₁ H₂ : Form1 N (SequenceAverages.N0 S)} (hF₁ : FieldBounds S X j U βd h₁ H₁)
    (hF₂ : FieldBounds S X j U βd h₂ H₂) : FieldBounds S X j U βd (h₁ + h₂) (H₁ + H₂) := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hg : Transports.gradU (aC S) U (H₁ + H₂) =
      fun i y => Transports.gradU (aC S) U H₁ i y + Transports.gradU (aC S) U H₂ i y :=
    funext fun i => funext fun y => by
      have h := gradU_add_smul (aC S) U H₁ H₂ 1 i y
      rwa [one_smul, one_smul] at h
  refine ⟨?_, ?_, ?_⟩
  · have hle : sup1On S X (H₁ + H₂) ≤ sup1On S X H₁ + sup1On S X H₂ :=
      supOn_add_le (fun q : Fin 4 × _ => H₁ q.1 q.2) (fun q : Fin 4 × _ => H₂ q.1 q.2)
    have m := mul_le_mul_of_nonneg_left hle hsj.le
    rw [mul_add] at m
    linarith only [m, hF₁.sup, hF₂.sup]
  · have hle : supGradOn S X U (H₁ + H₂) ≤ supGradOn S X U H₁ + supGradOn S X U H₂ := by
      unfold supGradOn
      rw [hg]
      exact supOn_add_le (fun q : Fin 4 × Fin 4 × _ => Transports.gradU (aC S) U H₁ (q.1, q.2.1) q.2.2)
        (fun q : Fin 4 × Fin 4 × _ => Transports.gradU (aC S) U H₂ (q.1, q.2.1) q.2.2)
    have m := mul_le_mul_of_nonneg_left hle (sq_nonneg (sp S.L S.k j))
    rw [mul_add] at m
    linarith only [m, hF₁.grad, hF₂.grad]
  · have hle : holderGradOn S X j U βd (H₁ + H₂) ≤ holderGradOn S X j U βd H₁ + holderGradOn S X j U βd H₂ := by
      unfold holderGradOn
      rw [hg]
      exact holderNormOn_add_le
    have m := mul_le_mul_of_nonneg_left hle (sq_nonneg (sp S.L S.k j))
    rw [mul_add] at m
    linarith only [m, hF₁.holder, hF₂.holder]

/-- **The ten inequalities of `prop:far-terms`** for `𝐀₀ = t𝓗`, `δ𝐀 = ζ𝓗`, `ψ'₀ = δψ' = 0`, and
`r = α₂/(3(1 + 3c_ζ)h)`. -/
theorem direct_hyps {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} (hjk : j ≤ S.k)
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ} {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
    {A' : XBonds S X → Mat} (hq : PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A')
    {H : Form1 N (SequenceAverages.N0 S)} {h c α₂ : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hhα : h ≤ α₂ / 3)
    (hF : FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H)
    {ζ : Site (SequenceAverages.N0 S) → ℝ} (hζ : ZetaBounds S X j c ζ) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    0 < α₂ / (3 * (1 + 3 * c) * h) ∧
    sp S.L S.k j * sup1On S X (t • H) ≤ α₂ / 3 ∧
    sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) (t • H) ≤ α₂ / 3 ∧
    sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd (t • H) ≤ α₂ / 3 ∧
    sp S.L S.k j ^ 2 * sup0On S X (0 : Form0 N (SequenceAverages.N0 S)) ≤ α₂ / 3 ∧
    sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd 0 ≤ α₂ / 3 ∧
    sp S.L S.k j * sup1On S X (((α₂ / (3 * (1 + 3 * c) * h) : ℝ) : ℂ) • zetaField S ζ H) ≤ α₂ / 3 ∧
    sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U)
      (((α₂ / (3 * (1 + 3 * c) * h) : ℝ) : ℂ) • zetaField S ζ H) ≤ α₂ / 3 ∧
    sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd
      (((α₂ / (3 * (1 + 3 * c) * h) : ℝ) : ℂ) • zetaField S ζ H) ≤ α₂ / 3 ∧
    sp S.L S.k j ^ 2 * sup0On S X (((α₂ / (3 * (1 + 3 * c) * h) : ℝ) : ℂ) • (0 : Form0 N (SequenceAverages.N0 S))) ≤
      α₂ / 3 ∧
    sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd
      (((α₂ / (3 * (1 + 3 * c) * h) : ℝ) : ℂ) • (0 : Form0 N (SequenceAverages.N0 S))) ≤ α₂ / 3 := by
  have hα₂ : 0 < α₂ := by linarith only [hh, hhα]
  have h3c : 0 < 1 + 3 * c := by linarith only [hc]
  have hr : 0 < α₂ / (3 * (1 + 3 * c) * h) := by positivity
  have hU : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S X) U) := fun κ y => by
    unfold supportedConfigValue
    split_ifs
    · exact hq.real_mem _
    · exact G.carrier.one_mem
  have hZ := FieldBounds.zeta hjk hU Q.βd_lt_one.le hc hF hζ
  have hT := hF.smul (s := t) (ρ := 1) ht
  rw [one_mul] at hT
  have hR := hZ.smul (s := (((α₂ / (3 * (1 + 3 * c) * h) : ℝ) : ℂ))) (ρ := α₂ / (3 * (1 + 3 * c) * h))
    (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le])
  have e : α₂ / (3 * (1 + 3 * c) * h) * ((1 + 3 * c) * h) = α₂ / 3 := by field_simp
  rw [e] at hR
  have z1 : sp S.L S.k j ^ 2 * sup0On S X (0 : Form0 N (SequenceAverages.N0 S)) ≤ α₂ / 3 := by
    rw [sup0On_zero, mul_zero]; positivity
  have z2 : sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd 0 ≤ α₂ / 3 := by
    rw [holder0On_zero, mul_zero]; positivity
  refine ⟨hr, hT.sup.trans hhα, hT.grad.trans hhα, hT.holder.trans hhα, z1, z2, hR.sup, hR.grad, hR.holder, ?_, ?_⟩
  · rw [smul_zero]; exact z1
  · rw [smul_zero]; exact z2

end RetainedSmallField
end CoreLean

end
