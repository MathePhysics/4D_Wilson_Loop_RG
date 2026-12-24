module

public import CoreLean.SS4g

@[expose] public section

/-! # `prop:space-stability`(i), SS5: the statement

`prop:space-stability`(i): let `c₁₃ = min{c₆, (512√N)⁻¹}`, `c₆ = (48√N)⁻¹`, `C₂₂ = 13 + 3C₈`, `C₈ = 1024N`. Let
`(𝐔, 𝐉)` be a pair on the bonds of `X` with `𝐔 = e^{ia₀A'}U`, which satisfies the conditions (i)–(iii) of
`def:pair-space` with the constants `(α₀, α₁, γ₀)` and the real part `U`, with `α₀ + α₁ ≤ c₁₃`; let `𝐀` be a `1`-form and
`ψ'` a `0`-form with values in `𝔤^c`, and `ρ ≤ c₁₃` with `eq:shift-domain`. Then the moved pair
`(e^{ia₀𝐀}𝐔, 𝐉')` (`movedPair`, `eq:moved-pair`) has the representative `e^{ia₀𝔷'}U` with the same real part
(`movedRepForm`, `𝔷' = a₀⁻¹Ψ(a₀𝐀, a₀A')`), and satisfies the condition (i) with `α₀`, the condition (ii) with
`α₁ + 2ρ`, the bound of the plaquettes in (iii) with `α₀ + C₂₂ρ`, and the condition on the second entry in (iii) with
`γ₀ + C₂₂ρ` (`space_stability_i`). The forms `𝐀` and `ψ'` are taken on the whole lattice (the forms on `X` extended by
`0`); only their values on `X` enter.
* `movedPair`, `movedRepForm`, `space_stability_i`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

/-- **The moved pair** `(e^{ia₀𝐀}𝐔, 𝐉')` on the bonds of `X`, `𝐉' = 𝐉 + D^*_𝐔(D_𝐔𝐀) + D_𝐔ψ' + 𝐅(𝐔, 𝐀)`. -/
def movedPair (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    (A : Form1 N (SequenceAverages.N0 S)) (ψ' : Form0 N (SequenceAverages.N0 S)) : PairOn (N := N) S X :=
  (restrictSupport S (fineSet S X) (move (pairConfig S q) A (a0 S)),
    restrictForm S X (movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ'))

/-- The form `𝔷' = a₀⁻¹Ψ(a₀𝐀, a₀A')` of the representative of the moved pair. -/
def movedRepForm {X : Set (Tor (ellT S.L S.mT))} (A' : XBonds S X → Mat) (A : Form1 N (SequenceAverages.N0 S)) :
    XBonds S X → Mat :=
  restrictForm S X (movedForm S A (formValue S X A'))

/-- **`prop:space-stability`(i).** -/
theorem space_stability_i (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) {Q : PairSetting hG S}
    {j : ℕ} (hjk : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat} (hq : PairConditions Q j X α₀ α₁ γ₀ q U A')
    (hα₀ : 0 ≤ α₀) (hαc : α₀ + α₁ ≤ min (1 / (48 * Real.sqrt N)) (1 / (512 * Real.sqrt N)))
    (A : Form1 N (SequenceAverages.N0 S)) (hAl : ∀ μ x, A μ x ∈ G.lieC) (ψ' : Form0 N (SequenceAverages.N0 S))
    (hψl : ∀ y, ψ' y ∈ G.lieC) {ρ : ℝ} (hρc : ρ ≤ min (1 / (48 * Real.sqrt N)) (1 / (512 * Real.sqrt N)))
    (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ)
    (hA2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ)
    (hA3 : sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd A ≤ ρ)
    (hψ1 : sp S.L S.k j ^ 2 * sup0On S X ψ' ≤ ρ)
    (hψ2 : sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ' ≤ ρ) :
    -- the representative, with the same real part
    (∀ b, (movedPair S hG q A ψ').1 b = expU ((Complex.I * aC S) • movedRepForm S A' A b) * U b) ∧
      (∀ b, (movedPair S hG q A ψ').2 b ∈ G.lieC) ∧ (∀ b, movedRepForm S A' A b ∈ G.lieC) ∧
      -- (ii) with `α₁ + 2ρ`
      sp S.L S.k j * sup1On S X (formValue S X (movedRepForm S A' A)) ≤ α₁ + 2 * ρ ∧
      sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U)
        (formValue S X (movedRepForm S A' A)) ≤ α₁ + 2 * ρ ∧
      -- (iii): the plaquettes with `α₀ + C₂₂ρ` and the second entry with `γ₀ + C₂₂ρ`
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
        hs ((plaq (pairConfig S (movedPair S hG q A ψ')) μ ν x : Mat) - 1) ≤
          (α₀ + (13 + 3 * (1024 * N)) * ρ) * (a0 S / sp S.L S.k j) ^ 2) ∧
      IsOfSize S hG Q.βd X (supportedConfigValue S (fineSet S X) U) j (γ₀ + (13 + 3 * (1024 * N)) * ρ)
        (formValue S X (movedPair S hG q A ψ').2) := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsqrt : 1 ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hnz0 : 0 ≤ sup1On S X (formValue S X A') := supOn_nonneg fun _ => norm_nonneg _
  have hnA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  have hα₁0 : 0 ≤ α₁ := le_trans (mul_nonneg hsj.le hnz0) hq.form_sup
  have hρ0 : 0 ≤ ρ := le_trans (mul_nonneg hsj.le hnA0) hA1
  -- the smallness conditions
  have hc : min (1 / (48 * Real.sqrt N)) (1 / (512 * Real.sqrt N)) * (512 * Real.sqrt N) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / (48 * Real.sqrt N)) (1 / (512 * Real.sqrt N)))
      (by positivity : (0 : ℝ) ≤ 512 * Real.sqrt N)
    rwa [one_div_mul_cancel (by positivity)] at this
  have hsm : Real.sqrt N * α₀ ≤ 1 / 512 := by
    have := mul_le_mul_of_nonneg_right hαc (by positivity : (0 : ℝ) ≤ 512 * Real.sqrt N)
    have e : (α₀ + α₁) * (512 * Real.sqrt N) = 512 * (Real.sqrt N * α₀) + 512 * (Real.sqrt N * α₁) := by ring
    have h1 : 0 ≤ Real.sqrt N * α₁ := mul_nonneg (Real.sqrt_nonneg _) hα₁0
    linarith only [this, e, hc, h1]
  have hα₁ : 512 * α₁ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hαc (by positivity : (0 : ℝ) ≤ 512 * Real.sqrt N)
    have h1 := mul_le_mul_of_nonneg_left hsqrt hα₁0
    have h2 : 0 ≤ Real.sqrt N * α₀ := mul_nonneg (Real.sqrt_nonneg _) hα₀
    have e : (α₀ + α₁) * (512 * Real.sqrt N) = 512 * (Real.sqrt N * α₀) + 512 * (Real.sqrt N * α₁) := by ring
    linarith only [this, e, hc, h1, h2]
  have hρs : 512 * Real.sqrt N * ρ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hρc (by positivity : (0 : ℝ) ≤ 512 * Real.sqrt N)
    linarith only [this, hc]
  have hρ32 : 32 * ρ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsqrt hρ0
    linarith only [this, hρs]
  -- the complex part (SS2) and the values on the bonds of `X`
  have hzl : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → formValue S X A' μ x ∈ G.lieC := fun μ x hx => by
    rw [formValue_on S A' hx]; exact hq.form_mem _
  have hCP := moved_complex_part S hG (supportedConfigValue S (fineSet S X) U)
    (fun μ x => by
      unfold supportedConfigValue; split_ifs
      · exact hq.real_mem _
      · exact G.carrier.one_mem) A (formValue S X A') (fun μ x _ => hAl μ x) hzl hq.form_sup hq.form_grad
    hA1 hA2 (by linarith only [hα₁]) hρ32
  have hval : ∀ b : XBonds S X, (movedPair S hG q A ψ').1 b = move (pairConfig S q) A (a0 S) b.val.1 b.val.2 :=
    fun b => rfl
  have hrepq : ∀ b : XBonds S X, pairConfig S q b.val.1 b.val.2 =
      expU ((Complex.I * aC S) • formValue S X A' b.val.1 b.val.2) * U b := fun b => by
    show supportedConfigValue S (fineSet S X) q.1 b.val.1 b.val.2 = _
    rw [configValue_on S q.1 b.prop, formValue_on S A' b.prop]
    exact hq.rep _
  have hsize := moved_second_size S hG hComplex hjk hq A hAl ψ' hψl hA1 hA2 hA3 hψ1 hψ2 hα₀ hsm hα₁ hρs
  have hrestrict := isOfSize_restrict S hG Q.βd_pos.le (subset_refl X) le_rfl hjk
    (U := supportedConfigValue S (fineSet S X) U) (U' := supportedConfigValue S (fineSet S X) U)
    (fun _ _ _ => rfl) (J := movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ')
    (J' := formValue S X (movedPair S hG q A ψ').2) (fun μ x hx => formValue_on S _ (μ := μ) (x := x) hx) hsize
  rw [div_self hsj.ne', one_pow, one_mul] at hrestrict
  refine ⟨fun b => ?_, fun b => ?_, fun b => hCP.2.1 _ _ b.prop, ?_, ?_, fun μ ν x hne hP => ?_, hrestrict⟩
  · rw [hval]
    show expU (Complex.I • ((a0 S : ℂ) • A b.val.1 b.val.2)) * pairConfig S q b.val.1 b.val.2 = _
    rw [hrepq b, ← mul_assoc, ← mul_smul, ← hCP.1 _ _ b.prop]
    rfl
  · -- the second entry takes values in `𝔤^c`
    have hUc := pairConfig_complexified S hG hComplex hq
    have hK'l : ∀ μ ν x, D1 (aC S) (pairConfig S q) A μ ν x ∈ G.lieC := D1_mem (aC S) hG hUc hAl
    have hmovc : ∀ μ x, expMul (aC S) A (pairConfig S q) μ x ∈ G.complexified := fun μ x =>
      G.complexified.mul_mem (Subgroup.subset_closure ⟨aC S • A μ x, (G.lieCSubmodule hG).smul_mem _ (hAl μ x),
        by rw [mul_smul]⟩) (hUc μ x)
    show formValue S X q.2 b.val.1 b.val.2 + Ds2 (aC S) (pairConfig S q) (D1 (aC S) (pairConfig S q) A) b.val.1 b.val.2 +
      D0 (aC S) (pairConfig S q) ψ' b.val.1 b.val.2 + Fcur S hG (pairConfig S q) A b.val.1 b.val.2 ∈ G.lieC
    rw [formValue_on S q.2 b.prop]
    refine (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
      (hq.second_mem _) (Ds2_mem (aC S) hG hUc hK'l _ _)) ?_) ?_
    · exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
        (GaugeGroup.Ad_mem_lieC hG (hUc _ _) (hψl _)) (hψl _))
    · exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (current_mem (aC S) hG hmovc _ _)
        (current_mem (aC S) hG hUc _ _)) (Ds2_mem (aC S) hG hUc hK'l _ _)
  · refine le_trans (mul_le_mul_of_nonneg_left (sup1On_restrict S (subset_refl X)
      (fun μ x hx => formValue_on S _ (μ := μ) (x := x) hx)) hsj.le) hCP.2.2.1
  · refine le_trans (mul_le_mul_of_nonneg_left (supGradOn_restrict S (subset_refl X) (fun _ _ _ => rfl)
      (fun μ x hx => formValue_on S _ (μ := μ) (x := x) hx)) (sq_nonneg _)) hCP.2.2.2
  · show hs ((plaq (supportedConfigValue S (fineSet S X)
      (restrictSupport S (fineSet S X) (move (pairConfig S q) A (a0 S)))) μ ν x : Mat) - 1) ≤ _
    rw [plaq_restrict_eq (S := S) (X := X) _ hP]
    have h := moved_pair_plaquettes S hG hq A hA1 hA2 hα₀ hsm hα₁ (by
      have := mul_le_mul_of_nonneg_left hsqrt hρ0
      linarith only [this, hρs]) μ ν x hne hP
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have k : (α₀ + 10 * ρ) * (a0 S / sp S.L S.k j) ^ 2 ≤
        (α₀ + (13 + 3 * (1024 * N)) * ρ) * (a0 S / sp S.L S.k j) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    exact h.trans k

end RetainedSmallField
end CoreLean

end
