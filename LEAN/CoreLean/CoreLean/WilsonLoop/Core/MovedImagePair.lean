module

public import CoreLean.DT4a
public import CoreLean.WilsonLoop.Core.MovedImage
import CoreLean.CubicNorms
import CoreLean.WilsonLoop.Core.LogMoveField
import CoreLean.WilsonLoop.Core.ProductDefectPsi

/-!
# The image of a moved pair as a moved pair

Supplement `lem:moved-image`, the move `𝐀ᴾ`. Let `V₁` and `V₂` be the configurations of the
pull-backs of the two endpoints of a move of run B. There is a form `𝐀ᴾ` with values in `𝔤` such
that `V₂ = e^{ia₀𝐀ᴾ}V₁`, and the pull-back of the second endpoint is the moved pair of the pull-back
of the first one by `𝐀ᴾ`, with `ψ' = 0` and with `f_{𝔰_δ}` added to its second entry.

## Main definitions

* `averagedMove`: the form `𝐀ᴾ` of two fields of run B.

## Main statements

* `exists_cfg_realPull_eq_expMul_averagedMove`: `𝐀ᴾ` has its values in `𝔤` and `V₂ = e^{ia₀𝐀ᴾ}V₁`.
* `exists_pullForms_second_eq_movedSecond`: the image of the moved pair is the moved pair by `𝐀ᴾ`.

## Implementation notes

The three numbers of `𝐀ᴾ` are bounded in the proof of `lem:moved-families`:
`fieldBounds_movedForm_neg` applies to the form `averagedMove`. They are not part of
`lem:moved-image`.

## References

Supplement `lem:moved-image`, `lem:moved-families`, `lem:product-field`. Core `eq:moved-pair`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop Blocks BlockPaths LatticeKappa
  PairTerms RegularAverages RelativeAverage RetainedUnit

/-- The current at the bond `(μ, x)` (Core `def:current`) reads the configuration only at bonds
whose first end is within one step of `x`. -/
theorem WilsonLoop.current_congr_of_dinf_le_one {N n : ℕ} [NeZero n] {G : GaugeGroup N} (a : ℂ)
    (hG : G.LieInput) {V V' : Config N n} (μ : Fin 4) {x : Site n}
    (h : ∀ κ z, dinf z x ≤ 1 → V κ z = V' κ z) :
    current a hG V μ x = current a hG V' μ x := by
  have hx : dinf x x ≤ 1 := by simp
  refine current_congr a hG fun ν hν ↦ ⟨plaq_congr fun κ z hz ↦ h κ z ?_,
    plaq_congr fun κ z hz ↦ h κ z ?_, h ν _ (dinf_sub_unit x ν)⟩
  · rcases hz with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hx, dinf_add_unit x ν, dinf_add_unit x μ, hx]
  · rcases hz with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact dinf_sub_unit x ν
    · rwa [sub_add_cancel]
    · refine Finset.sup_le fun κ _ ↦ ?_
      rcases eq_or_ne κ ν with rfl | hκ
      · have e : (x - unit n κ + unit n μ) κ = (x - unit n κ) κ := by simp [unit, hν]
        rw [e]
        exact (Finset.le_sup (f := fun i ↦ cd ((x - unit n κ) i - x i))
          (Finset.mem_univ κ)).trans (dinf_sub_unit x κ)
      · have e : (x - unit n ν + unit n μ) κ = (x + unit n μ) κ := by simp [unit, hκ]
        rw [e]
        exact (Finset.le_sup (f := fun i ↦ cd ((x + unit n μ) i - x i))
          (Finset.mem_univ κ)).trans (dinf_add_unit x μ)
    · exact dinf_sub_unit x ν

/-- **The inverse product field of two real fields** (Supplement `lem:product-field`) at one bond:
the form `𝐁 = movedForm Y₂ (-Y₁)` has its value in `𝔤` and `e^{ia₀Y₂}V = e^{ia₀𝐁}e^{ia₀Y₁}V`. -/
theorem WilsonLoop.expMul_movedForm_neg {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
    {Y₁ Y₂ : Form1 N (SequenceAverages.N0 S)} (V : Config N (SequenceAverages.N0 S)) {κ : Fin 4}
    {z : Site (SequenceAverages.N0 S)} (hm₁ : Y₁ κ z ∈ G.lie) (hm₂ : Y₂ κ z ∈ G.lie)
    (h₁ : a0 S * ‖Y₁ κ z‖ ≤ 1 / 32) (h₂ : a0 S * ‖Y₂ κ z‖ ≤ 1 / 32) :
    RetainedSmallField.movedForm S Y₂ (-Y₁) κ z ∈ G.lie ∧
      expMul (aC S) Y₂ V κ z =
        expMul (aC S) (RetainedSmallField.movedForm S Y₂ (-Y₁)) (expMul (aC S) Y₁ V) κ z := by
  have hn : a0 S * ‖(-Y₁) κ z‖ ≤ 1 / 32 := by rwa [Pi.neg_apply, Pi.neg_apply, norm_neg]
  refine ⟨movedForm_mem_lie hG (a0_pos S) hm₂ ((G.lieSubmodule hG).neg_mem hm₁) (by linarith), ?_⟩
  have e : expU ((Complex.I * aC S) • RetainedSmallField.movedForm S Y₂ (-Y₁) κ z) =
      expU ((Complex.I * aC S) • Y₂ κ z) * expU ((Complex.I * aC S) • (-Y₁) κ z) :=
    expU_psiField (a0_pos S) (by linarith) (by linarith)
  simp only [expMul]
  rw [e, Pi.neg_apply, Pi.neg_apply, smul_neg, expU_neg]
  group

namespace Lattices.SeqDom.IsLocalShift

variable {N : ℕ} {G : GaugeGroup N} {A : SeqDom}

local notation "Fine" => SequenceAverages.N0

/-- **The move `𝐀ᴾ` of run A** (Supplement, the proof of `lem:moved-families`, and
`lem:moved-image`): the form of `lem:product-field` with
`e^{ia₀𝐀ᴾ} = e^{ia₀Y_U(Z₂)}e^{-ia₀Y_U(Z₁)}`, for two fields `Z₁`, `Z₂` of run B over `U`. -/
def averagedMove (s : A.IsLocalShift) (U : Config N (Fine s.fine))
    (Z₁ Z₂ : Form1 N (Fine s.fine)) : Form1 N (Fine A) :=
  RetainedSmallField.movedForm A (firstMovedField U (aC s.fine) Z₂)
    (-firstMovedField U (aC s.fine) Z₁)

variable [NeZero N] {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}
  {U : Config N (Fine s.fine)}

/-- The configuration of a pull-back (Supplement `eq:pull-back`) depends on the field of the forms
only, so it is that of the real pair with this field. -/
theorem cfg_pullForms (s : A.IsLocalShift) (hG : G.LieInput) (U : Config N (Fine s.fine))
    (F : BaseForms N s.fine) (V : Config N (Fine A)) :
    (s.pullForms U (s.torusLiftT U) F).cfg V = (s.realPull hG U F.A).cfg V := by
  simp only [BaseForms.cfg, realPull, pullForms_A, realForms]

/-- **The configurations of the two pull-backs differ by the move `𝐀ᴾ`** (Supplement
`lem:moved-image`, `V₂ = e^{ia₀𝐀ᴾ}V₁`): at every bond with the first end within one step of `X`,
`𝐀ᴾ` has its value in `𝔤` and the identity holds, for two real fields of run B with small field
bounds on `X⁺`. -/
theorem exists_cfg_realPull_eq_expMul_averagedMove (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (Fine s.fine)}
        {αr ρ : ℝ}, IsRegularAverageSetting G s j X U αr → αr + ρ ≤ c →
      ∀ {Z₁ Z₂ : Form1 N (Fine s.fine)},
      RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z₁ →
      RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z₂ →
      ∀ κ z, (∃ x' ∈ fineSet A X, dinf z x' ≤ 1) →
        s.averagedMove U Z₁ Z₂ κ z ∈ G.lie ∧
          (s.realPull hG U Z₂).cfg (s.twoRunAverage U) κ z =
            expMul (aC A) (s.averagedMove U Z₁ Z₂)
              ((s.realPull hG U Z₁).cfg (s.twoRunAverage U)) κ z := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_realPull_values_near hG hGc L hL
  refine ⟨min c (1 / (32 * (C + 1))), by positivity, ?_⟩
  intro A s hAL j X U αr ρ h hr Z₁ Z₂ h₁ h₂ κ z hz
  obtain ⟨hr₁, hr₂⟩ := le_min_iff.1 hr
  obtain ⟨ν, hν⟩ := exists_ne κ
  have ha := a0_pos A
  have hr₀ : 0 ≤ αr + ρ := add_nonneg h.nonneg h₁.nonneg
  have hsmall : C * (αr + ρ) ≤ 1 / 32 := by
    rw [le_div_iff₀ (by positivity)] at hr₂
    nlinarith
  have hY {Z} (hZ : RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z) :
      (s.realPull hG U Z).A κ z ∈ G.lie ∧ a0 A * ‖(s.realPull hG U Z).A κ z‖ ≤ 1 / 32 := by
    obtain ⟨hm, hs⟩ := H s hAL h hr₁ Z hZ κ ν z hν.symm hz
    exact ⟨(hm κ z (plaqBond_1 _ _ _)).2,
      ((mul_le_mul_of_nonneg_right (a0_le_sp j) (norm_nonneg _)).trans hs).trans hsmall⟩
  obtain ⟨hm₁, hs₁⟩ := hY h₁
  obtain ⟨hm₂, hs₂⟩ := hY h₂
  exact expMul_movedForm_neg hG (s.twoRunAverage U) hm₁ hm₂ hs₁ hs₂

/-- **The image of a moved pair is a moved pair up to `f_{𝔰_δ}`** (Supplement `lem:moved-image`,
for the forms of `lem:moved-families` at one real parameter). With `V₁`, `S₁` the two entries of
the pull-back of the first endpoint and `𝐀ᴾ = averagedMove`: at the bonds with the first end within
one step of `X` the form `𝐀ᴾ` has its values in `𝔤` and the configuration of the pull-back of the
second endpoint is `e^{ia₀𝐀ᴾ}V₁`; at the bonds with the first end in `X` its second entry is the
second entry of the moved pair of `(V₁, S₁)` by `𝐀ᴾ` with `ψ' = 0`, plus `f_{𝔰_δ}`; and the forms
`𝔰_δ` are those of `exists_pullForms_second_movedPair_sub`. -/
theorem exists_pullForms_second_eq_movedSecond (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
      ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (Fine s.fine)}
        {αr ρ : ℝ}, IsRegularAverageSetting G s j X U αr → αr + ρ ≤ c →
      ∀ (F : BaseForms N s.fine) (B : Form1 N (Fine s.fine)),
      sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) B ≤ 1 / 8 →
      (∀ Z ∈ ({F.A, (F.curvatureMove hG U B).A} : Set (Form1 N (Fine s.fine))),
        RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z) →
      (∀ κ z, (∃ x' ∈ fineSet A X, dinf z x' ≤ 1) →
        s.averagedMove U F.A (F.curvatureMove hG U B).A κ z ∈ G.lie ∧
          (s.pullForms U (s.torusLiftT U) (F.curvatureMove hG U B)).cfg (s.twoRunAverage U) κ z =
            expMul (aC A) (s.averagedMove U F.A (F.curvatureMove hG U B).A)
              ((s.pullForms U (s.torusLiftT U) F).cfg (s.twoRunAverage U)) κ z) ∧
      ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 →
      ∃ E : BaseForms N A,
        (∀ μ, ∀ x ∈ fineSet A X,
          (s.pullForms U (s.torusLiftT U) (F.curvatureMove hG U B)).second (s.twoRunAverage U) μ x =
            movedSecond A hG ((s.pullForms U (s.torusLiftT U) F).cfg (s.twoRunAverage U))
              ((s.pullForms U (s.torusLiftT U) F).second (s.twoRunAverage U))
              (s.averagedMove U F.A (F.curvatureMove hG U B).A) 0 μ x +
            E.second (s.twoRunAverage U) μ x) ∧
        IsRealDivergenceFormsOn hG β X (s.twoRunAverage U) j (imageSize A j β C (αr + ρ)) E := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_pullForms_second_movedPair_sub hG hGc L hL
  obtain ⟨d, hd, HA⟩ := exists_cfg_realPull_eq_expMul_averagedMove hG hGc L hL
  refine ⟨min c d, C, by positivity, hC, ?_⟩
  intro A s hAL j X U αr ρ h hr F B hB hZ
  obtain ⟨hr₁, hr₂⟩ := le_min_iff.1 hr
  have hA := HA s hAL h hr₂ (hZ F.A (by simp)) (hZ (F.curvatureMove hG U B).A (by simp))
  simp only [cfg_pullForms s hG]
  refine ⟨hA, fun {β} hβ ↦ ?_⟩
  obtain ⟨⟨E, hE, he⟩, -⟩ := H s hAL h hr₁ F B hB hZ hβ
  refine ⟨E, fun μ x hx ↦ ?_, he⟩
  have hJ := current_congr_of_dinf_le_one (aC A) hG μ fun κ z hz ↦ (hA κ z ⟨x, hx, hz⟩).2
  rw [hE μ x hx, movedSecond_zero, hJ]

end Lattices.SeqDom.IsLocalShift

end CoreLean
