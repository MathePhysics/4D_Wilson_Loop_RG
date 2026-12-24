module

public import CoreLean.NearDataDeriv
public import CoreLean.RetainedNearSetting

@[expose] public section

/-! # `lem:near-part-space`: two preparations

* `scaled_field`: for `t ∈ [0, 1]` the field `t𝐀₀` satisfies `eq:near-field` with the number of `𝐀₀` (`field_line`
  from the zero form, whose quantities vanish: `form1_zero_bounds`).
* `NCHyp.mono_CΦ`: the hypotheses (a), (b), (c) of `lem:near-cancellation` with a number `C_Φ` hold with every larger
  number (each bound in which `C_Φ` enters increases with it). `lem:jet-cancellation` asks `C_Φ ⩾ 1`, which the proof
  of `lem:near-part-space` uses ("`1/r ⩽ K₀` since `C_Φ ⩾ 1`"). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The zero `1`-form has the quantities `0`. -/
theorem form1_zero_bounds (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sp S.L S.k n * sup1On S X (0 : Form1 N (SequenceAverages.N0 S)) ≤ ρ ∧
      sp S.L S.k n ^ 2 * supGradOn S X (fun _ _ => 1) (0 : Form1 N (SequenceAverages.N0 S)) ≤ ρ ∧
      sp S.L S.k n ^ 2 * holderGradOn S X n (fun _ _ => 1) β (0 : Form1 N (SequenceAverages.N0 S)) ≤ ρ := by
  have h1 : sup1On S X (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
    (supOn_le_iff le_rfl).2 fun _ _ => by simp
  have hg : Transports.gradU (aC S) (fun _ _ => (1 : Matˣ)) (0 : Form1 N (SequenceAverages.N0 S)) =
      fun _ _ => 0 := by
    funext q x
    simp [Transports.gradU, Dfw, Ad]
  have h2 : supGradOn S X (fun _ _ => 1) (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
    (supOn_le_iff le_rfl).2 fun q _ => by rw [hg]; simp
  have h3 : holderGradOn S X n (fun _ _ => 1) β (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 := by
    unfold holderGradOn
    rw [hg]
    exact (holderNormOn_le_iff le_rfl).2 fun _ x x' γ _ _ _ _ => by simp [Ad]
  have hs1 : 0 ≤ sp S.L S.k n := (Lattices.sp_pos (k := S.k) S.Lpos n).le
  have hs : 0 ≤ sp S.L S.k n ^ 2 := sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_left h1 hs1).trans (by rw [mul_zero]; exact hρ),
    (mul_le_mul_of_nonneg_left h2 hs).trans (by rw [mul_zero]; exact hρ),
    (mul_le_mul_of_nonneg_left h3 hs).trans (by rw [mul_zero]; exact hρ)⟩

/-- **`t𝐀₀` satisfies `eq:near-field` with the number of `𝐀₀`** for `t ∈ [0, 1]`. -/
theorem scaled_field (S : SeqDom) (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β : ℝ)
    (A₀ : Form1 N (SequenceAverages.N0 S)) {α : ℝ} (hα : 0 ≤ α)
    (h1 : sp S.L S.k n * sup1On S X A₀ ≤ α) (h2 : sp S.L S.k n ^ 2 * supGradOn S X (fun _ _ => 1) A₀ ≤ α)
    (h3 : sp S.L S.k n ^ 2 * holderGradOn S X n (fun _ _ => 1) β A₀ ≤ α) (hAl : ∀ μ x, A₀ μ x ∈ G.lieC)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sp S.L S.k n * sup1On S X ((t : ℂ) • A₀) ≤ α ∧
      sp S.L S.k n ^ 2 * supGradOn S X (fun _ _ => 1) ((t : ℂ) • A₀) ≤ α ∧
      sp S.L S.k n ^ 2 * holderGradOn S X n (fun _ _ => 1) β ((t : ℂ) • A₀) ≤ α ∧
      ∀ μ x, ((t : ℂ) • A₀) μ x ∈ G.lieC := by
  obtain ⟨z1, z2, z3⟩ := form1_zero_bounds (N := N) S X n β (le_refl (0 : ℝ))
  have h0l : ∀ μ x, (0 : Form1 N (SequenceAverages.N0 S)) μ x ∈ G.lieC := fun μ x =>
    (G.lieCSubmodule hG).zero_mem
  obtain ⟨l1, l2, l3, l4⟩ := field_line S hG X n β 0 A₀ le_rfl hα z1 z2 z3 h1 h2 h3 h0l hAl (t : ℂ)
  rw [zero_add] at l1 l2 l3 l4
  have hn : ‖(t : ℂ)‖ * α ≤ α := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_of_le_one_left hα ht1
  rw [zero_add] at l1 l2 l3
  exact ⟨l1.trans hn, l2.trans hn, l3.trans hn, l4⟩

end RetainedSmallField

namespace RetainedNear

open VanishingMoments

variable {N : ℕ} {G : GaugeGroup N}

/-- **The hypotheses of `lem:near-cancellation` hold with every larger `C_Φ`.** -/
theorem NCHyp.mono_CΦ {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*} [Fintype Ed] [DecidableEq Ed]
    {Γ : NCGraph q R Ed} {ι : Type*} [Fintype ι] {δ r CΦ CΦ' Φ0 ϑ : ℝ} {Xs : ι → Set P}
    {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ} (H : NCHyp hG Γ δ r CΦ Φ0 ϑ Xs Wf Φx) (hr : 0 < r) (hCΦ : 0 ≤ CΦ)
    (hle : CΦ ≤ CΦ') (hΦ0 : 0 ≤ Φ0) (hϑ : 0 ≤ ϑ) : NCHyp hG Γ δ r CΦ' Φ0 ϑ Xs Wf Φx := by
  have hq : CΦ / r ≤ CΦ' / r := div_le_div_of_nonneg_right hle hr.le
  have hq0 : 0 ≤ CΦ / r := div_nonneg hCΦ hr.le
  obtain ⟨K, hK, hKm, ε, hε⟩ := H.kernel
  refine ⟨H.X_ne, H.X_bdd, H.anal, H.inv, H.d1, H.d2, fun X m hm1 hm4 B'' hB Bs i D hD => ?_, H.Φx_nonneg,
    H.sum1, H.sum2, ⟨K, fun μ ν z => ?_, hKm, ε, fun b c hb => ⟨(hε b c hb).1, ?_⟩⟩⟩
  · refine (H.bnd X m hm1 hm4 B'' hB Bs i D hD).trans ?_
    have h0 := H.Φx_nonneg X
    have hp : (CΦ / r) ^ m ≤ (CΦ' / r) ^ m := pow_le_pow_left₀ hq0 hq m
    have he : 0 ≤ Real.exp (-δ * D) * ∏ j, ‖Bs j‖ := by positivity
    calc Φx X * (CΦ / r) ^ m * Real.exp (-δ * D) * ∏ j, ‖Bs j‖
        = Φx X * (CΦ / r) ^ m * (Real.exp (-δ * D) * ∏ j, ‖Bs j‖) := by ring
      _ ≤ Φx X * (CΦ' / r) ^ m * (Real.exp (-δ * D) * ∏ j, ‖Bs j‖) := by gcongr
      _ = Φx X * (CΦ' / r) ^ m * Real.exp (-δ * D) * ∏ j, ‖Bs j‖ := by ring
  · refine (hK μ ν z).trans ?_
    have hp : (CΦ / r) ^ 2 ≤ (CΦ' / r) ^ 2 := pow_le_pow_left₀ hq0 hq 2
    gcongr
  · refine (hε b c hb).2.trans ?_
    have hp : (CΦ / r) ^ 2 ≤ (CΦ' / r) ^ 2 := pow_le_pow_left₀ hq0 hq 2
    gcongr

end RetainedNear
end CoreLean

end
