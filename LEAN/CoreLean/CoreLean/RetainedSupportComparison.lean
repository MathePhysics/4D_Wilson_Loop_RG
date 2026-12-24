module

public import CoreLean.RetainedSupportMoved
public import CoreLean.RetainedSupportExteriorComparison
public import CoreLean.RetainedSupportedInnerBackground
public import Mathlib.Tactic.Monotonicity.Lemmas

@[expose] public section

/-! The segment estimate for joined supported moves, with their exterior data. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete WalkLocal SmallFieldBlocks
  RetainedGauge BlockFormDirichlet LayerBump LatticeKappa SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "TorS" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => LBond S → Mat
local instance supportComparisonDecEq : DecidableEq (LBond S) := Classical.decEq _

private theorem support_exterior_sub (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω) (B₁ B₂ : Rows) :
    retainedSupportExteriorForm W Ω hΩ (B₂ - B₁) =
      retainedSupportExteriorForm W Ω hΩ B₂ - retainedSupportExteriorForm W Ω hΩ B₁ := by
  classical
  funext i x
  simp only [retainedSupportExteriorForm, Pi.sub_apply]
  split_ifs <;> simp only [Pi.sub_apply, smul_sub, sub_zero]

/-- The comparison estimate for the full moved fields includes both the
physical interior response and the explicit exterior change. -/
theorem retained_support_moved_segment (hG : G.LieInput) (W : Set Fine) (Ω : Set TorS)
    (hΩ : S.IsWide Ω) (U : Cfg) (hU : IsGField G U) (V₀ : LBond S → Matˣ)
    (D : Forms → retainedLayerBonds S Ω → Mat) (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms)
    {r δ βb B₆ B₆' : ℝ} (hδ : 0 < δ) (hB₆ : 0 ≤ B₆)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hSum : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hBackground : RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆')
    (B₁ B₂ : Rows) (hB₁ : ∀ c, B₁ c ∈ G.lieC) (hB₂ : ∀ c, B₂ c ∈ G.lieC) (hNorm₁ : ‖B₁‖ ≤ r) (hNorm₂ : ‖B₂‖ ≤ r)
    (s : Finset (LBond S)) (hs : ∀ c ∉ s, (B₂ - B₁) c = 0) (y : Bp S) (x : Fine) (hx : bc S.toDomSeq x = y.val) :
    let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
    let K := A B₂ - A B₁
    let a := sp S.L S.k (S.toDomSeq.sc y.val)
    let C := B₆ + 48 * Real.exp (4 * δ)
    let M := retainedComparisonMoment S δ s (B₂ - B₁) y
    (a * ‖fun i => K i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U K i x‖ ≤ C * M) ∧
    (a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U K) i x‖ + a^3 * ‖fun i => Lap (aC S) U (K i) x‖ ≤ C * M) ∧
    2 * C * M ≤ 16 * C * (S.toContSeq).c1 (1 / 2) δ *
      Real.exp (-(δ / 2) * retainedDirectionDistance S s y.val) * ‖B₂ - B₁‖ := by
  classical
  intro A K a C M
  let P (B : Rows) := B - retainedSupportExteriorData W Ω B
  let I := retainedSupportedComparisonSolution hG Ω U V₀ D F₀
  let H := I (P B₂) - I (P B₁)
  let E := retainedSupportExteriorForm W Ω hΩ (B₂ - B₁)
  have hK : K = H + E := by
    change (I (P B₂) + retainedSupportExteriorForm W Ω hΩ B₂) -
      (I (P B₁) + retainedSupportExteriorForm W Ω hΩ B₁) = _
    rw [show E = _ from support_exterior_sub W Ω hΩ B₁ B₂]
    dsimp only [H]
    abel
  have hPlie (B : Rows) (hB : ∀ c, B c ∈ G.lieC) (c : LBond S) : P B c ∈ G.lieC := by
    simp only [P, Pi.sub_apply, retainedSupportExteriorData]
    split_ifs
    · rw [sub_self]
      exact (G.lieCSubmodule hG).zero_mem
    · simpa only [sub_zero] using hB c
  have hPdiff (c : LBond S) : (P B₂ - P B₁) c =
      if c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω then 0 else (B₂ - B₁) c := by
    simp only [P, Pi.sub_apply, retainedSupportExteriorData]
    split_ifs <;> simp only [sub_self, sub_zero]
  have hPzero (c : LBond S) (hc : c ∉ s) : (P B₂ - P B₁) c = 0 := by rw [hPdiff, hs c hc, ite_self]
  have hPnorm (c : LBond S) : ‖(P B₂ - P B₁) c‖ ≤ ‖(B₂ - B₁) c‖ := by
    rw [hPdiff]
    split_ifs <;> simp only [norm_zero, norm_nonneg, le_refl]
  have hMoment : retainedComparisonMoment S δ s (P B₂ - P B₁) y ≤ M :=
    Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hPnorm c) (Real.exp_pos _).le
  have hRM₀ : S.L ≤ S.R * S.L ^ S.mM := (by omega : S.L ≤ 2 * S.L).trans hRM
  have hDerivative (B : Rows) (hLie : ∀ c, B c ∈ G.lieC) (hNorm : ‖B‖ ≤ r)
      (c : LBond S) (b : Mat) (hb : b ∈ G.lieC) :
      let ΔB := Pi.single (M := fun _ : LBond S => Mat) c b
      RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖ΔB‖ (fderiv ℂ I B ΔB) := by
    intro ΔB
    have hZero (d : LBond S) (hd : d ≠ c) : ΔB d = 0 := by
      simp only [ΔB, Pi.single_eq_of_ne hd]
    refine (hBackground.2 B hLie hNorm).2.2.2.2 c ΔB (fun d => ?_) hZero
    by_cases hd : d = c
    · subst d
      simpa only [ΔB, Pi.single_eq_same] using hb
    · rw [hZero _ hd]
      exact (G.lieCSubmodule hG).zero_mem
  have hInt := retained_comparison_segment hG U I hδ hB₆ hRM₀ hSum
    (fun B hb hn => (hBackground.2 B hb hn).1) hDerivative
    (P B₁) (P B₂) (hPlie B₁ hB₁) (hPlie B₂ hB₂)
    ((retained_support_inner_data_norm W Ω B₁).trans hNorm₁) ((retained_support_inner_data_norm W Ω B₂).trans hNorm₂)
    s hPzero y x hx
  have hExt := retained_support_exterior_comparison W Ω hΩ U hU hRM (B₂ - B₁) s hs δ hδ.le y x hx
  have hM : 0 ≤ M := by dsimp only [M]; unfold retainedComparisonMoment; positivity
  have hAdd := retained_comparison_sample_add U x a (Lattices.sp_pos S.Lpos _).le H E
  have hInnerBound := mul_le_mul_of_nonneg_left hMoment hB₆
  rw [hK]
  refine ⟨hAdd.1.trans ?_, hAdd.2.trans ?_, ?_⟩
  · have H₁ := hInt.1.trans hInnerBound
    have E₁ := hExt.1
    dsimp only [C]
    linarith only [H₁, E₁, mul_nonneg (Real.exp_pos (4 * δ)).le hM]
  · have H₂ := hInt.2.1.trans hInnerBound
    have E₂ := hExt.2
    dsimp only [C]
    linarith only [H₂, E₂]
  · have hC : 0 ≤ 2 * C := by dsimp only [C]; positivity
    exact (mul_le_mul_of_nonneg_left (retained_comparison_moment_bound S hδ hRM₀ hSum s (B₂ - B₁) y) hC).trans_eq (by ring)

end

end CoreLean.RetainedVariational
