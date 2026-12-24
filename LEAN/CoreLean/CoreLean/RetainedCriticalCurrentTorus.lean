module

public import CoreLean.RetainedCriticalCurrentBound
public import CoreLean.RetainedVariationalProblem
public import CoreLean.RetainedInteriorAveragesStep

@[expose] public section

/-! The critical-current estimate when the support is the whole torus. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  BlockFormDirichlet LayerBump ConcretePairing PairConcrete
open LatticePaths BlockHolonomies SFBounds RegularAverages WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- The full support carries all the plaquettes and recovers the actual current. -/
theorem supportCurrent_univ (S : SeqDom) (hG : G.LieInput) (U : Cfg[S]) :
    supportCurrent S hG Set.univ U = current (aC S) hG U := by
  unfold supportCurrent current
  congr 1
  funext μ ν x
  simp [supportCurvature, PlaqIn]

private theorem current_retained_univ (S : SeqDom) (c : LBond S) :
    c ∈ retainedLayerBonds S (S.ef '' (Set.univ : Set Fine[S])) := by
  have he : S.ef (ynext S c.scale (initialFine S c) c.val.2.2) =
      S.bend c.scale c.val.2.1 c.val.2.2 := by
    rw [ef_ynext, ef_initialFine]
    rfl
  exact ⟨⟨initialFine S c, Set.mem_univ _, ef_initialFine S c⟩,
    ⟨_, Set.mem_univ _, he⟩⟩

-- Choose a common radius before the sequence and instantiate the physical test bound.
/-- The torus test-field inverse supplies both real surjectivity and the
critical-current bound at the same radius. -/
private theorem retained_current_torus_setup (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ εb CJ : ℝ, 0 < εb ∧ εb ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧ 0 ≤ CJ ∧
      ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ εb →
        (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j)
          (εp * (a0 S / sp S.L S.k j) ^ 2)) →
        (∀ ξ : LBond S → Mat, (∀ c, ξ c ∈ G.lie) →
          ∃ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) ∧ Qseq S (fun _ => True) logUnit U A = ξ) ∧
        (CriticalField S hG U →
          ∀ j ≤ S.k, ∀ μ x, x ∈ bondsOf (S.toDomSeq.Ω j) μ →
            ‖current (aC S) hG U μ x‖ ≤ CJ * εp / sp S.L S.k j ^ 3) := by
  classical
  obtain ⟨cf, C3, hcf, _, hC3, hField⟩ :=
    retained_function_field G hGc hG L hL (c4 := 1) (CQ := 3) (by norm_num) le_rfl
  obtain ⟨dr, hdr, hReal⟩ := Qseq_mem_lie_of_plaquettes_uniform_active G hGc hG L hL
  obtain ⟨dq, hdq, hRow⟩ := Qat_norm_le_of_plaquettes_uniform_active G hGc L hL
  let C₀ := 19 * Real.sqrt N * (C3 + 192) * 1280 * (L : ℝ)^2
  let K₁ := 3 * 1280 * (L : ℝ)^(-4 : ℤ)
  let Cinv := 2 * (1 + 8 * (L : ℝ) * K₁)
  let C₁ := 18 * Real.sqrt N * (L : ℝ)^2
  let C₂ := 8 * C₀ * (1 + 8 * (L : ℝ) * K₁)
  let r := min (min cf dr) dq
  let s := 1 / (2 * (C₁ + C₂ + 1))
  let b := blockFormPlaquetteThresholdFor hG hGc L hL
  let εb := min b (min r s)
  let CJ := (N : ℝ) * (64 * 1280 * (L : ℝ)^2) * Cinv * (24 * (L : ℝ)^3 * 3)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hCinv : 0 ≤ Cinv := by dsimp only [Cinv]; positivity
  have hb : 0 < b := blockFormPlaquetteThresholdFor_pos hG hGc L hL
  refine ⟨εb, CJ, lt_min hb (lt_min (lt_min (lt_min hcf hdr) hdq) (by dsimp only [s]; positivity)),
    min_le_left _ _, by dsimp only [CJ]; positivity, ?_⟩
  intro S hSL hRM U hU εp hεp hεb hP
  have hεr : εp ≤ r := hεb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : εp ≤ s := hεb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hF := hField S hSL hRM U hU hεp
    (hεr.trans ((min_le_left _ _).trans (min_le_left _ _))) hP
  have hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l :=
    fun _ hl => RetainedInteriorAveragesStep.level_size S hl
  have hsmall := (le_div_iff₀ (show 0 < 2 * (C₁ + C₂ + 1) by positivity)).mp hεs
  have hGrad : 18 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1 := by
    rw [hSL]
    change C₁ * εp ≤ 1
    nlinarith only [hsmall, mul_nonneg hC₂ hεp, hεp]
  have hTest :
      (8 * (C₀ * εp)) * (1 + 8 * (S.L : ℝ) * K₁) ≤ 1 / 2 := by
    rw [hSL, show 8 * (C₀ * εp) * (1 + 8 * (L : ℝ) * K₁) = C₂ * εp by unfold C₂; ring]
    nlinarith only [hsmall, mul_nonneg hC₁ hεp, hεp]
  have hRealRow (A : Forms[S]) (hA : ∀ μ x, A μ x ∈ G.lie) (c : LBond S) :
      Qseq S (fun _ => True) logUnit U A c ∈ G.lie :=
    hReal S hSL hRM hn U hU hεp
      (hεr.trans ((min_le_left _ _).trans (min_le_right _ _))) hP A hA c
  have hSameEntry (d c : LBond S) (Z : Mat) : ‖sameScaleEntry S U d c Z‖ ≤ (C₀ * εp) * ‖Z‖ := by
    by_cases he : sameScaleEntry S U d c = 0
    · simp [he, mul_nonneg (mul_nonneg hC₀ hεp) (norm_nonneg _)]
    · have h := (hF.same_scale_entry d c he).2 Z
      rw [hSL] at h
      exact h.trans_eq (by unfold C₀; ring)
  have hRaiseEntry (d c : LBond S) (Z : Mat) : ‖raisingEntry S U d c Z‖ ≤ K₁ * ‖Z‖ := by
    by_cases he : raisingEntry S U d c = 0
    · simp [he, mul_nonneg hK₁ (norm_nonneg _)]
    · have h := (hF.raising_entry d c he).2 Z
      rw [hSL] at h
      exact h
  constructor
  · intro ξ hξ
    obtain ⟨ν, hν, _, hQν, _⟩ := criticalCurrent_test_preimage S hG Set.univ U hU hRM hn
      (fun A hA c _ => hRealRow A hA c) (mul_nonneg hC₀ hεp) hK₁
      (fun d _ c _ => hSameEntry d c) (fun d _ c _ => hRaiseEntry d c)
      hTest ξ hξ (by simp)
    exact ⟨field S U ν, hF.field_mem_lie ν hν, funext fun c => hQν c (Set.mem_univ _)⟩
  intro hcrit j hj μ x hx
  rw [← supportCurrent_univ S hG U]
  have h := supportCurrent_bound_of_local_tests hG Set.univ U
    (by intro c _; simp [CriticalCurrentSupport, Set.subset_univ, bondsOf])
    hU hRM hn hεp (K := 3) (K₀ := C₀ * εp) (K₁ := K₁)
    (by norm_num) (mul_nonneg hC₀ hεp) hK₁
    (by simpa only [Set.univ_inter] using hP)
    (fun A hA c _ => hRealRow A hA c)
    (fun A c _ => by
      have e := hRow S hSL hRM hn U hU hεp (hεr.trans (min_le_right _ _)) hP A
        (rowIndex S c) (rowIndex_mem S c)
      rwa [← qseq_rowIndex S U A c] at e)
    (fun d _ c _ => hSameEntry d c)
    (fun d _ c _ => hRaiseEntry d c)
    hTest
    (fun c _ i κ y _ Z =>
      (gradientTerm_bound S hRM U hU hεp hGrad hP c i κ y Z).trans
        (mul_le_mul_of_nonneg_left (hs_le_opNorm (NeZero.pos N) Z) (by positivity [c.ac_pos])))
    (fun A hA _ hq => by
      rw [supportCurrent_univ]
      exact hcrit A hA (funext fun c => hq c (current_retained_univ S c)))
    j μ x (by simpa only [Set.univ_inter] using hx)
  rw [hSL] at h
  simpa only [hSL, CJ, Cinv] using h

/-- The whole-torus clause of the retained critical-current lemma. -/
theorem retained_critical_current_torus (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ εb CJ : ℝ, 0 < εb ∧ εb ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧ 0 ≤ CJ ∧
      ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ εb →
        (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j)
          (εp * (a0 S / sp S.L S.k j) ^ 2)) →
        CriticalField S hG U →
        ∀ j ≤ S.k, ∀ μ x, x ∈ bondsOf (S.toDomSeq.Ω j) μ →
          ‖current (aC S) hG U μ x‖ ≤ CJ * εp / sp S.L S.k j ^ 3 := by
  obtain ⟨εb, CJ, hb, hb', hCJ, h⟩ := retained_current_torus_setup hG hGc L hL
  exact ⟨εb, CJ, hb, hb', hCJ, fun S hSL hRM U hU _ hε hle hP => (h S hSL hRM U hU hε hle hP).2⟩

/-- The real Lie-valued torus average has an exact Lie-valued preimage for
each datum under the scale-dependent plaquette hypothesis. -/
theorem retained_Qseq_surjective_torus (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ εb : ℝ, 0 < εb ∧ εb ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧
      ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ εb →
        (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j)
          (εp * (a0 S / sp S.L S.k j) ^ 2)) →
        ∀ ξ : LBond S → Mat, (∀ c, ξ c ∈ G.lie) →
          ∃ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) ∧ Qseq S (fun _ => True) logUnit U A = ξ := by
  obtain ⟨εb, _, hb, hb', _, h⟩ := retained_current_torus_setup hG hGc L hL
  exact ⟨εb, hb, hb', fun S hSL hRM U hU _ hε hle hP => (h S hSL hRM U hU hε hle hP).1⟩

end

end CoreLean.RetainedVariational
