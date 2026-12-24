module

public import CoreLean.RetainedCriticalCurrentSupportedEntries
public import CoreLean.RetainedCriticalCurrentSupportedGradient
public import CoreLean.RetainedCriticalCurrentSupportLocality
public import CoreLean.RetainedCriticalCurrentBound
public import CoreLean.RetainedInteriorAveragesStep

@[expose] public section

/-! The critical current estimate for the retained bonds of any support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths
  BlockFormDirichlet LayerBump SFBounds BlockHolonomies RelativeAverage ConcretePairing PairConcrete
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Form[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))
local notation "Q[" S "," V "]" => Qseq S (fun _ => True) logUnit V

/-- The supported physical averaging range and critical-current bound at the common test-field radius. -/
theorem retained_supported_test_operator (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ εb CJ : ℝ, 0 < εb ∧ εb ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧ 0 ≤ CJ ∧
      ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (W : Set Fine[S]) (V : Cfg[S]), CriticalCurrentSupport S W V → LatticeKappa.IsGField G V →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ εb →
      (∀ j ≤ S.k, PlaqBoundHS V (W ∩ S.toDomSeq.Ω j)
        (εp * (a0 S / sp S.L S.k j) ^ 2)) →
      let D := retainedLayerBonds S (S.ef '' W)
      (∀ A : Form[S], (∀ i x, A i x ∈ G.lie) → ∀ c ∈ D, Q[S,V] A c ∈ G.lie) ∧
      (∀ ξ : LBond S → Mat, (∀ c, ξ c ∈ G.lie) → (∀ c ∉ D, ξ c = 0) →
        ∃ A : Form[S], (∀ i x, A i x ∈ G.lie) ∧ (∀ i x, x ∉ bondsOf W i → A i x = 0) ∧
          ∀ c ∈ D, Q[S,V] A c = ξ c) ∧
      ((∀ A : Form[S], (∀ i x, A i x ∈ G.lie) →
        (∀ i x, x ∉ bondsOf W i → A i x = 0) →
        (∀ c ∈ D, Q[S,V] A c = 0) →
        pairForm1 (aC S) A (supportCurrent S hG W V) = 0) →
      ∀ j ≤ S.k, ∀ i x, x ∈ bondsOf (W ∩ S.toDomSeq.Ω j) i →
        ‖supportCurrent S hG W V i x‖ ≤ CJ * εp / sp S.L S.k j ^ 3) := by
  obtain ⟨d, C, hd, hC, hrows⟩ := supportedRow_analytic_bounds hG hGc L hL
  let K := 19 * Real.sqrt N * (L : ℝ)^2
  let K₀ := (C + 264) * K * 1280
  let K₁ := 3 * 1280 * ((L : ℝ)^4)⁻¹
  let Cg := 18 * Real.sqrt N * (L : ℝ)^2
  let Ci := 8 * K₀ * (1 + 8 * (L : ℝ) * K₁)
  let r := min (min d (1 / 32)) (1 / (C + 1)) / (K + 1)
  let s := 1 / (2 * (Cg + Ci + 1))
  let b := blockFormPlaquetteThresholdFor hG hGc L hL
  let εb := min b (min r s)
  let CJ := (N : ℝ) * (64 * 1280 * (L : ℝ)^2) * (2 * (1 + 8 * (L : ℝ) * K₁)) *
    (24 * (L : ℝ)^3 * 3)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hCg : 0 ≤ Cg := by dsimp [Cg]; positivity
  have hCi : 0 ≤ Ci := by dsimp [Ci]; positivity
  have hr : 0 < r := div_pos (lt_min (lt_min hd (by norm_num)) (by positivity)) (by positivity)
  have hs : 0 < s := by dsimp [s]; positivity
  have hb : 0 < b := blockFormPlaquetteThresholdFor_pos hG hGc L hL
  refine ⟨εb, CJ, lt_min hb (lt_min hr hs), min_le_left _ _, by dsimp [CJ]; positivity, ?_⟩
  intro S hSL hRM W V hWV hV εp hεp hεb hPV D
  have hn (l : ℕ) (hl : l < S.k) : 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l :=
    RetainedInteriorAveragesStep.level_size S hl
  have hrε : εp ≤ r := hεb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsε : εp ≤ s := hεb.trans ((min_le_right _ _).trans (min_le_right _ _))
  let ε := K * εp
  have hε : 0 ≤ ε := mul_nonneg hK hεp
  have hre : ε ≤ min (min d (1 / 32)) (1 / (C + 1)) := by
    have ht := (le_div_iff₀ (show 0 < K + 1 by positivity)).mp hrε
    change εp * (K + 1) ≤ _ at ht
    dsimp [ε]
    linarith only [ht, hεp]
  have hεd := hre.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε32 := hre.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hCe : C * ε ≤ 1 := by
    have ht := (le_div_iff₀ (show 0 < C + 1 by positivity)).mp (hre.trans (min_le_right _ _))
    nlinarith only [ht, hε]
  have hSmall : 12 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1 / 4 := by
    rw [hSL]
    change 19 * Real.sqrt N * (L : ℝ)^2 * εp ≤ 1 / 32 at hε32
    nlinarith only [hε32, show 0 ≤ Real.sqrt N * (L : ℝ)^2 * εp by positivity]
  have hbound := (le_div_iff₀ (show 0 < 2 * (Cg + Ci + 1) by positivity)).mp hsε
  have hGrad : 18 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1 := by
    rw [hSL]
    change Cg * εp ≤ 1
    nlinarith only [hbound, mul_nonneg hCi hεp, hεp]
  have hTest : (8 * (K₀ * εp)) * (1 + 8 * (S.L : ℝ) * K₁) ≤ 1 / 2 := by
    rw [hSL, show 8 * (K₀ * εp) * (1 + 8 * (L : ℝ) * K₁) = Ci * εp by dsimp [Ci]; ring]
    nlinarith only [hbound, mul_nonneg hCg hεp, hεp]
  have hGauge (c : LBond S) (hc : c ∈ D) (hp : 0 < c.scale) :=
    currentRow_gauge_on_support S hRM V hV hWV hεp hSmall hPV c hc hp
  let u (c : LBond S) (hc : c ∈ D) (hp : 0 < c.scale) := (hGauge c hc hp).choose
  have hu (c : LBond S) (hc : c ∈ D) (hp : 0 < c.scale) := (hGauge c hc hp).choose_spec.1
  have hlogs (c : LBond S) (hc : c ∈ D) (hp : 0 < c.scale)
      (t : Bond (SequenceAverages.N0 S)) (h₀ : t.site ∈ Xc S c.scale (initialFine S c) c.val.2.2)
      (h₁ : t.plus ∈ Xc S c.scale (initialFine S c) c.val.2.2) :
      ∃ X : Mat, (V.gauge (u c hc hp)).val t = expU (Complex.I • X) ∧
        ‖X‖ ≤ ε * ((S.L : ℝ)^c.scale)⁻¹ := by
    obtain ⟨X, hX, hXn⟩ := (hGauge c hc hp).choose_spec.2 t h₀ h₁
    refine ⟨X, hX, ?_⟩
    simpa only [ε, K, hSL] using hXn
  have hAverages (c : LBond S) (hc : c ∈ D) (hp : 0 < c.scale) :=
    hrows S hSL hn V hV c (u c hc hp) (hu c hc hp) hε hεd (by
      intro e he
      have et := (Finset.mem_filter.mp he).2
      exact hlogs c hc hp ⟨e.1, e.2, true⟩ et.1 et.2)
  have hReal (A : Form[S]) (hA : ∀ i x, A i x ∈ G.lie) (c : LBond S) (hc : c ∈ D) :
      Q[S, V] A c ∈ G.lie := by
    by_cases h₀ : c.scale = 0
    · rw [Qseq_scale_zero _ _ _ _ _ _ h₀]
      exact hA _ _
    exact (hAverages c hc (Nat.pos_of_ne_zero h₀)).2.2 A hA
  have hRow (A : Form[S]) (c : LBond S) (hc : c ∈ D) :
      ‖Q[S, V] A c‖ ≤ 3 * (((S.L : ℝ)^c.scale)^4)⁻¹ *
        ∑ e ∈ Bq S c.scale (initialFine S c) c.val.2.2, ‖A e.2 e.1‖ := by
    by_cases h₀ : c.scale = 0
    · have e : Q[S, V] A c = Q[S, oneC] A c := by
        rw [Qseq_scale_zero _ _ _ _ _ _ h₀, Qseq_scale_zero _ _ _ _ _ _ h₀]
      rw [e, qseq_rowIndex]
      exact (Qat_one_le_active S A (rowIndex_mem S c) hn).trans (by gcongr; norm_num)
    have hp := Nat.pos_of_ne_zero h₀
    exact supportedRow_norm S hn V c (u c hc hp) (hu c hc hp) hCe
      (hAverages c hc hp).1 (hAverages c hc hp).2.1 A
  have hE₀ (b : LBond S) (hb : b ∈ D) (c : LBond S) (hc : c ∈ D) (Z : Mat) :
      ‖sameScaleEntry S V b c Z‖ ≤ (K₀ * εp) * ‖Z‖ := by
    have hzero : 0 ≤ (K₀ * εp) * ‖Z‖ := by positivity
    by_cases h₀ : b.scale = 0
    · simpa [sameScaleEntry_scale_zero S V b c h₀] using hzero
    by_cases hj : c.scale = b.scale
    · have hp := Nat.pos_of_ne_zero h₀
      have hpc : 0 < c.scale := hj ▸ hp
      have ht := supportedSameScaleEntry_bound S hn V hV b c hp hj
        (u b hb hp) (u c hc hpc) (hu b hb hp) (hu c hc hpc)
        (by intro h; subst c; rfl) hC hε hε32 (hlogs b hb hp) (hlogs c hc hpc)
        (hAverages b hb hp).1 (hAverages b hb hp).2.1 Z
      exact ht.trans_eq (by dsimp [ε, K₀]; ring)
    have hbc : c ≠ b := fun h => hj (congrArg LBond.scale h)
    simpa [sameScaleEntry_apply, hj, hbc] using hzero
  have hE₁ (b : LBond S) (hb : b ∈ D) (c : LBond S) (_ : c ∈ D) (Z : Mat) :
      ‖raisingEntry S V b c Z‖ ≤ K₁ * ‖Z‖ := by
    by_cases hj : c.scale + 1 = b.scale
    · rw [raisingEntry_apply_of_next S V b c hj]
      have ht := raisingEntry_bound_at S V hV (CQ := 3) (by norm_num) b c hj
        (fun A => by simpa only [qseq_rowIndex] using hRow A b hb) Z
      simpa only [K₁, hSL] using ht
    have ht : 0 ≤ K₁ * ‖Z‖ := by positivity
    simpa [raisingEntry, hj] using ht
  refine ⟨hReal, ?_, ?_⟩
  · intro ξ hξ hξD
    obtain ⟨v, hv, hvD, hvQ, _⟩ := criticalCurrent_test_preimage S hG D V hV hRM hn
      hReal (mul_nonneg hK₀ hεp) hK₁ hE₀ hE₁ hTest ξ hξ hξD
    have hf := (field_dirichlet S hG Set.univ (Set.subset_univ _) V hV v
      (fun _ hc => (hc ⟨Set.mem_univ _, Set.mem_univ _⟩).elim) hv).1
    refine ⟨field S V v, hf, ?_, hvQ⟩
    intro i x hx
    change (∑ c, singleBump S V c (v c) i x) = 0
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c ∈ D
    · exact (hWV c hc).2.2 (v c) i x hx
    · simp [singleBump, hvD c hc, Ad]
  intro hcritV j _ i x hx
  have ht := supportCurrent_bound_of_local_tests hG W V hWV hV hRM hn hεp
    (K := 3) (K₀ := K₀ * εp) (K₁ := K₁) (by norm_num) (mul_nonneg hK₀ hεp) hK₁
    hPV hReal hRow hE₀ hE₁ hTest
    (fun c hc μ κ y _ Z =>
      (supportedGradient_bound S hRM V hV hWV hεp hGrad hPV c hc μ κ y Z).trans
        (mul_le_mul_of_nonneg_left (hs_le_opNorm (NeZero.pos N) Z) (by positivity [c.ac_pos])))
    hcritV j i x hx
  rw [hSL] at ht
  simpa only [CJ, hSL] using ht

-- Select global constants and apply the supported one-bond test.
/-- The Section 9 estimate for the actual masked divergence on a retained
support, with constants uniform in the sequence of domains. -/
theorem retained_critical_current (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) : RetainedCriticalCurrentTheorem hG hGc L hL := by
  obtain ⟨εb, CJ, hεb, hb, hCJ, hTest⟩ := retained_supported_test_operator hG hGc L hL
  refine ⟨εb, CJ, hεb, hb, hCJ, ?_⟩
  intro S hSL hRM W U hW hU εp hεp hεb hP hcrit j hj i x hx
  let V := currentSupportExtension S W U
  let D := retainedLayerBonds S (S.ef '' W)
  have hV : LatticeKappa.IsGField G V := currentSupportExtension_isGField S W U hU
  have hWV : CriticalCurrentSupport S W V := currentSupportExtension_support S hW
  have hPV (l : ℕ) (hl : l ≤ S.k) :
      PlaqBoundHS V (W ∩ S.toDomSeq.Ω l) (εp * (a0 S / sp S.L S.k l)^2) :=
    currentSupportExtension_plaquettes S Set.inter_subset_left (hP l hl)
  have hn (l : ℕ) (hl : l < S.k) : 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l :=
    RetainedInteriorAveragesStep.level_size S hl
  have hcritV (A : Form[S]) (hA : ∀ i x, A i x ∈ G.lie)
      (hAW : ∀ i x, x ∉ bondsOf W i → A i x = 0) (hQ : ∀ c ∈ D, Q[S, V] A c = 0) :
      pairForm1 (PairConcrete.aC S) A (supportCurrent S hG W V) = 0 := by
    have hc : ∀ c ∈ D, Q[S, U] A c = 0 := fun c hc =>
      (currentSupportExtension_Qseq S hn hW A c hc).symm.trans (hQ c hc)
    have ht : supportCurrent S hG W V = supportCurrent S hG W U :=
      funext fun i => funext fun x => currentSupportExtension_current S hG i x
    rw [ht]
    exact hcrit A hA hAW hc
  have ht := (hTest S hSL hRM W V hWV hV hεp hεb hPV).2.2 hcritV j hj i x hx
  rwa [currentSupportExtension_current S hG i x] at ht

end

end CoreLean.RetainedVariational
