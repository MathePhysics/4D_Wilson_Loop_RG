module

public import CoreLean.RetainedComplexCurrentRow

@[expose] public section

/-! Analyticity of the actual average on the plaquette-only background
hypothesis of the complex-current lemma. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex
  BlockFormDirichlet LayerBump SFBounds SFBox WalkLocal PairConcrete
  BlockHolonomies RelativeAverage LatticePaths MultiscaleAverages Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))
local notation "Q[" S "," V "]" => Qseq S (fun _ => True) logUnit V

/-- A chart on the bonds read by a single averaging row suffices for
analyticity of that row. The other links are extended by the identity. -/
theorem complexCurrent_Qseq_analyticAt_of_row_chart
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (S : SeqDom), S.L = L →
      (∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ (c : LBond S) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
        (U : E → Cfg[S]) (p₀ : E) (u : Fine[S] → GLN), (∀ x, u x ∈ G.carrier) →
      (∀ e ∈ Bq S c.scale (initialFine S c) c.val.2.2,
        AnalyticAt ℂ (fun p => (U p e.2 e.1 : Mat)) p₀) →
      (∀ᶠ p in 𝓝 p₀, ∀ e ∈ Bq S c.scale (initialFine S c) c.val.2.2,
        ∃ X : Mat, ((U p).gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ δ * ((S.L : ℝ)^c.scale)⁻¹) →
      ∀ A : Forms[S], AnalyticAt ℂ (fun p => Q[S, U p] A c) p₀ := by
  classical
  obtain ⟨d₁, hd₁, hGood⟩ := QGood1_of_region_active ((L - 1) / 2) (by omega) G hGc (NeZero.pos N)
  obtain ⟨d₂, hd₂, hCov⟩ := Qseq_gauge_of_box_logs_uniform_active G hGc (NeZero.pos N) L hL
  let d := min d₁ d₂
  have hd : 0 < d := lt_min hd₁ hd₂
  refine ⟨d, hd, ?_⟩
  intro S hSL hn c E _ _ U p₀ u hu hU hNear A
  let B := Bq S c.scale (initialFine S c) c.val.2.2
  let V (p : E) : Cfg[S] := fun i x => if (x, i) ∈ B then ((U p).gauge u) i x else 1
  have hV (i : Fin 4) (x : Fine[S]) : AnalyticAt ℂ (fun p => (V p i x : Mat)) p₀ := by
    by_cases hx : (x, i) ∈ B
    · simp only [V, ite_eq_left hx, Config.gauge, Units.val_mul]
      exact (analyticAt_const.fun_mul (hU (x, i) hx)).fun_mul analyticAt_const
    · simp only [V, ite_eq_right hx]
      exact analyticAt_const
  obtain ⟨X, hX, hXzero, hXnorm⟩ :=
    exists_config_log_of_box S (rowIndex_mem S c) ((U p₀).gauge u) (ε := d) hNear.self_of_nhds
  have hV₀ : V p₀ = cfgX X := by
    funext i x
    by_cases hx : (x, i) ∈ B
    · exact (if_pos hx).trans (hX (x, i) hx).1
    · simp only [V, ite_eq_right hx, cfgX, hXzero (x, i) hx, smul_zero, expU_zero]
  have hCone := hGood S (by simp [hS, hSL]) hn (rowIndex_mem S c) hd.le (min_le_left _ _) hXnorm
  rw [← hV₀, ef_initialFine S c] at hCone
  let F (p : E) := Q[S, V p] (AdF1 u A) c
  have hF : AnalyticAt ℂ F p₀ :=
    SFAnalytic.Qcomp_analyticAt_active V hV hn (AdF1 u A) c.scale c.property.1 _ _ hCone
  have hOut := Ad_analyticAt (W := fun _ => (u (initialFine S c))⁻¹) analyticAt_const hF
  apply hOut.congr
  filter_upwards [hNear] with p hp
  have hVQ : F p = Q[S, (U p).gauge u] (AdF1 u A) c := by
    simp only [F, qseq_rowIndex]
    exact Qat_congr_config_active S hn _ (rowIndex_mem S c) fun e he =>
      if_pos (show e ∈ B from he)
  rw [hVQ, hCov S hSL hn (U p) c u hu hd.le (min_le_right _ _) hp A, Ad_inv_Ad]

/-- The actual layer average is analytic at small physical perturbations.
The same chart gives real Lie preservation when the perturbation is real. -/
theorem complexCurrent_moved_average_analytic_and_real_of_row_plaquettes (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      ComplexCurrentRowPlaquettes S U εp →
      ∀ (A : Forms[S]), (∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ r) →
      ∀ (B : Forms[S]),
        AnalyticAt ℂ (fun X : Forms[S] => Q[S, AverageHolo.moveC U (aC S • X)] B) A ∧
        ((∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
          ∀ c, Q[S, AverageHolo.moveC U (aC S • A)] B c ∈ G.lie) := by
  obtain ⟨d, hd, hChart⟩ := complexCurrent_Qseq_analyticAt_of_row_chart hGc L hL
  obtain ⟨dr, hdr, hReal⟩ := Qseq_mem_lie_of_box_logs_uniform_active G hGc hG L hL
  let K := 19 * Real.sqrt N * (L : ℝ)^2
  let q := min (min d dr / 2) (1 / 256)
  let r := q / (K + 2 * L + 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hr : 0 < r := div_pos (lt_min (div_pos (lt_min hd hdr) (by norm_num)) (by norm_num)) (by positivity)
  refine ⟨r, hr, ?_⟩
  intro S hSL hRM U hU εp hεp hεpr hP A hA B
  let U' (X : Forms[S]) := AverageHolo.moveC U (aC S • X)
  let s := K * εp
  let t := 2 * (L : ℝ) * r
  have hs : 0 ≤ s := mul_nonneg hK hεp
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hst : s + t ≤ q := by
    have he := (le_div_iff₀ (show 0 < K + 2 * (L : ℝ) + 1 by positivity)).mp (le_rfl : r ≤ r)
    change r * (K + 2 * (L : ℝ) + 1) ≤ q at he
    dsimp [s, t]
    linarith only [he, mul_le_mul_of_nonneg_left hεpr hK, hr.le]
  have hSmall : s + t ≤ 1 / 256 := hst.trans (min_le_right _ _)
  have hLogs : 2 * (s + t) ≤ min d dr := by linarith only [hst.trans (min_le_left _ _)]
  have hBaseSmall : 12 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1 / 4 := by
    rw [hSL]
    have h : 19 * Real.sqrt N * (L : ℝ)^2 * εp ≤ 1 / 256 := (le_add_of_nonneg_right ht).trans hSmall
    nlinarith only [h, show 0 ≤ Real.sqrt N * (L : ℝ)^2 * εp by positivity]
  have hn (l : ℕ) (hl : l < S.k) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l :=
    RetainedInteriorAveragesStep.level_size S hl
  have hAt (c : LBond S) : AnalyticAt ℂ (fun X => Q[S, U' X] B c) A ∧
      ((∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) → Q[S, U' A] B c ∈ G.lie) := by
    by_cases hc : c.scale = 0
    · simp only [Qseq_scale_zero _ _ _ _ _ _ hc]
      exact ⟨analyticAt_const, fun _ hB => hB _ _⟩
    have hj := Nat.pos_of_ne_zero hc
    obtain ⟨u, hu, hUlog⟩ := rowBox_gauge_logs_on_box S U hU hεp hBaseSmall c hj (hP c hj)
    have hBase (e : Fine[S] × Fin 4) (he : e ∈ Bq S c.scale (initialFine S c) c.val.2.2) :
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧ ‖X‖ ≤ s * ((S.L : ℝ)^c.scale)⁻¹ := by
      have h := (Finset.mem_filter.mp he).2
      obtain ⟨X, hX, hXn⟩ := hUlog ⟨e.1, e.2, true⟩ (Xc_subset_rowBox S c h.1) (Xc_subset_rowBox S c h.2)
      exact ⟨X, hX, by simpa only [s, K, hSL] using hXn⟩
    have hNear : ∀ᶠ p in 𝓝 A, ∀ e ∈ Bq S c.scale (initialFine S c) c.val.2.2,
        ‖(aC S • p) e.2 e.1‖ ≤ t * ((S.L : ℝ)^c.scale)⁻¹ := by
      refine Filter.eventually_all.mpr fun e => ?_
      by_cases he : e ∈ Bq S c.scale (initialFine S c) c.val.2.2
      · have hEval : ContinuousAt (fun p : Forms[S] => (aC S • p) e.2 e.1) A := by
          have heval := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine[S] => Mat) e.1).comp
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fine[S] → Mat) e.2)).continuous
          exact heval.continuousAt.const_smul (aC S)
        have h₀ := complexCurrent_moved_row_size S hRM c hj A hr.le hA e he
        rw [hSL] at h₀
        have hlt : ‖(aC S • A) e.2 e.1‖ < t * ((S.L : ℝ)^c.scale)⁻¹ := by
          rw [hSL]
          apply h₀.trans_lt
          exact mul_lt_mul_of_pos_right (by dsimp [t]; nlinarith only [mul_pos hLpos hr])
            (inv_pos.mpr (pow_pos hLpos _))
        exact (hEval.norm.eventually (Iio_mem_nhds hlt)).mono fun p hp _ => hp.le
      · exact Filter.Eventually.of_forall fun p hp => (he hp).elim
    have hNear' : ∀ᶠ p in 𝓝 A, ∀ e ∈ Bq S c.scale (initialFine S c) c.val.2.2,
        ∃ X : Mat, ((U' p).gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ (2 * (s + t)) * ((S.L : ℝ)^c.scale)⁻¹ :=
      hNear.mono fun p hp e he =>
        complexCurrent_moved_row_logs S U c u hu (aC S • p) hs ht hSmall hBase hp e he
    have hULink (e : Fine[S] × Fin 4) :
        AnalyticAt ℂ (fun p => (U' p e.2 e.1 : Mat)) A :=
      (RelativeAverage.moveC_analyticAt U (aC S • A) e.2 e.1).comp
        (analyticAt_id.fun_const_smul (c := aC S))
    have hNearA : ∀ᶠ p in 𝓝 A, ∀ e ∈ Bq S c.scale (initialFine S c) c.val.2.2,
        ∃ X : Mat, ((U' p).gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ d * ((S.L : ℝ)^c.scale)⁻¹ := hNear'.mono fun p hp e he => by
      obtain ⟨X, hX, hnX⟩ := hp e he
      exact ⟨X, hX, hnX.trans (mul_le_mul_of_nonneg_right
        (hLogs.trans (min_le_left _ _)) (by positivity))⟩
    refine ⟨hChart S hSL hn c U' A u hu (fun e _ => hULink e) hNearA B, ?_⟩
    intro hAr hBr
    have hU' : LatticeKappa.IsGField G (U' A) := fun i x =>
      G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hAr i x) (a0 S))) (hU i x)
    exact hReal S hSL hn (U' A) hU' c u hu (by positivity) (hLogs.trans (min_le_right _ _))
      hNear'.self_of_nhds B hBr
  exact ⟨analyticAt_pi_iff.mpr fun c => (hAt c).1, fun hAr hBr c => (hAt c).2 hAr hBr⟩

theorem complexCurrent_moved_average_analytic_and_real (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ (A : Forms[S]), (∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ r) →
      ∀ (B : Forms[S]),
        AnalyticAt ℂ (fun X : Forms[S] => Q[S, AverageHolo.moveC U (aC S • X)] B) A ∧
        ((∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
          ∀ c, Q[S, AverageHolo.moveC U (aC S • A)] B c ∈ G.lie) := by
  obtain ⟨r,hr,h⟩ := complexCurrent_moved_average_analytic_and_real_of_row_plaquettes hG hGc L hL
  refine ⟨r,hr,?_⟩
  intro S hSL hRM U hU ε hε hεr hP
  exact h S hSL hRM U hU hε hεr (complexCurrent_row_plaquettes_of_global S U hRM hP)
/-- The actual layer average is analytic at every sufficiently small
physical perturbation of a plaquette-regular gauge field. -/
theorem complexCurrent_moved_average_analytic_of_row_plaquettes (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      ComplexCurrentRowPlaquettes S U εp →
      ∀ (A : Forms[S]), (∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ r) →
      ∀ (B : Forms[S]), AnalyticAt ℂ (fun X : Forms[S] => Q[S, AverageHolo.moveC U (aC S • X)] B) A := by
  obtain ⟨r, hr, h⟩ := complexCurrent_moved_average_analytic_and_real_of_row_plaquettes
    (GaugeGroup.lieInput_of_isClosed hGc) hGc L hL
  exact ⟨r, hr, fun S hSL hRM U hU _ hε hle hP A hA B => (h S hSL hRM U hU hε hle hP A hA B).1⟩

theorem complexCurrent_moved_average_analytic (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ (A : Forms[S]), (∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ r) →
      ∀ (B : Forms[S]), AnalyticAt ℂ (fun X : Forms[S] => Q[S, AverageHolo.moveC U (aC S • X)] B) A := by
  obtain ⟨r,hr,h⟩ := complexCurrent_moved_average_analytic_of_row_plaquettes hGc L hL
  refine ⟨r,hr,?_⟩
  intro S hSL hRM U hU ε hε hεr hP
  exact h S hSL hRM U hU hε hεr (complexCurrent_row_plaquettes_of_global S U hRM hP)
/-- Real Lie preservation extends to the actual complex layer average by
analytic continuation along the line through the two real parts. -/
theorem complexCurrent_moved_average_mem_lieC_of_row_plaquettes (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      ComplexCurrentRowPlaquettes S U εp →
      ∀ (A B : Forms[S]), (∀ i x, A i x ∈ G.lieC) → (∀ i x, B i x ∈ G.lieC) →
        (∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ r) →
        ∀ c, Q[S, AverageHolo.moveC U (aC S • A)] B c ∈ G.lieC := by
  classical
  obtain ⟨r₀, hr₀, hQ⟩ := complexCurrent_moved_average_analytic_and_real_of_row_plaquettes hG hGc L hL
  let r := r₀ / 3
  have hr : 0 < r := div_pos hr₀ (by norm_num)
  refine ⟨r, hr, ?_⟩
  intro S hSL hRM U hU εp hε hεr hP A B hAc hBc hA c
  have hε₀ : εp ≤ r₀ := hεr.trans (by dsimp [r]; linarith only [hr₀.le])
  choose A₁ hA₁ A₂ hA₂ hAeq hA₁n hA₂n using fun i x => RelativeAverage.lieC_parts (hAc i x)
  choose B₁ hB₁ B₂ hB₂ hBeq _ _ using fun i x => RelativeAverage.lieC_parts (hBc i x)
  let P (t : ℂ) := A₁ + t • A₂
  let R (t : ℂ) := B₁ + t • B₂
  let T (t : ℂ) := Q[S, AverageHolo.moveC U (aC S • P t)]
  let f (t : ℂ) := T t (R t) c
  let g (t : ℂ) := f t - piProj hG (f t)
  have hPnorm (t : ℂ) (ht : ‖t‖ < 2) (i : Fin 4) (x : Fine[S]) :
      vectorBlockSpacing S x * ‖P t i x‖ ≤ r₀ := by
    have hvalue : ‖P t i x‖ ≤ (1 + ‖t‖) * ‖A i x‖ := by
      change ‖A₁ i x + t • A₂ i x‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, add_mul, one_mul]
      exact add_le_add (hA₁n i x) (mul_le_mul_of_nonneg_left (hA₂n i x) (norm_nonneg t))
    have hs := (vectorBlockSpacing_pos S x).le
    calc
      _ ≤ vectorBlockSpacing S x * ((1 + ‖t‖) * ‖A i x‖) := mul_le_mul_of_nonneg_left hvalue hs
      _ = (1 + ‖t‖) * (vectorBlockSpacing S x * ‖A i x‖) := by ring
      _ ≤ 3 * r := mul_le_mul (by linarith only [ht]) (hA i x) (by positivity) (by norm_num)
      _ = r₀ := by dsimp [r]; ring
  have hP_analytic (t : ℂ) : AnalyticAt ℂ P t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hR_analytic (t : ℂ) : AnalyticAt ℂ R t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hAna : AnalyticOnNhd ℂ g (ball (0 : ℂ) 2) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht
    have hT (F : Forms[S]) : AnalyticAt ℂ (fun z => T z F) t :=
      ((hQ S hSL hRM U hU hε hε₀ hP (P t) (hPnorm t ht) F).1).comp (hP_analytic t)
    have hVec := analyticAt_linearMap_apply hT (hR_analytic t)
    have hf : AnalyticAt ℂ f t :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c).analyticAt _).comp hVec
    exact hf.sub ((piL hG).toContinuousLinearMap.analyticAt _ |>.comp hf)
  have hReal (t : ℝ) (ht : |t| < 2) : g t = 0 := by
    have hAr (i : Fin 4) (x : Fine[S]) : P (t : ℂ) i x ∈ G.lie :=
      hG.add_mem _ (hA₁ i x) _ (G.smul_mem_lie (hA₂ i x) t)
    have hBr (i : Fin 4) (x : Fine[S]) : R (t : ℂ) i x ∈ G.lie :=
      hG.add_mem _ (hB₁ i x) _ (G.smul_mem_lie (hB₂ i x) t)
    have hNorm : ‖(t : ℂ)‖ < 2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using ht
    have hz := (hQ S hSL hRM U hU hε hε₀ hP (P t) (hPnorm t hNorm) (R t)).2 hAr hBr c
    exact sub_eq_zero.mpr (piProj_self hG (GaugeGroup.lie_subset_lieC hz)).symm
  have hFreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), g t = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Complex.ofReal_zero] at h
        exact h
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    refine ht.frequently (Eventually.frequently (Eventually.of_forall fun n => hReal _ ?_))
    rw [abs_of_nonneg (by positivity)]
    exact ((div_le_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])).trans_lt
      (by norm_num)
  have hZero := hAna.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 2).isPreconnected
    (mem_ball_self (by norm_num)) hFreq
  have hgI : g Complex.I = 0 := hZero (by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num)
  have hPI : P Complex.I = A := by
    funext i x
    exact (hAeq i x).symm
  have hRI : R Complex.I = B := by
    funext i x
    exact (hBeq i x).symm
  simp only [g, f, T, hPI, hRI, sub_eq_zero] at hgI
  rw [hgI]
  exact proj_mem hG _

theorem complexCurrent_moved_average_mem_lieC (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ (A B : Forms[S]), (∀ i x, A i x ∈ G.lieC) → (∀ i x, B i x ∈ G.lieC) →
        (∀ i x, vectorBlockSpacing S x * ‖A i x‖ ≤ r) →
        ∀ c, Q[S, AverageHolo.moveC U (aC S • A)] B c ∈ G.lieC := by
  obtain ⟨r,hr,h⟩ := complexCurrent_moved_average_mem_lieC_of_row_plaquettes hG hGc L hL
  refine ⟨r,hr,?_⟩
  intro S hSL hRM U hU ε hε hεr hP
  exact h S hSL hRM U hU hε hεr (complexCurrent_row_plaquettes_of_global S U hRM hP)
end

end CoreLean.RetainedVariational
