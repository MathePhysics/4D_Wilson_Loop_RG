module

public import CoreLean.SchwarzCauchy
public import CoreLean.WilsonLoop.Core.LinkCharts
public import CoreLean.WilsonLoop.Core.PrincipalConstraintMoves

/-!
# The constraint field of two families of moves of one set of data

Let `V₀` be data with values in `G`, whose plaquettes are small in the blocks of the ends of a bond, and let `V` and `V'` be complex moves of `V₀` there. If they are holomorphic in a parameter, then so is the constraint field `𝖻(V, V')` at the bond. Schwarz's lemma along the segment from `V'` to
`V` then shows that the constraint field is at most a multiple of the distance of `V` from `V'` (Core, `eq:third-constraint`, `lem:landau-constraint`(ii)).

## Main statements

* `RetainedGauge.exists_analyticAt_principalConstraintField_of_ratios`: the constraint field is holomorphic, if the ratios of the transports are holomorphic and close to `1`.
* `RetainedGauge.exists_analyticAt_principalConstraintField_of_moves`: the constraint field of two families of moves.
* `RetainedGauge.exists_principalConstraintField_le_of_near_moves`: its bound by the distance of the two moves.

## References

* Core, `def:constraint-field`, `eq:third-constraint`, `lem:landau-constraint`.
-/

@[expose] public section

open Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational MultiscaleAverages LatticePaths BlockPaths BlockHolonomies AxialReference RelativeAverage RetainedCloseTransports WilsonLoop

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The constraint field is holomorphic, if the ratios of the transports are** (Core, `eq:constraint-field`, `eq:block-mean-factor`): there is `c > 0`, depending on `K` only, such that the field `𝖻(V, V₀)(c')` of two families of data is holomorphic at a point, if the values at `c'` are, if in the
blocks of the ends of `c'` outside the domain the ratios of the transports are holomorphic and within `c` of `1`, and if `V(c')V₀(c')⁻¹` is within `c` of `1`, where `K` bounds the norms of `V(c')` and its inverse. -/
theorem exists_analyticAt_principalConstraintField_of_ratios {K : ℝ} (hK : 1 ≤ K) :
    ∃ c > (0 : ℝ), ∀ (S : SeqDom) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V V₀ : E → LBond S → GLN) (e₀ : E) (c' : LBond S), AnalyticAt ℂ (fun e ↦ (V e c' : Mat)) e₀ → AnalyticAt ℂ (fun e ↦ (V₀ e c' : Mat)) e₀ →
      (∀ n, c'.scale = n + 1 → ∀ p : Tor (ellT S.L S.mT), (p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) → p ∉ S.Ω (n + 1) → ∀ x : Pts (hS S),
        AnalyticAt ℂ (fun e ↦ ((blockTransport .mean (layerConfig S (V e) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x * (blockTransport .mean (layerConfig S (V₀ e) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ : GLN) : Mat)) e₀ ∧
          ‖((blockTransport .mean (layerConfig S (V e₀) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x * (blockTransport .mean (layerConfig S (V₀ e₀) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ : GLN) : Mat) - 1‖ ≤ c) →
      ‖(V e₀ c' : Mat)‖ * ‖((V e₀ c')⁻¹ : GLN).val‖ ≤ K → ‖((V e₀ c' * (V₀ e₀ c')⁻¹ : GLN) : Mat) - 1‖ ≤ c →
      AnalyticAt ℂ (fun e ↦ principalConstraintField S (V e) (V₀ e) c') e₀ := by
  have hK₀ : 0 < K := one_pos.trans_le hK
  refine ⟨1 / (1024 * K), by positivity, fun S E _ _ V V₀ e₀ c' hVa hV₀a hratio hVK hη ↦ ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 / (1024 * K) := ⟨_, rfl⟩
  rw [← hD] at hratio hη
  have hD₀ : 0 ≤ D := by rw [hD]; positivity
  have hKD : 1024 * (K * D) = 1 := by rw [hD]; field_simp
  have hDK : D ≤ K * D := le_mul_of_one_le_left hD₀ hK
  -- the factors at the two ends
  have hfac (p : Tor (ellT S.L S.mT)) (hp : p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) :
      AnalyticAt ℂ (fun e ↦ (principalConstraintFactor S (V₀ e) (V e) c'.scale p : Mat)) e₀ ∧ ‖(principalConstraintFactor S (V₀ e₀) (V e₀) c'.scale p : Mat) - 1‖ ≤ 4 * D := by
    have h1 : ‖((1 : GLN) : Mat) - 1‖ ≤ 4 * D := by
      rw [Units.val_one, sub_self, norm_zero]
      positivity
    obtain hs | ⟨n, hs⟩ : c'.scale = 0 ∨ ∃ n, c'.scale = n + 1 := by
      cases c'.scale <;> simp
    · rw [hs]
      exact ⟨analyticAt_const, h1⟩
    rw [hs]
    by_cases hpΩ : p ∈ S.Ω (n + 1)
    · simp only [principalConstraintFactor, ite_eq_left hpΩ]
      exact ⟨analyticAt_const, h1⟩
    obtain ⟨W, hW⟩ : ∃ W : E → Pts (hS S) → GLN, W = fun e x ↦ blockTransport .mean (layerConfig S (V e) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x *
        (blockTransport .mean (layerConfig S (V₀ e) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ := ⟨_, rfl⟩
    have hWa (x : Pts (hS S)) : AnalyticAt ℂ (fun e ↦ (W e x : Mat)) e₀ := by
      rw [hW]
      exact (hratio n hs p hp hpΩ x).1
    have hWn (x : Pts (hS S)) : ‖(W e₀ x : Mat) - 1‖ ≤ D := by
      rw [hW]
      exact (hratio n hs p hp hpΩ x).2
    obtain ⟨hm, hm'⟩ := analyticAt_expMeanLog_near (S := S) (W := W) (e := e₀) (η := D) hWa hWn hD₀ (by linarith only [hDK, hKD])
    -- near the point the integral logarithm is that of the series
    have hev : ∀ᶠ e in 𝓝 e₀, principalConstraintFactor S (V₀ e) (V e) (n + 1) p = expMeanLog S (W e) := by
      have h₁ : ∀ᶠ e in 𝓝 e₀, ∀ x, ‖(W e x : Mat) - 1‖ < 1 := eventually_all.2 fun x ↦
        ((hWa x).continuousAt.sub continuousAt_const).norm.eventually_lt_const ((hWn x).trans_lt (by linarith only [hDK, hKD]))
      filter_upwards [h₁] with e he
      rw [hW] at he ⊢
      rw [principalConstraintFactor_eq_of_ratios S (V e) (V₀ e) n p he]
      simp only [constraintFactor, ite_eq_right hpΩ]
    refine ⟨hm.congr (hev.mono fun e he ↦ by beta_reduce; rw [he]), ?_⟩
    rw [hev.self_of_nhds]
    exact hm'
  obtain ⟨ha₁, hn₁⟩ := hfac _ (Or.inl rfl)
  obtain ⟨ha₂, hn₂⟩ := hfac _ (Or.inr rfl)
  -- the quotient
  have hq : AnalyticAt ℂ (fun e ↦ (constraintQuotientWithFactor S (principalConstraintFactor S (V₀ e)) (V e) (V₀ e) c' : Mat)) e₀ := by
    simp only [constraintQuotientWithFactor, Units.val_mul]
    exact (((RelativeAverage.inv_analyticAt ha₁).fun_mul hVa).fun_mul ha₂).fun_mul (RelativeAverage.inv_analyticAt hV₀a)
  have hq₁ : ‖(constraintQuotientWithFactor S (principalConstraintFactor S (V₀ e₀)) (V e₀) (V₀ e₀) c' : Mat) - 1‖ < 1 := by
    obtain ⟨m₁, hm₁⟩ : ∃ m₁ : GLN, m₁ = principalConstraintFactor S (V₀ e₀) (V e₀) c'.scale c'.val.2.1 := ⟨_, rfl⟩
    obtain ⟨m₂, hm₂⟩ : ∃ m₂ : GLN, m₂ = principalConstraintFactor S (V₀ e₀) (V e₀) c'.scale (S.bend c'.scale c'.val.2.1 c'.val.2.2) := ⟨_, rfl⟩
    rw [← hm₁] at hn₁
    rw [← hm₂] at hn₂
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : GLN, q₁ = m₁⁻¹ := ⟨_, rfl⟩
    obtain ⟨q₂, hq₂⟩ : ∃ q₂ : GLN, q₂ = V e₀ c' * m₂ * (V e₀ c')⁻¹ := ⟨_, rfl⟩
    obtain ⟨q₃, hq₃⟩ : ∃ q₃ : GLN, q₃ = V e₀ c' * (V₀ e₀ c')⁻¹ := ⟨_, rfl⟩
    have hquot : constraintQuotientWithFactor S (principalConstraintFactor S (V₀ e₀)) (V e₀) (V₀ e₀) c' = q₁ * q₂ * q₃ := by
      rw [hq₁, hq₂, hq₃, hm₁, hm₂]
      unfold constraintQuotientWithFactor
      group
    have h₁ : ‖(q₁ : Mat) - 1‖ ≤ 1 / 16 := by
      rw [hq₁]
      exact (Units.norm_inv_sub_one_le_two_mul _ hn₁ (by linarith only [hDK, hKD])).trans (by linarith only [hDK, hKD])
    have h₂ : ‖(q₂ : Mat) - 1‖ ≤ 1 / 16 := by
      have h₃ : (q₂ : Mat) - 1 = (V e₀ c' : Mat) * ((m₂ : Mat) - 1) * ((V e₀ c')⁻¹ : GLN).val := by
        rw [hq₂, mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
      have h₄ : ‖(V e₀ c' : Mat)‖ * ‖((V e₀ c')⁻¹ : GLN).val‖ * ‖(m₂ : Mat) - 1‖ ≤ K * (4 * D) := mul_le_mul hVK hn₂ (norm_nonneg _) hK₀.le
      have h₅ : ‖(V e₀ c' : Mat) * ((m₂ : Mat) - 1) * ((V e₀ c')⁻¹ : GLN).val‖ ≤ ‖(V e₀ c' : Mat)‖ * ‖(m₂ : Mat) - 1‖ * ‖((V e₀ c')⁻¹ : GLN).val‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      rw [h₃]
      linarith only [h₄, h₅, hKD]
    have h₃ : ‖(q₃ : Mat) - 1‖ ≤ 1 / 16 := by
      rw [hq₃]
      exact hη.trans (by linarith only [hDK, hKD])
    rw [hquot, Units.val_mul, Units.val_mul]
    have h₄ := one_add_norm_mul_sub_one (q₁ : Mat) (q₂ : Mat)
    have h₅ := one_add_norm_mul_sub_one ((q₁ : Mat) * (q₂ : Mat)) (q₃ : Mat)
    have h₈ := mul_le_mul (add_le_add_right h₁ 1) (add_le_add_right h₂ 1) (by positivity) (by positivity)
    have h₉ := mul_le_mul (h₄.trans h₈) (add_le_add_right h₃ 1) (by positivity) (by norm_num)
    have h₁₀ : (1 + 1 / 16 : ℝ) * (1 + 1 / 16) * (1 + 1 / 16) < 2 := by norm_num
    linarith only [h₅, h₉, h₁₀]
  have hlog : AnalyticAt ℂ (fun e ↦ (Complex.I * (c'.ac : ℂ))⁻¹ • LogM (constraintQuotientWithFactor S (principalConstraintFactor S (V₀ e)) (V e) (V₀ e) c' : Mat)) e₀ :=
    ((analyticOnNhd_LogM _ hq₁).comp_of_eq hq rfl).fun_const_smul
  refine hlog.congr ?_
  filter_upwards [(hq.continuousAt.sub continuousAt_const).norm.eventually_lt_const hq₁] with e he
  exact congrArg ((Complex.I * (c'.ac : ℂ))⁻¹ • ·) (Logarithm.principalLog_eq_LogM he).symm

/-- **The constraint field of two families of complex moves of one set of data is holomorphic** (Core, `eq:third-constraint`): let the data `V₀` have values in `G` on the bonds which the constraint field at `c'` reads, with plaquettes at most `ε` in the blocks of the ends of `c'`, and let `V`, `V'`
be families of data which are holomorphic at a point, and which there are `e^{iY}V₀` and `e^{iY'}V₀` with `Y`, `Y'` at most `δ`. Then `𝖻(V, V')(c')` is holomorphic at the point. -/
theorem exists_analyticAt_principalConstraintField_of_moves (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) : ∃ c > (0 : ℝ), ∀ S : SeqDom, S.L = L → ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V₀ : LBond S → GLN) (V V' : E → LBond S → GLN) (e₀ : E) (c' : LBond S) {ε δ : ℝ},
    0 ≤ ε → ε ≤ c → 0 ≤ δ → δ ≤ c →
    (∀ b, criticalRegularConstraintUses S c' b → V₀ b ∈ G.carrier ∧ (AnalyticAt ℂ (fun e ↦ (V e b : Mat)) e₀ ∧ ∃ Y, ‖Y‖ ≤ δ ∧ V e₀ b = expU (Complex.I • Y) * V₀ b) ∧ AnalyticAt ℂ (fun e ↦ (V' e b : Mat)) e₀ ∧ ∃ Y, ‖Y‖ ≤ δ ∧ V' e₀ b = expU (Complex.I • Y) * V₀ b) →
    (∀ n, c'.scale = n + 1 → ∀ p : Tor (ellT S.L S.mT), (p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) → p ∉ S.Ω (n + 1) → PlaqBoundHS (layerConfig S V₀ n) (block (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S)) ε) →
    AnalyticAt ℂ (fun e ↦ principalConstraintField S (V e) (V' e) c') e₀ := by
  classical
  obtain ⟨c₁, hc₁, C₁, hC₁, Htr⟩ := exists_trans_of_moves G ((L - 1) / 2)
  obtain ⟨c₂, hc₂, Hfac⟩ := exists_analyticAt_principalConstraintField_of_ratios (N := N) (K := 4) (by norm_num)
  have hC₀ : 0 < C₁ := by linarith only [hC₁]
  refine ⟨min c₁ (min (c₂ / (16 * C₁)) (1 / (64 * C₁))), by positivity, ?_⟩
  intro S hSL E _ _ V₀ V V' e₀ c' ε δ hε hεc hδ hδc hV hP
  subst hSL
  simp only [le_min_iff] at hεc hδc
  obtain ⟨e₁, e₂, e₄⟩ := hεc
  obtain ⟨d₁, d₂, d₄⟩ := hδc
  rw [le_div_iff₀ (by positivity)] at e₂ e₄ d₂ d₄
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = C₁ * (ε + δ) := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := by rw [hs]; positivity
  have hδs : δ ≤ s := by
    have h₁ : 1 * (ε + δ) ≤ C₁ * (ε + δ) := mul_le_mul_of_nonneg_right hC₁ (add_nonneg hε hδ)
    rw [hs]
    linarith only [h₁, hε]
  have hs₂ : 8 * s ≤ c₂ := by rw [hs]; linarith only [e₂, d₂]
  have hs₄ : 32 * s ≤ 1 := by rw [hs]; linarith only [e₄, d₄]
  have hdiv {a b : GLN} (ha : ‖(a : Mat) - 1‖ ≤ 2 * s) (hb : ‖(b : Mat) - 1‖ ≤ s) : ‖((b * a : GLN) : Mat) - 1‖ ≤ 4 * s := by
    have t₆ := one_add_norm_mul_sub_one (b : Mat) (a : Mat)
    have t₇ : ‖(b : Mat) - 1‖ * ‖(a : Mat) - 1‖ ≤ s * (2 * s) := mul_le_mul hb ha (norm_nonneg _) hs₀
    have t₈ : s * (2 * s) ≤ s * 1 := mul_le_mul_of_nonneg_left (by linarith only [hs₄, hs₀]) hs₀
    rw [Units.val_mul]
    linarith only [ha, hb, t₆, t₇, t₈]
  obtain ⟨hW, ⟨hVa, Y, hYn, hYe⟩, hVa', Y', hYn', hYe'⟩ := hV c' (Or.inl rfl)
  have hexp {Y : Mat} (hY : ‖Y‖ ≤ δ) : ‖((expU (Complex.I • Y) : GLN) : Mat) - 1‖ ≤ 2 * s := (norm_expU_I_smul_sub_one_le_two_mul (hY.trans (by linarith only [hδs, hs₄, hs₀]))).trans (by linarith only [hY, hδs])
  refine Hfac S V V' e₀ c' hVa hVa' (fun n hsc p hp hpΩ x ↦ ?_) ?_ ?_
  · have hnk : n < S.k := by
      have h : c'.scale ≤ S.k := c'.2.1
      omega
    have hsize := RetainedInteriorAveragesStep.level_size S hnk
    have h3 := S.three_le_L
    have hLS := L_eq S
    obtain ⟨z, hz⟩ : ∃ z, z = up (hS S) S.mT S.k n (crd S (n + 1) p) := ⟨_, rfl⟩
    have hP' := hP n hsc p hp hpΩ
    rw [← hz] at hP' ⊢
    have hBm {w : Site (nn (hS S) S.mT S.k n)} (hw : w ∈ block z (hS S)) : Bm z (hS S) w := by
      obtain ⟨m, hm, rfl⟩ := hw
      exact bm_ofs (by omega) hm
    -- the data on the bonds of the block
    have hdata (μ : Fin 4) (w : Site (nn (hS S) S.mT S.k n)) (hw : w ∈ block z (hS S)) (hw' : w + unit _ μ ∈ block z (hS S)) :
        layerConfig S V₀ n μ w ∈ G.carrier ∧ (AnalyticAt ℂ (fun e ↦ (layerConfig S (V e) n μ w : Mat)) e₀ ∧ ∃ Y, ‖Y‖ ≤ δ ∧ layerConfig S (V e₀) n μ w = expU (Complex.I • Y) * layerConfig S V₀ n μ w) ∧
          AnalyticAt ℂ (fun e ↦ (layerConfig S (V' e) n μ w : Mat)) e₀ ∧ ∃ Y, ‖Y‖ ≤ δ ∧ layerConfig S (V' e₀) n μ w = expU (Complex.I • Y) * layerConfig S V₀ n μ w := by
      unfold layerConfig
      dsimp only
      split
      · refine hV _ (Or.inr ⟨n, hsc, rfl, p, hp, hpΩ, ?_⟩)
        change Bm _ (hS S) (crd S n (levelPoint S n w)) ∧ Bm _ (hS S) (crd S n (levelPoint S n w) + unit _ μ)
        rw [RetainedInteriorStraddling.levelCoordinates S hnk.le, ← hz]
        exact ⟨hBm hw, hBm hw'⟩
      · have h₂ : ∃ Y : Mat, ‖Y‖ ≤ δ ∧ (1 : GLN) = expU (Complex.I • Y) * 1 := ⟨0, by rwa [norm_zero], by rw [smul_zero, expU_zero, one_mul]⟩
        exact ⟨G.carrier.one_mem, ⟨analyticAt_const, h₂⟩, analyticAt_const, h₂⟩
    obtain ⟨v, -, hv⟩ := Htr (y := z) (V₀ := layerConfig S V₀ n) (ε := ε) (by omega) hε e₁ (fun μ w hw hw' ↦ (hdata μ w hw hw').1) hP'
    obtain ⟨t₁, t₂⟩ := hv (V := fun e ↦ layerConfig S (V e) n) (e₀ := e₀) hδ d₁ (fun μ w hw hw' ↦ (hdata μ w hw hw').2.1) x
    obtain ⟨t₃, t₄⟩ := hv (V := fun e ↦ layerConfig S (V' e) n) (e₀ := e₀) hδ d₁ (fun μ w hw hw' ↦ (hdata μ w hw hw').2.2) x
    rw [← hs] at t₂ t₄
    have e (e : E) : blockTransport .mean (layerConfig S (V e) n) z (hS S) x * (blockTransport .mean (layerConfig S (V' e) n) z (hS S) x)⁻¹ = trans (layerConfig S (V e) n) z (hS S) x * v x * (trans (layerConfig S (V' e) n) z (hS S) x * v x)⁻¹ := by
      change trans (layerConfig S (V e) n) z (hS S) x * (trans (layerConfig S (V' e) n) z (hS S) x)⁻¹ = _
      group
    simp only [e]
    refine ⟨?_, (hdiv (Units.norm_inv_sub_one_le_two_mul _ t₄ (by linarith only [hs₄])) t₂).trans (by linarith only [hs₂, hs₀])⟩
    have h₁ : (fun e ↦ ((trans (layerConfig S (V e) n) z (hS S) x * v x * (trans (layerConfig S (V' e) n) z (hS S) x * v x)⁻¹ : GLN) : Mat)) =
        fun e ↦ ((trans (layerConfig S (V e) n) z (hS S) x * v x : GLN) : Mat) * (((trans (layerConfig S (V' e) n) z (hS S) x * v x)⁻¹ : GLN) : Mat) := funext fun e ↦ Units.val_mul _ _
    rw [h₁]
    exact t₁.fun_mul (RelativeAverage.inv_analyticAt t₃)
  · -- the norms of the value and its inverse
    have h₁ : ‖(V₀ c' : Mat)‖ ≤ 1 := CStarRing.norm_of_mem_unitary (G.unitary _ hW) |>.le
    have h₂ : ‖(((V₀ c')⁻¹ : GLN) : Mat)‖ ≤ 1 := CStarRing.norm_of_mem_unitary (G.unitary _ (G.carrier.inv_mem hW)) |>.le
    have h₃ : ‖((expU (Complex.I • Y) : GLN) : Mat)‖ ≤ 2 := by
      have h₄ := norm_le_norm_add_norm_sub' ((expU (Complex.I • Y) : GLN) : Mat) 1
      rw [norm_one] at h₄
      linarith only [h₄, hexp hYn, hs₄]
    have h₄ : ‖(((expU (Complex.I • Y))⁻¹ : GLN) : Mat)‖ ≤ 2 := by
      have h₅ := norm_le_norm_add_norm_sub' (((expU (Complex.I • Y))⁻¹ : GLN) : Mat) 1
      have h₆ := Units.norm_inv_sub_one_le_two_mul _ (hexp hYn) (by linarith only [hs₄])
      rw [norm_one] at h₅
      linarith only [h₅, h₆, hs₄]
    rw [hYe, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    have h₅ := (norm_mul_le ((expU (Complex.I • Y) : GLN) : Mat) (V₀ c' : Mat)).trans (mul_le_mul h₃ h₁ (norm_nonneg _) zero_le_two)
    have h₆ := (norm_mul_le (((V₀ c')⁻¹ : GLN) : Mat) (((expU (Complex.I • Y))⁻¹ : GLN) : Mat)).trans (mul_le_mul h₂ h₄ (norm_nonneg _) zero_le_one)
    exact (mul_le_mul h₅ h₆ (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · have h₁ : V e₀ c' * (V' e₀ c')⁻¹ = expU (Complex.I • Y) * (expU (Complex.I • Y'))⁻¹ := by
      rw [hYe, hYe']
      group
    have h₂ := Units.norm_inv_sub_one_le_two_mul _ (hexp hYn') (by linarith only [hs₄])
    have h₃ := one_add_norm_mul_sub_one ((expU (Complex.I • Y) : GLN) : Mat) (((expU (Complex.I • Y'))⁻¹ : GLN) : Mat)
    have h₄ := mul_le_mul (hexp hYn) h₂ (norm_nonneg _) (by positivity)
    have h₅ : 2 * s * (2 * (2 * s)) ≤ 2 * s * 1 := mul_le_mul_of_nonneg_left (by linarith only [hs₄, hs₀]) (by positivity)
    rw [h₁, Units.val_mul]
    linarith only [hexp hYn, h₂, h₃, h₄, h₅, hs₂]

/-- **The constraint field of two complex moves near each other** (Core, `eq:third-constraint`, "The constraint field", `lem:landau-constraint`(ii)): let the data `V₀` have values in `G` on the bonds which the constraint field at `c'` reads, with plaquettes at most `c` in the blocks of the ends of
`c'`, and let there `V = e^{iY}V₀` and `V' = e^{iY'}V₀` with `Y`, `Y'` in `𝔤ᶜ` and at most `c`, and `‖VV'⁻¹ - 1‖ ≤ α`. Then `𝖻(V, V')(c')` lies in `𝔤ᶜ`, and `a_j‖𝖻(V, V')(c')‖ ≤ Cα`, with numbers which depend on `G` and `L` only. -/
theorem exists_principalConstraintField_le_of_near_moves (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) : ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ S : SeqDom, S.L = L → ∀ (V₀ V V' : LBond S → GLN) (c' : LBond S) {α : ℝ}, 0 ≤ α → α ≤ c →
    (∀ b, criticalRegularConstraintUses S c' b → V₀ b ∈ G.carrier ∧ (∃ Y ∈ G.lieC, ‖Y‖ ≤ c ∧ V b = expU (Complex.I • Y) * V₀ b) ∧ (∃ Y ∈ G.lieC, ‖Y‖ ≤ c ∧ V' b = expU (Complex.I • Y) * V₀ b) ∧ ‖((V b * (V' b)⁻¹ : GLN) : Mat) - 1‖ ≤ α) →
    (∀ n, c'.scale = n + 1 → ∀ p : Tor (ellT S.L S.mT), (p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) → p ∉ S.Ω (n + 1) → PlaqBoundHS (layerConfig S V₀ n) (block (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S)) c) →
    principalConstraintField S V V' c' ∈ G.lieC ∧ c'.ac * ‖principalConstraintField S V V' c'‖ ≤ C * α := by
  classical
  have hG : G.LieInput := G.lieInput_of_compactSpace
  obtain ⟨c₁, hc₁, C₁, hC₁, Hle⟩ := exists_principalConstraintField_le_of_moves G L
  obtain ⟨c₂, hc₂, Han⟩ := exists_analyticAt_principalConstraintField_of_moves G L
  obtain ⟨r₀, hr₀, Hlog⟩ := G.exists_lieC_eq_expU_of_near
  have hC₀ : 0 < C₁ := by linarith only [hC₁]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min c₁ c₂) (min r₀ 1) := ⟨_, rfl⟩
  have hm₀ : 0 < m := by rw [hm]; positivity
  have hml := hm.le
  simp only [le_min_iff] at hml
  obtain ⟨⟨m₁, m₂⟩, m₃, m₄⟩ := hml
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = m / 16 := ⟨_, rfl⟩
  have hd₀ : 0 < d := by rw [hd]; positivity
  have hdm : 16 * d = m := by rw [hd]; ring
  refine ⟨d / 4, by positivity, 64 * C₁, by linarith only [hC₁], ?_⟩
  intro S hSL V₀ V V' c' α hα hαc hV hP
  have hac : 0 < c'.ac := c'.ac_pos
  -- the segment from `V'` to `V`
  have hchoose (b : LBond S) : ∃ Z : Mat, criticalRegularConstraintUses S c' b → Z ∈ G.lieC ∧ ‖Z‖ ≤ 2 * α ∧ V b = expU (Complex.I • Z) * V' b := by
    by_cases hb : criticalRegularConstraintUses S c' b
    swap
    · exact ⟨0, fun h ↦ absurd h hb⟩
    obtain ⟨-, ⟨Y, hY, -, hYe⟩, ⟨Y', hY', -, hYe'⟩, hn⟩ := hV b hb
    have hmem : V b * (V' b)⁻¹ ∈ G.complexified ⊔ G.carrier := by
      have h₁ : V b * (V' b)⁻¹ = expU (Complex.I • Y) * (expU (Complex.I • Y'))⁻¹ := by
        rw [hYe, hYe']
        group
      rw [h₁]
      exact (le_sup_left : G.complexified ≤ G.complexified ⊔ G.carrier) (G.complexified.mul_mem (GaugeGroup.expU_I_smul_mem_complexified hY) (G.complexified.inv_mem (GaugeGroup.expU_I_smul_mem_complexified hY')))
    obtain ⟨Z, hZ, hZn, hZe⟩ := Hlog hα (by linarith only [hαc, hdm, m₃, hd₀]) hmem hn
    exact ⟨Z, fun _ ↦ ⟨hZ, hZn, by rw [← hZe, inv_mul_cancel_right]⟩⟩
  choose Z hZ using hchoose
  obtain ⟨W, hW⟩ : ∃ W : ℂ → LBond S → GLN, W = fun z b ↦ expU (Complex.I • z • Z b) * V' b := ⟨_, rfl⟩
  have hWa (b : LBond S) (z : ℂ) : AnalyticAt ℂ (fun z ↦ (W z b : Mat)) z := by
    rw [hW]
    simp only [Units.val_mul, expU_val]
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq ((analyticAt_id.smul analyticAt_const).fun_const_smul (c := Complex.I)) rfl).fun_mul analyticAt_const
  have hmove (z : ℂ) (hz : ‖z‖ * (2 * α) ≤ d) (b : LBond S) (hb : criticalRegularConstraintUses S c' b) : ∃ Y ∈ G.lieC, ‖Y‖ ≤ m ∧ W z b = expU (Complex.I • Y) * V₀ b := by
    obtain ⟨-, -, ⟨Y', hY', hYn', hYe'⟩, -⟩ := hV b hb
    obtain ⟨hZ₁, hZ₂, -⟩ := hZ b hb
    have h₁ : z • Z b ∈ G.lieC := (G.lieCSubmodule hG).smul_mem z hZ₁
    have h₂ : ‖z • Z b‖ ≤ d := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hZ₂ (norm_nonneg z)).trans hz
    have h₃ : ‖((expU (Complex.I • z • Z b) : GLN) : Mat) - 1‖ ≤ 2 * d := (norm_expU_I_smul_sub_one_le_two_mul (h₂.trans (by linarith only [hdm, m₄, hd₀]))).trans (by linarith only [h₂])
    have h₄ : ‖((expU (Complex.I • Y') : GLN) : Mat) - 1‖ ≤ 2 * d := (norm_expU_I_smul_sub_one_le_two_mul (hYn'.trans (by linarith only [hdm, m₄, hd₀]))).trans (by linarith only [hYn', hd₀])
    have h₅ : ‖((expU (Complex.I • z • Z b) * expU (Complex.I • Y') : GLN) : Mat) - 1‖ ≤ 8 * d := by
      have h₆ := one_add_norm_mul_sub_one ((expU (Complex.I • z • Z b) : GLN) : Mat) ((expU (Complex.I • Y') : GLN) : Mat)
      have h₇ := mul_le_mul h₃ h₄ (norm_nonneg _) (by positivity)
      have h₈ : 2 * d * (2 * d) ≤ 2 * d * 1 := mul_le_mul_of_nonneg_left (by linarith only [hdm, m₄, hd₀]) (by positivity)
      rw [Units.val_mul]
      linarith only [h₃, h₄, h₆, h₇, h₈, hd₀]
    obtain ⟨Y, hY, hYn, hYe⟩ := Hlog (ϑ := 8 * d) (by positivity) (by linarith only [hdm, m₃, hd₀])
      ((le_sup_left : G.complexified ≤ G.complexified ⊔ G.carrier) (G.complexified.mul_mem (GaugeGroup.expU_I_smul_mem_complexified h₁) (GaugeGroup.expU_I_smul_mem_complexified hY'))) h₅
    refine ⟨Y, hY, hYn.trans_eq (by rw [← hdm]; ring), ?_⟩
    rw [hW, ← hYe]
    dsimp only
    rw [hYe', mul_assoc]
  have hmove' (b : LBond S) (hb : criticalRegularConstraintUses S c' b) : ∃ Y ∈ G.lieC, ‖Y‖ ≤ m ∧ V' b = expU (Complex.I • Y) * V₀ b := by
    obtain ⟨-, -, ⟨Y', hY', hYn', hYe'⟩, -⟩ := hV b hb
    exact ⟨Y', hY', hYn'.trans (by linarith only [hdm, hd₀]), hYe'⟩
  have hP' : ∀ n, c'.scale = n + 1 → ∀ p : Tor (ellT S.L S.mT), (p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) → p ∉ S.Ω (n + 1) → PlaqBoundHS (layerConfig S V₀ n) (block (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S)) m :=
    fun n hn p hp hpΩ μ ν x hx ↦ (hP n hn p hp hpΩ μ ν x hx).trans (by linarith only [hdm, hd₀])
  have hbound (z : ℂ) (hz : ‖z‖ * (2 * α) ≤ d) := Hle S hSL V₀ (W z) V' c' (ε := m) (δ := m) hm₀.le m₁ hm₀.le m₁ (fun b hb ↦ ⟨(hV b hb).1, hmove z hz b hb, hmove' b hb⟩) hP'
  have hV₁ : principalConstraintField S V V' c' = principalConstraintField S (W 1) V' c' :=
    retained_principal_constraint_local V (W 1) V' V' c' (fun b hb ↦ by rw [hW]; dsimp only; rw [one_smul]; exact (hZ b hb).2.2) fun _ _ ↦ rfl
  have hone : ‖(1 : ℂ)‖ * (2 * α) ≤ d := by
    rw [norm_one, one_mul]
    linarith only [hαc, hd₀]
  rw [hV₁]
  refine ⟨(hbound 1 hone).1, ?_⟩
  have hW₀ (b : LBond S) : W 0 b = V' b := by rw [hW]; dsimp only; rw [zero_smul, smul_zero, expU_zero, one_mul]
  have hzero : principalConstraintField S (W 0) V' c' = 0 := by
    rw [show W 0 = V' from funext hW₀]
    exact principalConstraintField_self S V' c'
  rcases hα.eq_or_lt with h0 | hα₀
  · have h₁ : principalConstraintField S (W 1) V' c' = 0 := by
      rw [← hzero]
      refine retained_principal_constraint_local (W 1) (W 0) V' V' c' (fun b hb ↦ ?_) fun _ _ ↦ rfl
      have h₂ : Z b = 0 := norm_le_zero_iff.1 ((hZ b hb).2.1.trans (by linarith only [h0]))
      rw [hW]
      dsimp only
      simp only [h₂, smul_zero]
    rw [h₁, norm_zero, mul_zero]
    positivity
  -- Schwarz's lemma
  have hball {z : ℂ} (hz : z ∈ ball (0 : ℂ) (d / (2 * α))) : ‖z‖ * (2 * α) ≤ d := by
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hz
    exact hz.le
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ principalConstraintField S (W z) V' c') (ball 0 (d / (2 * α))) := fun z hz ↦
    (Han S hSL V₀ W (fun _ ↦ V') z c' (ε := m) (δ := m) hm₀.le m₂ hm₀.le m₂ (fun b hb ↦ by
      obtain ⟨Y, -, h₁⟩ := hmove z (hball hz) b hb
      obtain ⟨Y', -, h₂⟩ := hmove' b hb
      exact ⟨(hV b hb).1, ⟨hWa b z, Y, h₁⟩, analyticAt_const, Y', h₂⟩) hP').differentiableAt.differentiableWithinAt
  have hS₁ := SchwarzCauchy.schwarz_one hdiff (K := C₁ * (m + m) / c'.ac) (fun z hz ↦ by
    rw [hzero, sub_zero, le_div_iff₀' hac]
    exact (hbound z (hball hz)).2) (z := 1) (by rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ (by positivity)]; linarith only [hαc, hd₀])
  rw [hzero, sub_zero, sub_zero, norm_one, mul_one] at hS₁
  have h₁ := mul_le_mul_of_nonneg_left hS₁ hac.le
  refine h₁.trans_eq ?_
  rw [← hdm]
  field_simp
  ring

end CoreLean.RetainedGauge

end
