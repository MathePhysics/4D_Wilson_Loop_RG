module

public import CoreLean.WilsonLoop.Core.AwayFromOldPlaquettes
public import CoreLean.WilsonLoop.Core.ChainErrorSmall
public import CoreLean.WilsonLoop.Core.StageTestAction

/-!
# The constants of the chain of the stages

The comparisons of the chain `U, U^{(0)}, …, U^{(k)}` (Core, `prop:operation-failures`, step (b) of the proof) hold for data which are regular with a number `ε` below a number `a₀` of the constants of the minimisers.

* `MinimiserConstants.exists_chainNumbers`: the number `a₀`, and the comparison of two successive stages on the near plaquettes.
-/

@[expose] public section

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The constants of the chain** (Core, `prop:operation-failures`, step (b) of the proof): there is `a₀ > 0` such that for `ε ≤ a₀` the conditions of the comparisons of `U ∈ 𝒦_X` with `U^{(0)}` and of `U^{(m)}` with `U^{(m+1)}` hold, the latter with a number `δ` which bounds
the deviation of the data after the gauge transformation of the stage. -/
theorem MinimiserConstants.exists_chainNumbers {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) {Kd : BackgroundFieldNumbers} {eMc : ℕ} {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hδ₂ : 0 < Q.δ₂) (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) :
    ∃ Cs cs : ℝ, IsAxialStraightConstants hr hG Cs cs ∧ ∃ a₀ > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε ≤ a₀ → K.B₃ * ε ≤ cs ∧ K.IsStageComparison Kd Q eMc ε (Cs * (K.B₃ * ε)) ∧
      ∃ δ : ℝ, K.IsStageComparison Kd Q eMc ε δ ∧ ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n) {W : Data G C.toScales},
        IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 m W) ε →
        IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) ε →
        ∀ {Pl : Finset (Site C.size × Fin 4 × Fin 4)}, Pl ⊆ plaquettesIn (ℓ.componentSupport X) → (∀ p ∈ Pl, p.1 ∈ ℓ.nearSites X P.toOperationParams) → ∀ E E' : GField G C.size,
          |regionAction (fun _ ↦ 1) Pl ((hX.stageMinimiser hL 𝔫 m W).extend E).toConfig -
            regionAction (fun _ ↦ 1) Pl ((hX.stageMinimiser hL 𝔫 (m + 1) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)).extend E').toConfig| ≤
            10 * Q.Cc * (K.B₃ * ε) * (2 * δ) * C.nearWeight Q.δ₂ (P.oldOrder n) n := by
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants hr hG
  obtain ⟨c, hc, H⟩ := exists_abs_near_action_sub_le (N := N) hr hG L
  have hB := K.B₃_nonneg
  have hCs : 0 ≤ Cs := zero_le_one.trans hs.one_le
  have hroom : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc := by
    have := Q.Cs_pos; have := Q.aCirc_pos; have := K.B₃_pos; positivity
  obtain ⟨A, hA⟩ : ∃ x : ℝ, x = L ^ 3 * K.B₃ + K.B₃ * (2 * (L ^ 2 * (L ^ 3 * K.B₃))) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = 2800 * Real.sqrt N * L ^ 2 * A := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hrs := regAvgSmallConst_pos G hr.pos K.L_pos
  refine ⟨Cs, cs, hs, ?_⟩
  obtain ⟨a₀, ha₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <| (eventually_const_mul_le_nhdsGT_zero K.B₃ hs.pos).and <|
    (eventually_const_mul_le_nhdsGT_zero 1 K.a₁v_pos).and <| (eventually_const_mul_le_nhdsGT_zero 1 (K.εStar_pos Kd eMc)).and <| (eventually_const_mul_le_nhdsGT_zero K.B₃ (twoMinimisersThreshold_pos (N := N))).and <|
    (eventually_const_mul_le_nhdsGT_zero ((L : ℝ) ^ 2 * K.B₃) hrs).and <| (eventually_const_mul_le_nhdsGT_zero (2 * ((L : ℝ) ^ 2 * K.B₃)) (K.εStar_pos Kd eMc)).and <|
    (eventually_const_mul_le_nhdsGT_zero (2 * ((L : ℝ) ^ 2 * K.B₃)) K.a₁v_pos).and <| (eventually_const_mul_le_nhdsGT_zero ((L : ℝ) ^ 3 * K.B₃) K.a₀v_pos).and <| (eventually_const_mul_le_nhdsGT_zero (Cs * K.B₃) hr.pos).and <|
    (eventually_const_mul_le_nhdsGT_zero (2 * (Cs * K.B₃)) hroom).and <| (eventually_const_mul_le_nhdsGT_zero D hr.pos).and <| (eventually_const_mul_le_nhdsGT_zero (2 * D) hroom).and <|
    (eventually_const_mul_le_nhdsGT_zero ((L : ℝ) ^ 2 * (L ^ 3 * K.B₃)) hrs).and <| (eventually_const_mul_le_nhdsGT_zero (2 * ((L : ℝ) ^ 2 * (L ^ 3 * K.B₃))) K.a₁v_pos).and (eventually_const_mul_le_nhdsGT_zero A hc)).exists
  refine ⟨a₀, ha₀, fun ε hε hεa ↦ ?_⟩
  have mono {x b : ℝ} (hx : 0 ≤ x) (h : x * a₀ ≤ b) : x * ε ≤ b := (mul_le_mul_of_nonneg_left hεa hx).trans h
  have h₁ := mono hB h₁
  have h₂ := mono zero_le_one h₂
  have h₃ := mono zero_le_one h₃
  have h₄ := mono hB h₄
  have h₅ := mono (by positivity) h₅
  have h₆ := mono (by positivity) h₆
  have h₇ := mono (by positivity) h₇
  have h₈ := mono (by positivity) h₈
  have h₉ := mono (by positivity) h₉
  have h₁₀ := mono (by positivity) h₁₀
  have h₁₁ := mono hD0 h₁₁
  have h₁₂ := mono (by positivity) h₁₂
  have h₁₃ := mono (by positivity) h₁₃
  have h₁₄ := mono (by positivity) h₁₄
  have h₁₅ := mono hA0 h₁₅
  have hlog : 32 * Real.log L ≤ Q.δ₂ / 2 * ((27 * L ^ eMc : ℕ) : ℝ) := by
    have h := (le_max_right _ _).trans hsum
    rw [div_le_iff₀ (by positivity)] at h
    push_cast
    linarith only [h]
  have hsm : ∀ δ : ℝ, 0 ≤ δ → δ ≤ r → 2 * δ ≤ 8 * Q.Cs * K.B₃ * Q.aCirc → K.IsStageComparison Kd Q eMc ε δ := fun δ hδ hδr hδq ↦
    { ε_nonneg := hε, ε_le := by linarith only [h₂], ε_le_εStar := by linarith only [h₃]
      isOperationClass := { nonneg := by positivity, le_twoMinimisersThreshold := h₄, le_regAvgSmallConst := by linarith only [h₅], le_εStar := by linarith only [h₆] }
      averages_le := by linarith only [h₇], pow_mul_le := by linarith only [h₈], δ_nonneg := hδ, δ_le := hδr, δ_le_room := hδq, log_le := hlog }
  have hα : 2800 * Real.sqrt N * L ^ 2 * (A * ε) = D * ε := by rw [hD]; ring
  have hsmD := hsm (D * ε) (by positivity) h₁₁ (by linarith only [h₁₂])
  refine ⟨h₁, hsm _ (by positivity) (by linarith only [h₉]) (by linarith only [h₁₀]), D * ε, hsmD, ?_⟩
  intro C 𝔫 hS h𝔱 n ℓ P X hX hL m hm W hV hV' Pl hPl hPl' E E'
  have e₁ : 0 ≤ (L : ℝ) ^ 3 * (K.B₃ * ε) := by positivity
  have e₂ : 0 ≤ K.B₃ * (2 * ((L : ℝ) ^ 2 * (L ^ 3 * (K.B₃ * ε)))) := by positivity
  have e₃ : A * ε = L ^ 3 * (K.B₃ * ε) + K.B₃ * (2 * (L ^ 2 * (L ^ 3 * (K.B₃ * ε)))) := by rw [hA]; ring
  have key := H K hS h𝔱 hQ hX hL hm (α := A * ε) (by rw [hα]; exact hsmD) (by linarith only [h₁₃]) (by linarith only [h₁₄]) (by linarith only [e₂, e₃]) (by linarith only [e₁, e₃]) h₁₅ hV hV' hPl hPl' E E'
  rwa [hα] at key

end CoreLean.WilsonLoop

end
