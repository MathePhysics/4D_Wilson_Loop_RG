module

public import CoreLean.WilsonLoop.Core.StepArgNums
public import CoreLean.WilsonLoop.Core.StepOldNums
public import CoreLean.WilsonLoop.Core.RangedFieldBounds
public import CoreLean.LABgNumbers

@[expose] public section

/-!
# The numbers of the ranged fields of a step for small `γ`

Core (`BALABAN_CORE.tex`), the proof of `prop:inner-exponent`: the field in the potentials of the old terms is at most a multiple of the threshold `ϑ_n`, with a constant which depends on the
numbers of the walks only. Hence the numbers `η₀`, `ε₃`, `ε₄`, `ε₅` of the potentials of the old terms are small for small `γ`.

* `exists_etaConst`: the number `η₀` of `lem:step-field` is at most `C_ηx` if the bound of the rows is at most `C_bx`.
* `exists_gamma_stepOld`: **the numbers of the old terms in the potentials of a step**, in the form of `HistoryTests.BoundaryChangeStep.stepParts`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths

/-- **The number `η₀` against the threshold**: a multiple of the number `x` which bounds the rows, with a constant independent of the sequence of domains. -/
theorem exists_etaConst (L : ℕ) {δ κp C₁₉ Cb : ℝ} (hδ : 0 < δ) (hC₁₉ : 0 ≤ C₁₉) (hCb : 0 ≤ Cb) : ∃ Cη : ℝ, 0 < Cη ∧ ∀ {S : SeqDom} {n mw : ℕ} (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {F : WalkNums}, S.L = L → F.δ = δ → ∀ {Bb x : ℝ}, 0 ≤ x → Bb ≤ Cb * x → FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ Cη * x := by
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * (δ / 4 / 2))) * (1 / 2 * (δ / 4 / 2))⁻¹ ^ 4 := ⟨_, rfl⟩
  have h0 : 0 ≤ c1 := by rw [hc1]; positivity
  refine ⟨20 * C₁₉ * c1 * Real.exp (112 * κp) * Cb + 1, by positivity, ?_⟩
  intro S n mw hmw' hC F hL hF Bb x hx hBb
  have e : (WalkFamilies.walkSeq S n mw hmw' hC).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = c1 := by
    change 2 ^ 21 * (S.L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * (F.δ / 4 / 2))) * (1 / 2 * (F.δ / 4 / 2))⁻¹ ^ 4 = c1
    rw [hL, hF, hc1]
  unfold FieldNums.η₀
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hBb (by positivity : 0 ≤ 20 * C₁₉ * c1 * Real.exp (112 * κp))
  linarith only [h1, hx]

/-- **The numbers of the old terms in the potentials of a step for small `γ`.** The bound of the rows is `B_b ≤ C_bK_εϑ_n`; the conclusions are the hypotheses on the numbers `η`, `ε₃`, `ε₄`, `ε₅`
of `HistoryTests.BoundaryChangeStep.stepParts`. -/
theorem exists_gamma_stepOld (D : ThresholdData) (hp₀ : 1 / 2 < D.p₀) (hq : D.p₀ + 2 < D.q₀) (hq₁ : D.q₁ = D.q₀) (L e : ℕ) {δ κ₀ KD f c cζ βw B₀ κp C₁₉ Cb Kε c₁₂ rs ct τ : ℝ} (hδ : 0 < δ)
    (hκ₀ : 5 < κ₀) (hf : 0 < f) (hc : 0 < c) (hcζ : 0 ≤ cζ) (hβw : 0 ≤ βw) (hB₀ : 0 ≤ B₀) (hC₁₉ : 0 ≤ C₁₉) (hCb : 0 ≤ Cb) (hKε : 0 < Kε) (hc₁₂ : 0 < c₁₂) (hrs : 0 < rs) (hct : 0 < ct) (hτ : 0 < τ) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e →
      (∀ j, j + 2 ≤ C.k → C.eR j ≤ C.eR (j + 2) + 1) ∧ ∀ {n : ℕ}, n + 1 ≤ C.k → ∀ {S : SeqDom}, S.L = C.L → ∀ {F : WalkNums}, F.δ = δ →
        ∀ {mw : ℕ} (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw),
            (L : ℝ) ^ 12 * layerOmega S F ≤ 1 / 2 →
        ∀ {R : CollectionRadii}, R.depthConstant { D with γ := γ, γ_pos := hγ } C f c ≤ KD → (∀ j ≤ n, R.ρ₀ j = s.α₀ j / f) → (∀ j ≤ n, R.ρ₁ j = s.α₁ j / f) →
          (∀ j ≤ n, R.ρ₂ j = c * R.ρ₀ j) →
        ∀ {ϱ : ℕ → ℝ}, (∀ j ≤ n, 0 ≤ ϱ j ∧ ϱ j ≤ s.ĝ j ^ κ₀) → ∀ (T : Finset (Fin (n + 1))) {Bb ts : ℝ}, Bb ≤ Cb * (Kε * s.ϑ n) → ct * s.α₀ n ≤ ts →
          Kε * s.ϑ n ≤ rs ∧ 16 * Real.exp (112 * κp) * Bb ≤ c₁₂ ∧ ∃ η : ℝ, 0 < η ∧ 2 * η ≤ ts ∧ 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η ∧
          (2 + cζ) * (1 / 5 * (C.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) ≤ 1 / 512 ∧
          ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 512 → 0 ≤ Bb → ∀ {Kb : ℕ → ℝ}, (∀ i, Kb i ≤ 2 * B₀ * relicCount C s.ĝ i) → ∃ ε₃ ε₄ ε₅ : ℝ,
            2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) * (∑ j ∈ T, (C.L : ℝ) ^ (4 * (n -
                (j : ℕ))) * ((C.L : ℝ) ^ 3 * layerOmega S F) ^ (n - min n
                ((j : ℕ) + R.depth C j - 1) - 1) *
              ϱ j) ≤ ε₃ ∧
            2 ^ 50 * PolymerGrid.D7 * ((C.L : ℝ) ^ C.eM) ^ 4 * (C.L : ℝ) ^ 8 * βw * weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
              (x + 10 * weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)) ≤ ε₄ ∧
            2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (nearFactor S n F (4 * Label.reach C n) * ∑ i : Fin (n + 1), (C.L : ℝ) ^ (4 * (n - (i : ℕ))) *
              ((C.L : ℝ) ^ 3 * layerOmega S F) ^ (n - (i : ℕ) - 1) * (B₀ * (2 * PolymerGrid.D7) +
                  (Kb i + (C.L : ℝ) ^ 4 * Kb ((i : ℕ) - 1))) + PolymerGrid.D7 * B₀) ≤ ε₅ ∧
            0 ≤ ε₃ + ε₄ + ε₅ ∧ ε₃ + ε₄ + ε₅ ≤ τ := by
  obtain ⟨Cη, hCη, Hη⟩ := exists_etaConst L (κp := κp) hδ hC₁₉ (mul_nonneg hCb hKε.le)
  obtain ⟨γ₁, h₁, h₁', H₁⟩ := exists_gamma_oldTerms D ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hp₀.le) hq hq₁ L e (KD := KD) hδ hκ₀ hf hc hcζ hβw hB₀ hCη.le hct hτ
  obtain ⟨γ₂, h₂, -, H₂⟩ := exists_gamma_thresholds D hp₀ hKε one_pos hrs
  obtain ⟨γ₃, h₃, -, H₃⟩ := exists_gamma_thresholds D hp₀ hKε (by positivity : 0 < 16 * Real.exp (112 * κp) * Cb + 1) hc₁₂
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min h₁ (lt_min h₂ h₃), (min_le_left _ _).trans_lt h₁', ?_⟩
  intro γ hγ hγm s C hs hL he
  obtain ⟨hγ1, hγ23⟩ := le_min_iff.1 hγm
  obtain ⟨hγ2, hγ3⟩ := le_min_iff.1 hγ23
  obtain ⟨a1, a2⟩ := H₁ γ hγ hγ1 hs hL he
  refine ⟨a1, ?_⟩
  intro n hn S hSL F hF mw hmw' hC hω R hKD hR₀ hR₁ hR₂ ϱ hϱ T Bb ts hBb hts
  obtain ⟨b1, b2⟩ := H₂ γ hγ hγ2 hs ((Nat.le_succ n).trans hn)
  have b3 := (H₃ γ hγ hγ3 hs ((Nat.le_succ n).trans hn)).1
  have hKϑ : 0 < Kε * s.ϑ n := (Real.exp_pos _).trans_le b2
  have hϑ : 0 < s.ϑ n := pos_of_mul_pos_right hKϑ hKε.le
  obtain ⟨η₁, hη₁⟩ : ∃ y, y = Cη * s.ϑ n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = FieldNums.η₀ hmw' hC F κp C₁₉ Bb := ⟨_, rfl⟩
  have hyη : y ≤ η₁ := by
    rw [hy, hη₁]
    exact Hη hmw' hC (hSL.trans hL) hF hϑ.le (hBb.trans_eq (mul_assoc _ _ _).symm)
  have hη₁0 : 0 < η₁ := hη₁ ▸ mul_pos hCη hϑ
  obtain ⟨d1, d2, d3, d4⟩ := a2 hn hSL hF hω hKD hR₀ hR₁ hR₂ hϱ T hη₁0 hη₁.le rfl hts
  have hρ : weightRho S cζ y ≤ weightRho S cζ η₁ := by
    unfold weightRho
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyη (by positivity)) (by positivity)
  refine ⟨(one_mul _).ge.trans b1, ?_, 2 * (S.L : ℝ) ^ 3 * η₁, d1, d2, ?_, ?_, ?_⟩
  · have h5 := mul_le_mul_of_nonneg_left hBb (by positivity : 0 ≤ 16 * Real.exp (112 * κp))
    linarith only [h5, b3, hKϑ]
  · rw [← hy, ← hSL]
    exact mul_le_mul_of_nonneg_left hyη (by positivity)
  · rw [← hy, ← hSL]
    exact hρ.trans d3
  · intro x hx hx1 hBb0 Kb hKb
    obtain ⟨ε₃, ε₄, ε₅, e3, e4, e5, e6, e7⟩ := d4 hx hx1 hKb
    refine ⟨ε₃, ε₄, ε₅, e3, ?_, e5, e6, e7⟩
    rw [← hy]
    have hy0 : 0 ≤ y := by
      rw [hy]
      unfold FieldNums.η₀
      have h0 : 0 ≤ (WalkFamilies.walkSeq S n mw hmw' hC).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) := by
        change 0 ≤ 2 ^ 21 * (S.L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * (F.δ / 4 / 2))) * (1 / 2 * (F.δ / 4 / 2))⁻¹ ^ 4
        positivity
      positivity
    have hρ0 : 0 ≤ weightRho S cζ y := by unfold weightRho; positivity
    refine le_trans ?_ e4
    refine mul_le_mul (mul_le_mul_of_nonneg_left hρ ?_) (by linarith only [hρ]) (by linarith only [hx, hρ0]) (mul_nonneg ?_ (hρ0.trans hρ))
    all_goals exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) PolymerGrid.D7_pos.le) (by positivity)) (by positivity)) hβw

end CoreLean.WilsonLoop

end
