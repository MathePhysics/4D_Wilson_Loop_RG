module

public import CoreLean.WilsonLoop.Core.HistoryRegularRelic

/-!
# Data with a history are regular in the layers — the induction of `prop:history-regular`(i)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:history-regular`(i)) shows that data
with a history at which the test function of the label does not vanish are regular in the layers, by
an induction on the number of the steps and operations of the formation. The cases are
`Label.isLayerRegularData_step` and `Label.isLayerRegularData_operation`, with the bound of the
relic regions `HistoryNumbers.RelicTestsPass.plaqSmallOn`; this file puts them together.

## Main statements

* `CoreLean.WilsonLoop.HistoryNumbers.historyRegular_of_numbers`: `prop:history-regular`(i) for
  tests at the numbers of `thm:minimiser`, under explicit conditions on the numbers.

## Implementation notes

The conditions are those which the proof of part (i) reads: the hypotheses of `lem:old-tests` on the
numbers and its first conclusion, those of `prop:box-background`, and that `δ_n` is at least the
bounds of the top layer and of the relic regions.  The conditions `eq:join-room` of the proposition
enter in its part (ii) only, through the comparison of the minimisers of two sequences
(`lem:step-plaquettes`, `lem:join-plaquettes`).

## References

* Core, `prop:history-regular`(i) and its proof, `def:history`, `lem:old-tests`(i),
  `prop:box-background`(i), `eq:relic-data-room`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **Data with a history are regular in the layers** (Core, `prop:history-regular`(i)), for tests
at the numbers `K` of `thm:minimiser` and the block size `M_c = L^{eMc}`, with numbers `c₉`, `B₈`,
`c₁₀`, `C₁₄` of `prop:box-general` and `O` of `lem:old-tests`(i).  The conditions on the numbers are
the hypotheses of `lem:old-tests` at every step, `M^{16} ε_n ≤ c₁₀` and `M⁵ R_n ε_n ≤ c₁₀`
(`prop:box-background`), and that `δ_n` is at least the bound `2(1 + κ_s) ε_n` of the plaquettes at
the cubes of the test functions and the bound `(5 B₈ M⁶ + 4(1 + κ_s) M₀) ε_n` of those in the relic
regions (`eq:relic-data-room`). -/
theorem HistoryNumbers.historyRegular_of_numbers {H : HistoryNumbers C G} {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r C.L} {eMc : ℕ}
    {heMc : eMc ≤ C.mT} (hcube : H.cubeTest = K.cubeTestParams hr hG C eMc heMc)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {O : OldTestsConstants}
    (hO : O.PlaquetteTestsHold H.toHistoryTests)
    (hnum : ∀ n < C.k, H.OldTestsNumbers O n)
    (h₁ : ∀ n ≤ C.k, (C.M : ℝ) ^ 16 * (H.ε n).toReal ≤ c₁₀)
    (h₂ : ∀ n ≤ C.k, (C.M : ℝ) ^ 5 * C.R n * (H.ε n).toReal ≤ c₁₀) {δ : ℕ → ℝ}
    (hδ : ∀ n ≤ C.k, 2 * ((1 + H.κs) * (H.ε n).toReal) ≤ δ n)
    (hrelic : ∀ n ≤ C.k,
      (5 * B₈ * (C.M : ℝ) ^ 6 + 4 * (1 + H.κs) * (H.op n).M₀) * (H.ε n).toReal ≤ δ n) :
    H.HistoryRegular δ := by
  have hM₂ (n : ℕ) (hn : n < C.k) : eMc ≤ C.eM₂ := by
    have := (hnum n hn).eMc_le_eM₂
    rwa [hcube] at this
  have hP (n : ℕ) (hn : n < C.k) : H.cubeTest.ParameterBounds :=
    hcube ▸ K.parameterBounds_cubeTestParams hr hG rfl hMc (hM₂ n hn)
  intro m ℓ F
  induction F with
  | zero => exact fun _ h ↦ absurd h (by norm_num)
  | @step n ℓ f hk σ hLR ih =>
    intro V _ hF _
    obtain ⟨Vn, hV, hf, hχ, hσ⟩ := (Label.Formation.hasHistory_step_iff_afterStep f hk σ hLR V).1 hF
    refine Label.isLayerRegularData_step (hP n hk) hO (hnum n hk) (hδ _ hk) (fun _ ↦ ?_) hLR
      ⟨fun j hj b hb _ _ ↦ hV j hj b hb⟩ hσ fun hn ↦ ih _ hn hf (by rwa [Function.update_self])
    refine le_trans ?_ (hδ 0 (Nat.zero_le _))
    nlinarith [(hnum n hk).κs_pos, ENNReal.toReal_nonneg (a := H.ε 0)]
  | @operation n ℓ f ρ hLR ih =>
    intro V hn hF hχ
    obtain ⟨⟨W, hW, hWχ, hVW⟩, hρ, hpass⟩ := hF
    -- the numbers of the order `n`, from the step to it
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have hi : i < C.k := ℓ.ord_le
    have hR := (hnum i hi).fifty_le_R
    have hε' := (hnum i hi).ε_succ_ne_top
    have hε := (hnum i hi).ε_succ_ne_zero
    refine Label.isLayerRegularData_operation (hP i hi) hn (by omega) (hnum i hi).κs_pos hε hε'
      (hδ _ hi) hLR hρ (ih W hn hW hWχ) hVW hχ fun Y hY ↦ ?_
    exact ((hpass Y hY).plaqSmallOn hcube hMc (hM₂ i hi) hb hLR hρ i.succ_ne_zero
      (hnum i hi).κs_pos (hnum i hi).κs_le (by omega) (ENNReal.toReal_pos hε hε') (h₁ _ hi)
      (h₂ _ hi) hχ (Finset.mem_sdiff.1 hY).1).mono (hrelic _ hi)

end WilsonLoop

end CoreLean
