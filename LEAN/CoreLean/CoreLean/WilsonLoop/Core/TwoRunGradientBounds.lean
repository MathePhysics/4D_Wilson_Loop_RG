module

public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.WilsonLoop.Core.TwoRunCurlEstimate
import CoreLean.WilsonLoop.Core.TwoRunGradientDataA
import CoreLean.WilsonLoop.Core.TwoRunGradientDataB
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# The bounds of the gradients of two runs

The sources `(K^X, 0, p^X)` of the gradients of the two runs (Supplement
`eq:gradient-representation`) are at most `C (α + γ + ‖A'‖^B)` in `Y(σ)`, for a small form `A'` of
run B with values in `𝔤` and real parameters (Supplement `eq:two-run-gradients`).  There is one
theorem for each of the four bounds of `TwoRunStep.HasGradientBounds`.

## Main statements

* `TwoRunStep.exists_curlB_le`, `TwoRunStep.exists_valueB_le`: the bounds of `K^B` and `p^B`.
* `TwoRunStep.exists_curlA_le`, `TwoRunStep.exists_valueA_le`: the bounds of `K^A` and `p^A`, at the
  shifted argument `A''`.

## Implementation notes

The value entries of both runs are bounded by `ParameterFamilies.exists_gradientValue_le`, from
data in `Y(σ)` which are small in units of `a_n`.  The transposes of Core `eq:minimiser-transpose`
enter in divergence form, so that the constants do not depend on the spacings.

## References

* Supplement `prop:two-run-gradients`, `eq:gradient-representation`, `eq:two-run-gradients`,
  `eq:shifted-argument`.
* Core `eq:minimiser-transpose`, `lem:potential-gradients`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkLocal WalkFamilies PairConcrete
  LatticePaths RetainedSmallField MovedCurvature RelativeAverage
open SequenceOperators (bondsOf)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-! ### Run B -/

variable (hG ν) in
/-- **The bound of `K^B`** (Supplement `prop:two-run-gradients`, `eq:two-run-gradients`): for
`α + γ ≤ r`, at real parameters, and for `A'` with values in `𝔤` and `‖A'‖^B ≤ r`, the norm of each
component of `K^B` at the plaquettes of `Y(σ)` is at most `C (α + γ + ‖A'‖^B)`. -/
theorem exists_curlB_le (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r → ∀ μ μ',
          retainedTripleSetHolder (S := T.shift.fine) (T.plaquettesB Yc σ μ μ') T.quadB.U
            (fun _ ↦ 1) ν.β₀ (-2) (fun _ : Unit ↦ (T.gradientSourceB Yc σ s A').1 μ μ') ≤
              C * (T.α + T.γ + T.normB A') := by
  obtain ⟨c, hc, H₁⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  obtain ⟨C, hC, H₂⟩ := exists_holder_gradientSourceB_le_of_unshift hG ν
  refine ⟨min c (1 / (12 * (ν.L : ℝ) ^ 2 + 1)), by positivity, 3 * C, by positivity,
    fun T hT Yc σ s hs him A' hA' hle μ μ' ↦ ?_⟩
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  rw [le_div_iff₀ (by positivity)] at hle₂
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hr := T.normB_nonneg A'
  obtain ⟨hmem, hn⟩ := H₁ T (by linarith [hT.trans (min_le_left _ _)]) Yc σ s hs him A' hA' hle₁
  refine (H₂ T Yc σ s A' _ hs rfl hmem ?_ μ μ').trans ?_
  · nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 6 * (ν.L : ℝ) ^ 2)]
  · rw [mul_comm 3 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC

variable (hG ν) in
/-- **The bound of `p^B`** (Supplement `prop:two-run-gradients`, `eq:two-run-gradients`): for
`α + γ ≤ r`, at real parameters, and for `A'` with values in `𝔤` and `‖A'‖^B ≤ r`, the norm of each
component of `p^B` at the interior bonds of `Y(σ)` is at most `C (α + γ + ‖A'‖^B)`. -/
theorem exists_valueB_le (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r → ∀ μ,
          retainedTripleSetValue (S := T.shift.fine) (T.interiorBondsB Yc σ μ) (fun _ ↦ 1) (-3)
            (fun _ : Unit ↦ (T.gradientSourceB Yc σ s A').2.2 μ) ≤
              C * (T.α + T.γ + T.normB A') := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_isSmallArgumentAt_B hG ν hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := ParameterFamilies.exists_gradientValue_le hν
  refine ⟨min c₁ (c₂ / (2 * C₁ + 1)), by positivity, C₂ * C₁, by positivity,
    fun T hT Yc σ s hs him A' hA' hle μ ↦ ?_⟩
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.1 hT
  rw [le_div_iff₀ (by positivity)] at hle₂ hT₂
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hr := T.normB_nonneg A'
  have hdata := H₁ T (by linarith) Yc σ s hs him A' hA' hle₁
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨-, x, ⟨z, hz, hzx⟩, rfl⟩
  obtain rfl := GridMaps.ef_inj hzx
  have key := H₂ T.numB T.termsB T.twelve_le_L hs.isDefinedAtB
    (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)) T.vectorBlockSpacing_B hdata (by linarith)
    μ z (T.ySigma_fine Yc σ ▸ hz)
  rw [landauSiteWeight, one_mul, T.vectorBlockSpacing_B, neg_neg,
    Real.rpow_ofNat, mul_assoc C₂]
  exact key

/-! ### Run A -/

variable (hG ν) in
/-- **The bound of `K^A`** (Supplement `prop:two-run-gradients`, `eq:two-run-gradients`): for
`α + γ ≤ r`, at real parameters, and for `A'` with values in `𝔤` and `‖A'‖^B ≤ r`,
`a_n² ‖K^A‖ ≤ C (α + γ + ‖A'‖^B)` at the plaquettes of `Y(σ)`. -/
theorem exists_curlA_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r →
          ∀ μ μ' x, PlaqIn (T.sitesA Yc σ) μ μ' x →
            T.spacing ^ 2 * ‖(T.gradientSourceA Yc σ s A').1 μ μ' x‖ ≤
              C * (T.α + T.γ + T.normB A') := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_isSmallArgumentAt_A hG ν hGc hν
  refine ⟨c, hc, 2 * C + Real.sqrt N * C, by positivity,
    fun T hT Yc σ s hs him A' hA' hle μ μ' x hx ↦ ?_⟩
  have h := H T hT Yc σ s hs him A' hA' hle
  have h₁ := h.curv_moved_le μ μ' x hx
  have h₂ := h.curv_le T.spacing_pos hx
  have h₃ := h.curl_le μ μ' x hx
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
    (sq_nonneg _)).trans ?_
  linarith

variable (hG ν) in
/-- **The bound of `p^A`** (Supplement `prop:two-run-gradients`, `eq:two-run-gradients`): for
`α + γ ≤ r`, at real parameters, and for `A'` with values in `𝔤` and `‖A'‖^B ≤ r`,
`a_n³ ‖p^A‖ ≤ C (α + γ + ‖A'‖^B)` at the interior bonds of `Y(σ)`. -/
theorem exists_valueA_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r →
          ∀ μ x, IsInteriorBond T.A (T.sitesA Yc σ) μ x →
            T.spacing ^ 3 * ‖(T.gradientSourceA Yc σ s A').2.2 μ x‖ ≤
              C * (T.α + T.γ + T.normB A') := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_isSmallArgumentAt_A hG ν hGc hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := ParameterFamilies.exists_gradientValue_le hν
  refine ⟨min c₁ (c₂ / (2 * C₁ + 1)), by positivity, C₂ * C₁, by positivity,
    fun T hT Yc σ s hs him A' hA' hle μ x hx ↦ ?_⟩
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.1 hT
  rw [le_div_iff₀ (by positivity)] at hle₂ hT₂
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hr := T.normB_nonneg A'
  rw [mul_assoc C₂]
  exact H₂ T.numA T.termsA T.twelve_le_L hs.isDefinedAtA (T.tripleA Yc σ s hs ν.β (Or.inl rfl))
    T.vectorBlockSpacing_A (H₁ T hT₁ Yc σ s hs him A' hA' hle₁) (by linarith) μ x hx

end CoreLean.WilsonLoop.TwoRunStep
