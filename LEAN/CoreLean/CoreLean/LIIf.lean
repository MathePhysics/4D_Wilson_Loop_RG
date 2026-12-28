module

public import CoreLean.LIIe
public import CoreLean.RetainedBondProjection

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIf: the uniform uniqueness of the Landau correction

The uniqueness counterpart of `retainedLandauCorrectionAt_with_residual_uniform_of_local_plaquettes`: constants
`δ, ρ, δ_L` depending only on `G` and the half block size, such that for a base with small local plaquettes and the
hypotheses of the correction on the prefix, two real supported corrections of `(A₁, u₁)` in a ball of radius `r`
(with the smallness conditions in terms of `ρ, δ_L`) for which `u₁e^{iλ}` is admissible and the corrected field is in
the Landau gauge coincide (`correction_unique_of_siteFactorDomains_at`, with the uniform chart lemmas as in the
existence proof).
* `correction_unique_uniform_of_local_plaquettes`. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SFBounds SmallFieldBlocks WalkLocal BlockFormDirichlet RelativeAverage MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Coarse[" S "]" => BPt S → Mat
local notation "logUnit" => fun W : Matˣ => LogM (W : Mat)

/-- **The uniform uniqueness of the Landau correction** (see the module documentation). -/
theorem correction_unique_uniform_of_local_plaquettes
    (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h)
    {B_R C_H : ℝ} (hBR : 0 ≤ B_R) (hCH : 0 ≤ C_H) :
    ∃ δ ρ δL : ℝ, 0 < δ ∧ 0 < ρ ∧ ρ ≤ (2 : ℝ)⁻¹ ^ 14 ∧ 0 < δL ∧
      ∀ (S : SeqDom), hS S = h → ∀ m : ℕ, 0 < m → m ≤ S.k →
      (∀ n, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n) →
      8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (α : ℝ),
      let T := S.truncate m
      0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ → LatticeKappa.IsGField G U₀ →
      ∀ W : Set Fine[S], AdmissibilityPlaquettesOn T U₀ W α →
      (∀ x, T.ef x ∈ T.Ω 1 → x ∈ T.ef ⁻¹' ΩD) →
      (∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        Wf T U₀ y x ∈ G.complexified) →
      (∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y,
        (Wf T U₀ y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      SequenceSymmetry.UnitG' T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N) →
      UnitMD T hG (⟨fun _ => True, logUnit, U₀, 0, 1, T.ef ⁻¹' ΩD⟩ : Data T N) →
      GaugeStepOperatorProperties T hG ΩD U₀ B_R C_H →
      ∀ (A₁ : Forms[S]) (u₁ : Fine[S] → GLN) (β r : ℝ), 0 ≤ β → 0 ≤ r →
      (∀ μ x, A₁ μ x ∈ G.lie) → (∀ x, u₁ x ∈ G.carrier) →
      (∀ j ≤ m, ∀ μ x, S.ef x ∈ S.Ω j →
        let a := sp S.L S.k (min j (m - 1))
        a * ‖A₁ μ x‖ ≤ β ∧ ∀ ν : Fin 4, a ^ 2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ β) →
      Admissible T .mean U₀ u₁ → InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁) →
      (S.L : ℝ) * β < ρ → 2 * r ≤ ρ → 2 * (2 + 2 * (4 / ρ ^ 2) * ρ) * r ≤ δL →
      (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14 → 2 * r ≤ (2 : ℝ)⁻¹ ^ 14 → 4 * (S.L : ℝ) ^ 4 * B_R * β ≤ r / 2 →
      16 * (B_R * (32 * 2 ^ 12 * (S.L : ℝ) ^ 2) + (1 + B_R) * C_H * (4 / ρ ^ 2)) *
        ((S.L : ℝ) ^ 4 * β + 2 * r) ≤ 1 →
      ∀ lam lam' : Scalars[S], CorrectionRealSupported T hG ΩD lam → CorrectionRealSupported T hG ΩD lam' →
        GaugeCorrectionBound T U₀ lam r → GaugeCorrectionBound T U₀ lam' r →
        Admissible T .mean U₀ (fun x => u₁ x * expU (Complex.I • lam x)) →
        Admissible T .mean U₀ (fun x => u₁ x * expU (Complex.I • lam' x)) →
        InLandauGauge T hG ΩD U₀ (correctedField T U₀ A₁ lam) →
        InLandauGauge T hG ΩD U₀ (correctedField T U₀ A₁ lam') → lam = lam' := by
  obtain ⟨δDer, hδDer, hDer⟩ := admissibilityChartAtZero_of_local_plaquettes G hGc h hh
  obtain ⟨δHol, ρHol, hδHol, hρHol, hρHolSmall, hHol⟩ :=
    admissibilityLog_weighted_chart_of_local_plaquettes G hGc h hh
  obtain ⟨δReal, hδReal, hReal⟩ := admissibleFactors_and_domains_of_real_of_local_plaquettes G hGc h hh
  obtain ⟨δLog, hδLog, _, hLog⟩ := log_mem_lie G hGc
  let L : ℕ := 2 * h + 1
  have hL : 0 < L := by dsimp only [L]; omega
  let δ := min δDer (min δHol δReal)
  have hδ : 0 < δ := lt_min hδDer (lt_min hδHol hδReal)
  let ρ := min ρHol (δReal / (5 * (L : ℝ)))
  have hρ : 0 < ρ := lt_min hρHol (div_pos hδReal (by positivity))
  have hρHol' : ρ ≤ ρHol := min_le_left _ _
  have hρReal : 5 * (L : ℝ) * ρ ≤ δReal := by
    have h := (le_div_iff₀ (show 0 < 5 * (L : ℝ) by positivity)).1 (min_le_right ρHol (δReal / (5 * (L : ℝ))))
    dsimp only [ρ]
    linarith only [h]
  have hρSmall0 : ρ ≤ (2 : ℝ)⁻¹ ^ 14 := hρHol'.trans hρHolSmall
  refine ⟨δ, ρ, δLog, hδ, hρ, hρSmall0, hδLog, ?_⟩
  intro S hS' m hm hmk hSize hRM ΩD U₀ α T hα hαδ hU W hLocal hD hW hUnit hK0 hKD hOps
  have hSL : S.L = L := (L_eq S).trans (by rw [hS'])
  have hRM₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hOne : (1 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L.trans' (by decide)
    change 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    exact (show 2 * (S.L : ℝ) ≤ 8 * (S.L : ℝ) ^ 2 by nlinarith [sq_nonneg ((S.L : ℝ) - 1)]).trans hRM
  have hαDer : (T.L : ℝ) ^ 2 * α ≤ δDer := hαδ.trans (min_le_left _ _)
  have hαHol : (T.L : ℝ) ^ 2 * α ≤ δHol := hαδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαReal : (T.L : ℝ) ^ 2 * α ≤ δReal := hαδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hDerT := hDer T hS' (fun l _ => hSize l) hRM₂ U₀ α hα hαDer hU W hLocal
  have hρSmall : ρ ≤ (2 : ℝ)⁻¹ ^ 14 := hρHol'.trans hρHolSmall
  intro A₁ u₁ β r hβ hr hLieA₁ hu₁ hInput hAdm hAx hKρ hrρ hrδ hβs hrs hRad hSmall lam lam' hv hw hvb hwb
    hAv hAw hL hL'
  refine correction_unique_of_siteFactorDomains_at S hm hmk hG ΩD U₀ hρ hρSmall hBR hCH hRM hU hD hW hUnit hK0 hKD
    hOps hDerT ?_ (fun W hW hNear => (hLog W hW δLog hNear le_rfl).1) ?_ A₁ u₁ hβ hr hLieA₁ hu₁ hInput hAdm hAx
    hKρ hrρ hrδ hβs hrs hRad hSmall lam lam' hv hw hvb hwb hAv hAw hL hL'
  · intro T' A lam hA hLam y
    exact hHol T hS' hSize hRM₂ U₀ α hα hαHol hU W hLocal A lam
      (fun μ x => (hA μ x).trans hρHol')
      ⟨fun x => (hLam.1 x).trans hρHol',
        fun μ x => (hLam.2.1 μ x).trans hρHol',
        fun x => (hLam.2.2 x).trans hρHol'⟩ y
  · intro T' A u₁ hLieA hu₁ hA hAdm hAx
    have htr : (T.L : ℝ) * (2 * ρ) ≤ δReal := by
      change (S.L : ℝ) * (2 * ρ) ≤ _
      rw [hSL]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hρ.le]
    have htr' : (T.L : ℝ) * (5 * ρ) ≤ δReal := by
      change (S.L : ℝ) * (5 * ρ) ≤ _
      rw [hSL]
      linarith only [hρReal]
    obtain ⟨hFactor, hDomain⟩ := hReal T hS' hSize hRM₂ U₀ α (2 * ρ) hα hαReal hU W hLocal
      (by positivity) htr A (fun μ x => (hA μ x).trans_lt (by linarith)) hLieA
    refine ⟨hDomain u₁ hu₁, ?_⟩
    intro lam hLamReal hLam
    have hLieA' := correctedField_mem_lie T U₀ A lam hρSmall hρSmall hA hLam hG hU hLieA hLamReal.2
    have hA' := correctedField_weighted_bound T U₀ A lam hρSmall hρSmall hA hLam
    obtain ⟨hFactor', hDomain'⟩ := hReal T hS' hSize hRM₂ U₀ α (5 * ρ) hα hαReal hU W hLocal
      (by positivity) htr' (correctedField T U₀ A lam) (fun μ x => (hA' μ x).trans_lt (by linarith))
      hLieA'
    have hExp (x : Fine[S]) : expU (Complex.I • lam x) ∈ G.carrier :=
      RelativeAverage.exp_mem_of_lie G (hLamReal.2 x)
    constructor
    · intro y
      unfold admissibilityProduct
      exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hFactor y)) (hExp _)) (hFactor' y)
    · exact hDomain' (fun x => u₁ x * expU (Complex.I • lam x))
        (fun x => G.carrier.mul_mem (hu₁ x) (hExp x))

end

end CoreLean.RetainedGauge
