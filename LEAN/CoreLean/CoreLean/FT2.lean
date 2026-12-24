module

public import CoreLean.FT1
public import CoreLean.FarTerms

@[expose] public section

/-! # `prop:far-terms`, FT2: the bound `eq:far-term`

Proof of `prop:far-terms`: "For `|t_□| ≤ r` the field `𝐀₀ + t_□δ𝐀` with the function `ψ'₀ + t_□δψ'` satisfies
`eq:shift-domain` with `ρ = ⅔α₂` [...] By Proposition `prop:space-stability`(ii) the function
`t_□ ↦ 𝐄(X, (e^{ia₀𝐀}𝐔, 𝐉'), z)` is holomorphic on a neighbourhood of the closed disc of radius `r` and bounded there
by `E₀e^{−κd_j(X)}`, and Cauchy's estimate for the derivative at the centre gives `eq:far-term`." With `α₂ = c₁₅min{α₀, α₁}`
of `shifted_term` and `𝐀₀, ψ'₀` and `rδ𝐀, rδψ'` in `eq:shift-domain` with `⅓α₂`, the quadruples
`(𝐔, 𝐉, 𝐀₀ + tδ𝐀, ψ'₀ + tδψ')` lie in the set of (ii) for `|t| < 2r` (`shift_domain_line`:
`⅓α₂ + |t|⅓α₂/r < α₂`); the term is holomorphic on the disc `|t| < 2r` (`shifted_term` on the polydisc of `ℂ¹`), so
continuous on the closed disc of radius `r` and differentiable inside, and bounded on its circle; Cauchy's estimate
(`FarTerms.far_term`) gives `|∂_t𝐄|_{t = 0}| ≤ r⁻¹E₀e^{−κd_j(X)}` (`far_term_bound`).
* `line_quads`, `far_term_bound`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The quadruples of the line `t ↦ (𝐔, 𝐉, 𝐀₀ + tδ𝐀, ψ'₀ + tδψ')`, `|t| < 2r`, lie in the set of (ii). -/
theorem line_quads {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) {q : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (hq : PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A')
    {A₀ δA : Form1 N (SequenceAverages.N0 S)} (hA₀ : ∀ μ x, A₀ μ x ∈ G.lieC) (hδA : ∀ μ x, δA μ x ∈ G.lieC)
    {ψ₀ δψ : Form0 N (SequenceAverages.N0 S)} (hψ₀ : ∀ y, ψ₀ y ∈ G.lieC) (hδψ : ∀ y, δψ y ∈ G.lieC) {r : ℝ}
    (hr : 0 < r)
    (h1 : sp S.L S.k j * sup1On S X A₀ ≤ α₂ / 3)
    (h2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A₀ ≤ α₂ / 3)
    (h3 : sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd A₀ ≤ α₂ / 3)
    (h4 : sp S.L S.k j ^ 2 * sup0On S X ψ₀ ≤ α₂ / 3)
    (h5 : sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ₀ ≤ α₂ / 3)
    (k1 : sp S.L S.k j * sup1On S X (((r : ℝ) : ℂ) • δA) ≤ α₂ / 3)
    (k2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) (((r : ℝ) : ℂ) • δA) ≤ α₂ / 3)
    (k3 : sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd (((r : ℝ) : ℂ) • δA) ≤
      α₂ / 3)
    (k4 : sp S.L S.k j ^ 2 * sup0On S X (((r : ℝ) : ℂ) • δψ) ≤ α₂ / 3)
    (k5 : sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd (((r : ℝ) : ℂ) • δψ) ≤
      α₂ / 3) :
    ∀ t : ℂ, ‖t‖ < 2 * r → (q, A₀ + t • δA, ψ₀ + t • δψ) ∈ shiftQuads Q j X α₀ α₁ α₂ := by
  intro t ht
  obtain ⟨l1, l2, l3, l4, l5⟩ := shift_domain_line S (supportedConfigValue S (fineSet S X) U) Q.βd A₀ δA ψ₀ δψ hr
    h1 h2 h3 h4 h5 k1 k2 k3 k4 k5 t
  refine ⟨U, A', hq, fun μ x => (G.lieCSubmodule hG).add_mem (hA₀ μ x) ((G.lieCSubmodule hG).smul_mem t (hδA μ x)),
    fun y => (G.lieCSubmodule hG).add_mem (hψ₀ y) ((G.lieCSubmodule hG).smul_mem t (hδψ y)),
    α₂ / 3 + ‖t‖ * (α₂ / 3) / r, ?_, l1, l2, l3, l4, l5⟩
  have : ‖t‖ * (α₂ / 3) / r ≤ 2 * (α₂ / 3) := by
    rw [div_le_iff₀ hr]
    have := mul_le_mul_of_nonneg_right ht.le (by positivity : (0 : ℝ) ≤ α₂ / 3)
    linarith only [this]
  linarith only [this]

/-- **`eq:far-term`** (see the module documentation). -/
theorem far_term_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A' →
    ∀ (A₀ δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A₀ μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
    ∀ (ψ₀ δψ : Form0 N (SequenceAverages.N0 S)), (∀ y, ψ₀ y ∈ G.lieC) → (∀ y, δψ y ∈ G.lieC) →
    ∀ {r : ℝ}, 0 < r →
      sp S.L S.k j * sup1On S X A₀ ≤ c₁₅ * min α₀ α₁ / 3 →
      sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A₀ ≤ c₁₅ * min α₀ α₁ / 3 →
      sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd A₀ ≤
        c₁₅ * min α₀ α₁ / 3 →
      sp S.L S.k j ^ 2 * sup0On S X ψ₀ ≤ c₁₅ * min α₀ α₁ / 3 →
      sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ₀ ≤ c₁₅ * min α₀ α₁ / 3 →
      sp S.L S.k j * sup1On S X (((r : ℝ) : ℂ) • δA) ≤ c₁₅ * min α₀ α₁ / 3 →
      sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) (((r : ℝ) : ℂ) • δA) ≤
        c₁₅ * min α₀ α₁ / 3 →
      sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd (((r : ℝ) : ℂ) • δA) ≤
        c₁₅ * min α₀ α₁ / 3 →
      sp S.L S.k j ^ 2 * sup0On S X (((r : ℝ) : ℂ) • δψ) ≤ c₁₅ * min α₀ α₁ / 3 →
      sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd (((r : ℝ) : ℂ) • δψ) ≤
        c₁₅ * min α₀ α₁ / 3 →
      ‖deriv (fun t : ℂ => T.E X (movedPair S hG q (A₀ + t • δA) (ψ₀ + t • δψ)) z) 0‖ ≤
        1 / r * (E₀ * Real.exp (-κ * linearSize S j X)) := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz q U A' hq A₀ δA hA₀ hδA ψ₀ δψ hψ₀ hδψ r
    hr h1 h2 h3 h4 h5 k1 k2 k3 k4 k5
  obtain ⟨hB, hH⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz
  have hα₂ : 0 ≤ c₁₅ * min α₀ α₁ := mul_nonneg hc₁₅.le (le_min hα₀ hα₁)
  -- the quadruples of the disc `|t| < 2r`
  have hquad := line_quads hα₂ hq hA₀ hδA hψ₀ hδψ hr h1 h2 h3 h4 h5 k1 k2 k3 k4 k5
  -- the term is holomorphic on the disc `|t| < 2r`
  have hpd := hH (isOpen_polydisc (m := 1) (fun _ => 0) (fun _ => 2 * r)) (fun _ => q) (fun w => A₀ + w 0 • δA)
    (fun w => ψ₀ + w 0 • δψ) (differentiableOn_const _)
    ((differentiable_const _).add ((differentiable_apply 0).smul_const δA)).differentiableOn
    ((differentiable_const _).add ((differentiable_apply 0).smul_const δψ)).differentiableOn
    (fun w hw => hquad (w 0) (by simpa using hw 0))
  have hdisc : DifferentiableOn ℂ (fun t : ℂ => T.E X (movedPair S hG q (A₀ + t • δA) (ψ₀ + t • δψ)) z)
      (ball 0 (2 * r)) := by
    have hι : DifferentiableOn ℂ (fun t : ℂ => (fun _ : Fin 1 => t)) (ball 0 (2 * r)) :=
      (differentiable_pi.2 fun _ => differentiable_id).differentiableOn
    have hmaps : MapsTo (fun t : ℂ => (fun _ : Fin 1 => t)) (ball 0 (2 * r)) (polydisc (fun _ => 0) fun _ => 2 * r) :=
      fun t ht i => by simpa [mem_ball_zero_iff] using ht
    have hc := hpd.comp hι hmaps
    simp only [Function.comp_def] at hc
    exact hc
  have hcl : DiffContOnCl ℂ (fun t : ℂ => T.E X (movedPair S hG q (A₀ + t • δA) (ψ₀ + t • δψ)) z) (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl (hdisc.mono ?_)
    rw [closure_ball 0 hr.ne']
    exact closedBall_subset_ball (by linarith only [hr])
  refine FarTerms.far_term hr hcl fun t ht => ?_
  have hts : ‖t‖ = r := by simpa using ht
  exact (hB _ (hquad t (by rw [hts]; linarith only [hr]))).2

end RetainedSmallField
end CoreLean

end
