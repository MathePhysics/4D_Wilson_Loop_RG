module

public import CoreLean.SS7b

@[expose] public section

/-! # `prop:space-stability`(ii), SS7c: the shifted term

`prop:space-stability`(ii), last sentence: "Consequently, for a term `𝐄(X, ·, z)` of a family of regular terms with the
constants `α₀`, `α₁`, `E₀`, `κ`, the function `(𝐔, 𝐉, 𝐀, ψ') ↦ 𝐄(X, (e^{ia₀𝐀}𝐔, 𝐉'), z)` is holomorphic on the set of
these quadruples and bounded there by `E₀e^{−κd_j(X)}`." Proof, "The term": "The moved pair is a holomorphic function of
`(𝐔, 𝐉, 𝐀, ψ')` [...] By Definition `def:regular-terms`(i) and (iii) the function `eq:shifted-term` is therefore
holomorphic on the set of these quadruples and bounded there by `E₀e^{−κd_j(X)}`." The quadruples are those of (ii)
(`shiftQuads`: a representative of `𝔘^c_j(X; ½α₀, ½α₁)` with its real part, `𝐀` and `ψ'` with values in `𝔤^c`, and
`eq:shift-domain` with some `ρ ≤ c₁₅ min{α₀, α₁}`). Their moved pairs lie in `𝔘^c_j(X; α₀, α₁)` (`space_stability_ii`),
which gives the bound (`RegularTerms.bound`), and in the manifold of pairs (`pairSpace₂_manifold`). Holomorphy is
holomorphy along the families of quadruples, differentiable maps on an open subset of a complex normed space (the open
polydiscs of `ℂ^m` of `def:pair-families`, or an open set of forms `𝐀`): along such a family the coordinates of the
moved pairs are differentiable (SS7b), and the term agrees near every point with an analytic function of the
coordinates (`RegularTerms.holo`), so the composition is differentiable (`shifted_term`).
* `isOpen_polydisc`, `pairSpace₂_manifold`, `shiftQuads`, `shifted_term`. -/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MovedPlaquette

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem isOpen_polydisc {m : ℕ} (c : Fin m → ℂ) (r : Fin m → ℝ) : IsOpen (polydisc c r) := by
  have e : polydisc c r = ⋂ i, {z : Fin m → ℂ | ‖z i - c i‖ < r i} := by ext z; simp [polydisc]
  rw [e]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (((continuous_apply i).sub continuous_const).norm) continuous_const

/-- The pairs of `𝔘^c_j(X; α₀, α₁)` lie in the manifold `(G^c)^𝖻 × (𝔤^c)^𝖻`. -/
theorem pairSpace₂_manifold {G : GaugeGroup N} {hG : G.LieInput} (hComplex : G.carrier ≤ G.complexified)
    {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ}
    {q : PairOn (N := N) S X} (hq : q ∈ pairSpace₂ Q j X α₀ α₁) : q ∈ PairManifold S G X := by
  obtain ⟨U, A', h⟩ := hq
  intro b
  refine ⟨?_, h.second_mem b⟩
  rw [h.rep b, mul_smul]
  exact G.complexified.mul_mem
    (Subgroup.subset_closure ⟨aC S • A' b, (G.lieCSubmodule hG).smul_mem _ (h.form_mem b), rfl⟩)
    (hComplex (h.real_mem b))

/-- **The quadruples `(𝐔, 𝐉, 𝐀, ψ')` of (ii)** with `ρ ≤ ρ₀`. -/
def shiftQuads {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (j : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) (α₀ α₁ ρ₀ : ℝ) :
    Set (PairOn (N := N) S X × Form1 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S)) :=
  {p | ∃ (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat),
    PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) p.1 U A' ∧ (∀ μ x, p.2.1 μ x ∈ G.lieC) ∧
    (∀ y, p.2.2 y ∈ G.lieC) ∧ ∃ ρ : ℝ, ρ ≤ ρ₀ ∧
      sp S.L S.k j * sup1On S X p.2.1 ≤ ρ ∧
      sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) p.2.1 ≤ ρ ∧
      sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd p.2.1 ≤ ρ ∧
      sp S.L S.k j ^ 2 * sup0On S X p.2.2 ≤ ρ ∧
      sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd p.2.2 ≤ ρ}

/-- **The shifted term `eq:shifted-term`** (see the module documentation). -/
theorem shifted_term (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
      (∀ p ∈ shiftQuads Q j X α₀ α₁ (c₁₅ * min α₀ α₁),
        movedPair S hG p.1 p.2.1 p.2.2 ∈ pairSpace₂ Q j X α₀ α₁ ∧
        ‖T.E X (movedPair S hG p.1 p.2.1 p.2.2) z‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {O : Set F}, IsOpen O →
        ∀ (qf : F → PairOn (N := N) S X) (Af : F → Form1 N (SequenceAverages.N0 S))
        (ψf : F → Form0 N (SequenceAverages.N0 S)),
        DifferentiableOn ℂ (fun w => pairCoords S (qf w)) O → DifferentiableOn ℂ Af O → DifferentiableOn ℂ ψf O →
        (∀ w ∈ O, (qf w, Af w, ψf w) ∈ shiftQuads Q j X α₀ α₁ (c₁₅ * min α₀ α₁)) →
        DifferentiableOn ℂ (fun w => T.E X (movedPair S hG (qf w) (Af w) (ψf w)) z) O := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hSS⟩ := space_stability_ii G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz
  have hmem : ∀ p ∈ shiftQuads Q j X α₀ α₁ (c₁₅ * min α₀ α₁),
      movedPair S hG p.1 p.2.1 p.2.2 ∈ pairSpace₂ Q j X α₀ α₁ := by
    rintro p ⟨U, A', hrep, hAl, hψl, ρ, hρ, h1, h2, h3, h4, h5⟩
    exact (hSS S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a hrep p.2.1 hAl p.2.2 hψl hρ h1 h2 h3 h4 h5).2
  refine ⟨fun p hp => ⟨hmem p hp, T.bound X hX z hz _ (hmem p hp)⟩, ?_⟩
  intro F _ _ O hopen qf Af ψf hq hA hψ hin w hw
  have hmem' : ∀ w' ∈ O, movedPair S hG (qf w') (Af w') (ψf w') ∈ pairSpace₂ Q j X α₀ α₁ :=
    fun w' hw' => hmem (qf w', Af w', ψf w') (hin w' hw')
  have hn := hopen.mem_nhds hw
  have hg := movedPair_coords_differentiableAt hG qf Af ψf (hq.differentiableAt hn) (hA.differentiableAt hn)
    (hψ.differentiableAt hn)
  have hp₀ := hmem' w hw
  obtain ⟨O, -, hOmem, hF⟩ := T.holo X hX z hz
  obtain ⟨F, hFan, hev⟩ := hF _ (pairSpace₂_manifold hComplex hp₀) (hOmem _ hp₀)
  have hEv : (fun w' => T.E X (movedPair S hG (qf w') (Af w') (ψf w')) z) =ᶠ[𝓝 w]
      F ∘ (fun w' => pairCoords S (movedPair S hG (qf w') (Af w') (ψf w'))) := by
    filter_upwards [hg.continuousAt.tendsto.eventually hev, hn] with w' h1 h2
    exact h1 (movedPair S hG (qf w') (Af w') (ψf w')) (pairSpace₂_manifold hComplex (hmem' w' h2)) rfl
  exact ((hFan.differentiableAt.comp w hg).congr_of_eventuallyEq hEv).differentiableWithinAt

end RetainedSmallField
end CoreLean

end
