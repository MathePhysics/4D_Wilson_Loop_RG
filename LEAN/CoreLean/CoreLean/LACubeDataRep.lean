module

public import CoreLean.CubeGaugeProof
public import CoreLean.CovGaugeProof
public import CoreLean.BGA5
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # The data of a cube at a representative whose derived configuration is a transform

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "let `l = n + 1` and the pair
be the critical pair `q^Y` of a representative of (ii) with `□₀ ⊂ Y^{∼−2}`. [...] in the second with the radii
`ᾱ₀ = 2α'₀` and `ᾱ₁ = C_dpα'₁` (Lemma `lem:domain-pair`(iv)), and in both its configuration is `e^{ia₀𝔥}` in the covariant
gauge of the cube."

`cube_data_rep`: the gauge of a cube with its chart (`cube_gauge_chart_statement`) gives, at every representative
`(q, U, A')` of the set of the cube, the fields of `CubeTermsData` which concern the gauge: `g.w = c.w` and `g.h = c.h`, the
decomposition `w = w_rw_c`, the bounds `eq:cube-gauge` of `𝔥` on `□^{∼4}` at the Hölder exponent `β_d`, and, when the
derived configuration of the representative is the transform of its configuration by a transformation which equals `id`
at the points of the determining set (`lem:domain-pair`(iv) for the critical pair), `𝐔^Θ = e^{ia₀𝔥}` on the bonds of
`□₀` (`def:covariant-gauge`(iii), `covariant_gauge_statement`). This is `cube_data_background` without the background.
* `cube_data_rep`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The data of a cube at a representative** (see the module documentation). -/
theorem cube_data_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₁₁ C₁₇ : ℝ, 0 < c₁₁ ∧ 0 < C₁₇ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      0 ≤ Q.βd → Q.βd ≤ P₀.βb →
    ∀ (m : ℕ) (hm : m + 1 ≤ S.k) {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
      C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) ≤ 1 / 2 →
    ∀ (k : Fin 4 → Fin (stepQ S m)),
    ∃ (c : CubeChart Q m hm k) (g : CubeGauge Q m hm k α₀ α₁ (baseSite S m k)),
      (∀ q U' A', g.w q U' A' = c.w q U' ∧ g.h q U' A' = c.h q) ∧
      (∀ q U' A', CubePairRep Q (m + 1) hm (cube0 S m k) α₀ α₁ q U' A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S m k), g.w q U' A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁))) ∧
      ∀ q U' A', CubePairRep Q (m + 1) hm (cube0 S m k) α₀ α₁ q U' A' →
        sp S.L S.k (m + 1) * sup1On S (cube4 S m k) (g.h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
        sp S.L S.k (m + 1) ^ 2 * supGradOn S (cube4 S m k) (fun _ _ => 1) (g.h q U' A') ≤
          C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
        sp S.L S.k (m + 1) ^ 2 * holderGradOn S (cube4 S m k) (m + 1) (fun _ _ => 1) Q.βd (g.h q U' A') ≤
          C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
        landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k)) (fun _ _ => 1)
          (fun _ => 1) (g.h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
        ((∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ y : BPt (derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k)), g' (crd S 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
              cubeDerived Q m hm k q U' μ x = (pairConfig S q).gauge g' μ x) →
          ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
            (pairConfig S q).gauge (cubeTheta g q U' A') μ x = expU ((Complex.I * aC S) • g.h q U' A' μ x)) := by
  obtain ⟨c₁, C₁₇, hc₁, hC₁₇, hCG⟩ := cube_gauge_chart_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀ (le_refl P₀.βb)
  obtain ⟨c₂, hc₂, hCov⟩ := covariant_gauge_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨min c₁ c₂, C₁₇, lt_min hc₁ hc₂, hC₁₇, fun S Q hSL hSame hϱ hM h10 hβd0 hβdb m hm α₀ α₁ hα₀ hα₁ hsm h17 k
    => ?_⟩
  obtain ⟨c, g, hcg, hbounds, -⟩ := hCG S Q hSL hSame hϱ hM h10 m hm hα₀ hα₁ (hsm.trans (min_le_left _ _)) k
  have hdec : ∀ q U' A', CubePairRep Q (m + 1) hm (cube0 S m k) α₀ α₁ q U' A' →
      ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ fineSet S (cube0 S m k), g.w q U' A' x = wr x * wc x ∧
          ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) := by
    intro q U' A' h
    obtain ⟨wr, wc, hwr, hw⟩ := (hbounds q U' A' h).2.2.2.2
    exact ⟨wr, wc, hwr, fun x hx => ⟨(hw x hx).1, (hw x hx).2.trans (le_of_eq (by ring))⟩⟩
  obtain ⟨-, -, -, -, hIII, -⟩ := hCov S Q hSL hSame hϱ hM h10 m hm hα₀ hα₁ (hsm.trans (min_le_right _ _)) k C₁₇ g
    hC₁₇.le h17 hdec
  refine ⟨c, g, fun q U' A' => hcg q U' A', hdec, fun q U' A' hq => ?_⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hbounds q U' A' hq
  exact ⟨h1, h2, h3 Q.βd hβd0 hβdb, h4, fun ⟨g', hg'1, hg'⟩ => hIII q U' A' g' hq hg'1 hg'⟩

end RetainedSmallField
end CoreLean
