module

public import CoreLean.FT2
public import CoreLean.FT3
public import CoreLean.DT4b
public import CoreLean.DT4c

@[expose] public section

/-! # `cor:direct-terms`(i)

"(i) `D_{X,ζ}(t)` is a holomorphic function of `t`, of the pair, and of `𝓗`, it vanishes if `ζ` vanishes at every site
of `X`, it does not change when the pair and `𝓗` are replaced by `(𝐔^u, Ad_u𝐉)` and `Ad_u𝓗` for a gauge transformation
`u` of the sites of `X` with values in `G`, and `|D_{X,ζ}(t)| ≤ 3(1 + 3c_ζ)(h/α₂)E₀e^{−κd_j(X)}`."

*The bound* (`direct_term_bound`): `prop:far-terms` (`far_term_bound`) with the ten inequalities of `direct_hyps`,
`1/r = 3(1 + 3c_ζ)h/α₂`. *The holomorphy* (`direct_term_holo`): `far_term_holo` with the families `t𝓗` and `ζ𝓗`, the
quadruples of the line from `line_quads`. *The vanishing* (`direct_term_vanish`): for `|τ| < 2r` the moved pairs lie in
`𝔘^c_j(X; α₀, α₁)` (`shifted_term`, `line_quads`), and if `ζ = 0` on the sites of `X` they have the first entry and the
second entry at the interior bonds of the moved pair of `t𝓗` (`movedPair_local`), so the term does not depend on `τ`
there (`OldFamily.interior_local`). *The invariance* (`direct_term_inv`): `e^{ia₀Ad_u𝐀}𝐔^u = (e^{ia₀𝐀}𝐔)^u`
(`movedPair_gauge`); the transform `p''` by `u^{−1}` of the moved pair of the transformed data lies in the space
(`pairSpace₂_of_interior`), the term takes the same value at `p''^u` and at `p''` (`OldFamily.gauge_inv`), and at `p''`
and at the moved pair (`OldFamily.interior_local`). The four parts with common constants (`direct_terms_i`).
* `direct_term_bound`, `direct_term_holo`, `direct_term_vanish`, `direct_term_inv`, `direct_terms_i`. -/

open Set Metric Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`cor:direct-terms`(i), the bound `eq:direct-term`.** -/
theorem direct_term_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      T.dom.ArgRep X q U A' →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) → ∀ {h c : ℝ}, 0 < h → 0 ≤ c →
      h ≤ c₁₅ * min α₀ α₁ / 3 → FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
    ∀ {ζ : Site (SequenceAverages.N0 S) → ℝ}, ZetaBounds S X j c ζ → ∀ {t : ℂ}, ‖t‖ ≤ 1 →
      ‖directTerm S hG T.E z q H ζ t‖ ≤
        3 * (1 + 3 * c) * (h / (c₁₅ * min α₀ α₁)) * (E₀ * Real.exp (-κ * linearSize S j X)) := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hFT⟩ := far_term_bound G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz q U A' hq H hH h c hh hc hhα hF ζ hζ t ht
  obtain ⟨hr, h1, h2, h3, h4, h5, k1, k2, k3, k4, k5⟩ := direct_hyps hjk hq.rep hh hc hhα hF hζ ht
  have hA₀ : ∀ μ x, (t • H) μ x ∈ G.lieC := fun μ x => (G.lieCSubmodule hG).smul_mem t (hH μ x)
  have hδA : ∀ μ x, zetaField S ζ H μ x ∈ G.lieC := fun μ x => (G.lieCSubmodule hG).smul_mem _ (hH μ x)
  have hz0 : ∀ y, (0 : Form0 N (SequenceAverages.N0 S)) y ∈ G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  have hD := hFT S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz hq (t • H) (zetaField S ζ H) hA₀ hδA 0 0 hz0 hz0
    hr h1 h2 h3 h4 h5 k1 k2 k3 k4 k5
  simp only [smul_zero, add_zero] at hD
  have hα₂ : 0 < c₁₅ * min α₀ α₁ := by linarith only [hh, hhα]
  have e : 1 / (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)) = 3 * (1 + 3 * c) * (h / (c₁₅ * min α₀ α₁)) := by
    field_simp
  rw [e] at hD
  exact hD

/-- **`cor:direct-terms`(i), the holomorphy** in `t`, in the pair, and in `𝓗`: along differentiable families on a
polydisc, at every point of which the hypotheses hold. -/
theorem direct_term_holo (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X → ∀ {h c : ℝ}, 0 < h → 0 ≤ c → h ≤ c₁₅ * min α₀ α₁ / 3 →
    ∀ {ζ : Site (SequenceAverages.N0 S) → ℝ}, ZetaBounds S X j c ζ →
    ∀ {m : ℕ} (cc : Fin m → ℂ) (rr : Fin m → ℝ) (qf : (Fin m → ℂ) → PairOn (N := N) S X)
      (Hf : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 S)) (tf : (Fin m → ℂ) → ℂ),
      DifferentiableOn ℂ (fun w => pairCoords S (qf w)) (polydisc cc rr) → DifferentiableOn ℂ Hf (polydisc cc rr) →
      DifferentiableOn ℂ tf (polydisc cc rr) →
      ∀ U : SupportedConfig S (fineSet S X) N, (∀ w ∈ polydisc cc rr, (∃ A' : XBonds S X → Mat,
        T.dom.ArgRep X (qf w) U A' ∧
        FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h (Hf w)) ∧
        (∀ μ x, Hf w μ x ∈ G.lieC) ∧ ‖tf w‖ ≤ 1) →
      DifferentiableOn ℂ (fun w => directTerm S hG T.E z (qf w) (Hf w) ζ (tf w)) (polydisc cc rr) := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hFH⟩ := far_term_holo G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz h c hh hc hhα ζ hζ m cc rr qf Hf tf
    hqd hHd htd U hw
  have hα₂ : 0 ≤ c₁₅ * min α₀ α₁ := by linarith only [hh, hhα]
  have hr : 0 < c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h) := by
    have : 0 < 1 + 3 * c := by linarith only [hc]
    have : 0 < c₁₅ * min α₀ α₁ := by linarith only [hh, hhα]
    positivity
  have hz0 : ∀ y, (0 : Form0 N (SequenceAverages.N0 S)) y ∈ G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  have hζd : DifferentiableOn ℂ (fun w => zetaField S ζ (Hf w)) (polydisc cc rr) :=
    differentiableOn_pi.2 fun ν => differentiableOn_pi.2 fun y =>
      ((differentiableOn_pi.1 (differentiableOn_pi.1 hHd ν) y).const_smul (((ζ y : ℝ) : ℂ)))
  have hfam : ∀ w ∈ polydisc cc rr, ∀ τ : ℂ, ‖τ‖ < 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)) →
      (qf w, tf w • Hf w + τ • zetaField S ζ (Hf w), (fun _ => (0 : Form0 N (SequenceAverages.N0 S))) w +
        τ • (fun _ => (0 : Form0 N (SequenceAverages.N0 S))) w) ∈ shiftQuadsAt T.dom X U (c₁₅ * min α₀ α₁) := by
    intro w hw' τ hτ
    obtain ⟨⟨A', hq, hF⟩, hHl, ht⟩ := hw w hw'
    obtain ⟨-, h1, h2, h3, h4, h5, k1, k2, k3, k4, k5⟩ := direct_hyps hjk hq.rep hh hc hhα hF hζ ht
    exact line_quads hα₂ hq (fun μ x => (G.lieCSubmodule hG).smul_mem _ (hHl μ x))
      (fun μ x => (G.lieCSubmodule hG).smul_mem _ (hHl μ x)) hz0 hz0 hr h1 h2 h3 h4 h5 k1 k2 k3 k4 k5 τ hτ
  have hD := hFH S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz hr cc rr qf (fun w => tf w • Hf w)
    (fun w => zetaField S ζ (Hf w)) (fun _ => 0) (fun _ => 0) hqd (htd.smul hHd) hζd
    (differentiableOn_const _) (differentiableOn_const _) U hfam
  simp only [smul_zero, add_zero] at hD
  exact hD

/-- The moved pairs of the line have the property `PP`, for `|τ| < 2r`, if the pairs of the quadruples do (as the membership in the class). -/
theorem direct_line_mem {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ}
    (hjk : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ α₂ : ℝ}
    {𝔡 : TermDomain Q j α₀ α₁} {PP : PairOn (N := N) S X → Prop} {U : SupportedConfig S (fineSet S X) N}
    (hB : ∀ p ∈ shiftQuadsAt 𝔡 X U α₂, PP (movedPair S hG p.1 p.2.1 p.2.2)) {q : PairOn (N := N) S X} {A' : XBonds S X → Mat}
    (hq : 𝔡.ArgRep X q U A') {H : Form1 N (SequenceAverages.N0 S)}
    (hH : ∀ μ x, H μ x ∈ G.lieC) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hhα : h ≤ α₂ / 3)
    (hF : FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H)
    {ζ : Site (SequenceAverages.N0 S) → ℝ} (hζ : ZetaBounds S X j c ζ) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    0 < α₂ / (3 * (1 + 3 * c) * h) ∧ ∀ τ : ℂ, ‖τ‖ < 2 * (α₂ / (3 * (1 + 3 * c) * h)) →
      PP (movedPair S hG q (t • H + τ • zetaField S ζ H) 0) := by
  obtain ⟨hr, h1, h2, h3, h4, h5, k1, k2, k3, k4, k5⟩ := direct_hyps hjk hq.rep hh hc hhα hF hζ ht
  have hα₂ : 0 ≤ α₂ := by linarith only [hh, hhα]
  have hz0 : ∀ y, (0 : Form0 N (SequenceAverages.N0 S)) y ∈ G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  refine ⟨hr, fun τ hτ => ?_⟩
  have hl := line_quads hα₂ hq (fun μ x => (G.lieCSubmodule hG).smul_mem t (hH μ x))
    (fun μ x => (G.lieCSubmodule hG).smul_mem _ (hH μ x)) hz0 hz0 hr h1 h2 h3 h4 h5 k1 k2 k3 k4 k5 τ hτ
  have := hB _ hl
  simp only [smul_zero, add_zero] at this
  exact this

/-- **`cor:direct-terms`(i), the vanishing**: `D_{X,ζ}(t) = 0` if `ζ` vanishes at every site of `X`. -/
theorem direct_term_vanish (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      T.dom.ArgRep X q U A' →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) → ∀ {h c : ℝ}, 0 < h → 0 ≤ c →
      h ≤ c₁₅ * min α₀ α₁ / 3 → FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
    ∀ {ζ : Site (SequenceAverages.N0 S) → ℝ}, ZetaBounds S X j c ζ → ∀ {t : ℂ}, ‖t‖ ≤ 1 →
      (∀ x ∈ fineSet S X, ζ x = 0) → directTerm S hG T.E z q H ζ t = 0 := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz q U A' hq H hH h c hh hc hhα hF ζ hζ t ht
    hζ0
  obtain ⟨hB, -⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz
  obtain ⟨hr, hmem⟩ := direct_line_mem hjk (PP := (· ∈ T.dom.set X)) (fun p hp => (hB p ⟨U, hp⟩).1) hq hH hh hc hhα hF hζ ht
  have h2r : (0 : ℝ) < 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)) := by linarith only [hr]
  have hmem0 := hmem 0 (by rw [norm_zero]; exact h2r)
  rw [zero_smul, add_zero] at hmem0
  have hev : (fun τ : ℂ => T.E X (movedPair S hG q (t • H + τ • zetaField S ζ H) 0) z) =ᶠ[𝓝 0]
      fun _ => T.E X (movedPair S hG q (t • H) 0) z := by
    refine eventually_of_mem (ball_mem_nhds 0 h2r) fun τ hτ => ?_
    have hτ' : ‖τ‖ < 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)) := mem_ball_zero_iff.1 hτ
    have hloc := movedPair_local S hG q (A := t • H + τ • zetaField S ζ H) (A' := t • H) fun ν y hy => by
      show t • H ν y + τ • (((ζ y : ℝ) : ℂ) • H ν y) = t • H ν y
      rw [hζ0 y hy, Complex.ofReal_zero, zero_smul, smul_zero, add_zero]
    exact T.interior_local X hX z hz _ (hmem τ hτ') _ hmem0 hloc.1 hloc.2
  unfold directTerm
  rw [hev.deriv_eq, deriv_const]

/-- **`cor:direct-terms`(i), the invariance** under the gauge transformations of the sites with values in `G`. -/
theorem direct_term_inv (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      T.dom.ArgRep X q U A' →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) → ∀ {h c : ℝ}, 0 < h → 0 ≤ c →
      h ≤ c₁₅ * min α₀ α₁ / 3 → FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
    ∀ {ζ : Site (SequenceAverages.N0 S) → ℝ}, ZetaBounds S X j c ζ → ∀ {t : ℂ}, ‖t‖ ≤ 1 →
    T.IsInvariant → ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
      directTerm S hG T.E z (gaugePair S u q) (AdF1 u H) ζ t = directTerm S hG T.E z q H ζ t := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz q U A' hq H hH h c hh hc hhα hF ζ hζ t ht
    hinv u hu
  obtain ⟨hB, -⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz
  obtain ⟨hr, hmem⟩ := direct_line_mem hjk (PP := (· ∈ T.dom.set X)) (fun p hp => (hB p ⟨U, hp⟩).1) hq hH hh hc hhα hF hζ ht
  have h2r : (0 : ℝ) < 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)) := by linarith only [hr]
  have huC : ∀ x, u x ∈ G.complexified := fun x => hComplex (hu x)
  -- the entries of the pair
  have hq1 : ∀ b, q.1 b ∈ G.complexified := by
    rintro ⟨⟨μ, x⟩, hb⟩
    rw [hq.rep.rep]
    have hUc : ∀ ν y, supportedConfigValue S (fineSet S X) U ν y ∈ G.complexified := fun ν y => by
      unfold supportedConfigValue
      split_ifs
      · exact hComplex (hq.rep.real_mem _)
      · exact G.complexified.one_mem
    have hAl : ∀ ν y, formValue S X A' ν y ∈ G.lieC := fun ν y => by
      unfold formValue
      split_ifs
      · exact hq.rep.form_mem _
      · exact (G.lieCSubmodule hG).zero_mem
    have hE := expMul_mem (aC S) hG hUc hAl μ x
    have e : expMul (aC S) (formValue S X A') (supportedConfigValue S (fineSet S X) U) μ x =
        expU ((Complex.I * aC S) • A' ⟨(μ, x), hb⟩) * U ⟨(μ, x), hb⟩ := by
      show expU ((Complex.I * aC S) • formValue S X A' μ x) * supportedConfigValue S (fineSet S X) U μ x = _
      rw [formValue_on S _ hb, configValue_on S _ hb]
    rw [e] at hE
    exact hE
  have hq2 : ∀ b, q.2 b ∈ G.lieC := hq.rep.second_mem
  -- the field of the transformed data
  have hAd : ∀ τ : ℂ, t • AdF1 u H + τ • zetaField S ζ (AdF1 u H) = AdF1 u (t • H + τ • zetaField S ζ H) :=
    fun τ => funext fun ν => funext fun y => by
      simp only [AdF1, zetaField, Pi.add_apply, Pi.smul_apply, Ad_add, Ad_smul]
  have hev : (fun τ : ℂ => T.E X (movedPair S hG (gaugePair S u q) (t • AdF1 u H + τ • zetaField S ζ (AdF1 u H)) 0)
      z) =ᶠ[𝓝 0] fun τ => T.E X (movedPair S hG q (t • H + τ • zetaField S ζ H) 0) z := by
    refine eventually_of_mem (ball_mem_nhds 0 h2r) fun τ hτ => ?_
    have hτ' : ‖τ‖ < 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)) := mem_ball_zero_iff.1 hτ
    have hAτ : ∀ μ x, (t • H + τ • zetaField S ζ H) μ x ∈ G.lieC := fun μ x =>
      (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem t (hH μ x))
        ((G.lieCSubmodule hG).smul_mem τ ((G.lieCSubmodule hG).smul_mem _ (hH μ x)))
    have hcov := movedPair_gauge S hG q (t • H + τ • zetaField S ζ H) huC
    have hp'' := T.dom.interior_mem X _ (hmem τ hτ') _ (pairSpace₂_of_interior S (T.dom.set_sub X (hmem τ hτ')) hcov.1 hcov.2
      (movedPair_gauge_mem S hG huC hq1 hq2 hAτ)) hcov.1 hcov.2
    show T.E X (movedPair S hG (gaugePair S u q) (t • AdF1 u H + τ • zetaField S ζ (AdF1 u H)) 0) z = _
    rw [hAd τ, ← gaugePair_inv S (movedPair S hG (gaugePair S u q) (AdF1 u (t • H + τ • zetaField S ζ H)) 0) u,
      hinv X hX z hz _ hp'' u hu]
    exact T.interior_local X hX z hz _ hp'' _ (hmem τ hτ') hcov.1 hcov.2
  unfold directTerm
  exact hev.deriv_eq

/-- **`cor:direct-terms`(i)**, with common constants `a₆` and `α₂ = c₁₅min{α₀, α₁}`. -/
theorem direct_terms_i (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X → ∀ {h c : ℝ}, 0 < h → 0 ≤ c → h ≤ c₁₅ * min α₀ α₁ / 3 →
    ∀ {ζ : Site (SequenceAverages.N0 S) → ℝ}, ZetaBounds S X j c ζ →
      -- the bound, the vanishing, and the invariance
      (∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
        T.dom.ArgRep X q U A' →
        ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) →
          FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H → ∀ {t : ℂ}, ‖t‖ ≤ 1 →
        ‖directTerm S hG T.E z q H ζ t‖ ≤
            3 * (1 + 3 * c) * (h / (c₁₅ * min α₀ α₁)) * (E₀ * Real.exp (-κ * linearSize S j X)) ∧
          ((∀ x ∈ fineSet S X, ζ x = 0) → directTerm S hG T.E z q H ζ t = 0) ∧
          (T.IsInvariant → ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
            directTerm S hG T.E z (gaugePair S u q) (AdF1 u H) ζ t = directTerm S hG T.E z q H ζ t)) ∧
      -- the holomorphy
      ∀ {m : ℕ} (cc : Fin m → ℂ) (rr : Fin m → ℝ) (qf : (Fin m → ℂ) → PairOn (N := N) S X)
        (Hf : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 S)) (tf : (Fin m → ℂ) → ℂ),
        DifferentiableOn ℂ (fun w => pairCoords S (qf w)) (polydisc cc rr) →
        DifferentiableOn ℂ Hf (polydisc cc rr) → DifferentiableOn ℂ tf (polydisc cc rr) →
        ∀ U : SupportedConfig S (fineSet S X) N, (∀ w ∈ polydisc cc rr, (∃ A' : XBonds S X → Mat,
          T.dom.ArgRep X (qf w) U A' ∧
          FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h (Hf w)) ∧
          (∀ μ x, Hf w μ x ∈ G.lieC) ∧ ‖tf w‖ ≤ 1) →
        DifferentiableOn ℂ (fun w => directTerm S hG T.E z (qf w) (Hf w) ζ (tf w)) (polydisc cc rr) := by
  obtain ⟨a₁, c₁, ha₁, hc₁, hb⟩ := direct_term_bound G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₂, c₂, ha₂, hc₂, hho⟩ := direct_term_holo G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₃, c₃, ha₃, hc₃, hva⟩ := direct_term_vanish G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₄, c₄, ha₄, hc₄, hin⟩ := direct_term_inv G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min (min a₁ a₂) (min a₃ a₄), min (min c₁ c₂) (min c₃ c₄), lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄),
    lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄), ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz h c hh hc hhα ζ hζ
  have hm : 0 ≤ min α₀ α₁ := le_min hα₀ hα₁
  have hcm : ∀ {c' : ℝ}, min (min c₁ c₂) (min c₃ c₄) ≤ c' → h ≤ c' * min α₀ α₁ / 3 := fun hle =>
    hhα.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hm) (by norm_num))
  have a1 : α₀ ≤ a₁ ∧ α₁ ≤ a₁ := ⟨hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _)),
    hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have a2 : α₀ ≤ a₂ ∧ α₁ ≤ a₂ := ⟨hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _)),
    hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have a3 : α₀ ≤ a₃ ∧ α₁ ≤ a₃ := ⟨hα₀a.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hα₁a.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have a4 : α₀ ≤ a₄ ∧ α₁ ≤ a₄ := ⟨hα₀a.trans ((min_le_right _ _).trans (min_le_right _ _)),
    hα₁a.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have h1 := hcm ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := hcm ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := hcm ((min_le_right _ _).trans (min_le_left _ _))
  have h4 := hcm ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun hq H hH hF t ht => ⟨?_, fun hζ0 => hva S Q hSL hSame hϱ hM hjk hα₀ hα₁ a3.1 a3.2 T hX hz hq hH hh hc
    h3 hF hζ ht hζ0, fun hinv u hu => hin S Q hSL hSame hϱ hM hjk hα₀ hα₁ a4.1 a4.2 T hX hz hq hH hh hc h4 hF hζ ht hinv u hu⟩,
    fun cc rr qf Hf tf hqd hHd htd U hw => hho S Q hSL hSame hϱ hM hjk hα₀ hα₁ a2.1 a2.2 T hX hz hh hc h2 hζ cc rr qf
      Hf tf hqd hHd htd U hw⟩
  -- the bound with `c₁` gives the bound with the smaller constant
  have hb' := hb S Q hSL hSame hϱ hM hjk hα₀ hα₁ a1.1 a1.2 T hX hz hq hH hh hc h1 hF hζ ht
  have hm1 : 0 < c₁ * min α₀ α₁ := by linarith only [hh, h1]
  have hK : 0 < 3 * (1 + 3 * c) * (h / (c₁ * min α₀ α₁)) :=
    mul_pos (by linarith only [hc]) (div_pos hh hm1)
  have hE : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) :=
    (mul_nonneg_iff_of_pos_left hK).1 ((norm_nonneg _).trans hb')
  refine hb'.trans ?_
  have hmin : 0 < min (min c₁ c₂) (min c₃ c₄) * min α₀ α₁ := by linarith only [hh, hhα]
  have hle : h / (c₁ * min α₀ α₁) ≤ h / (min (min c₁ c₂) (min c₃ c₄) * min α₀ α₁) :=
    div_le_div_of_nonneg_left hh.le hmin (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hm)
  have h3c : 0 ≤ 3 * (1 + 3 * c) := by linarith only [hc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle h3c) hE

end RetainedSmallField
end CoreLean

end
