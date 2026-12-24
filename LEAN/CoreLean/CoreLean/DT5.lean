module

public import CoreLean.DT4d

@[expose] public section

/-! # `cor:direct-terms`: the last statement

"At the background, for `𝓗 = 𝓗_n`, the restriction of `(U_{n+1}, J(U_{n+1}))`, and functions `ζ_□` as in Lemma
`lem:direct-division`, the sum over `□` of the integrals of `D_{X,ζ_□}(t)` over `t ∈ [0, 1]` is the change of the term
between `U_{n+1}` and `U_n`, by that lemma." Proof: "The last statement of the corollary is Lemma `lem:direct-division`
with `F = 𝐄(X, ·, z)`, whose hypotheses hold by the same bounds at the background."

`lem:direct-division` asks the invariance of `F` at the pair of the endpoint only, which lies in the space; the terms are
invariant on the space (`direct_division_on`). At the background `q = (U₁, J(U₁))|_X`, the moved pair of `𝐀` and the
pair `(e^{ia₀𝐀}U₁, J(e^{ia₀𝐀}U₁))|_X` of `lem:direct-division` have the same first entry and the same second entry at
the interior bonds (`eq:current-expansion`, `moved_second_current`), both lie in the space for `|τ| < 2r`, and the term
takes the same value at both (`RegularTerms.interior_local`); the term is holomorphic along the line (`shifted_term`),
so the real derivative of `lem:direct-division` is `D_{X,ζ}(t)` (`direct_term_bridge`); and the path of
`lem:direct-division` lies in the space (the bridge with `ζ = 0`). Hence `direct_terms_last`.
* `direct_division_on`, `zetaBounds_zero`, `direct_term_bridge`, `direct_terms_last`. -/

open Set Metric Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`lem:direct-division`** with the invariance of `F` asked on `𝔇` only. -/
theorem direct_division_on {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (X : Set (Tor (ellT S.L S.mT))) {F : PairOn (N := N) S X → ℂ}
    {𝔇 : Set (PairOn (N := N) S X)}
    (hinv : ∀ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) → ∀ q ∈ 𝔇, F (gaugePair S w q) = F q)
    (hF : HolomorphicOnPairs S G F 𝔇)
    {U₁ Un : Config N (SequenceAverages.N0 S)} (hU₁ : ∀ μ x, U₁ μ x ∈ G.carrier)
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ μ x, H μ x ∈ G.lie)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, currentPair S hG X (expMul (aC S) ((t : ℂ) • H) U₁) ∈ 𝔇)
    (hUn : ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
      Un = (expMul (aC S) H U₁).gauge u)
    {ι : Type*} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ) (hζ : ∀ y, ∑ i, ζ i y = 1) :
    F (currentPair S hG X Un) - F (currentPair S hG X U₁) =
      ∑ i, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => F (currentPair S hG X
        (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y) U₁))) 0 := by
  obtain ⟨u, hu, rfl⟩ := hUn
  have hend : currentPair S hG X (expMul (aC S) H U₁) ∈ 𝔇 := by
    have := hpath 1 ⟨zero_le_one, le_rfl⟩
    rwa [Complex.ofReal_one, one_smul] at this
  rw [← currentPair_gauge S hG X _ u fun x => AverageHolo.carrier_le_complexified G hGc hconn (hu x),
    hinv u hu _ hend]
  exact path_division S hG X (fun μ x => AverageHolo.carrier_le_complexified G hGc hconn (hU₁ μ x))
    (fun μ x => GaugeGroup.lie_subset_lieC (hH μ x)) hF hpath ζ hζ

omit [NeZero N] in
/-- The function `0` satisfies the last three bounds of `eq:direct-field` with `c_ζ = 0`. -/
theorem zetaBounds_zero (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) :
    ZetaBounds S X j 0 (fun _ => 0) :=
  ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ => by simp [dZeta],
    fun _ _ _ _ => by simp [dZeta]⟩

/-- **The bridge**: at the background the pairs of `lem:direct-division` lie in the space along the line, and the real
derivative of `lem:direct-division` is `D_{X,ζ}(t)`. -/
theorem direct_term_bridge (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {U₁ : Config N (SequenceAverages.N0 S)}, (∀ μ x, U₁ μ x ∈ G.carrier) →
    ∀ {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (currentPair S hG X U₁) U A' →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) → ∀ {h c : ℝ}, 0 < h → 0 ≤ c →
      h ≤ c₁₅ * min α₀ α₁ / 3 → FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
    ∀ {ζ : Site (SequenceAverages.N0 S) → ℝ}, ZetaBounds S X j c ζ → ∀ {t : ℝ}, |t| ≤ 1 →
      currentPair S hG X (expMul (aC S) ((t : ℂ) • H) U₁) ∈ pairSpace₂ Q j X α₀ α₁ ∧
      HasDerivAt (fun r : ℝ => T.E X (currentPair S hG X
          (expMul (aC S) (fun μ y => ((t + r * ζ y : ℝ) : ℂ) • H μ y) U₁)) z)
        (directTerm S hG T.E z (currentPair S hG X U₁) H ζ t) 0 := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz U₁ hU₁ U A' hq H hH h c hh hc hhα hF ζ
    hζ t ht
  obtain ⟨hB, hHol⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz
  have ht' : ‖(t : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hr, hmem⟩ := direct_line_mem hjk (fun p hp => (hB p hp).1) hq hH hh hc hhα hF hζ ht'
  have h2r : (0 : ℝ) < 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)) := by linarith only [hr]
  have hU₁c : ∀ μ x, U₁ μ x ∈ G.complexified := fun μ x => hComplex (hU₁ μ x)
  -- the moved pair and the pair of the moved configuration
  have hagree : ∀ A : Form1 N (SequenceAverages.N0 S),
      (currentPair S hG X (expMul (aC S) A U₁)).1 = (movedPair S hG (currentPair S hG X U₁) A 0).1 ∧
      ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 →
        (currentPair S hG X (expMul (aC S) A U₁)).2 b = (movedPair S hG (currentPair S hG X U₁) A 0).2 b := by
    intro A
    refine ⟨funext fun b => ?_, fun b hb => ?_⟩
    · obtain ⟨⟨μ, x⟩, hb⟩ := b
      show expU ((Complex.I * aC S) • A μ x) * U₁ μ x =
        expU (Complex.I • (((a0 S : ℝ) : ℂ) • A μ x)) * supportedConfigValue S (fineSet S X)
          (restrictSupport S (fineSet S X) U₁) μ x
      rw [configValue_on S _ hb, smul_smul]
      rfl
    · obtain ⟨⟨μ, x⟩, hb'⟩ := b
      exact (moved_second_current S hG U₁ A μ x hb).symm
  have hcur : ∀ τ : ℂ, ‖τ‖ < 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)) →
      currentPair S hG X (expMul (aC S) ((t : ℂ) • H + τ • zetaField S ζ H) U₁) ∈ pairSpace₂ Q j X α₀ α₁ := by
    intro τ hτ
    have hAτ : ∀ μ x, ((t : ℂ) • H + τ • zetaField S ζ H) μ x ∈ G.lieC := fun μ x =>
      (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (hH μ x))
        ((G.lieCSubmodule hG).smul_mem τ ((G.lieCSubmodule hG).smul_mem _ (hH μ x)))
    exact pairSpace₂_of_interior S (hmem τ hτ) (hagree _).1 (hagree _).2
      fun b => current_mem (aC S) hG (expMul_mem (aC S) hG hU₁c hAτ) b.val.1 b.val.2
  refine ⟨?_, ?_⟩
  · have := hcur 0 (by rw [norm_zero]; exact h2r)
    rwa [zero_smul, add_zero] at this
  -- the term along the line is holomorphic
  obtain ⟨-, h1, h2, h3, h4, h5, k1, k2, k3, k4, k5⟩ := direct_hyps hjk hq hh hc hhα hF hζ ht'
  have hα₂ : 0 ≤ c₁₅ * min α₀ α₁ := by linarith only [hh, hhα]
  have hz0 : ∀ y, (0 : Form0 N (SequenceAverages.N0 S)) y ∈ G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  have hquad := line_quads hα₂ hq (fun μ x => (G.lieCSubmodule hG).smul_mem (t : ℂ) (hH μ x))
    (fun μ x => (G.lieCSubmodule hG).smul_mem _ (hH μ x)) hz0 hz0 hr h1 h2 h3 h4 h5 k1 k2 k3 k4 k5
  have hpd := hHol (isOpen_polydisc (m := 1) (fun _ => 0) (fun _ => 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h))))
    (fun _ => currentPair S hG X U₁) (fun w => (t : ℂ) • H + w 0 • zetaField S ζ H)
    (fun w => (0 : Form0 N (SequenceAverages.N0 S)) + w 0 • (0 : Form0 N (SequenceAverages.N0 S)))
    (differentiableOn_const _)
    ((differentiable_const _).add ((differentiable_apply 0).smul_const _)).differentiableOn
    ((differentiable_const _).add ((differentiable_apply 0).smul_const _)).differentiableOn
    (fun w hw => hquad (w 0) (by simpa using hw 0))
  have hdisc : DifferentiableOn ℂ (fun τ : ℂ => T.E X (movedPair S hG (currentPair S hG X U₁)
      ((t : ℂ) • H + τ • zetaField S ζ H) 0) z) (ball 0 (2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)))) := by
    have hι : DifferentiableOn ℂ (fun τ : ℂ => (fun _ : Fin 1 => τ))
        (ball 0 (2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h)))) :=
      (differentiable_pi.2 fun _ => differentiable_id).differentiableOn
    have hmaps : MapsTo (fun τ : ℂ => (fun _ : Fin 1 => τ)) (ball 0 (2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h))))
        (polydisc (fun _ => 0) fun _ => 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h))) :=
      fun τ hτ i => by simpa [mem_ball_zero_iff] using hτ
    have hc := hpd.comp hι hmaps
    simp only [Function.comp_def, smul_zero, add_zero] at hc
    exact hc
  -- the two functions agree near `0`
  have hfg : (fun τ : ℂ => T.E X (currentPair S hG X (expMul (aC S) ((t : ℂ) • H + τ • zetaField S ζ H) U₁)) z)
      =ᶠ[𝓝 0] fun τ : ℂ => T.E X (movedPair S hG (currentPair S hG X U₁)
        ((t : ℂ) • H + τ • zetaField S ζ H) 0) z := by
    refine eventually_of_mem (ball_mem_nhds 0 h2r) fun τ hτ => ?_
    have hτ' := mem_ball_zero_iff.1 hτ
    exact T.interior_local X hX z hz _ (hcur τ hτ') _ (hmem τ hτ') (hagree _).1 (hagree _).2
  have hf := (hdisc.differentiableAt (ball_mem_nhds 0 h2r)).hasDerivAt
  have hg := hf.congr_of_eventuallyEq hfg
  have hg0 : HasDerivAt (fun τ : ℂ => T.E X (currentPair S hG X
      (expMul (aC S) ((t : ℂ) • H + τ • zetaField S ζ H) U₁)) z)
      (directTerm S hG T.E z (currentPair S hG X U₁) H ζ t) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]; exact hg
  have hreal := hg0.comp_ofReal
  have hform : ∀ r : ℝ, ((t : ℂ) • H + ((r : ℝ) : ℂ) • zetaField S ζ H) =
      fun μ y => ((t + r * ζ y : ℝ) : ℂ) • H μ y := fun r => funext fun μ => funext fun y => by
    simp only [zetaField, Pi.add_apply, Pi.smul_apply]
    push_cast
    rw [add_smul, mul_smul]
  simp only [hform] at hreal
  exact hreal

/-- **The last statement of `cor:direct-terms`**: at the background, the sum over the functions of the partition of the
integrals of `D_{X,ζ_□}(t)` over `t ∈ [0, 1]` is the change of the term between `U_{n+1}` and `U_n`. -/
theorem direct_terms_last (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {U₁ Un : Config N (SequenceAverages.N0 S)}, (∀ μ x, U₁ μ x ∈ G.carrier) →
    ∀ {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (currentPair S hG X U₁) U A' →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lie) → ∀ {h c : ℝ}, 0 < h → 0 ≤ c →
      h ≤ c₁₅ * min α₀ α₁ / 3 → FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
    (∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧ Un = (expMul (aC S) H U₁).gauge u) →
    ∀ {ι : Type} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ), (∀ i, ZetaBounds S X j c (ζ i)) →
      (∀ y, ∑ i, ζ i y = 1) →
      T.E X (currentPair S hG X Un) z - T.E X (currentPair S hG X U₁) z =
        ∑ i, ∫ t in (0 : ℝ)..1, directTerm S hG T.E z (currentPair S hG X U₁) H (ζ i) t := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hBr⟩ := direct_term_bridge G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz U₁ Un hU₁ U A' hq H hH h c hh hc hhα hF
    hUn ι _ ζ hζ hsum
  have hHc : ∀ μ x, H μ x ∈ G.lieC := fun μ x => GaugeGroup.lie_subset_lieC (hH μ x)
  have habs : ∀ t ∈ Icc (0 : ℝ) 1, |t| ≤ 1 := fun t ht => abs_le.2 ⟨by linarith only [ht.1], ht.2⟩
  -- the path of `lem:direct-division` lies in the space
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      currentPair S hG X (expMul (aC S) ((t : ℂ) • H) U₁) ∈ pairSpace₂ Q j X α₀ α₁ := fun t ht =>
    (hBr S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz hU₁ hq hHc hh le_rfl hhα hF (zetaBounds_zero S X j)
      (habs t ht)).1
  have hdd := direct_division_on S hG hGc hconn X (F := fun p => T.E X p z) (𝔇 := pairSpace₂ Q j X α₀ α₁)
    (fun w hw p hp => T.gauge_inv X hX z hz p hp w hw) (T.holo X hX z hz) hU₁ hH hpath hUn ζ hsum
  beta_reduce at hdd
  rw [hdd]
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun t ht => ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
  exact (hBr S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz hU₁ hq hHc hh hc hhα hF (hζ i)
    (habs t ht')).2.deriv

end RetainedSmallField
end CoreLean

end
