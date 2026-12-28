module

public import CoreLean.DD1b
public import CoreLean.DT4d
public import CoreLean.OldFamilyMoves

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
takes the same value at both (`OldFamily.interior_local`); the term is holomorphic along the line (`shifted_term`),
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
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {U₁ : Config N (SequenceAverages.N0 S)}, (∀ μ x, U₁ μ x ∈ G.carrier) →
    ∀ {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      T.dom.ArgRep X (currentPair S hG X U₁) U A' →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) → ∀ {h c : ℝ}, 0 < h → 0 ≤ c →
      h ≤ c₁₅ * min α₀ α₁ / 3 → FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
    ∀ {ζ : Site (SequenceAverages.N0 S) → ℝ}, ZetaBounds S X j c ζ → ∀ {t : ℝ}, |t| ≤ 1 →
      currentPair S hG X (expMul (aC S) ((t : ℂ) • H) U₁) ∈ T.dom.set X ∧
      HasDerivAt (fun r : ℝ => T.E X (currentPair S hG X
          (expMul (aC S) (fun μ y => ((t + r * ζ y : ℝ) : ℂ) • H μ y) U₁)) z)
        (directTerm S hG T.E z (currentPair S hG X U₁) H ζ t) 0 := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz U₁ hU₁ U A' hq H hH h c hh hc hhα hF ζ
    hζ t ht
  obtain ⟨hB, hHol, -⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz
  have ht' : ‖(t : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hr, hmem⟩ := direct_line_mem hjk (PP := (· ∈ T.dom.set X)) (fun p hp => (hB p ⟨U, hp⟩).1) hq hH hh hc hhα hF hζ ht'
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
      currentPair S hG X (expMul (aC S) ((t : ℂ) • H + τ • zetaField S ζ H) U₁) ∈ T.dom.set X := by
    intro τ hτ
    have hAτ : ∀ μ x, ((t : ℂ) • H + τ • zetaField S ζ H) μ x ∈ G.lieC := fun μ x =>
      (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (hH μ x))
        ((G.lieCSubmodule hG).smul_mem τ ((G.lieCSubmodule hG).smul_mem _ (hH μ x)))
    exact T.dom.interior_mem X _ (hmem τ hτ) _ (pairSpace₂_of_interior S (T.dom.set_sub X (hmem τ hτ)) (hagree _).1 (hagree _).2
      fun b => current_mem (aC S) hG (expMul_mem (aC S) hG hU₁c hAτ) b.val.1 b.val.2) (hagree _).1 (hagree _).2
  refine ⟨?_, ?_⟩
  · have := hcur 0 (by rw [norm_zero]; exact h2r)
    rwa [zero_smul, add_zero] at this
  -- the term along the line is holomorphic
  obtain ⟨-, h1, h2, h3, h4, h5, k1, k2, k3, k4, k5⟩ := direct_hyps hjk hq.rep hh hc hhα hF hζ ht'
  have hα₂ : 0 ≤ c₁₅ * min α₀ α₁ := by linarith only [hh, hhα]
  have hz0 : ∀ y, (0 : Form0 N (SequenceAverages.N0 S)) y ∈ G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  have hquad := line_quads hα₂ hq (fun μ x => (G.lieCSubmodule hG).smul_mem (t : ℂ) (hH μ x))
    (fun μ x => (G.lieCSubmodule hG).smul_mem _ (hH μ x)) hz0 hz0 hr h1 h2 h3 h4 h5 k1 k2 k3 k4 k5
  have hpd := hHol (isOpen_polydisc (m := 1) (fun _ => 0) (fun _ => 2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h))))
    (fun _ => currentPair S hG X U₁) (fun w => (t : ℂ) • H + w 0 • zetaField S ζ H)
    (fun w => (0 : Form0 N (SequenceAverages.N0 S)) + w 0 • (0 : Form0 N (SequenceAverages.N0 S)))
    (differentiableOn_const _)
    ((differentiable_const _).add ((differentiable_apply 0).smul_const _)).differentiableOn
    ((differentiable_const _).add ((differentiable_apply 0).smul_const _)).differentiableOn U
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
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {U₁ Un : Config N (SequenceAverages.N0 S)}, (∀ μ x, U₁ μ x ∈ G.carrier) →
    ∀ {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      T.dom.ArgRep X (currentPair S hG X U₁) U A' →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lie) → ∀ {h c : ℝ}, 0 < h → 0 ≤ c →
      h ≤ c₁₅ * min α₀ α₁ / 3 → FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
    (∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧ Un = (expMul (aC S) H U₁).gauge u) →
    ∀ {ι : Type} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ), (∀ i, ZetaBounds S X j c (ζ i)) →
      (∀ y, ∑ i, ζ i y = 1) →
      T.E X (currentPair S hG X Un) z - T.E X (currentPair S hG X U₁) z =
        ∑ i, ∫ t in (0 : ℝ)..1, directTerm S hG T.E z (currentPair S hG X U₁) H (ζ i) t := by
  obtain ⟨a₁, c₁, ha₁, hc₁, hBr⟩ := direct_term_bridge G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₂, c₂, ha₂, hc₂, hMv⟩ := config_move_facts G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min a₁ a₂, min c₁ c₂, lt_min ha₁ ha₂, lt_min hc₁ hc₂, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz U₁ Un hU₁ U A' hq H hH h c hh hc hhα hF
    hUn ι _ ζ hζ hsum
  have hm := le_min hα₀ hα₁
  have hh1 : h ≤ c₁ * min α₀ α₁ / 3 := hhα.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hm) (by norm_num))
  have hh2 : h ≤ c₂ * min α₀ α₁ / 3 := hhα.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hm) (by norm_num))
  have hHc : ∀ μ x, H μ x ∈ G.lieC := fun μ x => GaugeGroup.lie_subset_lieC (hH μ x)
  have habs : ∀ t ∈ Icc (0 : ℝ) 1, |t| ≤ 1 := fun t ht => abs_le.2 ⟨by linarith only [ht.1], ht.2⟩
  obtain ⟨hfacts, hholo⟩ := hMv S Q hSL hSame hϱ hM hjk hα₀ hα₁ (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T hX hz
    (fun μ x => hComplex (hU₁ μ x)) hq
  have hUG : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S X) U) := fun κ y => by
    unfold supportedConfigValue
    split_ifs
    · exact hq.rep.real_mem _
    · exact G.carrier.one_mem
  -- the end of the path
  have hend : T.E X (currentPair S hG X Un) z = T.E X (currentPair S hG X (expMul (aC S) H U₁)) z := by
    obtain ⟨u, hu, rfl⟩ := hUn
    rw [← currentPair_gauge S hG X _ u fun x => hComplex (hu x)]
    obtain ⟨r1, r2⟩ := currentPair_real hG X (expMul_mem_carrier' (S := S) hU₁ hH)
    exact T.gauge_inv X hX z hz _ (hfacts H hHc ⟨hF.sup.trans (by linarith only [hh, hh2]), hF.grad.trans (by linarith only [hh, hh2]),
      hF.holder.trans (by linarith only [hh, hh2])⟩).1 r1 r2 u hu
  -- the function of the parameters is smooth near the diagonal
  have hsmooth : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fun x : ι → ℝ =>
      T.E X (currentPair S hG X (expMul (aC S) (fldL S ζ H x) U₁)) z) (t • (1 : ι → ℝ)) := fun t ht => by
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card ι + 1 := ⟨_, rfl⟩
    have hn0 : 0 < n := by rw [hn]; positivity
    have h3c : 0 < 1 + 3 * c := by linarith only [hc]
    have hδ : 0 < 1 / (n * (1 + 3 * c)) := by positivity
    -- the complex parameters
    have hAf : DifferentiableOn ℂ (fun w : ι → ℂ => (t : ℂ) • H + ∑ i, w i • zetaField S (ζ i) H) (ball 0 (1 / (n * (1 + 3 * c)))) :=
      ((differentiable_const _).add (Differentiable.fun_sum fun i _ => (differentiable_apply i).smul_const _)).differentiableOn
    have hBd : ∀ w ∈ ball (0 : ι → ℂ) (1 / (n * (1 + 3 * c))), (∀ μ x, ((t : ℂ) • H + ∑ i, w i • zetaField S (ζ i) H) μ x ∈ G.lieC) ∧
        FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (c₂ * min α₀ α₁) ((t : ℂ) • H + ∑ i, w i • zetaField S (ζ i) H) :=
      fun w hw => by
        have hw' : ∀ i, ‖w i‖ ≤ 1 / (n * (1 + 3 * c)) := fun i => (norm_le_pi_norm w i).trans (mem_ball_zero_iff.1 hw).le
        constructor
        · intro μ x
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
          exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (hHc μ x)) ((G.lieCSubmodule hG).sum_mem fun i _ =>
            (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).smul_mem _ (hHc μ x)))
        · have hs : ∀ s : Finset ι, FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd ((s.card : ℝ) * (1 / n * h))
              (∑ i ∈ s, w i • zetaField S (ζ i) H) := fun s => by
            classical
            induction s using Finset.induction_on with
            | empty =>
              rw [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty]
              have h0 := hF.smul (s := 0) (ρ := 0) (by rw [norm_zero])
              rwa [zero_mul, zero_smul] at h0
            | insert i s hi ih =>
              rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_comm (w i • _)]
              have h1 := (FieldBounds.zeta hjk hUG Q.βd_lt_one.le hc hF (hζ i)).smul (hw' i)
              have e : 1 / (n * (1 + 3 * c)) * ((1 + 3 * c) * h) = 1 / n * h := by field_simp
              rw [e] at h1
              have h2 := ih.add h1
              rwa [show (s.card : ℝ) * (1 / n * h) + 1 / n * h = ((s.card + 1 : ℕ) : ℝ) * (1 / n * h) by push_cast; ring] at h2
          have h1 := (hF.smul (s := (t : ℂ)) (ρ := 1) (by rw [Complex.norm_real]; exact habs t ht)).add (hs Finset.univ)
          have h2 : 1 * h + ((Finset.univ : Finset ι).card : ℝ) * (1 / n * h) ≤ c₂ * min α₀ α₁ := by
            have h3 : ((Finset.univ : Finset ι).card : ℝ) * (1 / n * h) ≤ h := by
              rw [← mul_assoc, mul_one_div]
              refine mul_le_of_le_one_left hh.le ((div_le_one hn0).2 ?_)
              rw [hn, Finset.card_univ]
              linarith only
            linarith only [h3, hh, hh2]
          exact ⟨h1.sup.trans h2, h1.grad.trans h2, h1.holder.trans h2⟩
    have hAn := HoloOsgood.analyticOnNhd_of_differentiableOn isOpen_ball (hholo isOpen_ball _ hAf hBd) 0 (mem_ball_self hδ)
    -- the real parameters
    have hι : ContDiffAt ℝ 1 (fun x : ι → ℝ => fun i => ((x i - t : ℝ) : ℂ)) (t • (1 : ι → ℝ)) :=
      contDiffAt_pi.2 fun i => by
        have h1 : ContDiff ℝ 1 (fun x : ι → ℝ => x i - t) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.sub contDiff_const
        exact (Complex.ofRealCLM.contDiff.comp h1).contDiffAt
    have h0 : (fun i => (((t • (1 : ι → ℝ)) i - t : ℝ) : ℂ)) = 0 := funext fun i => by simp
    have hcomp := ContDiffAt.comp (g := fun w : ι → ℂ => T.E X (currentPair S hG X (expMul (aC S) ((t : ℂ) • H + ∑ i, w i • zetaField S (ζ i) H) U₁)) z)
      (t • (1 : ι → ℝ)) (by rw [h0]; exact (hAn.contDiffAt.restrict_scalars ℝ).of_le le_top) hι
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    have hx : fldL S ζ H x = (t : ℂ) • H + ∑ i, ((x i - t : ℝ) : ℂ) • zetaField S (ζ i) H := by
      funext μ y
      rw [fldL_apply]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, zetaField, smul_smul]
      rw [← Finset.sum_smul, ← add_smul]
      congr 1
      have h1 : ∑ i, (x i - t) * ζ i y = ∑ i, x i * ζ i y - t := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, hsum, mul_one]
      have h2 := congrArg (fun r : ℝ => (r : ℂ)) h1
      push_cast at h2 ⊢
      rw [h2]; ring
    show T.E X (currentPair S hG X (expMul (aC S) (fldL S ζ H x) U₁)) z = _
    rw [hx]
    rfl
  rw [hend, config_path_division S (fun V => T.E X (currentPair S hG X V) z) U₁ H ζ hsum hsmooth]
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun t ht => ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
  exact (hBr S Q hSL hSame hϱ hM hjk hα₀ hα₁ (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T hX hz hU₁ hq hHc hh hc hh1 hF (hζ i)
    (habs t ht')).2.deriv

end RetainedSmallField
end CoreLean

end
