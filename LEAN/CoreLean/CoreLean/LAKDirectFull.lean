module

public import CoreLean.LAKBounds
public import CoreLean.FT4
public import CoreLean.DT5

@[expose] public section

/-! # The constituent of the first kind at the restriction of the field

BALABAN_CORE.tex, Definition `def:constituents`(i): `𝖪_𝔠 ≔ ∫₀¹D_{X,ζ_□}(t) dt` "with the function of Corollary
`cor:direct-terms` for the term `𝐄^{(j)}(X, ·, z)`, the restriction of the pair to `X`, and the restriction of `𝓗` to
the bonds of `X`"; in `cor:direct-terms` "the second entry is formed at the interior bonds of `X`".

`KDirect` is formed with the restriction of `𝓗` to the bonds of `X`; `direct_terms_last` with `𝓗` itself, the moved pair
then reading `𝓗` at the bonds near `X` through the second entry at the bonds of `X` which are not interior. The two
agree (`KDirect_eq_full`): the moved pairs have the same configuration (it reads the field at the bonds of `X`) and the
same second entry at the interior bonds (it is the current of the moved configuration there, `moved_second_current`,
which reads the configuration on the plaquettes of the bond, `six_of_interior`); both lie in the space for the
parameter `τ` near `0` (`direct_line_mem` with `𝓗` and with its restriction, whose bounds on `X` are those of `𝓗`,
`FieldBounds.congr`), and the terms do not read the second entry at the other bonds (`RegularTerms.interior_local`). So
the two functions of `τ` agree near `0`, and so do their derivatives. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝖪_𝔠` of the first kind at the background is the integral of `D_{X,ζ}` with the field itself** (see the module
documentation). -/
theorem KDirect_eq_full (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X →
    ∀ {U₁ : Config N (SequenceAverages.N0 S)} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat},
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (currentPair S hG X U₁) U A' →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) → ∀ {h c : ℝ}, 0 < h → 0 ≤ c →
      h ≤ c₁₅ * min α₀ α₁ / 3 → FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
      2 * (S.L ^ j + 2) < SequenceAverages.N0 S →
    ∀ {n : ℕ} (i : GIdx S n), ZetaBounds S X j c (zetaSite i) →
      KDirect (n := n) hG T.E z i (currentPair S hG X U₁) H =
        ∫ t in (0 : ℝ)..1, directTerm S hG T.E z (currentPair S hG X U₁) H (zetaSite i) t := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz U₁ U A' hq H hH h c hh hc hhα hF hN n i
    hζ
  obtain ⟨hB, -⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz
  set H' := restrictH X H with hH'd
  have hHH : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → H' μ x = H μ x := fun μ x hx => restrictH_eq H hx
  have hH'l : ∀ μ x, H' μ x ∈ G.lieC := restrictH_lie hG hH
  have hF' : FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H' :=
    hF.congr hN fun μ x hx => (hHH μ x hx).symm
  unfold KDirect
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ht' : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  obtain ⟨hr, hmem⟩ := direct_line_mem hjk (fun p hp => (hB p hp).1) hq hH hh hc hhα hF hζ ht'
  obtain ⟨-, hmem'⟩ := direct_line_mem hjk (fun p hp => (hB p hp).1) hq hH'l hh hc hhα hF' hζ ht'
  -- the two moved pairs agree on the configuration and at the interior bonds
  have hA : ∀ τ : ℂ, ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      ((t : ℂ) • H' + τ • zetaField S (zetaSite i) H') μ x = ((t : ℂ) • H + τ • zetaField S (zetaSite i) H) μ x :=
    fun τ μ x hx => by simp only [Pi.add_apply, Pi.smul_apply, zetaField, hHH μ x hx]
  have hEq : (fun τ : ℂ => T.E X (movedPair S hG (currentPair S hG X U₁)
      ((t : ℂ) • H' + τ • zetaField S (zetaSite i) H') 0) z) =ᶠ[𝓝 0]
      fun τ : ℂ => T.E X (movedPair S hG (currentPair S hG X U₁)
        ((t : ℂ) • H + τ • zetaField S (zetaSite i) H) 0) z := by
    have hball : Metric.ball (0 : ℂ) (2 * (c₁₅ * min α₀ α₁ / (3 * (1 + 3 * c) * h))) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds _ (by linarith only [hr])
    filter_upwards [hball] with τ hτ
    rw [Metric.mem_ball, dist_zero_right] at hτ
    refine T.interior_local X hX z hz _ (hmem' τ hτ) _ (hmem τ hτ) ?_ ?_
    · -- the configurations
      dsimp only [movedPair]
      refine RetainedVariational.restrictSupport_congr fun μ x hx => ?_
      simp only [MovedPlaquette.move, hA τ μ x hx]
    · -- the second entries at the interior bonds
      intro b hb
      obtain ⟨⟨μ, x⟩, hb'⟩ := b
      have e1 := moved_second_current S hG (X := X) U₁ ((t : ℂ) • H' + τ • zetaField S (zetaSite i) H') μ x hb
      have e2 := moved_second_current S hG (X := X) U₁ ((t : ℂ) • H + τ • zetaField S (zetaSite i) H) μ x hb
      have hV : ∀ ν y, y ∈ bondsOf (fineSet S X) ν →
          expMul (aC S) ((t : ℂ) • H' + τ • zetaField S (zetaSite i) H') U₁ ν y =
            expMul (aC S) ((t : ℂ) • H + τ • zetaField S (zetaSite i) H) U₁ ν y := fun ν y hy => by
        simp only [expMul, hA τ ν y hy]
      have h3 := SupportCont.current_local (aC S) hG _ _ μ x (six_of_interior hV hb)
      exact e1.trans (h3.trans e2.symm)
  unfold directTerm
  exact hEq.deriv_eq

/-- **The constituents of the first kind of a term sum to its change** (`KDirect_eq_full` and the last statement of
`cor:direct-terms`, `direct_terms_last`): at the background `U₁` and `U_n = (e^{ia₀𝓗}U₁)^u`,
`Σ_□𝖪_{(τ,□)}(𝓗) = 𝐄(X, U_n, z) − 𝐄(X, U₁, z)`. -/
theorem KDirect_division (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
      2 * (S.L ^ j + 2) < SequenceAverages.N0 S →
    (∃ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧ Un = (expMul (aC S) H U₁).gauge u) →
    ∀ {n : ℕ}, (∀ i : GIdx S n, ZetaBounds S X j c (zetaSite i)) → (∀ y, ∑ i : GIdx S n, zetaSite i y = 1) →
      ∑ i : GIdx S n, KDirect (n := n) hG T.E z i (currentPair S hG X U₁) H =
        T.E X (currentPair S hG X Un) z - T.E X (currentPair S hG X U₁) z := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hFull⟩ := KDirect_eq_full G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆', c₁₅', ha₆', hc₁₅', hLast⟩ := direct_terms_last G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min a₆ a₆', min c₁₅ c₁₅', lt_min ha₆ ha₆', lt_min hc₁₅ hc₁₅', ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz U₁ Un hU₁ U A' hq H hH h c hh hc hhα hF
    hN hUn n hζ hsum
  have hHc : ∀ μ x, H μ x ∈ G.lieC := fun μ x => GaugeGroup.lie_subset_lieC (hH μ x)
  have hm : ∀ {x y : ℝ}, 0 ≤ x → x ≤ min y y → x ≤ y := fun _ h => h.trans (min_le_left _ _)
  have hh1 : h ≤ c₁₅ * min α₀ α₁ / 3 := hhα.trans (by
    have := min_le_left c₁₅ c₁₅'; have h0 : 0 ≤ min α₀ α₁ := le_min hα₀ hα₁; nlinarith)
  have hh2 : h ≤ c₁₅' * min α₀ α₁ / 3 := hhα.trans (by
    have := min_le_right c₁₅ c₁₅'; have h0 : 0 ≤ min α₀ α₁ := le_min hα₀ hα₁; nlinarith)
  rw [hLast S Q hSL hSame hϱ hM hjk hα₀ hα₁ (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T hX hz
    hU₁ hq hH hh hc hh2 hF hUn (fun i : GIdx S n => zetaSite i) hζ hsum]
  exact Finset.sum_congr rfl fun i _ => hFull S Q hSL hSame hϱ hM hjk hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
    (hα₁a.trans (min_le_left _ _)) T hX hz hq hHc hh hc hh1 hF hN i (hζ i)
