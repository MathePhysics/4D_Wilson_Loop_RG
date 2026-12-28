module

public import CoreLean.LACubeGaugeMono
public import CoreLean.PairTerms7
public import CoreLean.LAKCube20

@[expose] public section

/-! # One gauge of a cube for the pairs and for the background

BALABAN_CORE.tex, proof of `prop:localised-action`: the constituents of the third kind read, at the background, the
gauge of a cube for the radii `ᾱ₀ = ᾱ₁ = B₃ε₁`, and at the critical pair of (ii) the gauge for the radii of
`lem:domain-pair`. By `CubeGauge.mono` one gauge for the larger radii serves for both, and the potentials of the pairs
and of the background are then formed with one function.

`IsPairCube`, `exists_pairCube`: a chart `c` of the cube and a gauge `g` for `(α₀, α₁)` with `g.w = c.w`, `g.h = c.h` which
is a gauge of `prop:cube-gauge` (`IsCubeGaugeOf`), and whose restriction to the radii `(α_b, α_b)`, `α_b ⩽ α₀, α₁`, has
the properties `BgCube` at every background with the constant `α_b`; `g` reads a pair through its configuration only. The
chart and the gauge do not depend on the background: the potentials of the pairs are functions of the pair alone. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

/-- **The bounds `eq:cube-gauge` and the decomposition of `w` for every chart of the cube**, at a representative for the
radii `(α₀, α₁)` (`cube_h_rep`, `cube_factor`): the constant does not depend on the chart. -/
theorem cubeChart_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₁₁ C₁₇ : ℝ, 0 < c₁₁ ∧ 0 < C₁₇ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      0 ≤ Q.βd → Q.βd ≤ P₀.βb →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (c.h q) ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (c.h q) ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) Q.βd (c.h q) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1) (fun _ => 1)
        (c.h q) ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ fineSet S (cube0 S n k), c.w q U x = wr x * wc x ∧
          ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) := by
  classical
  obtain ⟨cH, CB, hcH, hCB, hH⟩ := cube_h_rep G hG hGc hN R₀ P₀ hP₀
  obtain ⟨cF, Cf, hcF, hCf, hF⟩ := cube_factor G hG hGc hN R₀ hL11 P₀ hP₀
  obtain ⟨Chol, hChol⟩ : ∃ x, x = holderConstant R₀.L P₀.B₆' P₀.δ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = max 1 (max (|P₀.Cmm| * CB) (max (|Chol| * CB) Cf)) := ⟨_, rfl⟩
  have hC1 : |P₀.Cmm| * CB ≤ C := hC ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : |Chol| * CB ≤ C := hC ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC3 : Cf ≤ C := hC ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨min cH cF, C, lt_min hcH hcF, hC ▸ zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro S Q hSL hSame hϱ hM h10 hβ0 hβ n hn k c α₀ α₁ hα₀ hα₁ hsm q U A' hq
  obtain ⟨-, -, hBl, -, hBCB, hBn, -, hhn, -, -, -⟩ := hH _ (lt_min hcH hcF) (min_le_left _ _) S Q hSL hSame hϱ hM h10
    n hn k c hα₀ hα₁ hsm q U A' hq
  obtain ⟨wr, wc, hwr, hw⟩ := hF _ (lt_min hcH hcF) (min_le_right _ _) S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ hsm
    q U A' hq
  have hMα₀ : 0 ≤ (S.L : ℝ) ^ S.mM * α₀ := by positivity
  have hMα : 0 ≤ (S.L : ℝ) ^ S.mM * (α₀ + α₁) := by positivity
  have hCmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hB₆' : Q.P.B₆' = P₀.B₆' := hSame.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ : Q.P.δ = P₀.δ := hSame.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hβbQ : Q.P.βb = P₀.βb := hSame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlandC : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
      (fun _ => 1) (c.h q) ≤ C * ((S.L : ℝ) ^ S.mM * α₀) := by
    refine le_C17 hMα₀ (hhn.trans ?_) hC1
    rw [hCmm, mul_assoc]
    exact mul_le_mul (le_abs_self _) hBCB (norm_nonneg _) (abs_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, wr, wc, hwr, fun x hx => ⟨(hw x hx).1, le_C17 hMα (hw x hx).2 hC3⟩⟩
  · rw [mul_assoc]; exact (cube4_sup_le S Q hn k hM (c.h q)).trans hlandC
  · rw [mul_assoc]; exact (cube4_grad_le S Q hn k hM (c.h q)).trans hlandC
  · have hhol := cube_holder S G hG R₀ P₀ hP₀ Q hSL hSame hM h10 hn k c.hΩ c.D c.F₀ c.inner
      (CubeChart.B Q n hn k q) hBl hBn.le Q.βd hβ0 (hβ.trans hβbQ.ge)
    have hc : 768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) *
        ((cubeT S Q n hn k).toContSeq).c1 (1 / 2) Q.P.δ = Chol := by
      have hc1 : ((cubeT S Q n hn k).toContSeq).c1 (1 / 2) P₀.δ =
          2 ^ 21 * (S.L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * P₀.δ)) * (1 / 2 * P₀.δ)⁻¹ ^ 4 := rfl
      have hLr : (S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
      rw [hChol, holderConstant, hB₆', hδ, hc1, hLr]
    rw [hc] at hhol
    rw [mul_assoc]
    refine hhol.trans (le_C17 hMα₀ ?_ hC2)
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) hBCB (norm_nonneg _) (abs_nonneg _)
  · rw [mul_assoc]; exact hlandC

/-- **A chart `c` and a gauge `g` of a cube for the pairs and for every background** (see the module documentation): `g` is the gauge of `c`, a gauge of
`prop:cube-gauge`, reads a pair through its configuration only, and has the properties `BgCube` at each background with the bounds. The conditions mention no
background outside `bg`, so that one gauge serves for all of them. -/
structure IsPairCube {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (cbg C₁₇ : ℝ) {α₀ α₁ : ℝ} (m : ℕ) (hn : m + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S m)) (c : CubeChart Q m hn k) (g : CubeGauge Q m hn k α₀ α₁ (baseSite S m k)) : Prop where
  eq : ∀ q U' A', g.w q U' A' = c.w q U' ∧ g.h q U' A' = c.h q
  of : IsCubeGaugeOf Q m hn k C₁₇ g
  congr : ∀ (q q' : PairOn (N := N) S (cube0 S m k)) U' A', q.1 = q'.1 → g.h q U' A' = g.h q' U' A' ∧ g.w q U' A' = g.w q' U' A'
  bg : ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (U : Config N (SequenceAverages.N0 S)), (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG W U Q.P.aV0 → CriticalField S hG U →
    ∀ αb : ℝ, 0 < αb → RetainedBaseFieldBounds (S := S) hG W U αb →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ cbg → αb ≤ cbg → (S.L : ℝ) ^ 2 * αb ≤ cbg →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * αb)) ≤ cbg → Q.P.C_d' * (2 * αb) ≤ Q.P.aV1' → 2 * αb ≤ Q.P.aV1 →
      C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb)) ≤ 1 / 2 →
    ∀ (h0 : αb ≤ α₀) (h1 : αb ≤ α₁), IsGood S m k → BgCube Q U αb C₁₇ m hn k c (g.mono h0 h1)

/-- **One gauge of a cube for the pairs and for the background** (see the module documentation). -/
theorem exists_pairCube (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₁₁ C₁₇ cbg : ℝ, 0 < c₁₁ ∧ 0 < C₁₇ ∧ 0 < cbg ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      2 * S.L ≤ S.R * S.L ^ S.mM → 0 ≤ Q.βd → Q.βd ≤ P₀.βb →
    ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
      C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) ≤ 1 / 2 →
    ∀ (m : ℕ) (hn : m + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S m)),
    ∃ (c : CubeChart Q m hn k) (g : CubeGauge Q m hn k α₀ α₁ (baseSite S m k)), IsPairCube Q cbg C₁₇ m hn k c g := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hCG⟩ := cube_data_rep G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₂, C₂, hc₂, hC₂, hCB⟩ := cubeChart_bounds G hG hGc hN R₀ hL11 P₀ hP₀
  obtain ⟨cbg, hcbg, hBG⟩ := background_cubes G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨min c₁ c₂, max C₁ C₂, cbg, lt_min hc₁ hc₂, lt_max_of_lt_left hC₁, hcbg,
    fun S Q hSL hSame hϱ hM h10 hRM hβd0 hβdb α₀ α₁ hα₀ hα₁ hs11 hs17 m hn k => ?_⟩
  have hMp : 0 ≤ (S.L : ℝ) ^ S.mM := by positivity
  obtain ⟨c, g, hcg, hdec, hbd⟩ := hCG S Q hSL hSame hϱ hM h10 hβd0 hβdb m hn hα₀ hα₁ (hs11.trans (min_le_left _ _))
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hs17) k
  refine ⟨c, g, hcg, ⟨c, hcg, ?_, ?_⟩, ?_, ?_⟩
  · intro q U' A' h
    obtain ⟨wr, wc, hwr, hw⟩ := hdec q U' A' h
    exact ⟨wr, wc, hwr, fun x hx => ⟨(hw x hx).1,
      (hw x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩⟩
  · intro q U' A' h
    obtain ⟨p1, p2, p3, p4, p5⟩ := hbd q U' A' h
    have hle1 : C₁ * (S.L : ℝ) ^ S.mM * α₀ ≤ max C₁ C₂ * (S.L : ℝ) ^ S.mM * α₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hMp) hα₀
    exact ⟨p1.trans hle1, p2.trans hle1, p3.trans hle1, p4.trans hle1, p5⟩
  · intro q q' U' A' hqq
    have hcfg : pairConfig S q = pairConfig S q' := by unfold pairConfig; rw [hqq]
    exact ⟨by rw [(hcg q U' A').2, (hcg q' U' A').2, c.h_congr hcfg],
      by rw [(hcg q U' A').1, (hcg q' U' A').1, c.w_congr hcfg U' U']⟩
  · intro W hW U hUG hreg hcrit αb hαb hregα hb1 hb2 hb3 hb4 hb5 hb6 hc17 h0 h1 hgood
    have hB := @hCB S Q hSL hSame hϱ hM h10 hβd0 hβdb m hn k c αb αb hαb.le hαb.le
      ((mul_le_mul_of_nonneg_left (add_le_add h0 h1) hMp).trans (hs11.trans (min_le_right _ _)))
    have hle : ∀ {x : ℝ}, x ≤ C₂ * (S.L : ℝ) ^ S.mM * αb → x ≤ max C₁ C₂ * (S.L : ℝ) ^ S.mM * αb := fun h =>
      h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hMp) hαb.le)
    have hh : ∀ q U' A', (g.mono h0 h1).h q U' A' = c.h q := fun q U' A' => (hcg q U' A').2
    have hdecb : ∀ q U' A', CubePairRep Q (m + 1) hn (cube0 S m k) αb αb q U' A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S m k), (g.mono h0 h1).w q U' A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
              max C₁ C₂ * ((S.L : ℝ) ^ S.mM * (αb + αb)) := by
      intro q U' A' h
      obtain ⟨wr, wc, hwr, hw⟩ := (hB q U' A' h).2.2.2.2
      refine ⟨wr, wc, hwr, fun x hx => ⟨?_, (hw x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩⟩
      rw [← (hw x hx).1]
      exact congrFun (hcg q U' A').1 x
    obtain ⟨hq, -, hreal⟩ := hBG S Q hSL hSame hϱ hM h10 hRM hW U hUG hreg hcrit αb hαb hregα hb1 hb2 hb3 hb4 hb5 hb6 m hn k
      hgood
    obtain ⟨hΘ, h𝔥, hgauge⟩ := hreal (g.mono h0 h1) (max C₁ C₂) (lt_max_of_lt_left hC₁).le hc17 hdecb
    have hqe : cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
        (restrictForm S (cube0 S m k) (current (aC S) hG U)) = restrictPair S (cube0 S m k) U (current (aC S) hG U) :=
      cubeMkPair_zero S m k _ _
    rw [← hqe] at hq hΘ h𝔥 hgauge
    obtain ⟨b1, b2, b3, b4, -⟩ := hB _ _ _ hq
    refine ⟨fun q U' A' => (hcg q U' A').1, hdecb, hq, ?_, ?_, ?_, ?_, hgauge, hΘ, h𝔥⟩
    · rw [hh]; exact hle b1
    · rw [hh]; exact hle b2
    · rw [hh]; exact hle b3
    · rw [hh]; exact hle b4

end RetainedSmallField
end CoreLean
