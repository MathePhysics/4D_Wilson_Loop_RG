module

public import CoreLean.LACubeChartConfig
public import CoreLean.LACritK
public import CoreLean.LAKCubeHolo
public import CoreLean.LAKCubePair

@[expose] public section

/-! # `𝖪_□` at the restricted critical pair is holomorphic in the field and the form

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": "the form `𝓗(𝔟_B)` of the critical pair [...]
depend[s] holomorphically on [the parameter] [...]. All the functions from which the four terms are formed are holomorphic
in these and in `a`: [...] the functions `𝖪_𝔠`". `critK_pair_differentiable`: with the data of the cube at the
restriction of a critical pair `(e^{ia₀F}U₀, J)` to `□₀` (those of `critK_v`), `𝖪_□` at the gauge of
`cubeMkPair A' (U₀|□₀) (J|□₀)` is complex differentiable jointly in the field and in `A'` at `(H, F|□₀)`
(`KCube_pair_differentiable` at these data). With `critK_eq_J0` this is the holomorphy of `critK` along critical pairs.
For `prop:localised-action`(iv): with families of terms and weights and a field depending on a parameter `y` as in
`KCube_differentiable`, `critK` at the pair is continuous in `y` where the field is `H` (`KCube_differentiable` at the
same data, `critK` being `𝖪_□` at the data of the cube).
* `critK_pair_differentiable`. -/

universe u

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝖪_□` at the gauge of the restricted critical pair is differentiable jointly in the field and the form `A'`**
(see the module documentation). -/
theorem critK_pair_differentiable (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
      (hM6 : 6 ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hL : 15 ≤ S.L)
      (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (m : Fin (n + 1)) (hm : (m : ℕ) + 1 ≤ S.k) (hm1 : 1 ≤ (m : ℕ)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
      (c : CubeChart Q m hm k.1) {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁')
      (hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ) (g : CubeGauge Q m hm k.1 α₀' α₁' (baseSite S m k.1))
      (hgw : ∀ q U A', g.w q U A' = c.w q U) (hC₁₇ : 0 ≤ C₁₇)
      (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
      (hdec : ∀ q U A', CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S m k.1), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')))
      (U₀ UY : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
      (hUY : UY = AverageHolo.moveC U₀ (aC S • F))
      (hq : CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F))
      (hh1 : sp S.L S.k (m + 1) * sup1On S (cube4 S m k.1) (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀')
      (hh2 : sp S.L S.k (m + 1) ^ 2 * supGradOn S (cube4 S m k.1) (fun _ _ => 1) (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀')
      (hh3 : sp S.L S.k (m + 1) ^ 2 * holderGradOn S (cube4 S m k.1) (m + 1) (fun _ _ => 1) Q.βd (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀')
      (hland : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k.1)) (fun _ _ => 1)
        (fun _ => 1) (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀')
      (hgauge : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ →
        (pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY))).gauge (cubeTheta g (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) μ x = expU ((Complex.I * aC S) • g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F) μ x))
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S m k.1) m (pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY))) Q.βd η H →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 → 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
      DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × (XBonds S (cube0 S m k.1) → Mat) =>
        KCube Q OD E β m k cZ (g.h (cubeMkPair m k.1 p.2 (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) (current (aC S) hG UY))) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) p.2)
          (cubeTheta g (cubeMkPair m k.1 p.2 (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) (current (aC S) hG UY))) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) p.2) p.1)
        (H, restrictForm S (cube0 S m k.1) F) ∧
      -- (iv): the continuity in a parameter
      (∀ {Y : Type u} [TopologicalSpace Y] (Ef : Y → ℕ → TermFamily (N := N) S) (βf : Y → ℕ → ℝ)
        (Tf : Y → ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ), (∀ y j, Ef y j = (Tf y j).E) →
        (∀ j, Continuous fun y => βf y j) →
        (∀ j X, IsLocDomain S j X → ∀ z, ∀ q, (∀ y, q ∈ (Tf y j).dom.set X) → (∀ b, q.1 b ∈ G.carrier) →
          (∀ b, q.2 b ∈ G.lie) → Continuous fun y => (Tf y j).E X q z) →
      ∀ (Hc : Y → Form1 N (SequenceAverages.N0 S)), Continuous Hc → ∀ y₀, formProj hG (Hc y₀) = H →
        ContinuousAt (fun y => critK Q OD (Ef y) (βf y) m k cZ g UY U₀ F (Hc y)) y₀) ∧
      -- the linearity in the old terms
      ∀ (𝔡 : ∀ j : ℕ, TermDomain Q j α₀ α₁) (H' : Form1 N (SequenceAverages.N0 S)), formProj hG H' = H →
        LinRel 𝔡 E₀ κ (fun E' β' => critK Q OD E' β' m k cZ g UY U₀ F H') := by
  obtain ⟨c₀₁, a₁, Cct₁, hc₀₁, ha₁, hCct₁, hV⟩ := KCube_pair_differentiable G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, Cct₂, hc₀₂, ha₂, hCct₂, hKD⟩ := KCube_differentiable.{u} G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨cζ, -, hZ⟩ := seqZeta_cubeZetaHyp
  set c₀ := min c₀₁ c₀₂ with hc₀d
  have hc₀ : 0 < c₀ := lt_min hc₀₁ hc₀₂
  refine ⟨c₀, min a₁ a₂, max Cct₁ Cct₂, hc₀, lt_min ha₁ ha₂, lt_max_of_lt_left hCct₁, ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hR hΩ hL OD E β cZ m hm hm1 k c α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16
    hdec U₀ UY F hUY hq hh1 hh2 hh3 hland hgauge α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET H η hη hHl hH hC1 hC2
  subst hUY
  have e := critPair_eq_cubeMkPair S m k.1 U₀ F (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F)))
  rw [e] at hq hh1 hh2 hh3 hland hgauge hH
  let D : CubeTermsData hG R₀ P₀ c₀ :=
    { S := S, Q := Q, hSL := hSL, hSame := hSame, hϱ := hϱ, hM := hM, hβd := hβd, h10 := h10, hM6 := hM6,
      m := m, hm := hm, hm1 := hm1, k := k.1, c := c, cζ := cζ,
      ζ := zetaSite (S := S) (n := n) (some ⟨m, k⟩), hζ := hZ S n (by omega) hM6 m k,
      α₀' := α₀', α₁' := α₁', hα₀' := hα₀', hα₁' := hα₁', hsm := hsm, C₁₇ := C₁₇, g := g, hgw := hgw,
      hC₁₇ := hC₁₇, h16 := h16, hdec := hdec,
      U := restrictSupport S (fineSet S (cube0 S m k.1)) U₀,
      J := restrictForm S (cube0 S m k.1) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F))),
      A' := restrictForm S (cube0 S m k.1) F, hq := hq,
      hh1 := hh1, hh2 := hh2, hh3 := hh3, hland := hland, hgauge := hgauge,
      H := H, η := η, hη := hη, hHl := hHl, hH := hH }
  have hηγ : 0 ≤ η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀' := by positivity
  have hC : ∀ {C : ℝ}, C ≤ max Cct₁ Cct₂ → C * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 ∧
      1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ := fun hle =>
    ⟨(mul_le_mul_of_nonneg_right hle hηγ).trans hC1, hC2⟩
  have hC₁ := hC (le_max_left Cct₁ Cct₂)
  have hC₂ := hC (le_max_right Cct₁ Cct₂)
  refine ⟨hV (D.relax (min_le_left c₀₁ c₀₂)) hn hR hΩ hL OD m.isLt k.2 rfl E β cZ hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T hET hC₁.1 hC₁.2,
    fun {Y} _ Ef βf Tf hETf hβc hEc Hc hHc y₀ hy₀ => ?_, fun 𝔡 H' hH' => ?_⟩
  swap
  · have hL := (hKD (D.relax (min_le_right c₀₁ c₀₂)) hn hR hΩ hL OD m.isLt k.2 rfl E β cZ hα₀ hα₁
      (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T hET hC₂.1 hC₂.2).2.2 𝔡
    have hcrit : (fun E' β' => critK Q OD E' β' m k cZ g (AverageHolo.moveC U₀ (aC S • F)) U₀ F H') =
        fun E' β' => KCube Q OD E' β' ⟨m, m.isLt⟩ ⟨k.1, k.2⟩ cZ D.h D.Θ H := funext fun E' => funext fun β' => by
      unfold critK
      rw [e, hH']
      rfl
    rw [hcrit]
    exact hL
  have hK := (hKD (D.relax (min_le_right c₀₁ c₀₂)) hn hR hΩ hL OD m.isLt k.2 rfl E β cZ hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T hET hC₂.1 hC₂.2).2.1 Ef βf Tf hETf hβc hEc
    (fun y => formProj hG (Hc y)) ((formProj hG).continuous.comp hHc) y₀ hy₀
  have hcrit : (fun y => critK Q OD (Ef y) (βf y) m k cZ g (AverageHolo.moveC U₀ (aC S • F)) U₀ F (Hc y)) =
      fun y => KCube Q OD (Ef y) (βf y) ⟨m, m.isLt⟩ ⟨k.1, k.2⟩ cZ D.h D.Θ (formProj hG (Hc y)) := funext fun y => by
    unfold critK
    rw [e]
    rfl
  rw [hcrit]
  exact hK

end RetainedSmallField
end CoreLean
