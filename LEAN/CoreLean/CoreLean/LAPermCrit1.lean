module

public import CoreLean.LAPermCube1
public import CoreLean.LAPermReal
public import CoreLean.LACritK
public import CoreLean.DT4b

@[expose] public section

/-! # `𝖪_□` at a real critical pair along the line through the hermitian parts of the field

BALABAN_CORE.tex, `lem:permuted-grid-maps`. Let the restriction of the critical pair to `□₀` be real, that is, with a `G`-valued
configuration and a `𝔤`-valued form `𝓗|_{□₀}`, and let `𝓗` be a `𝔤^c`-valued field with the bounds `eq:cube-field`. On the line
`z ↦ 𝓗₁ + z𝓗₂` through its hermitian parts (`fieldLine`) `𝖪_□` is complex differentiable for `|z| < 2` (`KCube_differentiable`), and at
the real points of the line its box terms are the integrals of `cube_real_facts`. The data of the cube are those of `critK_v`.
* `critK_line`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative GridMaps

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝖪_□` along the line through the hermitian parts of the field** (see the module documentation). -/
theorem critK_line (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a ρ₀ Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < ρ₀ ∧ 0 < Cct ∧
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
    ∀ (T : ∀ j : ℕ, RegularTerms (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
      (∀ b, (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)).1 b ∈ G.carrier) → (∀ b, restrictForm S (cube0 S m k.1) F b ∈ G.lie) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S m k.1) m (pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY))) Q.βd η H →
      1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ ρ →
      (∀ z : ℂ, ‖z‖ < 2 → DifferentiableAt ℂ (fun H' : Form1 N (SequenceAverages.N0 S) => KCube Q OD E β m k cZ
        (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
          (restrictForm S (cube0 S m k.1) F))
        (cubeTheta g (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
          (restrictForm S (cube0 S m k.1) F)) H') (fieldLine H z)) ∧
      ∀ t : ℝ, |t| < 2 → ∀ (τ : OldTerm S) (hτ : InKCube OD m k τ),
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, |r| ≤ 1 → ∃ v B, SmallInGauge Q (box S n τ) τ.scale hτ.2.2.1 (ρ * min 1 (min α₀ α₁))
          (expMul (aC S) (fun ν y => ((s + r * zetaSite (S := S) (n := n) (some ⟨m, k⟩) y : ℝ) : ℂ) • fieldLine H t ν y)
            (pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)))) v B) ∧
        boxInt Q (box S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1))
          (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
          (restrictForm S (cube0 S m k.1) F))
          (cubeAp S m k.1 (cubeTheta g (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
          (restrictForm S (cube0 S m k.1) F)) (fieldLine H t))
          (cubeFieldA S (cubeTheta g (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
          (restrictForm S (cube0 S m k.1) F)) (zetaSite (S := S) (n := n) (some ⟨m, k⟩)) (fieldLine H t)) =
        ∫ s in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q (box S n τ) τ.scale hτ.2.2.1 (ρ * min 1 (min α₀ α₁))
          (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1))
          (expMul (aC S) (fun ν y => ((s + r * zetaSite (S := S) (n := n) (some ⟨m, k⟩) y : ℝ) : ℂ) • fieldLine H t ν y)
            (pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY))))) 0 := by
  obtain ⟨c₀₁, a₁, C₁, hc₀₁, ha₁, hC₁, hKD⟩ := KCube_differentiable.{0} G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, ρ₀, C₂, hc₀₂, ha₂, hρ₀, hC₂, hRF⟩ := cube_real_facts G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨cζ, -, hZ⟩ := seqZeta_cubeZetaHyp
  refine ⟨min c₀₁ c₀₂, min a₁ a₂, min 1 ρ₀, 3 * max C₁ C₂, lt_min hc₀₁ hc₀₂, lt_min ha₁ ha₂, lt_min one_pos hρ₀,
    mul_pos three_pos (lt_max_of_lt_left hC₁), ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hR hΩ hL OD E β cZ m hm hm1 k c α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16
    hdec U₀ UY F hUY hq hh1 hh2 hh3 hland hgauge α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET hPr hFr H η hη hHl hH hC2 ρ hρ hρ1 hCρ
  subst hUY
  have hcfg : ∀ μ x, pairConfig S (restrictPair S (cube0 S m k.1) (AverageHolo.moveC U₀ (aC S • F)) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F)))) μ x ∈ G.carrier :=
    fun μ x => by
      show supportedConfigValue S (fineSet S (cube0 S m k.1)) _ μ x ∈ G.carrier
      unfold supportedConfigValue
      split_ifs with hx
      · exact hPr _
      · exact G.carrier.one_mem
  have hline := CubeFieldSmall.real_line hG hcfg (⟨hHl, hH⟩ : CubeFieldSmall G S m k.1 _ Q.βd η H)
  have e := critPair_eq_cubeMkPair S m k.1 U₀ F (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F)))
  rw [e] at hq hh1 hh2 hh3 hland hgauge hline
  -- the data of the cube at the point `z` of the line
  let D : ∀ z : ℂ, ‖z‖ ≤ 2 → CubeTermsData hG R₀ P₀ (min c₀₁ c₀₂) := fun z hz =>
    { S := S, Q := Q, hSL := hSL, hSame := hSame, hϱ := hϱ, hM := hM, hβd := hβd, h10 := h10, hM6 := hM6,
      m := m, hm := hm, hm1 := hm1, k := k.1, c := c, cζ := cζ,
      ζ := zetaSite (S := S) (n := n) (some ⟨m, k⟩), hζ := hZ S n (by omega) hM6 m k,
      α₀' := α₀', α₁' := α₁', hα₀' := hα₀', hα₁' := hα₁', hsm := hsm, C₁₇ := C₁₇, g := g, hgw := hgw,
      hC₁₇ := hC₁₇, h16 := h16, hdec := hdec,
      U := restrictSupport S (fineSet S (cube0 S m k.1)) U₀,
      J := restrictForm S (cube0 S m k.1) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F))),
      A' := restrictForm S (cube0 S m k.1) F, hq := hq,
      hh1 := hh1, hh2 := hh2, hh3 := hh3, hland := hland, hgauge := hgauge,
      H := fieldLine H z, η := 3 * η, hη := mul_pos three_pos hη, hHl := (hline z hz).1, hH := (hline z hz).2 }
  -- the sizes
  have hγ : 0 ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' := by positivity
  have hsz : ∀ C : ℝ, 0 < C → C ≤ max C₁ C₂ → C * (3 * η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ ρ := fun C hC hCm => by
    have h1 : C * (3 * η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ C * (3 * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀')) :=
      mul_le_mul_of_nonneg_left (by linarith only [hγ]) hC.le
    have h2 := mul_le_mul_of_nonneg_right hCm (show 0 ≤ 3 * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') by linarith only [hγ, hη])
    linarith only [h1, h2, hCρ]
  rw [e]
  refine ⟨fun z hz => ?_, fun t ht τ hτ => ?_⟩
  · exact (hKD ((D z hz.le).relax (min_le_left _ _)) hn hR hΩ hL OD m.isLt k.2 rfl E β cZ hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
      (hα₁a.trans (min_le_left _ _)) T hET ((hsz C₁ hC₁ (le_max_left _ _)).trans (hρ1.trans (min_le_left _ _))) hC2).1
  · have ht' : ‖(t : ℂ)‖ ≤ 2 := by rw [Complex.norm_real]; exact ht.le
    exact hRF ((D t ht').relax (min_le_right _ _)) hFr (fun μ x => fieldLine_real hG hHl t μ x) hn hR hΩ hL OD m.isLt k.2 rfl
      E cZ hα₀ hα₁ (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) (fun j _ _ => ⟨E₀, κ, T j, hET j⟩) hC2 ρ hρ
      (hρ1.trans (min_le_right _ _)) (hsz C₂ hC₂ (le_max_right _ _)) τ hτ

end RetainedSmallField
end CoreLean

end
