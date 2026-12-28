module

public import CoreLean.CubeAsm6
public import CoreLean.CubeAsm9

@[expose] public section

/-! # `lem:cube-terms`(v) at two representatives: the near function

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(v), for the number `N_{□,j}`.

`cube_terms_v_N`: for two representatives `q` and `q^u` in the setting of `cube_terms_iv` (the second with the field
`Ad_u𝓗`; the core's hypotheses of (v): "`(𝐔^u, Ad_u𝐉)` is a representative of the same set … `Ad_u𝓗` satisfies
`eq:cube-field` with respect to `𝐔^u`") and `u(x_□) = e^{iμ}`, `‖μ‖ ⩽ 1/8`: `N_{□,j}(q^u, Ad_u𝓗) = N_{□,j}(q, 𝓗)`. By the
identity of (iv) at both representatives (`cube_terms_iv`) the two numbers are the sums of the numbers `𝗇_𝖥` of the
terms of `Φ_□`, those of the action multiplied by `−Nβ_j`, and these agree term by term (`cube_terms_v_near`,
`cube_terms_v_near_action`; the sets of the terms lie in `□^{∼3}`, `cube2_sub_cube3`, `actSet_sub_cube3`).
The constant `c = u(x_□)` may be either kind of `GoodConst`: `e^{iμ}` with `μ ∈ 𝔤^c`, `‖μ‖ ⩽ 1/8`, or an element of `G`
(the last statement of (v): "This applies to every gauge transformation `u` of the sites of `□₀` with values in `G`").
* `cube_terms_v_N`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative
  RetainedNear

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:cube-terms`(v) for `N_{□,j}`** (see the module documentation). -/
theorem cube_terms_v_N (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ (c₀ Cns : ℝ) (a₆ CM : ℝ), 0 < c₀ ∧ 0 < Cns ∧ 0 < a₆ ∧ 0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → Q.βd = β → 10 * S.L ^ S.mM < S.L ^ S.mT →
      6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k)
      (ζ : Site (SequenceAverages.N0 S) → ℝ), CubeZetaHyp S n k cζ ζ → ∀ {α₀' α₁' : ℝ}, 0 ≤ α₀' → 0 ≤ α₁' →
      (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀ →
    ∀ (C₁₇ : ℝ) (g : CubeGauge Q n hn k α₀' α₁' (baseSite S n k)), (∀ q U A', g.w q U A' = c.w q U) →
      0 ≤ C₁₇ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1 →
      (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) →
    -- the first representative
    ∀ (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat),
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (cubeMkPair n k A' U J) U A' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β
        (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    -- the second representative
    ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) U' A'', (∀ x, u x ∈ G.complexified) →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (gaugePair S u (cubeMkPair n k A' U J)) U' A'' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1)
        (g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β
        (g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (gaugePair S u (cubeMkPair n k A' U J))).gauge
            (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') μ x =
          expU ((Complex.I * aC S) • g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'' μ x)) →
      FieldBounds S (cube4 S n k) n (pairConfig S (gaugePair S u (cubeMkPair n k A' U J))) Q.βd η (AdF1 u H) →
    GoodConst G (u (baseSite S n k)) →
    -- the near function
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c₀' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      (c_u : ZoneChart S Q univ j (hjn.trans (Nat.le_of_succ_le hn))),
      Cns ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
    ∀ (_ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ) (βj ℓr : ℝ),
      Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q (hjn.trans (Nat.le_of_succ_le hn)) c_u T βj ℓr →
      32 * (ngR S n j * sp S.L S.k j) ≤ ℓr →
      Cns * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cns * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
      (∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c₀' T.E ((N : ℝ) * βj))
          (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))
            (g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'')
            ((t : ℂ) • cubeFieldA S (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') (outerZeta S n k)
              (AdF1 u H))))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))
            (g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A''))
            ((t : ℂ) • cubeFieldA S (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') (outerZeta S n k)
              (AdF1 u H))
            (cubeFieldA S (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') ζ
              (AdF1 u H))))) =
        ∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c₀' T.E ((N : ℝ) * βj))
          (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) (g.h (cubeMkPair n k A' U J) U A')
            ((t : ℂ) • cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))
            (g.h (cubeMkPair n k A' U J) U A'))
            ((t : ℂ) • cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H))) := by
  classical
  obtain ⟨c₀iv, Cns₀, pns, a₆₀, C₂₀, CM₀, hc₀iv, hCns₀, ha₆₀, hC₂₀, hCM₀, hIV⟩ :=
    cube_terms_iv G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1 cζ hcζ
  obtain ⟨c₀n, an, Cn, CMn, hc₀n, han, hCn, hCMn, hVN⟩ := cube_terms_v_near G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  obtain ⟨c₀a, aa, Ca, CMa, hc₀a, haa, hCa, hCMa, hVA⟩ := cube_terms_v_near_action G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨min c₀iv (min c₀n c₀a), Cns₀ + Cn + Ca, min a₆₀ (min an aa), CM₀ + CMn + CMa,
    lt_min hc₀iv (lt_min hc₀n hc₀a), by positivity, lt_min ha₆₀ (lt_min han haa), by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hββ h10 hM6 n hn hn1 k c ζ hζ α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq
    hh1 hh2 hh3 hland hgauge H η hη hHl hH u U' A'' hu hq' hh1' hh2' hh3' hland' hgauge' hH' hgood j hj1 hjn
    c₀' c_u hCns hδM hℓ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE₀ hκ hCMc T βj ℓr hRef hℓr hC1 hC2
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  have hr0 : 0 ≤ sp S.L S.k j / sp S.L S.k n * (η + γ₀) := by positivity
  have hsm1 := hsm.trans (min_le_left _ _)
  have hsm2 := hsm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsm3 := hsm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha1 := hα₀a.trans (min_le_left _ _)
  have ha1' := hα₁a.trans (min_le_left _ _)
  have ha2 := hα₀a.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha2' := hα₁a.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha3 := hα₀a.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha3' := hα₁a.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hexp := Real.exp_pos (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM)
  have hM0 : CM₀ * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    nlinarith only [hCMc, hexp, hCMn, hCMa]
  have hMn : CMn * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    nlinarith only [hCMc, hexp, hCM₀, hCMa]
  have hMa : CMa * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    nlinarith only [hCMc, hexp, hCM₀, hCMn]
  have hsplit : ∀ {C : ℝ}, 0 ≤ C → C ≤ Cns₀ + Cn + Ca → C * (η + γ₀) ≤ 1 ∧
      C * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) ≤ min α₀ α₁ := fun {C} h0 h1 =>
    ⟨(mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1, by
      have := mul_le_mul_of_nonneg_right h1 hr0
      nlinarith only [this, hC2]⟩
  have hc0 := hsplit hCns₀.le (by linarith only [hCn, hCa])
  have hcn := hsplit hCn.le (by linarith only [hCns₀, hCa])
  have hca := hsplit hCa.le (by linarith only [hCns₀, hCn])
  -- the identity at the first representative
  have e1 := (hIV S Q hSL hSame hϱ hM hβd hββ h10 hM6 n hn hn1 k c ζ hζ hα₀' hα₁' hsm1 C₁₇ g hgw hC₁₇ h16 hdec U J A' hq
    hh1 hh2 hh3 hland hgauge H η hη hHl hH hj1 hjn c₀' c_u (by linarith only [hCns, hCn, hCa]) hδM hℓ hα₀ hα₁ ha1
    ha1' hE₀ hκ hM0 T βj ℓr hRef hℓr hc0.1 hc0.2).1
  -- the identity at the second representative
  obtain ⟨J'', hJ⟩ : ∃ J'', gaugePair S u (cubeMkPair n k A' U J) = cubeMkPair n k A'' U' J'' :=
    ⟨_, cubeMkPair_of_rep hq'⟩
  have hHl' : ∀ μ' x, AdF1 u H μ' x ∈ G.lieC := fun μ' x => GaugeGroup.Ad_mem_lieC hG (hu x) (hHl μ' x)
  have e2 := (hIV S Q hSL hSame hϱ hM hβd hββ h10 hM6 n hn hn1 k c ζ hζ hα₀' hα₁' hsm1 C₁₇ g hgw hC₁₇ h16 hdec U' J''
    A'' (hJ ▸ hq') (hJ ▸ hh1') (hJ ▸ hh2') (hJ ▸ hh3') (hJ ▸ hland') (hJ ▸ hgauge') (AdF1 u H) η hη hHl'
    (hJ ▸ hH') hj1 hjn c₀' c_u (by linarith only [hCns, hCn, hCa]) hδM hℓ hα₀ hα₁ ha1 ha1' hE₀ hκ hM0 T βj ℓr hRef
    hℓr hc0.1 hc0.2).1
  rw [hJ, e2, e1]
  -- term by term
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_) (Finset.sum_congr rfl fun z _ => ?_)
  · obtain ⟨⟨hXl, hX2⟩, hzT, hzX⟩ := (mem_nfPairs S _ n k p.1).1 p.2
    have h := hVN S Q hSL hSame hϱ hM hβd hββ h10 hM6 n hn hn1 k c ζ hζ hα₀' hα₁' hsm2 C₁₇ g hgw hC₁₇ h16 hdec U J A' hq
      hh1 hh2 hland hgauge H η hη hHl hH u U' A'' hu hq' hgood hj1 hjn c₀' hXl
      (hX2.trans (cube2_sub_cube3 S n k)) hα₀ hα₁ ha2 ha2' T p.1.2 ⟨hzT, hzX⟩ hMn hδM hcn.1 hcn.2
    rw [hJ] at h
    exact h
  · have h := hVA S Q hSL hSame hϱ hM hβd hββ h10 hM6 n hn hn1 k c ζ hζ hα₀' hα₁' hsm3 C₁₇ g hgw hC₁₇ h16 hdec U J A' hq
      hh1 hh2 hland hgauge H η hη hHl hH u U' A'' hu hq' hgood hj1 hjn c₀' z.1
      (actSet_sub_cube3 S Q hM hn k hjn z.2) hα₀ hα₁ ha3 ha3' hMa hδM hca.1 hca.2
    rw [hJ] at h
    rw [h]

end RetainedSmallField
end CoreLean

end
