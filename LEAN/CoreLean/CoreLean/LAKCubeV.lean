import CoreLean.LAKCubeHolo
import CoreLean.CubeAsm7

/-! # `𝖪_□` at two representatives of the pair of a cube

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": "For a cube `□` with
`□₀ ⊂ Y^{∼−2}` the two restrictions to `□₀` are representatives of the same set […], and Lemma `lem:cube-terms`(v),
with `u = v`, shows that `𝖪_□` takes the same value at both." `KCube_rep_v`: for the data `D` of a cube and a second
representative `(𝐔^u, Ad_u𝐉)` of the same set with `u(x_□) = e^{iμ}`, `‖μ‖ ⩽ 1/8`, the function `𝖪_□` formed with the
gauge of the cube at the second representative and the field `Ad_u𝓗` equals that formed at the first with `𝓗`: `𝖪_□`
is the finite sum over the terms treated by their boxes of the box terms, which agree by `lem:cube-terms`(v)
(`cube_terms_v_box`, `cube_terms_v_box_action`), with the geometry of the boxes of `KCube_differentiable`.
* `KCube_rep_v`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`𝖪_□` at two representatives of the pair of a cube** (see the module documentation). -/
theorem KCube_rep_v (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R → D.S.Ω (n + 2) = ∅ → 15 ≤ D.S.L →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm D.S) (hj : τ.scale ≤ D.S.k), ZoneChart D.S D.Q (box D.S n τ) τ.scale hj),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : ∀ j : ℕ, RegularTerms (S := D.S) D.Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ (u : Site (SequenceAverages.N0 D.S) → Matˣ) (U' : SupportedConfig D.S (fineSet D.S (cube0 D.S D.m D.k)) N)
      (A'' : XBonds D.S (cube0 D.S D.m D.k) → Mat), (∀ x, u x ∈ G.complexified) →
      CubePairRep D.Q (D.m + 1) D.hm (cube0 D.S D.m D.k) D.α₀' D.α₁'
        (gaugePair D.S u (cubeMkPair D.m D.k D.A' D.U D.J)) U' A'' →
    GoodConst G (u (baseSite D.S D.m D.k)) →
      KCube D.Q OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ
          (D.g.h (gaugePair D.S u (cubeMkPair D.m D.k D.A' D.U D.J)) U' A'')
          (cubeTheta D.g (gaugePair D.S u (cubeMkPair D.m D.k D.A' D.U D.J)) U' A'') (AdF1 u D.H) =
        KCube D.Q OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H := by
  classical
  obtain ⟨c₀₁, a₁, Cct₁, hc₀₁, ha₁, hCct₁, hV1⟩ := cube_terms_v_box G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, Cct₂, hc₀₂, ha₂, hCct₂, hV2⟩ := cube_terms_v_box_action G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨min c₀₁ c₀₂, min a₁ a₂, max Cct₁ Cct₂, lt_min hc₀₁ hc₀₂, lt_min ha₁ ha₂, lt_max_of_lt_left hCct₁, ?_⟩
  intro D n hn hR hΩ hL OD hDm hgood hDζ E β cZ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET hC1 hC2 u U' A'' hu hq' hgc
  have hnk : n ≤ D.S.k := Nat.le_of_succ_le hn
  have hηγ : 0 ≤ D.η + D.γ₀ := by
    have := D.hη.le
    have : 0 ≤ D.γ₀ := by unfold CubeTermsData.γ₀; have := D.S.Lpos; have := D.hα₀'; have := D.hC₁₇; positivity
    linarith
  have hC1₁ : Cct₁ * (D.η + D.γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hηγ).trans hC1
  have hC1₂ : Cct₂ * (D.η + D.γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_right _ _) hηγ).trans hC1
  have hC2' : ∀ j, j ≤ D.m → ∀ C, C ≤ max Cct₁ Cct₂ → 0 ≤ C →
      C * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ := fun j hj C hC hC0 => by
    have hr1 : sp D.S.L D.S.k j / sp D.S.L D.S.k D.m ≤ 1 :=
      (div_le_one (Lattices.sp_pos (k := D.S.k) D.S.Lpos _)).2 (Lattices.SeqDom.sp_mono D.S hj)
    calc C * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ C * 1 * (D.η + D.γ₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 hC0) hηγ
      _ ≤ max Cct₁ Cct₂ * (D.η + D.γ₀) := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hC hηγ
      _ ≤ min α₀ α₁ := hC2
  have hsm₁ : (D.S.L : ℝ) ^ D.S.mM * (D.α₀' + D.α₁') ≤ c₀₁ := D.hsm.trans (min_le_left _ _)
  have hsm₂ : (D.S.L : ℝ) ^ D.S.mM * (D.α₀' + D.α₁') ≤ c₀₂ := D.hsm.trans (min_le_right _ _)
  rw [KCube_eq_sum D.Q hnk OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ _ _ (AdF1 u D.H),
    KCube_eq_sum D.Q hnk OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hc : τ.Mem OD ∧ TreatedByBox D.S OD τ ∧ τ.scale ≤ D.S.k ∧
      ∃ x : Site (SequenceAverages.N0 D.S), D.S.ef x ∈ box D.S n τ ∧
        zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) x ≠ 0
  · simp only [dif_pos hc]
    refine congrArg (termWeight β τ * ·) ?_
    obtain ⟨hτ, hbox, hjk, hz⟩ := hc
    obtain ⟨-, hcubes⟩ := term_geometry_iv hn hR hΩ hL OD hτ hbox
    obtain ⟨hlvm0, hZ4, -, -⟩ := hcubes ⟨D.m, hDm⟩ ⟨D.k, hgood⟩
      (by obtain ⟨x, hx, hne⟩ := hz; exact ⟨D.S.ef x, hx, hne⟩)
    have hsc := cubeTerm_scale hn hR hΩ hL OD hτ hbox ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ hz
    have hlv := hbox.1
    have hlvn := (level_spec (S := D.S) n τ.set).1
    have hlvm : level D.S n τ.set = D.m ∨ level D.S n τ.set = D.m + 1 := hlvm0
    obtain ⟨hj1, -⟩ := OldTerm.scale_mem hτ
    have hjm : τ.scale ≤ D.m := by have : τ.scale + OD.Nt ≤ D.m := hsc; omega
    have hjlv : τ.scale ≤ level D.S n τ.set - 1 := by omega
    have hlvm' : level D.S n τ.set - 1 ≤ D.m := by omega
    have hlvk : level D.S n τ.set - 1 ≤ D.S.k := by have := D.hm; omega
    have hZc : IsCubeUnion D.S (gridSide D.S (D.S.L ^ D.S.mM) (level D.S n τ.set - 1)) (box D.S n τ) :=
      Zl_isCubeUnion D.S _ _
    cases τ with
    | triple j X z =>
      obtain ⟨-, -, hzZ, hXl, hzX, -⟩ := hτ
      have hfar := Zl_far' D.S hjlv hlvk hXl
      have hd := hV1 D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ D.hζ D.hα₀' D.hα₁'
        hsm₁ D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 D.hgauge D.H D.η D.hη D.hHl D.hH
        u U' A'' hu hq' hgc hj1 hjm hjlv hlvm' hZc hZ4 (cZ (.triple j X z) hjk) hXl hfar hα₀ hα₁
        (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) (T j) z ⟨(OD.Zs_sub j hzZ).1, hzX⟩ hC1₁
        (hC2' j hjm Cct₁ (le_max_left _ _) hCct₁.le)
      rw [hDζ] at hd
      have hE : boxFn E (.triple j X z) hjk (cZ (.triple j X z) hjk) =
          nearTerm (cZ (.triple j X z) hjk) (T j).E X z := by
        show nearTerm (cZ (.triple j X z) hjk) (E j) X z = _
        rw [hET j]
      rw [hE]
      exact hd
    | pair j z =>
      obtain ⟨-, -, hzL, -⟩ := hτ
      have hfar := actSet_box_far D.S hjlv hlvk D.hM6 hzL
      have hd := hV2 D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ D.hζ D.hα₀' D.hα₁'
        hsm₂ D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 D.hgauge D.H D.η D.hη D.hHl D.hH
        u U' A'' hu hq' hgc hj1 hjm hjlv hlvm' hZc hZ4 (cZ (.pair j z) hjk) z hfar hα₀ hα₁
        (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) hC1₂
        (hC2' j hjm Cct₂ (le_max_right _ _) hCct₂.le)
      rw [hDζ] at hd
      exact hd
  · simp only [dif_neg hc]

end RetainedSmallField
end CoreLean
