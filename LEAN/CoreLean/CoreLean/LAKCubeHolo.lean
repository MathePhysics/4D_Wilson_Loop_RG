import CoreLean.LACubeHolo
import CoreLean.LABoxTermBg
import CoreLean.LACubeSplit
import CoreLean.LACubeGeom
import CoreLean.LAFieldNear
import CoreLean.HoloOsgood5

/-! # The constituent of the third kind is complex differentiable in the field

`lem:cube-terms`(i) for each term of `eq:cube-constituent`: `𝖪_□ = Σ_τ w_τ𝖼^{Z_τ}_τ` is a finite sum over the terms of `𝒯`
(`KCube_eq_sum`) of terms which vanish unless `τ` is treated by its box and `ζ_□` does not vanish at some site of `Z_τ`;
for these the box `Z_τ` is a union of cubes of `π_{λ−1}` in `□^{∼4}` with `j ≤ λ − 1 ≤ m` and `X_τ` (or the set of the
action term) keeps the distance `Ma_{λ−1}/2` from its complement (`term_geometry_iv`, `Zl_isCubeUnion`, `Zl_far'`,
`actSet_box_far`, `cubeTerm_scale`), so that `cube_terms_box_holo` (`_action`) applies.
`KCube_differentiable`: for the data `D` of a cube, `𝓗 ↦ 𝖪_□(𝓗)` is complex differentiable at the field of `D`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`𝖪_□` is complex differentiable in the field** (see the module documentation). -/
theorem KCube_differentiable (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
      DifferentiableAt ℂ (fun H : Form1 N (SequenceAverages.N0 D.S) =>
        KCube D.Q OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ H) D.H := by
  classical
  obtain ⟨c₀₁, a₁, Cct₁, hc₀₁, ha₁, hCct₁, hH1⟩ := cube_terms_box_holo G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, Cct₂, hc₀₂, ha₂, hCct₂, hH2⟩ := cube_terms_box_holo_action G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨min c₀₁ c₀₂, min a₁ a₂, max Cct₁ Cct₂, lt_min hc₀₁ hc₀₂, lt_min ha₁ ha₂, lt_max_of_lt_left hCct₁, ?_⟩
  intro D n hn hR hΩ hL OD hDm hgood hDζ E β cZ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET hC1 hC2
  have hnk : n ≤ D.S.k := Nat.le_of_succ_le hn
  have hηγ : 0 ≤ D.η + D.γ₀ := by
    have := D.hη.le
    have : 0 ≤ D.γ₀ := by unfold CubeTermsData.γ₀; have := D.S.Lpos; have := D.hα₀'; have := D.hC₁₇; positivity
    linarith
  -- the data with the two thresholds
  have hC1₁ : Cct₁ * (D.η + D.γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hηγ).trans hC1
  have hC1₂ : Cct₂ * (D.η + D.γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right (le_max_right _ _) hηγ).trans hC1
  have hC2' : ∀ j, j ≤ D.m → ∀ C, C ≤ max Cct₁ Cct₂ → 0 ≤ C →
      C * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ := fun j hj C hC hC0 => by
    have hr1 : sp D.S.L D.S.k j / sp D.S.L D.S.k D.m ≤ 1 :=
      (div_le_one (Lattices.sp_pos (k := D.S.k) D.S.Lpos _)).2 (Lattices.SeqDom.sp_mono D.S hj)
    have hr0 : 0 ≤ sp D.S.L D.S.k j / sp D.S.L D.S.k D.m :=
      div_nonneg (Lattices.sp_pos (k := D.S.k) D.S.Lpos _).le (Lattices.sp_pos (k := D.S.k) D.S.Lpos _).le
    calc C * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ C * 1 * (D.η + D.γ₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 hC0) hηγ
      _ ≤ max Cct₁ Cct₂ * (D.η + D.γ₀) := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hC hηγ
      _ ≤ min α₀ α₁ := hC2
  -- the finite sum
  have hK : (fun H : Form1 N (SequenceAverages.N0 D.S) => KCube D.Q OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ H) =
      fun H => ∑ τ ∈ (oldTerms_finite hnk OD).toFinset,
        (if hτ : τ.Mem OD ∧ TreatedByBox D.S OD τ ∧ τ.scale ≤ D.S.k ∧
            ∃ x : Site (SequenceAverages.N0 D.S), D.S.ef x ∈ box D.S n τ ∧
              zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) x ≠ 0 then
          termWeight β τ * boxInt D.Q (box D.S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) D.h
            (cubeAp D.S D.m D.k D.Θ H) (cubeFieldA D.S D.Θ D.ζ H)
        else 0) :=
    funext fun H => by rw [KCube_eq_sum D.Q hnk OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ H, hDζ]
  rw [hK]
  refine DifferentiableAt.fun_sum fun τ _ => ?_
  by_cases hc : τ.Mem OD ∧ TreatedByBox D.S OD τ ∧ τ.scale ≤ D.S.k ∧
      ∃ x : Site (SequenceAverages.N0 D.S), D.S.ef x ∈ box D.S n τ ∧
        zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) x ≠ 0
  · simp only [dif_pos hc]
    refine DifferentiableAt.const_mul ?_ _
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
      have hd := hH1 (D.relax (min_le_left c₀₁ c₀₂)) hj1 hjm hjlv hlvm' hZc hZ4 (cZ (.triple j X z) hjk) hXl hfar hα₀ hα₁
        (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) (T j) z ⟨(OD.Zs_sub j hzZ).1, hzX⟩ hC1₁
        (hC2' j hjm Cct₁ (le_max_left _ _) hCct₁.le)
      have hE : boxFn E (.triple j X z) hjk (cZ (.triple j X z) hjk) =
          nearTerm (cZ (.triple j X z) hjk) (T j).E X z := by
        show nearTerm (cZ (.triple j X z) hjk) (E j) X z = _
        rw [hET j]
      rw [hE]
      exact hd
    | pair j z =>
      obtain ⟨-, -, hzL, -⟩ := hτ
      have hfar := actSet_box_far D.S hjlv hlvk D.hM6 hzL
      have hd := hH2 (D.relax (min_le_right c₀₁ c₀₂)) hj1 hjm hjlv hlvm' hZc hZ4 (cZ (.pair j z) hjk) z hfar hα₀ hα₁
        (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) hC1₂
        (hC2' j hjm Cct₂ (le_max_right _ _) hCct₂.le)
      exact hd
  · simp only [dif_neg hc]
    exact differentiableAt_const _

open Classical in
/-- **`𝓗 ↦ 𝖪_□(P𝓗)` is analytic at a `𝔤^c`-valued field at the background** with the bounds `eq:cube-field` and room `δ`
in the smallness conditions of `lem:cube-terms` (`KCube_differentiable` at the data with the field `P𝓗'` and
`η + K_m‖P𝓗' − 𝓗₀‖`, `FieldBounds.of_near`, for `𝓗'` near `𝓗₀`; `analyticAt_of_eventually_differentiableAt`). -/
theorem KCube_analytic_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
      (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM), 10 * S.L ^ S.mM < S.L ^ S.mT →
      Q.βd ≤ Q.P.βb → 0 ≤ Q.βd → 6 ≤ S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)), (∀ μ x, U μ x ∈ G.carrier) →
    ∀ (αb C₁₇ : ℝ), 0 < αb → 0 ≤ C₁₇ →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1 →
    ∀ (m : ℕ) (hm : m + 1 ≤ S.k), 1 ≤ m → ∀ (k : Fin 4 → Fin (stepQ S m)) (hgood : IsGood S m k)
      (c : CubeChart Q m hm k) (g : CubeGauge Q m hm k αb αb (baseSite S m k)), BgCube Q U αb C₁₇ m hm k c g →
    ∀ (H₀ : Form1 N (SequenceAverages.N0 S)) (η δ : ℝ), 0 < η → 0 < δ → (∀ μ x, H₀ μ x ∈ G.lieC) →
      4 * (S.L ^ m + 2) < SequenceAverages.N0 S → FieldBounds S (cube4 S m k) m U Q.βd η H₀ →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k), 27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L →
    ∀ (OD : OldTermData S n) (hDm : m < n + 1)
      (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : ∀ j : ℕ, RegularTerms (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
      Cct * (η + δ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1 →
      Cct * (η + δ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ min α₀ α₁ →
      AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) =>
        KCube Q OD E β ⟨m, hDm⟩ ⟨k, hgood⟩ cZ
          (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0)
          (cubeTheta g (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0)
          (formProj hG H)) H₀ := by
  obtain ⟨cζ, hcζ, hZζ⟩ := seqZeta_cubeZetaHyp
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hKD⟩ := KCube_differentiable G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, fun S Q hSL hSame hϱ hM h10 hβd hβd0 hM6 U hUG αb C₁₇ hαb hC₁₇ hsm h16 m hm
    hm1 k hgood c g hB H₀ η δ hη hδ hH₀l hN4 hF n hn hR hΩ hL OD hDm E β cZ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET hC1
    hC2 => ?_⟩
  refine HoloOsgood.analyticAt_of_eventually_differentiableAt ?_
  -- the fields near `𝓗₀`
  set K := fbConst S m Q.βd with hKdef
  have hK0 : 0 ≤ K := fbConst_nonneg S m Q.βd
  have hP0 : formProj hG H₀ = H₀ := formProj_of_mem hG hH₀l
  have hcont : Continuous fun H : Form1 N (SequenceAverages.N0 S) => K * ‖formProj hG H - H₀‖ :=
    continuous_const.mul (continuous_norm.comp
      (((formProj hG).continuous.sub continuous_const : Continuous fun H : Form1 N (SequenceAverages.N0 S) =>
        formProj hG H - H₀)))
  have hopen := isOpen_lt hcont (continuous_const (y := δ))
  have hmem : H₀ ∈ {H : Form1 N (SequenceAverages.N0 S) | K * ‖formProj hG H - H₀‖ < δ} := by
    show K * ‖formProj hG H₀ - H₀‖ < δ
    rw [hP0, sub_self, norm_zero, mul_zero]; exact hδ
  filter_upwards [hopen.mem_nhds hmem] with H' hH'
  have hH' : K * ‖formProj hG H' - H₀‖ < δ := hH'
  set η' := η + K * ‖formProj hG H' - H₀‖ with hη'
  have hη'0 : 0 < η' := by have := mul_nonneg hK0 (norm_nonneg (formProj hG H' - H₀)); linarith
  have hFB : FieldBounds S (cube4 S m k) m U Q.βd η' (formProj hG H') := FieldBounds.of_near hUG hβd0 hF
  let D : CubeTermsData hG R₀ P₀ c₀ :=
    { S := S, Q := Q, hSL := hSL, hSame := hSame, hϱ := hϱ, hM := hM, hβd := hβd, h10 := h10, hM6 := hM6,
      m := m, hm := hm, hm1 := hm1, k := k, c := c, cζ := cζ,
      ζ := zetaSite (S := S) (n := n) (some ⟨⟨m, hDm⟩, ⟨k, hgood⟩⟩),
      hζ := hZζ S n (by omega) hM6 ⟨m, hDm⟩ ⟨k, hgood⟩,
      α₀' := αb, α₁' := αb, hα₀' := hαb.le, hα₁' := hαb.le, hsm := hsm, C₁₇ := C₁₇, g := g, hgw := hB.gw,
      hC₁₇ := hC₁₇, h16 := h16, hdec := hB.dec,
      U := restrictSupport S (fineSet S (cube0 S m k)) U,
      J := restrictForm S (cube0 S m k) (current (aC S) hG U), A' := 0, hq := hB.rep,
      hh1 := hB.h1, hh2 := hB.h2, hh3 := hB.h3, hland := hB.land, hgauge := hB.gauge,
      H := formProj hG H', η := η', hη := hη'0, hHl := formProj_mem hG H',
      hH := FieldBounds.cubePair (by omega) k hN4 hFB }
  have hηγ : D.η + D.γ₀ ≤ η + δ + C₁₇ * (S.L : ℝ) ^ S.mM * αb := by
    show η' + C₁₇ * (S.L : ℝ) ^ S.mM * αb ≤ _
    linarith
  have hd := hKD D hn hR hΩ hL OD hDm hgood rfl E β cZ hα₀ hα₁ hα₀a hα₁a T hET
    ((mul_le_mul_of_nonneg_left hηγ hCct.le).trans hC1) ((mul_le_mul_of_nonneg_left hηγ hCct.le).trans hC2)
  have hc := DifferentiableAt.comp (f := formProj hG) H' hd (formProj hG).differentiableAt
  exact hc

end RetainedSmallField
end CoreLean
