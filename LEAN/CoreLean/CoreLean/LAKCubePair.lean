import CoreLean.LAKCubeHolo
import CoreLean.LACubeHoloPair

/-! # `𝖪_□` is holomorphic in the field and in the form of the representative of the cube

`lem:cube-terms`(i) read through `𝖪_□` (`eq:cube-constituent`): `KCube_pair_differentiable` is `KCube_differentiable`
jointly in the field `𝓗` and the form `A'` of the representative `(e^{ia₀A'}U, 𝐉)` of the set of the cube, with the gauge
`(𝔥, Θ)` of the cube at that representative (`cube_terms_box_holo_pair`, `cube_terms_box_holo_action_pair` for the box
terms of the finite sum).
* `KCube_pair_differentiable`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`𝖪_□` is complex differentiable jointly in the field and in the form `A'` of the representative of the
cube** (see the module documentation). -/
theorem KCube_pair_differentiable (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
      DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 D.S) × (XBonds D.S (cube0 D.S D.m D.k) → Matrix (Fin N) (Fin N) ℂ) =>
        KCube D.Q OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ (D.g.h (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) (cubeTheta D.g (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) p.1) (D.H, D.A') := by
  classical
  obtain ⟨c₀₁, a₁, Cct₁, hc₀₁, ha₁, hCct₁, hH1⟩ := cube_terms_box_holo_pair G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, Cct₂, hc₀₂, ha₂, hCct₂, hH2⟩ := cube_terms_box_holo_action_pair G hG hGc hconn hN R₀ hL11 P₀ hP₀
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
  have hK : (fun p : Form1 N (SequenceAverages.N0 D.S) × (XBonds D.S (cube0 D.S D.m D.k) → Matrix (Fin N) (Fin N) ℂ) => KCube D.Q OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ (D.g.h (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) (cubeTheta D.g (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) p.1) =
      fun p => ∑ τ ∈ (oldTerms_finite hnk OD).toFinset,
        (if hτ : τ.Mem OD ∧ TreatedByBox D.S OD τ ∧ τ.scale ≤ D.S.k ∧
            ∃ x : Site (SequenceAverages.N0 D.S), D.S.ef x ∈ box D.S n τ ∧
              zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) x ≠ 0 then
          termWeight β τ * boxInt D.Q (box D.S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) (D.g.h (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2)
            (cubeAp D.S D.m D.k (cubeTheta D.g (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) p.1) (cubeFieldA D.S (cubeTheta D.g (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) D.ζ p.1)
        else 0) :=
    funext fun p => by rw [KCube_eq_sum D.Q hnk OD E β ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ (D.g.h (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) (cubeTheta D.g (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) p.1, hDζ]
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

end RetainedSmallField
end CoreLean
