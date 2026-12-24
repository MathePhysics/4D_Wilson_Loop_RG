module

public import CoreLean.LACubeTerms

@[expose] public section

/-! # The box terms of a cube are complex differentiable in the field

`lem:cube-terms`(i): "`𝖼^Z_𝖥` is defined, it is a holomorphic function of `𝓗` and of the form `A'` of the representative at
a fixed real part". `cube_terms_box_holo` (`cube_terms_box_holo_action` for an action term) reads the holomorphy of
`cube_terms_i` (`cube_terms_i_action`) through the data of a cube (`CubeTermsData`), at the form `A'` of the data: the
box term is complex differentiable in `𝓗` at the field of the data.
* `cube_terms_box_holo`, `cube_terms_box_holo_action`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

/-- **The box term of a term `(j, X, z)` is complex differentiable in the field** (see the module documentation). -/
theorem cube_terms_box_holo (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ D.m) {m' : ℕ} (_ : j ≤ m') (_ : m' ≤ D.m)
      {Z : Set (Tor (ellT D.S.L D.S.mT))},
      IsCubeUnion D.S (gridSide D.S (D.S.L ^ D.S.mM) m') Z → Z ⊆ cube4 D.S D.m D.k →
    ∀ (cZ : ZoneChart D.S D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm))) {X : Set (Tor (ellT D.S.L D.S.mT))},
      IsLocDomain D.S j X → (∀ z ∈ X, ∀ w ∉ Z, gridSide D.S (D.S.L ^ D.S.mM) m' / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : RegularTerms (S := D.S) D.Q j α₀ α₁ E₀ κ), ∀ z ∈ D.S.TL j ∩ X,
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
      DifferentiableAt ℂ (fun H : Form1 N (SequenceAverages.N0 D.S) =>
        boxInt D.Q Z (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm cZ T.E X z) D.h
          (cubeAp D.S D.m D.k D.Θ H) (cubeFieldA D.S D.Θ D.ζ H)) D.H ∧
      -- the data along the segment lie in a polydisc on which the box functions of all terms are holomorphic
      ∃ r : ℝ, 0 < r ∧
        (∀ T' : RegularTerms (S := D.S) D.Q j α₀ α₁ E₀ κ, ∀ B, ‖B‖ < r → AnalyticAt ℂ (nearTerm cZ T'.E X z) B ∧
          ‖nearTerm cZ T'.E X z B‖ ≤ E₀ * Real.exp (-κ * linearSize D.S j X)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 D.S) × Form1 N (SequenceAverages.N0 D.S) => boxB D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm)) p.1 p.2)
            (D.h, (t : ℂ) • cubeAp D.S D.m D.k D.Θ D.H) ∧
          ‖projL hG (boxB D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm)) D.h ((t : ℂ) • cubeAp D.S D.m D.k D.Θ D.H))‖ < r := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hCT⟩ := cube_terms_i G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, fun D j hj1 hjn m' hjm hmn Z hZm hZ4 cZ X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a
    hα₁a T z hz hC1 hC2 => ?_⟩
  have hd := (hCT D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ D.hζ D.hα₀' D.hα₁'
    D.hsm D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 D.hgauge D.H D.η D.hη D.hHl D.hH hj1 hjn
    hjm hmn hZm hZ4 cZ hXl hfarX hα₀ hα₁ hα₀a hα₁a T z hz hC1 hC2).2.2
  have hl : DifferentiableAt ℂ (fun H : Form1 N (SequenceAverages.N0 D.S) => (H, D.A')) D.H :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  refine ⟨?_, hd.2⟩
  exact hd.1.comp D.H hl

/-- **The box term of an action term is complex differentiable in the field** (see the module documentation). -/
theorem cube_terms_box_holo_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ D.m) {m' : ℕ} (_ : j ≤ m') (_ : m' ≤ D.m)
      {Z : Set (Tor (ellT D.S.L D.S.mT))},
      IsCubeUnion D.S (gridSide D.S (D.S.L ^ D.S.mM) m') Z → Z ⊆ cube4 D.S D.m D.k →
    ∀ (cZ : ZoneChart D.S D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm))) (z : Site (SequenceAverages.N0 D.S)),
      (∀ p ∈ actSet D.S j z, ∀ w ∉ Z, gridSide D.S (D.S.L ^ D.S.mM) m' / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
      DifferentiableAt ℂ (fun H : Form1 N (SequenceAverages.N0 D.S) =>
        boxInt D.Q Z (hjn.trans (Nat.le_of_succ_le D.hm))
          (fun B => actionW (hBase D.S.L j z) (zoneE cZ (dataL hG _ B))) D.h
          (cubeAp D.S D.m D.k D.Θ H) (cubeFieldA D.S D.Θ D.ζ H)) D.H ∧
      -- the data along the segment lie in a polydisc on which the box function is holomorphic
      ∃ r : ℝ, 0 < r ∧
        (∀ B, ‖B‖ < r → AnalyticAt ℂ (fun B => actionW (hBase D.S.L j z) (zoneE cZ (dataL hG _ B))) B) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 D.S) × Form1 N (SequenceAverages.N0 D.S) => boxB D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm)) p.1 p.2)
            (D.h, (t : ℂ) • cubeAp D.S D.m D.k D.Θ D.H) ∧
          ‖projL hG (boxB D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm)) D.h ((t : ℂ) • cubeAp D.S D.m D.k D.Θ D.H))‖ < r := by
  obtain ⟨c₀, a, c₁₅, Cct, hc₀, ha, hc₁₅, hCct, hCT⟩ := cube_terms_i_action G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, fun D j hj1 hjn m' hjm hmn Z hZm hZ4 cZ z hfar α₀ α₁ hα₀ hα₁
    hα₀a hα₁a hC1 hC2 => ?_⟩
  have hd := (hCT D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ D.hζ D.hα₀' D.hα₁'
    D.hsm D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 D.hgauge D.H D.η D.hη D.hHl D.hH hj1 hjn
    hjm hmn hZm hZ4 cZ z hfar hα₀ hα₁ hα₀a hα₁a hC1 hC2).2.2
  have hl : DifferentiableAt ℂ (fun H : Form1 N (SequenceAverages.N0 D.S) => (H, D.A')) D.H :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  refine ⟨?_, hd.2⟩
  exact hd.1.comp D.H hl

/-- **The projection of the `1`-forms onto the `𝔤^c`-valued forms**, at every bond. -/
def formProj {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] : Form1 N n →L[ℂ] Form1 N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A μ x => ((lieCProj hG (A μ x) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)
      map_add' := fun A B => funext fun μ => funext fun x => by simp [map_add]
      map_smul' := fun c A => funext fun μ => funext fun x => by simp [map_smul] }

lemma formProj_apply {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (A : Form1 N n) (μ : Fin 4)
    (x : Site n) : formProj hG A μ x = ((lieCProj hG (A μ x) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) := rfl

lemma formProj_mem {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    formProj hG A μ x ∈ G.lieC := by
  rw [formProj_apply]; exact (lieCProj hG (A μ x)).2

lemma formProj_of_mem {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) : formProj hG A = A :=
  funext fun μ => funext fun x => by rw [formProj_apply]; exact lieCProj_coe hG (hA μ x)

end RetainedSmallField
end CoreLean
