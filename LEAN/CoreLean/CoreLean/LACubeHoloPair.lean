module

public import CoreLean.LACubeTerms

@[expose] public section

/-! # The box terms of a cube are holomorphic in the field and in the form of the representative

`lem:cube-terms`(i): "`𝖼^Z_𝖥` is defined, it is a holomorphic function of `𝓗` and of the form `A'` of the representative at
a fixed real part". `cube_terms_box_holo_pair` and `cube_terms_box_holo_action_pair` are `cube_terms_box_holo` and
`cube_terms_box_holo_action` with the joint statement of `cube_terms_i` (`cube_terms_i_action`): the box term, with the
gauge `(𝔥, Θ)` of the cube at the pair `(e^{ia₀A'}U, 𝐉)`, is complex differentiable jointly in `(𝓗, A')` at the data.
* `cube_terms_box_holo_pair`, `cube_terms_box_holo_action_pair`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

/-- **The box term of a term `(j, X, z)` is complex differentiable jointly in the field and the form `A'` of the representative** (see the
module documentation). -/
theorem cube_terms_box_holo_pair (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
      DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 D.S) × (XBonds D.S (cube0 D.S D.m D.k) → Matrix (Fin N) (Fin N) ℂ) =>
        boxInt D.Q Z (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm cZ T.E X z)
          (D.g.h (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2)
          (cubeAp D.S D.m D.k (cubeTheta D.g (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) p.1)
          (cubeFieldA D.S (cubeTheta D.g (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) D.ζ p.1)) (D.H, D.A') := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hCT⟩ := cube_terms_i G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, fun D j hj1 hjn m' hjm hmn Z hZm hZ4 cZ X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a
    hα₁a T z hz hC1 hC2 => ?_⟩
  have hd := (hCT D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ D.hζ D.hα₀' D.hα₁'
    D.hsm D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 D.hgauge D.H D.η D.hη D.hHl D.hH hj1 hjn
    hjm hmn hZm hZ4 cZ hXl hfarX hα₀ hα₁ hα₀a hα₁a T z hz hC1 hC2).2.2.1
  exact hd

/-- **The box term of an action term is complex differentiable jointly in the field and the form `A'` of the representative** (see the
module documentation). -/
theorem cube_terms_box_holo_action_pair (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
      DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 D.S) × (XBonds D.S (cube0 D.S D.m D.k) → Matrix (Fin N) (Fin N) ℂ) =>
        boxInt D.Q Z (hjn.trans (Nat.le_of_succ_le D.hm))
          (fun B => actionW (hBase D.S.L j z) (zoneE cZ (dataL hG _ B)))
          (D.g.h (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2)
          (cubeAp D.S D.m D.k (cubeTheta D.g (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) p.1)
          (cubeFieldA D.S (cubeTheta D.g (cubeMkPair D.m D.k p.2 D.U D.J) D.U p.2) D.ζ p.1)) (D.H, D.A') := by
  obtain ⟨c₀, a, c₁₅, Cct, hc₀, ha, hc₁₅, hCct, hCT⟩ := cube_terms_i_action G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, fun D j hj1 hjn m' hjm hmn Z hZm hZ4 cZ z hfar α₀ α₁ hα₀ hα₁
    hα₀a hα₁a hC1 hC2 => ?_⟩
  have hd := (hCT D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ D.hζ D.hα₀' D.hα₁'
    D.hsm D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq D.hh1 D.hh2 D.hgauge D.H D.η D.hη D.hHl D.hH hj1 hjn
    hjm hmn hZm hZ4 cZ z hfar hα₀ hα₁ hα₀a hα₁a hC1 hC2).2.2.1
  exact hd

end RetainedSmallField
end CoreLean
