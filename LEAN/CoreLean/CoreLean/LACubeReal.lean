module

public import CoreLean.CubeAsm4
public import CoreLean.LACubeTerms

@[expose] public section

/-! # `eq:cube-box-real` for the data of a cube

BALABAN_CORE.tex, `lem:cube-terms`(ii): "If `𝐔` is a gauge field and `𝓗` has its values in `𝔤`, then for `t ∈ [0, 1]`
and real `τ` with `|τ| ⩽ 1` the gauge field `e^{ia₀(t + τζ_□)𝓗}𝐔` on the bonds of `Z` is small on `Z` in the gauge
`Θ`, and `𝖼^Z_𝖥 = ∫₀¹ ∂/∂τ F^Z(e^{ia₀(t + τζ_□)𝓗}𝐔|_Z)|_{τ=0} dt` (`eq:cube-box-real`)"; used in the proof of
`prop:localised-action`(i): "In `eq:box-division` the term of an index `□` […] is `w_τ𝖼^{Z_τ}_τ` in the gauge of `□`, by
`eq:cube-box-real`".

`cube_terms_box_real`: `cube_terms_ii` read through the data `D` of a cube (`CubeTermsData`), at a real representative
(`A'` with values in `𝔤`) and a real field `𝓗`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

/-- **`eq:cube-box-real` for the data of a cube, for a term** (see the module documentation). -/
theorem cube_terms_box_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct rB c' : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < rB ∧ 0 < c' ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
      (∀ b, D.A' b ∈ G.lie) → (∀ μ x, D.H μ x ∈ G.lie) →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ D.m) {m' : ℕ} (_ : j ≤ m') (_ : m' ≤ D.m)
      {Z : Set (Tor (ellT D.S.L D.S.mT))},
      IsCubeUnion D.S (gridSide D.S (D.S.L ^ D.S.mM) m') Z → Z ⊆ cube4 D.S D.m D.k →
    ∀ (cZ : ZoneChart D.S D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm))) {X : Set (Tor (ellT D.S.L D.S.mT))},
      IsLocDomain D.S j X → (∀ z ∈ X, ∀ w ∉ Z, gridSide D.S (D.S.L ^ D.S.mM) m' / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : RegularTerms (S := D.S) D.Q j α₀ α₁ E₀ κ), ∀ z ∈ D.S.TL j ∩ X,
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ rZ : ℝ, Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) < rZ → rZ ≤ rB → rZ ≤ c' * min α₀ α₁ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ τ : ℝ, |τ| ≤ 1 →
        SmallInGauge D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm)) rZ
          (expMul (aC D.S) (fun ν y => ((t + τ * D.ζ y : ℝ) : ℂ) • D.H ν y)
            (pairConfig D.S (cubeMkPair D.m D.k D.A' D.U D.J))) D.Θ
          (boxB D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm)) D.h
            ((t : ℂ) • cubeAp D.S D.m D.k D.Θ D.H + (τ : ℂ) • cubeFieldA D.S D.Θ D.ζ D.H))) ∧
      boxInt D.Q Z (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm cZ T.E X z) D.h
          (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) =
        ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm)) rZ
          (nearTerm cZ T.E X z) (expMul (aC D.S) (fun ν y => ((t + r * D.ζ y : ℝ) : ℂ) • D.H ν y)
            (pairConfig D.S (cubeMkPair D.m D.k D.A' D.U D.J)))) 0 := by
  obtain ⟨c₀, a, Cct, rB, c', hc₀, ha, hCct, hrB, hc', hII⟩ := cube_terms_ii G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, rB, c', hc₀, ha, hCct, hrB, hc', fun D hA'r hHr j hj1 hjn m' hjm hmn Z hZm hZ4 cZ X hXl hfarX
    α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz hC1 hC2 rZ hrZ1 hrZ2 hrZ3 => ?_⟩
  exact hII D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ D.hζ D.hα₀' D.hα₁' D.hsm
    D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq hA'r D.hh1 D.hh2 D.hgauge D.H D.η D.hη hHr D.hH hj1 hjn
    hjm hmn hZm hZ4 cZ hXl hfarX hα₀ hα₁ hα₀a hα₁a T z hz hC1 hC2 rZ hrZ1 hrZ2 hrZ3

/-- **`eq:cube-box-real` for the data of a cube, for an action term.** -/
theorem cube_terms_box_real_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct rB : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < rB ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
      (∀ b, D.A' b ∈ G.lie) → (∀ μ x, D.H μ x ∈ G.lie) →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ D.m) {m' : ℕ} (_ : j ≤ m') (_ : m' ≤ D.m)
      {Z : Set (Tor (ellT D.S.L D.S.mT))},
      IsCubeUnion D.S (gridSide D.S (D.S.L ^ D.S.mM) m') Z → Z ⊆ cube4 D.S D.m D.k →
    ∀ (cZ : ZoneChart D.S D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm))) (z : Site (SequenceAverages.N0 D.S)),
      (∀ p ∈ actSet D.S j z, ∀ w ∉ Z, gridSide D.S (D.S.L ^ D.S.mM) m' / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ rZ : ℝ, Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) < rZ → rZ ≤ rB →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ τ : ℝ, |τ| ≤ 1 →
        SmallInGauge D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm)) rZ
          (expMul (aC D.S) (fun ν y => ((t + τ * D.ζ y : ℝ) : ℂ) • D.H ν y)
            (pairConfig D.S (cubeMkPair D.m D.k D.A' D.U D.J))) D.Θ
          (boxB D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm)) D.h
            ((t : ℂ) • cubeAp D.S D.m D.k D.Θ D.H + (τ : ℂ) • cubeFieldA D.S D.Θ D.ζ D.H))) ∧
      boxInt D.Q Z (hjn.trans (Nat.le_of_succ_le D.hm)) (fun B => actionW (hBase D.S.L j z) (zoneE cZ (dataL hG _ B)))
          D.h (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) =
        ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF D.Q Z j (hjn.trans (Nat.le_of_succ_le D.hm)) rZ
          (fun B => actionW (hBase D.S.L j z) (zoneE cZ (dataL hG _ B)))
          (expMul (aC D.S) (fun ν y => ((t + r * D.ζ y : ℝ) : ℂ) • D.H ν y)
            (pairConfig D.S (cubeMkPair D.m D.k D.A' D.U D.J)))) 0 := by
  obtain ⟨c₀, a, Cct, rB, hc₀, ha, hCct, hrB, hII⟩ := cube_terms_ii_action G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, rB, hc₀, ha, hCct, hrB, fun D hA'r hHr j hj1 hjn m' hjm hmn Z hZm hZ4 cZ z hfar
    α₀ α₁ hα₀ hα₁ hα₀a hα₁a hC1 hC2 rZ hrZ1 hrZ2 => ?_⟩
  exact hII D.S D.Q D.hSL D.hSame D.hϱ D.hM D.hβd D.h10 D.hM6 D.m D.hm D.hm1 D.k D.c D.ζ D.hζ D.hα₀' D.hα₁' D.hsm
    D.C₁₇ D.g D.hgw D.hC₁₇ D.h16 D.hdec D.U D.J D.A' D.hq hA'r D.hh1 D.hh2 D.hgauge D.H D.η D.hη hHr D.hH hj1 hjn
    hjm hmn hZm hZ4 cZ z hfar hα₀ hα₁ hα₀a hα₁a hC1 hC2 rZ hrZ1 hrZ2

end RetainedSmallField
end CoreLean
