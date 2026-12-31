module

public import CoreLean.WilsonLoop.Core.LocalisationFamilies
public import CoreLean.WilsonLoop.Core.TwoRunStep

/-!
# The numbers and the walk families of a step of two runs

A step of two runs (`TwoRunStep`) consists of a geometry, the walk families of the operators with
parameters, and corresponding quadruples at which the families are close.  This file states that the
numbers and the families exist on the geometry of a step.

## Main definitions

* `ParameterFamilies.ExpandsOnWalkConfigs`: the families expand the operators of the Core.

## Main statements

* `exists_twoRunNumbers`: Supplement `def:two-run-step`, the choice of the numbers and of the
  families.
* `exists_twoRunStep`: every quadruple over the geometry of a step, admissible at both exponents, is
  one of a step of two runs.

## Implementation notes

* **The order of the choices** is that of the sources: `M_w = L^{m_w}` after `L`, `G` and `β`, then
  the constant `C'` of `B_s ≤ C' e^{16κ₁}` and the radius `a_w` of Core `thm:walks`, then `κ₁` and
  the numbers `ν`, then the lower bound `L^{m₀}` of the block size `M = L^m`, then the geometry,
  with a torus which contains a cube of the side `M a_n`, then the walk families, and last the
  quadruples.
* **The conditions on the geometry** are `m₀ ≤ m` and `SeqDom.IsWalkGeometry` for run A.  The
  latter holds for the sequence of the walks of a step of the Core (`IsWalkStep.isWalkGeometry`),
  and for run B with run A (`SeqDom.IsWalkGeometry.fine`).  A geometry in which a cube of the
  parameters does not fit in the torus, or whose Dirichlet domain is not the torus, has no walk
  families.
* **What is assumed of the quadruples.**  `TwoRunQuadruple` has the entries `(K, ψ, p)` of both runs
  with values in `𝔤` at all sites, and `p` with its extension by zero.  The source gives the
  quadruple in `Y(σ)` and the representative of `p`.  That each local quadruple has such a
  representative, admissible and with the same bound, is not proved here.
* **The exponents.**  The source has both quadruples admissible at both exponents.  A step
  (`TwoRunStep`) asks the exponents of its families only, and the choice of the families asks the
  other two cases as well (`TwoRunQuadruple.IsCrossAdmissible`).

## References

* Supplement `def:two-run-step`, `prop:two-run-families-second`, `lem:two-run-parameter-operators`.
* Core `def:block-size`, `def:parameter-operators`, `prop:parameter-field`,
  `lem:real-walk-families`, `thm:walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **The families expand the operators `H`, `H₀` and `G̃` of the Core** (Core
`prop:parameter-field`(i)) at every quadruple which is admissible on all cubes of the Dirichlet
domain and whose configuration is one of Core `thm:walks` with the radius `a_w`.  At the parameters
`(1, …, 1)` the operators with parameters are then those of the Core. -/
def ParameterFamilies.ExpandsOnWalkConfigs {T : SeqDom} {m n : ℕ} {κ : ℝ}
    (E : ParameterFamilies T hG m n κ) (aw : ℝ) : Prop :=
  ∀ Φ : Quad T N, WalkFamilies.Admissible E.hD E.RW
      (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) Set.univ Φ →
    WalkConfig G T E.ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
    E.ExpandsAt Φ

namespace TwoRunStep

/-- **The numbers and the walk families of a step of two runs** (Supplement `def:two-run-step`,
`prop:two-run-families-second`, `lem:two-run-parameter-operators`; Core `def:block-size`,
`prop:parameter-field`).  For every block size `M_w` of the walks above a bound which depends on
`L`, `G` and `β`, and every `κ₁`, there are numbers `ν` and a lower bound `L^{m₀}` of the block size
with the following property.  Every geometry of a step with `m₀ ≤ m`, on whose sequence the walks
exist, has walk families for the two runs which expand the operators of the Core.  These families
give the operators of a step at all corresponding quadruples over the geometry which are admissible
at both exponents.

It needs the families of Core `prop:parameter-field` at the exponents `β` and `β₀` with common
numbers, their closeness, (T1)-(T3) at both exponents, and their real versions. -/
theorem exists_twoRunNumbers (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 28 ≤ L)
    (β : ℝ) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ mw₀ : ℕ, ∀ mw ≥ mw₀, ∃ C' > 0, ∃ aw > 0, ∀ κ, 0 ≤ κ → ∃ ν : TwoRunNumbers,
      ν.IsChosenFor L mw β κ C' ∧ ∃ m₀ : ℕ, ν.IsBlockExponent m₀ ∧
        ∀ Γ : TwoRunGeometry ν, m₀ ≤ Γ.m → Γ.A.IsWalkGeometry Γ.m Γ.n Γ.ΩD →
          ∃ F : TwoRunFamilies hG Γ,
            F.famA.ExpandsOnWalkConfigs aw ∧ F.famB.ExpandsOnWalkConfigs aw ∧
              ∀ q : TwoRunQuadruple G Γ, q.IsCrossAdmissible → F.IsStepAt q := by
  sorry

/-- **Corresponding quadruples over the geometry of a step, admissible at both exponents, are those
of a step of two runs** (Supplement `def:two-run-step`), for the numbers and the block sizes of
`exists_twoRunNumbers`. -/
theorem exists_twoRunStep (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 28 ≤ L)
    (β : ℝ) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ mw₀ : ℕ, ∀ mw ≥ mw₀, ∃ C' > 0, ∀ κ, 0 ≤ κ → ∃ ν : TwoRunNumbers,
      ν.IsChosenFor L mw β κ C' ∧ ∃ m₀ : ℕ, ν.IsBlockExponent m₀ ∧
        ∀ D : TwoRunData G ν, m₀ ≤ D.m → D.A.IsWalkGeometry D.m D.n D.ΩD →
          D.toTwoRunQuadruple.IsCrossAdmissible → ∃ T : TwoRunStep hG ν, T.toTwoRunData = D := by
  obtain ⟨mw₀, H⟩ := exists_twoRunNumbers hG hGc hconn L hL β hβ hβ'
  refine ⟨mw₀, fun mw hmw ↦ ?_⟩
  obtain ⟨C', hC', aw, -, H⟩ := H mw hmw
  refine ⟨C', hC', fun κ hκ ↦ ?_⟩
  obtain ⟨ν, hν, m₀, hm₀, H⟩ := H κ hκ
  refine ⟨ν, hν, m₀, hm₀, fun D hm hD hq ↦ ?_⟩
  obtain ⟨F, -, -, hF⟩ := H D.toTwoRunGeometry hm hD
  exact ⟨F.toStep D.toTwoRunQuadruple (hF _ hq), rfl⟩

end TwoRunStep

end CoreLean.WilsonLoop
