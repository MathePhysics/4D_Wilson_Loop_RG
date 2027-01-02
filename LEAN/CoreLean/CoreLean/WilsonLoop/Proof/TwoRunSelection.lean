module

public import CoreLean.WilsonLoop.Core.LocalisationFamilies
public import CoreLean.WilsonLoop.Core.TwoRunAdmissibleCurvature
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.WilsonLoop.Core.ConjugateExpansions
import CoreLean.WilsonLoop.Core.ParameterTriple
import CoreLean.WilsonLoop.Core.TwoRunNumberChoice
import CoreLean.WilsonLoop.Core.TwoRunBlockNorms
import CoreLean.WilsonLoop.Core.TwoRunScalarBlockNorms
import CoreLean.WilsonLoop.Core.TwoRunSourceSplit
import CoreLean.WilsonLoop.Core.TwoRunCloseCoreSeries
import CoreLean.WilsonLoop.Core.TwoRunCloseParametrix
import CoreLean.WilsonLoop.Core.TwoRunCloseProducts
import CoreLean.WilsonLoop.Core.TwoRunDivergenceMismatch
import CoreLean.WilsonLoop.Core.TwoRunLiftComparison
import CoreLean.WilsonLoop.Core.TwoRunRealFamilies
import CoreLean.WilsonLoop.Core.TwoRunScalarCube
import CoreLean.WilsonLoop.Core.TwoRunLocalFactors
import CoreLean.WilsonLoop.Core.TwoRunTestedDefect
import CoreLean.WilsonLoop.Core.TwoRunWalkSetting

/-!
# The numbers and the walk families of a step of two runs

A step of two runs (`TwoRunStep`) consists of a geometry, the walk families of the operators with
parameters, and corresponding quadruples at which the families are close.  This file states that the
numbers and the families exist on the geometry of a step.

## Main definitions

* `ParameterFamilies.ExpandsOnWalkConfigs`: the families expand the operators of the Core.

## Main statements

* `exists_twoRunNumbers`: Supplement `def:two-run-step`, the choice of the numbers and of the
  families at prescribed bounds for the cube constant and the linearising radius.
* `exists_twoRunNumbers_isLinearising` chooses the bounds from the uniform remainder estimates
  of Core `lem:constraint-remainder` and from the threshold of the averages of run B.
* `exists_twoRunStep`: every quadruple over the geometry of a step, admissible at both exponents, is
  one of a step of two runs.

## Implementation notes

* **The order of the choices.**  Fix the cube threshold and the row constants after `L` and
  `G`. Choose `M_w = L^{m_w}` after these constants and `β`, then
  the constant `C'` of `B_s ≤ C' e^{16κ₁}` and the radius `a_w` of Core `thm:walks`, then `κ₁` and
  the numbers `ν` (including `a₃` after `B_s`), then the lower bound `L^{m₀}` of the block size
  `M = L^m`, then the geometry with a torus containing a cube of the side `M a_n`, then the walk
  families, and last the quadruples.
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
`L`, `G`, `β` and the prescribed row constants, and every nonnegative `κ₁`, there are numbers `ν`
and a lower bound `L^{m₀}` of the block size with the following property. Every geometry of a
step with `m₀ ≤ m`, on whose sequence the walks exist, has walk families for the two runs which
expand the operators of the Core. These families give the operators of a step at all corresponding
quadruples over the geometry which are admissible at both exponents.

For Supplement `lem:two-run-linearising`, prescribe the cube threshold `c` and the constants
`ε, C₂, C₃` before choosing the walk block size. The choice must give `ccube ≤ c`, `1 ≤ B_s`
and both bounds on `a₃` in `TwoRunNumbers.IsLinearisingFor`. This permits shrinking the cube
domains and taking a smaller radius than the one in Core `prop:linearising-pair`.

It needs the families of Core `prop:parameter-field` at the exponents `β` and `β₀` with common
numbers, their closeness, (T1)-(T3) at both exponents, and their real versions. -/
theorem exists_twoRunNumbers (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 28 ≤ L)
    (β : ℝ) (hβ : 0 < β) (hβ' : β < 1)
    (c ε C₂ C₃ : ℝ) (hc : 0 < c) (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    ∃ mw₀ : ℕ, ∀ mw ≥ mw₀, ∃ C' > 0, ∃ aw > 0, ∀ κ, 0 ≤ κ → ∃ ν : TwoRunNumbers,
      ν.IsChosenFor L mw β κ C' ∧ ν.IsLinearisingFor N c ε C₂ C₃ ∧
      ∃ m₀ : ℕ, ν.IsBlockExponent m₀ ∧
        ∀ Γ : TwoRunGeometry ν, m₀ ≤ Γ.m → Γ.A.IsWalkGeometry Γ.m Γ.n Γ.ΩD →
          ∃ F : TwoRunFamilies hG Γ,
            F.famA.ExpandsOnWalkConfigs aw ∧ F.famB.ExpandsOnWalkConfigs aw ∧
              ∀ q : TwoRunQuadruple G Γ, q.IsCrossAdmissible → F.IsStepAt q := by
  -- The cubes, the walks and the partition functions of the two runs are the same; the families are
  -- compared on `TwoRunWalkSetting` with the quantifiers of `UniformlyOnTwoRuns`. Used in the
  -- assembly of the families of the two runs.
  have _ := @Lattices.SeqDom.IsLocalShift.IsTorusStep.hWDir_eq
  have _ := @IsSameWalk.linked_iff
  have _ := @IsSameWalk.compose
  have _ := @IsSameWalk.dist_le
  have _ := @TwoRunGeometry.isTorusStep
  have _ := @UniformlyOnTwoRuns
  -- The splitting of a source in divergence form at an intermediate scale. Used for the terms of
  -- one cube on all sources (Supplement `lem:two-run-one-cube`(ii)), in the assembly (unit 32).
  have _ := @exists_split_source
  -- The mismatch of the divergences of the part above the scale (Supplement `eq:split-mismatch`).
  -- Used for the terms of one cube on all sources, in the assembly of the families.
  have _ := @exists_mismatch_le
  -- The calculus of close families (Supplement `lem:two-run-calculus`(i)) and the common numbers of
  -- uniform statements. Used in the assembly of the families of the two runs.
  have _ := @exists_close_prodK
  have _ := @AreCloseFamiliesAt.sumElim.{0, 0, 0, 0}
  have _ := @AreCloseFamiliesAt.rescale.{0, 0, 0, 0}
  have _ := @AreCloseFamiliesAt.neg.{0, 0, 0, 0}
  have _ := @UniformlyOnTwoRuns.and
  have _ := @UniformlyOnTwoRuns.mono
  have _ := @TwoRunWalkSetting.IsClose.mono.{0, 0, 0, 0}
  have _ := @Lattices.SeqDom.IsLocalShift.pointMap_apply
  -- The transposed lift against the averages, at a site and by duality, and the average of a
  -- commutator: for the local factors, the mismatch of the divergences and the vertex of two runs,
  -- which the assembly of the families uses.
  have _ := @exists_norm_formMap_sub_averages_le
  have _ := @exists_sum_scalarMap_sub_formMap_le
  have _ := @exists_norm_firstQ2_lie_sub_le
  -- From a defect paired with test functions to its supremum and its Hölder quotient, with the gain
  -- `θ^{γ_u}`. Used for the vertex (Supplement `lem:two-run-vertex`), in the assembly (unit 32).
  have _ := @norm_le_of_tested.{0}
  have _ := @norm_le_of_pair0_tested
  have _ := @rpow_le_rpow_vertexExp
  have _ := @norm_Ad_sub_le_rpow_vertexExp
  -- (T1)-(T3) for both runs at both exponents, with one constant, and the choice of the numbers:
  -- the radius `a₃` after `B_s`, the block exponent after all numbers, and the case of even `L`,
  -- which has no geometry. Used in the assembly (unit 32).
  have _ := @ParameterFamilies.exists_isTripleAt
  have _ := @TwoRunNumbers.exists_isBlockExponent
  have _ := @TwoRunNumbers.exists_linearising_radius
  have _ := @exists_twoRunNumbers_of_even
  -- The block norms of the fields: the interpolation between two exponents and the maps `Q₁`
  -- and `Q'₁`. Used for the Hölder quotients of the terms of one cube (Supplement
  -- `lem:two-run-one-cube`(e)), in the assembly (unit 32).
  have _ := @exists_fieldNorm_interpolation
  have _ := @exists_fieldMap_blockNorm_le
  -- The real versions of close families are close, and families with real terms have real operators
  -- at real parameters (Core `lem:real-walk-families`(ii)). Used for `closeH`, `closeG`, `opsRealA`
  -- and `opsRealB` of `TwoRunFamilies.IsStepAt`, in the assembly (unit 32).
  have _ := @TwoRunWalkSetting.IsClose.real_data
  have _ := @TwoRunWalkSetting.IsClose.real_source
  have _ := @ParameterFamilies.IsReal.isRealAt
  have _ := @exists_scalarMap_blockNorm_le
  -- The operators commute with the conjugation of quadruples. Used for the expansions of the real
  -- versions of the families at configurations which are not real (`ExpandsOnWalkConfigs`), in the
  -- assembly (unit 32).
  have _ := @exists_operatorsEquivariant
  -- The Neumann series of close families and the three families of the Core which contain one:
  -- those of `G`, of the operators with a second entry, and of the perturbed block inverse. Used
  -- in the assembly of the families.
  have _ := @exists_close_serK
  have _ := @exists_close_gwGK
  have _ := @exists_close_lwKP
  have _ := @exists_close_pbK
  -- The local factors of the walk families of the two runs are close: the averages, their
  -- transposes, the difference and the divergence with the cutoffs of a cube (Supplement
  -- `lem:two-run-one-cube`(b), (i)). Used in the assembly of the families of the two runs.
  have _ := @exists_close_localAverage
  have _ := @exists_close_localAverageStar
  have _ := @exists_close_localBlockAverage
  have _ := @exists_close_localBlockAverageStar
  have _ := @exists_close_localDifference
  have _ := @exists_close_localDivergence
  -- The real versions of the families expand `H`, `H₀` and `G̃` at every admissible quadruple whose
  -- configuration is as in Core `thm:walks`, since the three operators commute with the conjugation
  -- of quadruples. Used for `ExpandsOnWalkConfigs`, in the assembly (unit 32).
  have _ := @exists_expandOperatorsAt_real.{0, 0, 0}
  -- The scalar terms `a₀² h_□ G'_□ h_□` and `h_□ C_□ h_□` of one cube are close in the two runs
  -- (Supplement `lem:two-run-one-cube`(iii)). Used for the walk families `X_□`, `Z_□` of the two
  -- runs, in the assembly (unit 32).
  have _ := @exists_close_scalarCube
  have _ := @exists_close_blockCube
  -- The parametrix of the block inverse of close families (Supplement `lem:two-run-calculus`(ii)).
  -- Used for the block inverse in the assembly of the families.
  have _ := @exists_close_biPK
  sorry

/-- The families and numbers of Supplement `def:two-run-step` can be selected with the
cube and radius bounds for `lem:two-run-linearising` at a single choice of constants for
the remainder rows. The row estimates are uniform in both runs and precede the choice of
the walk block size. The cube constant is also small for the averages of run B
(`TwoRunNumbers.HasSmallCubes`), as the admissibility in `def:two-run-step`(ii) is used in
`lem:moved-average` and `lem:two-run-linearising`. The proof rests on `exists_twoRunNumbers`,
whose selection of the families at prescribed constants remains unproved. -/
theorem exists_twoRunNumbers_isLinearising (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 28 ≤ L)
    (β : ℝ) (hβ : 0 < β) (hβ' : β < 1) :
    ∃ mw₀ : ℕ, ∀ mw ≥ mw₀, ∃ C' > 0, ∃ aw > 0, ∀ κ, 0 ≤ κ → ∃ ν : TwoRunNumbers,
      ν.IsChosenFor L mw β κ C' ∧ ν.IsLinearising hG ∧ ν.HasSmallCubes G hGc ∧
      ∃ m₀ : ℕ, ν.IsBlockExponent m₀ ∧
        ∀ Γ : TwoRunGeometry ν, m₀ ≤ Γ.m → Γ.A.IsWalkGeometry Γ.m Γ.n Γ.ΩD →
          ∃ F : TwoRunFamilies hG Γ,
            F.famA.ExpandsOnWalkConfigs aw ∧ F.famB.ExpandsOnWalkConfigs aw ∧
              ∀ q : TwoRunQuadruple G Γ, q.IsCrossAdmissible → F.IsStepAt q := by
  obtain ⟨c, ε, C₂, C₃, C_Q, C_K, hc, hε, hC₂, hC₃, hCQ, hCK, hrows⟩ :=
    ParameterFamilies.exists_remainder_rows_of_isDefinedAt hG hGc hconn L (by omega)
  -- a cube constant below the threshold of the rows and that of the averages
  have hd : 0 < min (1 / (5120 * Real.sqrt N)) (averageThreshold G hGc L / 10) :=
    lt_min (by have := Real.sqrt_pos.2 (Nat.cast_pos (α := ℝ).2 (NeZero.pos N)); positivity)
      (div_pos (averageThreshold_pos G hGc L) (by norm_num))
  obtain ⟨mw₀, H⟩ :=
    exists_twoRunNumbers hG hGc hconn L hL β hβ hβ' _ ε C₂ C₃ (lt_min hc hd) hε hC₂ hC₃
  refine ⟨mw₀, fun mw hmw ↦ ?_⟩
  obtain ⟨C', hC', aw, haw, H⟩ := H mw hmw
  refine ⟨C', hC', aw, haw, fun κ hκ ↦ ?_⟩
  obtain ⟨ν, hν, hlin, hsteps⟩ := H κ hκ
  obtain ⟨hcc, hcd⟩ := le_min_iff.1 hlin.ccube_le
  refine ⟨ν, hν, ⟨c, ε, C₂, C₃, C_Q, C_K, hε, hC₂, hC₃, hCQ, hCK, ?_, ?_⟩, ?_, hsteps⟩
  · rw [hν.L_eq]
    exact hrows
  · exact { hlin with ccube_mem := ⟨hlin.ccube_mem.1, hcc⟩ }
  · rw [TwoRunNumbers.HasSmallCubes, hν.L_eq]
    exact ⟨hlin.ccube_mem.1, hcd⟩

/-- **Corresponding quadruples over the geometry of a step, admissible at both exponents, are those
of a step of two runs** (Supplement `def:two-run-step`), for the numbers and the block sizes of
`exists_twoRunNumbers`, retaining the same bounds for `lem:two-run-linearising`. -/
theorem exists_twoRunStep (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 28 ≤ L)
    (β : ℝ) (hβ : 0 < β) (hβ' : β < 1)
    (c ε C₂ C₃ : ℝ) (hc : 0 < c) (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    ∃ mw₀ : ℕ, ∀ mw ≥ mw₀, ∃ C' > 0, ∀ κ, 0 ≤ κ → ∃ ν : TwoRunNumbers,
      ν.IsChosenFor L mw β κ C' ∧ ν.IsLinearisingFor N c ε C₂ C₃ ∧
      ∃ m₀ : ℕ, ν.IsBlockExponent m₀ ∧
        ∀ D : TwoRunData G ν, m₀ ≤ D.m → D.A.IsWalkGeometry D.m D.n D.ΩD →
          D.toTwoRunQuadruple.IsCrossAdmissible → ∃ T : TwoRunStep hG ν, T.toTwoRunData = D := by
  obtain ⟨mw₀, H⟩ :=
    exists_twoRunNumbers hG hGc hconn L hL β hβ hβ' c ε C₂ C₃ hc hε hC₂ hC₃
  refine ⟨mw₀, fun mw hmw ↦ ?_⟩
  obtain ⟨C', hC', aw, -, H⟩ := H mw hmw
  refine ⟨C', hC', fun κ hκ ↦ ?_⟩
  obtain ⟨ν, hν, hlin, m₀, hm₀, H⟩ := H κ hκ
  refine ⟨ν, hν, hlin, m₀, hm₀, fun D hm hD hq ↦ ?_⟩
  obtain ⟨F, -, -, hF⟩ := H D.toTwoRunGeometry hm hD
  exact ⟨F.toStep D.toTwoRunQuadruple (hF _ hq), rfl⟩

end TwoRunStep

end CoreLean.WilsonLoop
