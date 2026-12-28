module

public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Proof.CellSmooth
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.RunDensities

/-!
# The values of the regular sums of the densities of a construction — Core `eq:theorem-two`

Core `thm:inductive`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`, proved in
`sec:regular-values`; [WL] `thm:densities`(iii), `eq:balaban-theorem-two`) bounds the sums of the
first family of regular terms of the densities, less the counterterm, by the numbers of the points
of the layers (`Core/RegularValues.lean`).  This file states it for the densities of the histories
of a construction of [WL], from the property that they are densities
(`ParameterConstants.TubeSetting.IsHistoryDensities`).

## Main definitions

* `ZeroCouplingSetting.WLConstruction.HasRegularValues`: the bound for all densities of the
  histories of a construction, with given numbers of the spaces of pairs.

## Main statements

* `exists_eventually_hasRegularValues`: **Core `eq:theorem-two`** for the constructions with given
  constants, with a number `E₁(β')` uniform in the torus.  Not proved.

## Implementation notes

* **The numbers of the spaces of pairs.**  The regular terms are holomorphic on the spaces
  `𝔘^c_j`, which read the constants of the derived configurations, `β_d`, `B_r` and `M_c`.  They
  are constants of the construction in the Core, so `E₁` may depend on them, and they are fixed
  before it (`PairSpaceParams.HasNumbers`).  The property `WLConstruction.HasDensities` gives the
  spaces for each tube setting separately, without a relation between their numbers and without
  `DerivedConstants.Good`; so the bound with a uniform `E₁` applies to the densities of
  `HasDensities` only once these numbers are fixed there (ledger #89).

## References

* Core `thm:inductive`(iii), `eq:theorem-two`, `sec:regular-values`; [WL] `thm:densities`(iii),
  `eq:balaban-theorem-two`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField

variable {N : ℕ}

/-- **The densities of the histories of a construction have the bound `eq:theorem-two`** (Core
`thm:inductive`(iii); [WL] `eq:balaban-theorem-two`), with the constants `K`, the numbers `P₀`,
`β_d`, `B_r`, `M_c = L^{mc}` of the spaces of pairs and the function `E₁`: on every tube setting on
a torus which admits the steps, for all spaces of the Core with these numbers, every history of the
tube and all shared data with which its densities `ϱ_n`, `n ≤ k`, are densities, with the reference
length of half the side (`TubeSetting.IsHistoryDensities`), every term of every `ϱ_n` has the bound
(`CoreTerm.HasRegularValues`) with the number `E₁(β')` for every exponent `β' ∈ (0, β_d]`. -/
def ZeroCouplingSetting.WLConstruction.HasRegularValues {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
    (w : P.WLConstruction T) (K : DensityConstructionConstants) {hG : G.LieInput}
    (P₀ : DerivedConstants hG L) (βd Br : ℝ) (mc : ℕ) (E₁ : ℝ → ℝ) : Prop :=
  ∀ S : w.PC.TubeSetting, S.Admits → ∀ (Pp : PairSpaceParams N S.cubeSystem G)
    (derived : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) → PairSets N (S.cubeSystem.pi j hj))
    (families : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) → (X : Finset (S.cubeSystem.pi j hj).Idx) →
      Set (PolydiscFamily (PairOn N ((S.cubeSystem.pi j hj).unionSites X))))
    (relicFamilies : (m : ℕ) → (Y : Finset (Site S.cubeSystem.size)) →
      Set (PolydiscFamily (PairOn N Y × (Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
        (Fin m → Form1 N S.cubeSystem.size)))),
    Pp.HasNumbers P₀ βd Br mc →
    ∀ (β₁ βc : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
    ∀ D : DensityCouplings N S.cubeSystem,
      S.IsHistoryDensities (w.runFamily.runData S)
        (DensitySpaces.core Pp S.ref derived families relicFamilies) K.refCoeff
        (S.cubeSystem.size / 2) β₁ βc x D →
      ∀ n (hn : n ≤ S.k) i, ∀ β' ∈ Set.Ioc 0 βd,
        ((S.historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn).term i).HasRegularValues
          (w.runFamily.runData S).c D (E₁ β') β'

/-- **Core `eq:theorem-two`: the values of the regular sums** (Core `thm:inductive`(iii) for the
first family, `sec:regular-values`; [WL] `thm:densities`(iii), `eq:balaban-theorem-two`).  For a
simple group there is a threshold of the constants such that for all constants with the conditions
of [WL] beyond it and all numbers of the spaces of pairs, with the block size `M_c = L^{eMc}` of the
construction, with good constants of the derived configurations (upstream's `DerivedConstants.Good`)
and `β_d ≤ β_b` for the exponent `β_b` of `thm:background-field` (the Core has `β_b = ½(1 + β_d)`),
there is a function `E₁ ≥ 0` of the exponent `β'` such that for all small `γ` the densities of the
histories of every construction with these constants have the bound
`ZeroCouplingSetting.WLConstruction.HasRegularValues`.  The numbers `E₁(β')` depend on the constants
and on `β'` only, not on `γ`, the torus, the tube, the history, the order or the term.  Not proved.

*The proof of the Core.*  The background of a term is regular in the layers with small constants
(`prop:history-regular`(ii)), so in a cube of the scale of a layer `i > j` it is, in a gauge, the
exponential of a small field with a Hölder bound of its gradient (`thm:minimiser`(iv)).  In the
unit `a_j` this field is small like `L^{−(i−j)}`, and the terms of the small domains, which are
holomorphic on the spaces `𝔘^c_j`, have at it the second-order expansion of `lem:cell-smooth`,
whose quadratic part is cancelled by the counterterm `β_j A` (`lem:cell-energy`; `β_j` is a
coefficient of the family with the reference length `ℓ_r`).  The remainder is
`O(L^{−(4+β')(i−j)})` for each of the `L^{4(i−j)}` points of `T^{(j)}` in a cell of the layer `i`.
The large domains are exponentially small in `L^{i−j}`.

*What it uses of the hypotheses.*  Of the property that the densities are densities: that the first
family is one of regular terms, its coefficients, and that the backgrounds are minimal; the
regularity of the data comes from the run (`WLConstruction.hasPlaquetteHistories`).  The step
`lem:cell-energy` needs also the covariance of the sum of the family under the isometries of
`T^{(j)}` (`def:regular-terms`(iv)), which `IsRegular` does not contain (ledger #85).  At the
minimal configurations of the torus it is to come from `Density.IsStepFamilies.torusTotal_eq` and
the covariance of the step functional, which is proved for the functionals of order zero
(`levelFunction_comp_latticeSymm`) and not yet for `torusLevelFunctional`. -/
theorem exists_eventually_hasRegularValues (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) [NeZero L] :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∃ E₁ : ℝ → ℝ, (∀ β', 0 ≤ E₁ β') ∧
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (·.HasRegularValues K P₀ βd Br eMc E₁) := by
  -- Core `lem:cell-smooth` uses `lem:cell-energy` with covariance from the step.
  have _ := @exists_norm_nearCellSum_le
  have _ := @Density.IsStepFamilies.isCovariantFamily
  -- Core `def:smooth-pair`: the background in the gauge of a cell is smooth
  have _ := @isSmoothPair_ofCurrent
  sorry

end WilsonLoop

end CoreLean
