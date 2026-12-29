module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.CellMoments
public import CoreLean.WilsonLoop.Core.FamilyNearBounds
public import CoreLean.WilsonLoop.Core.PairSettingNumbers
public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial
public import CoreLean.WilsonLoop.Core.PartialCovariance
public import CoreLean.WilsonLoop.Core.PartialPolarisation
public import CoreLean.WilsonLoop.Core.PartialTotal
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Core.TwoPointMoments
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientBound
public import CoreLean.WilsonLoop.Proof.FamilyTotalSetting

/-!
# The energy of an affine field in a cell is exponentially small — Core `lem:cell-energy`

Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:regular-values`): for a
family `𝐄` of regular terms of the scale `j` and a coefficient `β_j` of it with a reference length
`ℓ_r`, the second-order part `𝔈_□(F̂)` of the sum of a cell `□` of `π_j`, less the counterterm, at
the affine field `L^{F̂}` of constant curvature is at most

`C_e E₀ (M⁸ N⁸ e^{−δ_e N} + M¹⁰ e^{−δ_e N_r}) a_j⁴ |F̂|²`,

`N = ℓ_𝕋/a_j`, `N_r = ℓ_r/a_j`.  This is the statement by which the counterterm cancels the terms of
the second order in the proof of `eq:theorem-two` (`Proof/RegularValues.lean`).

## Main definitions

* `DensityConstants.IsCovariantFamily`: the total of a family at the minimal configurations of the
  torus is invariant under the isometries of `T^{(j)}`, the clause (iv) of Core `def:regular-terms`.

## Main statements

* `exists_norm_cellEnergy_le`: **Core `lem:cell-energy`**.  Not proved.
* `Density.IsStepFamilies.isCovariantFamily`: the first family of a step has the covariance if the
  step functional has it.

## Implementation notes

* **The covariance is needed.**  `RegularFamily.IsRegular` does not contain the clause (iv) of
  `def:regular-terms` (ledger #85), and without the reflections the lemma is false: a density
  `∑ tr F_{μν} F_{μκ}`, `ν ≠ κ`, is invariant under the gauge transformations, the translations and
  the permutations of the coordinates, but is not a multiple of the action.  The clause enters only
  through the coefficients `Π(b, b')` of `prop:polarisation`(ii), (iv), so it is asked of the total
  at the minimal configurations near the trivial one.
* **The radii and the bound.**  The numbers of the family are any `α₀, α₁ > 0`, `κ` beyond the
  threshold of `prop:polarisation` and `E₀`, not only those of the first family: the Core applies
  the lemma also to the second family with its own bound and coefficient.
* **What the constants depend on**: the group, `L`, the numbers of the spaces of pairs, the block
  size `M`, `α₀`, `α₁`, `κ` and the number `K₉` of the coefficients with a reference length; not on
  the torus, the scale, the family, `E₀`, `β_j` or `ℓ_r`.  They do not depend on the numbers of
  `thm:minimiser` in `c` either: these enter through the germ of the minimal configurations at the
  trivial data only, which is the same for all of them (`eventuallyEq_torusMovedMinimiser`,
  `DensityConstants.eventuallyEq_familyTotal`).
* **The derivative is that of the terms.**  A family is constrained on the spaces of pairs only,
  and `𝔈_□` is a derivative along a line of pairs.  The line stays in the spaces near `s = 0`, for
  every set of sites (`eventually_ofCurrent_expMul_mem_pairSpace`), where the terms are holomorphic
  (`RegularFamily.IsRegular.analyticAt_cellSum_expMul`), so no free value of a term is read.  The
  same holds for the minimal configurations near the trivial data
  (`eventually_ofCurrent_zoneE_mem_pairSpace`).
* **The step "The kernel of the cell"** uses the polarisation of a part of the terms
  (`Core/PartialPolarisation.lean`).  The Core takes the kernel of all the domains with a base point
  in the cell and says that it is invariant under the permutations of the coordinates about the
  centre.  Clause (v) of `def:regular-terms`, which this needs, holds for the domains in less than
  half the torus only.  So the part to take is that of the domains in `Q'_c`, the sites within
  `¼ ℓ_𝕋 - a₀` of `c`: `Q'_c` is invariant, and its domains lie in less than half the torus
  (`Scales.fitsHalfTorus_siteBox`), which those of the Core's `Q_c` of the statement need not (its
  closed cells fill a cube of the side `½ ℓ_𝕋`); the domains of `Q_c` not in `Q'_c` leave `Q'_c` and
  are large (`CubeSystem.le_linearSize_of_mem_outerDomains`), so they join the error.  The kernel
  has the property (Perm) without an error (`RegularFamily.IsRegular.isCellKernel_partialKernel`).
  The other domains then enter in the sum over the translations of the grid, where the Core has
  their error anyway.  That
  sum bounds the second moments of the kernel by those of the polarisation of the family
  (`RegularFamily.IsRegular.norm_polarisationPairMoment_cellTotal_le`, `Core/CellMoments.lean`).
  The family of the lemma has the facts of the single terms which this step uses
  (`exists_hasNearBounds_toTermFamily`, Core `prop:near-derivatives`), with constants which depend
  on `α₀`, `α₁` through `min{α₀, α₁, a}`: the lemma asks no smallness of `α₀`, `α₁`, and
  `prop:near-derivatives` asks `α₀, α₁ ≤ a₆`.  The sum of the terms of the cell at the minimal
  configurations is the function whose polarisation that file bounds
  (`RegularFamily.IsRegular.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi`).
* **The counterterm** is a part of the family.  The functions `β_j A(h_z, ·)` form a family of
  regular terms on the smaller spaces with `√N α₀ ≤ ½`, and so does the family of the lemma less its
  counterterm, with a multiple of `E₀` as its bound, since `|β_j| ≤ C E₀` by `prop:polarisation`(i)
  (`DensityConstants.exists_isRegular_subAction`); the sum of the cell is the sum of the terms of
  this family (`RegularFamily.cellSum_siteBox_eq_sum_sumIn`).
* **The step "The moments"** of the proof is `IsCellKernel.norm_pairMoment_le`
  (`Core/TwoPointMoments.lean`).

## References

* Core `lem:cell-energy`, `def:regular-terms`(iv), `prop:polarisation`,
  `def:reference-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The covariance of the sum of a family under the isometries of the torus** (Core
`def:regular-terms`(iv)): the total `B ↦ ∑_z 𝐄(𝕋, U_{j+1}(e^{iB}), z)` of a family of the scale
`j + 1` at the minimal configurations of the torus sequence (`familyTotal`) is invariant, for `B`
near `0`, under the isometries of the lattice `T^{(j+1)}` (`LatticeSymm`), which act on the unit
fields by `LatticeSymm.fieldEquiv`. -/
def DensityConstants.IsCovariantFamily {C : CubeSystem} (c : DensityConstants C G) {j : ℕ}
    (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) : Prop :=
  ∀ h : LatticeSymm (C.cellNum (j + 1)),
    c.familyTotal hj E ∘ h.fieldEquiv (GaugeGroup.LieSpace c.hG) =ᶠ[𝓝 0] c.familyTotal hj E

/-- **The first family of a step is covariant if the step functional is** (Core
`eq:step-torus-identity`): the total of the family is the step functional up to a constant. -/
theorem Density.IsStepFamilies.isCovariantFamily {C : CubeSystem} {c : DensityConstants C G}
    {n : ℕ} {ϱ : Density C G n} {D₀ : DensityCouplings N C} {hk : n < C.k}
    {E Ec : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)}
    (h : ϱ.IsStepFamilies c D₀ hk E Ec)
    (hstep : ∀ g : LatticeSymm (C.cellNum (n + 1)),
      c.stepFunctional D₀.coupling D₀.β n hk ∘ g.fieldEquiv (GaugeGroup.LieSpace c.hG) =ᶠ[𝓝 0]
        c.stepFunctional D₀.coupling D₀.β n hk) :
    c.IsCovariantFamily hk E := fun g ↦ by
  obtain ⟨a, ha⟩ := h.exists_familyTotal_first_eq
  have hcont : Tendsto (g.fieldEquiv (GaugeGroup.LieSpace c.hG)) (𝓝 0) (𝓝 0) := by
    simpa using (g.fieldEquiv (GaugeGroup.LieSpace c.hG)).continuous.tendsto 0
  filter_upwards [ha, hcont.eventually ha, hstep g] with B h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

/-- **Core `lem:cell-energy`: the energy of an affine field in a cell.**  For a simple group there
are numbers `C_e` and `δ_e > 0`, depending on the constants of the construction, with the following
property.  Let `𝐄` be a family of regular terms of the scale `j + 1` on the spaces of pairs with the
constants `(α₀, α₁, E₀, κ)`, covariant under the isometries of the torus
(`DensityConstants.IsCovariantFamily`), and let `β` be a coefficient of `𝐄` with the reference
length `ℓ_r`, `32 M a_k ≤ ℓ_r ≤ ℓ_𝕋`.  Let `□` be a cell, a cube of `π_{j+1}`, with the centre `c`,
`x₀` a site in `□`, `Q_c` the cube of the side `½ ℓ_𝕋` about `c`, and `F̂` an antisymmetric family
of elements of `𝔤` with `‖F̂_{κν}‖ ≤ f`.  Then, for `N = ℓ_𝕋/a_{j+1}`, `N_r = ℓ_r/a_{j+1}`,

`|𝔈_□(F̂)| ≤ C_e E₀ (M⁸ N⁸ e^{−δ_e N} + M¹⁰ e^{−δ_e N_r}) a_{j+1}⁴ f²`.

Here `ℓ_r` is measured in units of `a₀`, as in `DensityConstants.IsRefCoeff`, and `Q_c` is the set
of the sites within `¼ ℓ_𝕋` of `c`: a cube of `π_{j+1}` lies in the cube of the side `½ ℓ_𝕋`
exactly when its sites do.  The pairs of `e^{i a₀ s L^{F̂}}` lie in the spaces of pairs for `s` near
`0`, and the sum of the cell is holomorphic in `s` there
(`RegularFamily.IsRegular.analyticAt_cellSum_expMul`), so that `𝔈_□(F̂)` is the derivative of the
terms on their domains.  Not proved.

*The proof of the Core.*  The unit fields `B` near `0` of the cell have a kernel `K(b, b')`, the
second derivative at `0` of the sum of the cell at the minimal configurations.  It satisfies the
Ward identity (gauge invariance of each term), is symmetric, decays from the centre
(`prop:near-derivatives`), and is invariant under the permutations of the coordinates about `c`; its
sum over the translations of the grid `π_{j+1}` is `Π − β Π^a` up to an error, and the second
moments of `Π − β Π^a` vanish up to an error because `β` is a coefficient of `𝐄`.  Then the moments
of `K` vanish up to an error (`IsCellKernel.norm_pairMoment_le`), which is the statement for the
minimal configurations of the data of the affine field; and these differ from `e^{i a₀ L^{F̂}}` by a
gauge transformation and an error. -/
theorem exists_norm_cellEnergy_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {L : ℕ}
    (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hκ : polarisationKappa ≤ κ) (K₉ : ℝ) :
    ∃ Ce δe : ℝ, 0 < δe ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
        c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (b : (C.pi (j + 1) hj).Idx), ∀ x₀ ∈ (C.pi (j + 1) hj).sites b,
      ∀ {F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ} {f : ℝ}, (∀ κ' ν, F κ' ν ∈ G.lie) →
        (∀ κ' ν, F ν κ' = -F κ' ν) → (∀ κ' ν, ‖F κ' ν‖ ≤ f) →
        ‖E.cellEnergy (C.spacing 0) c.hG β
            (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
            ((C.pi (j + 1) hj).sites b) x₀ F‖ ≤
          Ce * E₀ * ((C.M : ℝ) ^ 8 * (C.cellNum (j + 1) : ℝ) ^ 8 *
                Real.exp (-δe * C.cellNum (j + 1)) +
              (C.M : ℝ) ^ 10 * Real.exp (-δe * (ℓr / C.L ^ (j + 1)))) *
            C.spacing (j + 1) ^ 4 * f ^ 2 := by
  -- the germ of the minimal configurations does not contain the numbers of `c`
  have _ := @DensityConstants.eventuallyEq_familyTotal
  -- the pairs lie in the spaces of pairs near the trivial field, and the terms are holomorphic
  have _ := @RegularFamily.IsRegular.analyticAt_cellSum_expMul
  have _ := @eventually_ofCurrent_zoneE_mem_pairSpace
  -- the sum of the cell is that of the terms of one family of regular terms
  have _ := @RegularFamily.cellSum_siteBox_eq_sum_sumIn
  have _ := @DensityConstants.exists_isRegular_subAction
  -- the step "The kernel of the cell"
  have _ := @exists_hasNearBounds_toTermFamily
  have _ := @RegularFamily.IsRegular.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi
  have _ := @exists_coefficients
  have _ := @RegularFamily.IsRegular.isCellKernel_partialKernel
  have _ := @RegularFamily.IsRegular.norm_polarisationPairMoment_cellTotal_le
  have _ := @HasNearBounds.sum_partialKernel_eq
  -- the step "The moments"
  have _ := @IsCellKernel.norm_pairMoment_le (V := ℂ)
  sorry

end WilsonLoop

end CoreLean
