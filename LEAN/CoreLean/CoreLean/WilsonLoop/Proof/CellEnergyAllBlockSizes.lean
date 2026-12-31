module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.CellDomainSum
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.CellTotalMoments
public import CoreLean.WilsonLoop.Core.ChartTangent
public import CoreLean.WilsonLoop.Core.CriticalAffineField
public import CoreLean.WilsonLoop.Core.CutAffineField
public import CoreLean.WilsonLoop.Core.FamilyNearBounds
public import CoreLean.WilsonLoop.Core.FieldForm
public import CoreLean.WilsonLoop.Core.FieldTermDerivatives
public import CoreLean.WilsonLoop.Core.FluctuationField
public import CoreLean.WilsonLoop.Core.PairSettingNumbers
public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial
public import CoreLean.WilsonLoop.Core.PartialCovariance
public import CoreLean.WilsonLoop.Core.PartialPolarisation
public import CoreLean.WilsonLoop.Core.PartialTotal
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Core.TwoPointMoments
public import CoreLean.WilsonLoop.Core.UnitFieldBounds
public import CoreLean.WilsonLoop.Proof.CellEnergyBounds
public import CoreLean.WilsonLoop.Proof.CellEnergy
public import CoreLean.WilsonLoop.Proof.CellKernel
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientBound
public import CoreLean.WilsonLoop.Proof.FamilyMoments
public import CoreLean.WilsonLoop.Proof.FamilyTotalSetting

/-!
# The energy of an affine field in a cell, for every block size — Core `lem:cell-energy`

Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:regular-values`): for a
family `𝐄` of regular terms of the scale `j` and a coefficient `β_j` of it with a reference length
`ℓ_r`, the second-order part `𝔈_□(F̂)` of the sum of a cell `□` of `π_j`, less the counterterm, at
the affine field `L^{F̂}` of constant curvature is at most

`C_e E₀ (M⁸ N⁸ e^{−δ_e N} + M¹⁰ e^{−δ_e N_r}) a_j⁴ |F̂|²`,

`N = ℓ_𝕋/a_j`, `N_r = ℓ_r/a_j`.  This is the statement by which the counterterm cancels the terms of
the second order in the proof of `eq:theorem-two` (`Proof/RegularValues.lean`).

## Main statements

* `exists_norm_cellEnergy_le_all_mc`: **Core `lem:cell-energy`** for every block size
  `M_c = L^{m_c}` of the spaces of pairs.  Upstream's `exists_norm_cellEnergy_le`
  (`Proof/CellEnergy.lean`), proved by another route, asks `M_c` beyond a threshold which depends
  on the group and `L`; this statement has no threshold, so it implies that one (take the
  threshold `0`).  `lem:cell-smooth` (`exists_norm_nearCellSum_le_all_mc`,
  `Proof/CellSmoothAllBlockSizes.lean`) and the regular values (`Proof/RegularNearSum.lean`) use
  it, so that this step bounds the block size of the construction from below by nothing.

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
  `thm:minimiser` in `c` either: these enter through the coefficient `β(𝐄)` and the hypothesis on
  the covariance only, that is through the germ of the minimal configurations at the trivial data,
  and the germ and the coefficient are the same for all of them
  (`DensityConstants.eventuallyEq_familyTotal`, `DensityConstants.familyCoeff_congr`).
  The proof bounds the coefficient by numbers which do not depend on `c`.
* **The derivative is that of the terms.**  A family is constrained on the spaces of pairs only,
  and `𝔈_□` is a derivative along a line of pairs.  The line stays in the spaces near `s = 0`, for
  every set of sites (`eventually_ofCurrent_expMul_mem_pairSpace`), where the terms are holomorphic
  (`RegularFamily.IsRegular.analyticAt_cellSum_expMul`), so no free value of a term is read, and the
  energy is the second derivative in the complex parameter
  (`RegularFamily.IsRegular.cellEnergy_eq_iteratedDeriv`).  The
  same holds for the minimal configurations near the trivial data
  (`eventually_ofCurrent_zoneE_mem_pairSpace`).
* **The step "The kernel of the cell"** uses the polarisation of a part of the terms
  (`Core/PartialPolarisation.lean`).  The Core takes the kernel of all the domains with a base point
  in the cell and says that it is invariant under the permutations of the coordinates about the
  centre.  Clause (v) of `def:regular-terms`, which this needs, holds for the domains in less than
  half the torus only.  So the part to take is that of the domains in `Q_c`, as in `𝔈_□`: `Q_c` is
  invariant, and its domains lie in less than half the torus; the kernel has the property (Perm)
  without an error (`RegularFamily.IsRegular.isCellKernel_partialKernel`).  The other domains then
  enter in the sum over the translations of the grid, where the Core has their error anyway.  That
  sum bounds the second moments of the kernel by those of the polarisation of the family
  (`RegularFamily.IsRegular.norm_polarisationPairMoment_cellTotal_le`,
  `Core/CellTotalMoments.lean`).
  The family of the lemma has the facts of the single terms which this step uses
  (`exists_hasNearBounds_toTermFamily`, Core `prop:near-derivatives`), with constants which depend
  on `α₀`, `α₁` through `min{α₀, α₁, a}`: the lemma asks no smallness of `α₀`, `α₁`, and
  `prop:near-derivatives` asks `α₀, α₁ ≤ a₆`.  The sum of the terms of the cell at the minimal
  configurations is the function whose polarisation that file bounds
  (`RegularFamily.IsRegular.eventually_sum_sumIn_torusMovedMinimiser_eq_partialPhi`).
* **The counterterm** is a part of the family.  The functions `β_j A(h_z, ·)` form a family of
  regular terms on the smaller spaces with `√N α₀ ≤ ½`, and so does the family of the lemma less its
  counterterm, with a multiple of `E₀` as its bound (`DensityConstants.exists_isRegular_subAction`,
  where `RegularFamily.IsRegular.mono` passes to the smaller spaces).  Here `|β_j| ≤ C E₀`, since
  `|β(𝐄)| ≤ C_β E₀` by `prop:polarisation`(i) (`DensityConstants.exists_norm_familyCoeff_le`) and
  `β_j` differs from `β(𝐄)` by at most `K₉ E₀` (`DensityConstants.IsRefCoeff.abs_le`).  The property
  (Perm) about the centre of the cell holds for the counterterm on every torus: its only domain at a
  base point is the block of `3⁴` cubes about it, and the `h_z` are covariant
  (`CubeGrid.hat_site`).  For `𝐄` the clauses (v) and (vi) of `def:regular-terms` give it only for
  the domains which fit in half the torus, hence the restriction to `Q_c`.  The sum of the cell is
  the sum of the terms of the family less its counterterm on a torus of at least eight cubes of
  `π_j` in each direction (`RegularFamily.cellSum_siteBox_eq_sum_sumIn`); the hypothesis
  `32 M a_k ≤ ℓ_r ≤ ℓ_𝕋` gives this.
* **The small tori.**  Where the steps ask that `N` is at least a number which depends on the
  constants only (`exists_criticalAffineField`), the smaller tori are left to `C_e`: on every torus
  `𝔈_□(F̂)` is at most a multiple of `M⁴ N² E₀ a_j⁴ |F̂|²`, with a number which does not depend on
  the step or on the torus (`DensityConstants.exists_norm_cellEnergy_le_sq`,
  `Proof/CellEnergyBounds.lean`).  The larger tori are
  `DensityConstants.exists_norm_cellEnergy_le_of_le_cellNum`.
* **The rate depends on `M`.**  The domains which leave the cube of the side `⅛ ℓ_𝕋` about the
  centre have `d(X) ≥ N/(16M) − 3`, as `d` counts cubes of the side `M a_j`; so `δ_e ≤ 1/(16M)`.
* **The cutoff** `χ` vanishes outside the cube of the side `½ ℓ_𝕋` about the centre, not `⅓ ℓ_𝕋`:
  the profile is upstream's, and `Q_c` is where the terms are read.
* **The step "The moments"** of the proof is `IsCellKernel.norm_pairMoment_le`
  (`Core/TwoPointMoments.lean`).  That the second moments of the family less its counterterm vanish
  up to an error is `DensityConstants.exists_norm_polarisationMoment_subAction_le`
  (`Proof/FamilyMoments.lean`); the kernel of a cell of that family and the bound of its moments are
  `DensityConstants.exists_isCellKernel_subAction` (`Proof/CellKernel.lean`).
* **The step "The data of the affine field"**: the second derivative of the part of the cell at real
  data which are affine near the centre of the cell is
  `DensityConstants.exists_norm_partialForm_affine_le` (`Core/CellKernelForm.lean`,
  `Proof/CellKernel.lean`).  The field `χ L^{F̂}` is `cutAffineField` (`Core/CutAffineField.lean`),
  and its averages are affine there (`levelAverage_cutAffineField_add`).  Its current is small and
  vanishes near the cell (`exists_norm_bondDivergence_bondCurvature_cutAffineField_le`).
* **The step "The fine field"**: the Core compares the minimal configuration with `χL^{F̂}` by (T3)
  of the background triple.  Here the difference is, up to a gradient, the field `𝔊∂^*∂(χL^{F̂})` of
  the fluctuation covariance at the trivial pair (`pairForm1_dStarD_fluctuation`,
  `Core/FluctuationResponse.lean`), and Core `prop:divergence-operators` (iv) bounds it
  (`exists_fluctuationField_of_le_cellNum`, `Core/FluctuationField.lean`), also when `m_𝕋` is not
  large, as only the lattice `T^{(j)}` enters.  The derivative of the minimal
  configurations at the averages of `χL^{F̂}` is `χL^{F̂} − 𝔊∂^*∂(χL^{F̂})`, up to a gradient
  (`DomainSeq.exists_fderiv_zoneHK_zoneField_eq`, `Core/ChartTangent.lean`).  The terms, as
  functions of the fine field, have no first derivative at `0`, their second derivative vanishes on
  the gradients, and Cauchy's estimate bounds it (`Core/FieldTermDerivatives.lean`).  So `𝔈_□(F̂)`
  and the polarisation of the part of the cell are the values of one bilinear form `fieldForm` at
  `L^{F̂}` and at the derivative of the minimal configurations (`Core/FieldForm.lean`).
  The numbers of `eq:shift-domain` of a field with values in `𝔤` follow from bounds in the units of
  the lattice (`DomainSeq.xNorm_lieLift_le`, `Core/UnitFieldBounds.lean`).
  In these numbers the two fields differ, up to a gradient, by a field which is
  exponentially small near the cell, and at most of the order of `L^{F̂}` in all of `Q_c`
  (`exists_criticalAffineField`, `Core/CriticalAffineField.lean`).  The sum over the domains of the
  cell is in `Core/CellDomainSum.lean`: the domains with `d(X) < N/(16M) − 3` are near the cell.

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

open RetainedSmallField GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **What the hypothesis `32 M a_k ≤ ℓ_𝕋` gives**: a torus of at least eight cubes of `π_{j+1}` and
of 32 points of `T^{(j+1)}` per side. -/
private theorem CubeSystem.pi_side_le_size_and_le_cellNum {C : CubeSystem} {j : ℕ}
    (hj : j + 1 ≤ C.k) (h₁ : 32 * C.M * C.L ^ C.k ≤ C.size) :
    8 * (C.pi (j + 1) hj).side ≤ C.size ∧ 32 ≤ C.cellNum (j + 1) := by
  have h₂ : C.L ^ (j + 1) ≤ C.L ^ C.k := Nat.pow_le_pow_right C.L_pos hj
  have h₃ := Nat.mul_le_mul_left C.M h₂
  have h₄ : 0 < C.M := pow_pos C.L_pos _
  refine ⟨by rw [CubeSystem.pi_side]; nlinarith, ?_⟩
  refine le_of_mul_le_mul_left ?_ (pow_pos C.L_pos (j + 1))
  rw [C.L_pow_mul_cellNum (hj.trans (Nat.le_add_left _ _))]
  nlinarith

/-- **The energy on the small tori**, where `1 ≤ D e^{−δ n}`. -/
private theorem energy_le_of_small {e c T M n X Y D : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hDX : 1 ≤ D * X)
    (h : e ≤ c * (M ^ 4 * n ^ 2 * T)) :
    e ≤ c * D * (T * (M ^ 8 * n ^ 8 * X + M ^ 10 * Y)) := by
  linear_combination h +
    mul_le_mul_of_nonneg_left hDX (show 0 ≤ c * (M ^ 4 * n ^ 2 * T) by positivity) +
    mul_le_mul_of_nonneg_left (pow_four_mul_sq_mul_le_add hM hn hX hY le_rfl)
      (show 0 ≤ c * D * T by positivity)

/-- **Core `lem:cell-energy`: the energy of an affine field in a cell, for every block size.**
For a simple group and every block size `M_c = L^{m_c}` of the spaces of pairs there are numbers
`C_e` and `δ_e > 0`, depending on the constants of the construction, with the following property.
Let `𝐄` be a family of regular terms of the scale `j + 1` on the spaces of pairs with the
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
terms on their domains.

The rate `δ_e` depends on the block size `M`, `δ_e ≤ 1/(16M)`, and so does `C_e`; and `C_e` covers
the tori on which `N` is below a number which depends on the constants only (see the implementation
notes).

*The proof.*  The unit fields `B` near `0` of the cell have a kernel `K(b, b')`, the
second derivative at `0` of the sum of the cell at the minimal configurations.  It satisfies the
Ward identity (gauge invariance of each term), is symmetric, decays from the centre
(`prop:near-derivatives`), and is invariant under the permutations of the coordinates about `c`; its
sum over the translations of the grid `π_{j+1}` is `Π − β Π^a` up to an error, and the second
moments of `Π − β Π^a` vanish up to an error because `β` is a coefficient of `𝐄`.  Then the moments
of `K` vanish up to an error (`IsCellKernel.norm_pairMoment_le`), which is the statement for the
minimal configurations of the data of the affine field; and these differ from `e^{i a₀ L^{F̂}}` by a
gauge transformation and an error. -/
theorem exists_norm_cellEnergy_le_all_mc [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {L : ℕ}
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
  by_cases hβ₀ : 0 < βd ∧ βd < 1
  swap
  · exact ⟨0, 1, one_pos, fun C _ _ c _ Pp hPp ↦
      absurd ⟨hPp.βd_eq ▸ Pp.βd_pos, hPp.βd_eq ▸ Pp.βd_lt_one⟩ hβ₀⟩
  have hκ₃ : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ := by
    rw [polarisationKappa] at hκ
    linarith
  obtain ⟨C₁, hC₁, H₁⟩ := DensityConstants.exists_norm_cellEnergy_le_sq (N := N) (G := G)
    (by omega : 28 ≤ L) hP₀ eM hα₀ hα₁ (le_polarisationKappa.trans hκ) K₉
  obtain ⟨C₂, hC₂, δ, hδ, n₁, H₂⟩ := DensityConstants.exists_norm_cellEnergy_le_of_le_cellNum
    hsimple (by omega : 28 ≤ L) hP₀ hβ₀.1 hβ₀.2 hβd eM hα₀ hα₁ hκ₃ K₉
  refine ⟨C₂ + C₁ * Real.exp (δ * n₁), δ, hδ, ?_⟩
  intro C hCL hCM c hc Pp hPp j hj E E₀ hE hcov ℓr β hℓ hℓ' hβ b x₀ hx₀ F f hF _ hFf
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  obtain ⟨h8, hn⟩ := CubeSystem.pi_side_le_size_and_le_cellNum hj (by exact_mod_cast hℓ.trans hℓ')
  have hℓ₀ : 0 ≤ ℓr := le_trans (by positivity) hℓ
  have hM₁ : (1 : ℝ) ≤ C.M := Nat.one_le_cast.2 (pow_pos C.L_pos _)
  have hn₁ : (1 : ℝ) ≤ C.cellNum (j + 1) := Nat.one_le_cast.2 (by omega)
  have hF' (κ' ν : Fin 4) : ‖(LieSpace.mk (F κ' ν) (hF κ' ν) : LieSpace c.hG)‖ ≤ f :=
    (LieSpace.norm_eq_hs _).trans_le ((hs_le_opNorm (NeZero.pos N) _).trans (hFf κ' ν))
  have hT : 0 ≤ E₀ * (C.spacing (j + 1) ^ 2 * f) ^ 2 := by positivity
  have hX := Real.exp_pos (-δ * C.cellNum (j + 1))
  have hY := Real.exp_pos (-δ * (ℓr / C.L ^ (j + 1)))
  have hS : 0 ≤ E₀ * (C.spacing (j + 1) ^ 2 * f) ^ 2 *
      ((C.M : ℝ) ^ 8 * (C.cellNum (j + 1) : ℝ) ^ 8 * Real.exp (-δ * C.cellNum (j + 1)) +
        (C.M : ℝ) ^ 10 * Real.exp (-δ * (ℓr / C.L ^ (j + 1)))) := by positivity
  suffices h : ‖E.cellEnergy (C.spacing 0) c.hG β
      (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4)) ((C.pi (j + 1) hj).sites b) x₀ F‖ ≤
        (C₂ + C₁ * Real.exp (δ * n₁)) * (E₀ * (C.spacing (j + 1) ^ 2 * f) ^ 2 *
          ((C.M : ℝ) ^ 8 * (C.cellNum (j + 1) : ℝ) ^ 8 * Real.exp (-δ * C.cellNum (j + 1)) +
            (C.M : ℝ) ^ 10 * Real.exp (-δ * (ℓr / C.L ^ (j + 1))))) from
    h.trans_eq (by ring)
  by_cases hlarge : n₁ ≤ C.cellNum (j + 1)
  · exact (H₂ C hCL hCM c hc Pp hPp.sameNumbers hPp.βd_eq hj E hE hcov hℓ₀ hβ h8 hlarge b x₀ hx₀
      hF').trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hS)
  -- the tori with a bounded number of cells: `1 ≤ e^{δ n₁} e^{−δ n}`
  have h₁ : 1 ≤ Real.exp (δ * n₁) * Real.exp (-δ * C.cellNum (j + 1)) := by
    have h₂ : (C.cellNum (j + 1) : ℝ) ≤ n₁ := Nat.cast_le.2 (not_le.1 hlarge).le
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left h₂ hδ.le])
  refine (H₁ C hCL hCM c hc Pp hPp.sameNumbers (hPp.βd_eq.trans_le hβd) hj E hE hℓ₀ hβ h8
    (by omega) b x₀ hx₀ hF').trans ((energy_le_of_small hT hC₁ (Real.exp_pos _).le hM₁ hn₁ hX.le
      hY.le h₁ le_rfl).trans ?_)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₂) hS

end WilsonLoop

end CoreLean
