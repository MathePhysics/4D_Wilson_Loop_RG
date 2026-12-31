module

public import CoreLean.WilsonLoop.Core.TorusMinimiserSetting
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientChain

/-!
# The total of a family does not depend on the numbers of the minimiser near the trivial field

The total `B ↦ ∑_z 𝐄(𝕋, U_{j+1}(e^{iB}), z)` of a family of regular terms at the minimal
configurations of the torus (`DensityConstants.familyTotal`, Core `def:polarisation`) is formed with
the numbers of `thm:minimiser`, the log radius and the block size `M_c` among the constants of a
density.  Its germ at `B = 0` contains none of them: the constants which are not fixed before the
torus do not enter the polarisation of a family.

## Main statements

* `DensityConstants.fits_torus`: the torus sequence with the block size `M_c` fits the numbers of
  `thm:minimiser`.
* `DensityConstants.eventuallyEq_familyTotal`: the totals of a family for two sets of constants have
  the same germ at `0`.
* `DensityConstants.familyCoeff_congr`: hence they have the same coefficient `β(𝐄)`.

## References

* Core `def:polarisation`, `def:reference-coefficient`, `thm:minimiser`(i), (ii).
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.DensityConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The torus sequence of the constants of a density fits the numbers of `thm:minimiser`** (Core
`thm:minimiser`, `eq:layer-condition`): `M_c ≥ R₂ M₁`, and `10 M₁ < R₂ M₁ ≤ M_c ≤ L^{m_𝕋}`. -/
theorem fits_torus (c : DensityConstants C G) {p : ℕ} (hp : p ≤ C.k) :
    c.minimiser.Fits (DomainSeq.torus C.toScales c.eMc c.heMc c.minimiser.R₂ p hp) where
  L_eq := rfl
  eM₁_le := (Nat.pow_le_pow_iff_right c.minimiser.one_lt_L).1 c.M₁_le
  R₂_mul_le := Nat.mul_le_mul_left _ c.M₁_le
  ten_mul_lt := by
    have h₁ := c.minimiser.twentyOne_mul_le_R₂
    have h₂ := c.minimiser.one_lt_L
    calc 10 * C.L ^ c.minimiser.eM₁ < c.minimiser.R₂ * C.L ^ c.minimiser.eM₁ :=
          Nat.mul_lt_mul_of_pos_right (by omega) c.minimiser.M₁_pos
      _ ≤ C.L ^ c.eMc := c.R₂_mul_M₁_le
      _ ≤ C.L ^ C.mT := Nat.pow_le_pow_right C.L_pos c.heMc

variable {c c' : DensityConstants C G} {j : ℕ} {hj : j + 1 ≤ C.k}

/-- **The total of a family at the minimal configurations has the same germ at `0` for all
constants of a density** (Core `def:polarisation`): the minimal configurations `U_{j+1}(e^{iB})` do
not depend on them near `B = 0` (`eventuallyEq_torusMovedMinimiser`).  Nothing is asked of the
family. -/
theorem eventuallyEq_familyTotal (H : c.minimiser.IsMinimalOrbit c.hr c.hG)
    (H' : c'.minimiser.IsMinimalOrbit c'.hr c'.hG)
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) :
    c.familyTotal hj E =ᶠ[𝓝 0] c'.familyTotal hj E := by
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have : NeZero c'.minimiser.R₂ := ⟨c'.minimiser.R₂_pos.ne'⟩
  filter_upwards [eventuallyEq_torusMovedMinimiser H H' (c.fits_torus hj) (c'.fits_torus hj)]
    with B hB
  exact congrArg (fun U ↦ ∑ z, E.sumIn (C.spacing 0 : ℂ) c.hG Finset.univ U z) hB

/-- **The coefficient `β(𝐄)` of a family is the same for all constants of a density** (Core
`def:polarisation`). -/
theorem familyCoeff_congr (H : c.minimiser.IsMinimalOrbit c.hr c.hG)
    (H' : c'.minimiser.IsMinimalOrbit c'.hr c'.hG)
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) :
    c.familyCoeff hj E = c'.familyCoeff hj E :=
  polarisationBeta_congr (eventuallyEq_familyTotal H H' E)

end CoreLean.WilsonLoop.DensityConstants
