module

public import CoreLean.RetainedAxialSmallness
public import CoreLean.WilsonLoop.Core.MeanTransportBridge
public import CoreLean.WilsonLoop.Core.RetainedTransportRule
public import CoreLean.WilsonLoop.Lattice.GFieldConfig

/-!
# `lem:axial-smallness` for the transport rules: a block of order one in upstream's coordinates

Core `lem:axial-smallness` (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares two gauge fields
of `T^{(i)}` with small plaquettes and the same transports on the blocks of order one of a bond of
`T^{(i+1)}`.  Upstream proves it on a periodic lattice, for the points at the offsets `|m_σ| ≤ h`
from a site and for its two rules `RetainedGauge.blockTransport`.  This file is the dictionary
between one block of order one of the lattices of `Scales` and upstream's block of the centre of
the block, used by the forms of the lemma in the notions of this library:
`exists_norm_mul_inv_sub_one_le_of_transport_eq_of_norm_le` and
`exists_norm_mul_inv_sub_one_le_of_transport_eq` (`Core/AxialSmallnessOp.lean`) for the bonds in
one block, and `exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage_of_norm_le` and
`exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage`
(`Core/AxialSmallnessBetweenOp.lean`) for the two blocks of a bond.

## Main statements

* `CoreLean.LatticePaths.PlaqIn.mem`: the corners of a plaquette with corners in a set lie in it.
* `CoreLean.RetainedCloseTransports.block_eq_regB`: upstream's block of the one-block estimate is
  the block `RegB` of the holonomies.
* `CoreLean.WilsonLoop.Scales.axialOffset_add_unit`: the offsets of the two ends of a bond in one
  block of order one differ by the unit vector of the bond.
* `CoreLean.WilsonLoop.Scales.plaqBoundHS_regB_blockCentre_of_parent_eq`: the plaquettes of
  upstream's block of the centre of a block of order one are plaquettes with corners in the block.

## Implementation notes

* **The domain of the mean.**  The rule `TransportRule.mean` is the Core's mean on the domain of
  the mean and the rule `ax` off it.  Small plaquettes put a field in the domain of the mean at
  every point of a block (`Scales.meanDomain_of_plaqBoundHS`), where the rule is upstream's
  `.mean`.
* **Homes.**  `LatticePaths.PlaqIn.mem` belongs to `Lattice/PlaqIn.lean`,
  `Scales.axialOffset_add_unit` to `Core/AxialTransport.lean`, and
  `Scales.plaqBoundHS_regB_blockCentre_of_parent_eq` to `Core/MeanTransport.lean`; they are here
  because those files have many dependents.

## References

* Core, `lem:axial-smallness` (the case "Bonds in one block" of its proof), `def:transports`,
  `def:block-paths`(i).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths LatticeKappa BlockPaths BlockHolonomies RelativeAverage

/-! ### Upstream's block and its transports -/

/-- **The corners of a plaquette with corners in `R` lie in `R`**: upstream's `PlaqIn R μ ν x` for
the four corners `plaqCorners x μ ν`. -/
theorem LatticePaths.PlaqIn.mem {n : ℕ} {R : Set (Site n)} {μ ν : Fin 4} {x w : Site n}
    (hx : PlaqIn R μ ν x) (hw : w ∈ WilsonLoop.plaqCorners x μ ν) : w ∈ R := by
  simp only [WilsonLoop.plaqCorners, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  exacts [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

namespace RetainedCloseTransports

/-- Upstream's block `block y h` of the one-block estimates is the block `RegB y h` of the
holonomies: the points at the offsets `|m_σ| ≤ h` from `y`. -/
theorem block_eq_regB {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) : block y h = RegB y h :=
  rfl

end RetainedCloseTransports

namespace WilsonLoop

open CubeGrid

/-! ### The blocks of order one in upstream's coordinates -/

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The offsets of the two ends of a bond in one block of order one** differ by the unit vector
of the bond: if `z + e_ρ` lies in the block of order one of `z`, its offsets from the centre of the
block are those of `z` plus `e_ρ`. -/
theorem axialOffset_add_unit {z : Site (S.cellNum n)} {ρ : Fin 4}
    (h : parent (S.cells n (by omega)) (S.cells (n + 1) hn) (z + unit _ ρ) =
      parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) :
    S.axialOffset hn (z + unit _ ρ) = S.axialOffset hn z + Pi.single ρ 1 := by
  have hc : S.blockCentre n hn (z + unit _ ρ) = S.blockCentre n hn z :=
    congrArg (S.centreChild n hn) h
  have hL := S.L_pos
  have hN : 2 * S.L < S.cellNum n := by
    have := S.three_le_cellNum_succ hn
    rw [← S.L_mul_cellNum_succ (by omega)]
    nlinarith
  funext σ
  have hm := S.natAbs_axialOffset_le hn z σ
  have h1 : (Pi.single ρ 1 : Fin 4 → ℤ) σ = 0 ∨ (Pi.single ρ 1 : Fin 4 → ℤ) σ = 1 := by
    rcases eq_or_ne σ ρ with rfl | hne
    · exact Or.inr (Pi.single_eq_same _ _)
    · exact Or.inl (Pi.single_eq_of_ne hne _)
  have hadd : (S.axialOffset hn z + (Pi.single ρ 1 : Fin 4 → ℤ)) σ =
      S.axialOffset hn z σ + (Pi.single ρ 1 : Fin 4 → ℤ) σ := rfl
  rw [axialOffset, hc, ZMod.valMinAbs_spec, Set.mem_Ioc]
  refine ⟨?_, by omega, by omega⟩
  simp only [axialOffset, Pi.add_apply, Int.cast_add, ZMod.coe_valMinAbs, unit, Pi.single_apply]
  split_ifs
  · simp [add_sub_right_comm]
  · simp

/-- **The plaquettes of upstream's block of the centre of a block of order one** (Core,
`lem:axial-smallness`(i)): if the plaquettes of a gauge field `V` of `T^{(n)}` with their corners
in the block of order one of `z` are at most `α`, then the plaquettes of `V` with corners in
upstream's block `RegB y h` of the centre `y` of that block, `h = (L - 1)/2`, are at most `α`
(upstream's `CoreLean.BlockHolonomies.PlaqBoundHS`): the corners of such a plaquette lie in the
block (`Scales.parent_eq_of_mem_regB_blockCentre`). -/
theorem plaqBoundHS_regB_blockCentre_of_parent_eq {G : GaugeGroup N} {V : GField G (S.cellNum n)}
    {α : ℝ} {z : Site (S.cellNum n)}
    (hP : ∀ (x : Site (S.cellNum n)) (μ ν : Fin 4), (∀ w ∈ plaqCorners x μ ν,
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
          parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) →
      (plaqDev V (x, μ, ν) : ℝ) ≤ α) :
    PlaqBoundHS V.toConfig (RegB (S.blockCentre n hn z) ((S.L - 1) / 2)) α :=
  fun μ ν x hx ↦ hP x μ ν fun _ hw ↦ S.parent_eq_of_mem_regB_blockCentre hn (hx.mem hw)

end Scales

end WilsonLoop

end CoreLean
