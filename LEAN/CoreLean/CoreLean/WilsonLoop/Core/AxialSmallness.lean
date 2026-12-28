module

public import CoreLean.RetainedAxialSmallness
public import CoreLean.WilsonLoop.Core.MeanTransportBridge
public import CoreLean.WilsonLoop.Core.RetainedTransportRule
public import CoreLean.WilsonLoop.Lattice.GFieldConfig

/-!
# `lem:axial-smallness` for the transport rules: the bonds in one block

Core `lem:axial-smallness` (`Continuum Limit Drafts/BALABAN_CORE.tex`): let `𝔱 ∈ {ax, m}`, let
`c̃` be a bond of `T^{(i+1)}` and `V₀`, `V` gauge fields of `T^{(i)}` whose plaquettes with corners
in the two blocks `B¹(c̃)` are at most `α₀ L⁻²`, with the same transports from the centres of the
two blocks, and whose averages at `c̃` are within `α₁` of each other.  Then
`‖V(b) V₀(b)⁻¹ - 1‖ ≤ C_ax α₀ + α₁`, `C_ax = 59 √N`, for the bonds `b` of the two blocks.

This file states and proves the case of the bonds with both ends in one block, for which the
Core's proof reads the two fields in that block only, in the notions of this library: the blocks
of order one of the lattices of `Scales` and the rules `TransportRule.ax` and `TransportRule.mean`,
as the rules `TransportRule.ofRetained` of upstream's two names (`Core/RetainedTransportRule.lean`).
It is read from upstream's `RetainedAxialSmallness.retained_axial_smallness_one_block`, which is
stated on a periodic lattice for the points at the offsets `|m_σ| ≤ h` from a site and for
upstream's two rules `RetainedGauge.blockTransport`.

## Main statements

* `CoreLean.RetainedCloseTransports.block_eq_regB`: upstream's block of the one-block estimate is
  the block `RegB` of the holonomies.
* `CoreLean.WilsonLoop.Scales.axialOffset_add_unit`: the offsets of the two ends of a bond in one
  block of order one differ by the unit vector of the bond.
* `CoreLean.WilsonLoop.Scales.plaqBoundHS_regB_blockCentre_of_parent_eq`: the plaquettes of
  upstream's block of the centre of a block of order one are plaquettes with corners in the block.
* `CoreLean.WilsonLoop.Scales.sqrt_mul_le_of_mul_le`: at plaquettes `α L⁻²` with
  `(3/2) √N α ≤ ρ` the quotients of the paths of a block lie within `ρ`.
* `CoreLean.WilsonLoop.exists_norm_mul_inv_sub_one_le_of_transport_eq`: **`lem:axial-smallness`
  for the bonds in one block**, with the Core's constant `C_ax = 59 √N`.

## Implementation notes

* **The domain of the mean.**  The rule `TransportRule.mean` is the Core's mean on the domain of
  the mean and the rule `ax` off it.  The smallness constant puts the two fields in the domain of
  the mean at every point of the block (`Scales.meanDomain_of_plaqBoundHS`), where the rule is
  upstream's `.mean`.
* **The rule `ax` in upstream's lemma.**  Upstream's lattice estimates are stated for a mean
  (`LatticeKappa.IsMeanOf`) of the holonomies of a family of staircase paths; its retained form
  reads the rule `.axial` as the family all of whose paths are the path of the increasing order,
  whose mean is the value on that path.  This is the rule `ax` of the Core
  (`TransportRule.ax_transport_eq_blockTransport`).
* **The bonds between two blocks** are the other case of the lemma; the lemma on the two blocks of
  a bond, with the averages of hypothesis (iii), is
  `exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage`
  (`Core/AxialSmallnessBetween.lean`), read from upstream's
  `RetainedAxialSmallness.retained_axial_smallness` in the same way.
* **Homes.**  `Scales.axialOffset_add_unit` belongs to `Core/AxialTransport.lean`, and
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
(upstream's `CoreLean.BlockHolonomies.PlaqBoundHS`).  It is
`Scales.plaqBoundHS_regB_blockCentre_of_plaqDev_le` on the cell of the parent of `z`. -/
theorem plaqBoundHS_regB_blockCentre_of_parent_eq {G : GaugeGroup N} {V : GField G (S.cellNum n)}
    {α : ℝ} {z : Site (S.cellNum n)}
    (hP : ∀ (x : Site (S.cellNum n)) (μ ν : Fin 4), (∀ w ∈ plaqCorners x μ ν,
        parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
          parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) →
      (plaqDev V (x, μ, ν) : ℝ) ≤ α) :
    PlaqBoundHS V.toConfig (RegB (S.blockCentre n hn z) ((S.L - 1) / 2)) α :=
  S.plaqBoundHS_regB_blockCentre_of_plaqDev_le hn subset_rfl fun p hp ↦
    hP p.1 p.2.1 p.2.2 fun w hw ↦
      (CubeGrid.cubeOf_centre_eq_parent (S.cells_side_dvd_cells _ hn n.le_succ) w).symm.trans
        (CubeGrid.mem_sites.1 (hp (DomainSeq.centre_mem_plaqCornerSites_of_mem _ hw)))

variable (S) in
/-- **The quotients of the paths of a block at plaquettes `α L⁻²`** (Core, the proof of
`lem:axial-smallness`): for `α ≥ 0` with `(3/2) √N α ≤ ρ` the bound `√N · 6h² (α L⁻²)`,
`h = (L - 1)/2`, of `Scales.meanDomain_of_plaqBoundHS` is at most `ρ`, since `4h² ≤ L²`. -/
theorem sqrt_mul_le_of_mul_le {ρ α : ℝ} (hα : 0 ≤ α) (h : 3 / 2 * (Real.sqrt N * α) ≤ ρ) :
    Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (α * ((S.L : ℝ) ^ 2)⁻¹)) ≤ ρ := by
  have hL : ((2 * ((S.L - 1) / 2) + 1 : ℕ) : ℝ) = S.L :=
    congrArg Nat.cast S.L_eq_two_mul_blockRadius_add_one.symm
  have hL0 : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.L_pos.ne'
  have h1 := AxialStraightLattice.small_aux (h := (S.L - 1) / 2) (a0 := α)
    (Real.sqrt_nonneg (N : ℝ)) (by positivity : 0 ≤ α * ((S.L : ℝ) ^ 2)⁻¹)
    (by rw [hL]; field_simp)
  linarith

end Scales

/-! ### `lem:axial-smallness`, the bonds in one block -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **`lem:axial-smallness` at the bonds in one block** (Core, the case "Bonds in one block" of the
proof, for the rules `ax` and `m`): there is a number `c_ax > 0`, depending on `G`, `r_G` and `L`
only, such that for each of the two rules `𝔱` (`TransportRule.ofRetained`), all gauge fields `V₀`,
`V` of `T^{(i)}`, `i + 1 ≤ k`, every `0 ≤ α₀ ≤ c_ax` and every point `ỹ` of `T^{(i+1)}`: if the
plaquettes of `V₀` and of `V` with corners in the block `B¹(ỹ)` are at most `α₀ L⁻²` (hypothesis
(i)) and the transports `V_𝔱(ỹ, z) = V₀_𝔱(ỹ, z)` to the points `z` of the block agree (hypothesis
(ii)), then `‖V(b) V₀(b)⁻¹ - 1‖ ≤ 59 √N α₀` for every bond `b` of `T^{(i)}` with both ends in the
block.

For such a bond the Core's proof uses the hypotheses (i) and (ii) on the one block only, and
neither (iii) (the averages at the bond `c̃`) nor the neighbouring block; the bound is the Core's
without `α₁`.  It is upstream's `RetainedAxialSmallness.retained_axial_smallness_one_block` at the
centre of the block. -/
theorem exists_norm_mul_inv_sub_one_le_of_transport_eq (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄, S.L = L →
      ∀ (t : RetainedGauge.TransportRule) ⦃i : ℕ⦄ (hi : i + 1 ≤ S.k)
      (V₀ V : GField G (S.cellNum i)) ⦃α₀ : ℝ⦄, 0 ≤ α₀ → α₀ ≤ c → ∀ y₁ : Site (S.cellNum (i + 1)),
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), (∀ w ∈ plaqCorners z μ ν,
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) w = y₁) →
        (plaqDev V₀ (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), (∀ w ∈ plaqCorners z μ ν,
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) w = y₁) →
        (plaqDev V (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ z : Site (S.cellNum i),
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        (TransportRule.ofRetained S hr hG t).transport i hi V z =
          (TransportRule.ofRetained S hr hG t).transport i hi V₀ z) →
      ∀ (ρ : Fin 4) (z : Site (S.cellNum i)),
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) z = y₁ →
        parent (S.cells i (by omega)) (S.cells (i + 1) hi) (z + unit _ ρ) = y₁ →
        ‖(((V ρ z * (V₀ ρ z)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 59 * Real.sqrt N * α₀ := by
  rcases lt_or_ge L 3 with hL | hL
  · exact ⟨1, one_pos, fun S hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨cax, hcax, H⟩ := RetainedAxialSmallness.retained_axial_smallness_one_block G
    G.isClosed_mats ((L - 1) / 2) (by omega)
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hϱ : 0 < GaugeGroup.meanRadiusOf r := GaugeGroup.meanRadiusOf_pos hr.pos
  refine ⟨min cax (GaugeGroup.meanRadiusOf r / (2 * Real.sqrt N)), lt_min hcax (by positivity), ?_⟩
  rintro S rfl t i hi V₀ V α₀ hα₀ hα y₁ hP₀ hP htr ρ z hz hz'
  have hα' : α₀ / ((2 * ((S.L - 1) / 2) + 1 : ℕ) : ℝ) ^ 2 = α₀ * ((S.L : ℝ) ^ 2)⁻¹ := by
    rw [show 2 * ((S.L - 1) / 2) + 1 = S.L from S.L_eq_two_mul_blockRadius_add_one.symm,
      div_eq_mul_inv]
  -- the plaquettes of upstream's block of the centre
  have hB : ∀ W : GField G (S.cellNum i),
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), (∀ w ∈ plaqCorners z μ ν,
          parent (S.cells i (by omega)) (S.cells (i + 1) hi) w = y₁) →
        (plaqDev W (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      PlaqBoundHS W.toConfig (RegB (S.blockCentre i hi z) ((S.L - 1) / 2))
        (α₀ * ((S.L : ℝ) ^ 2)⁻¹) := fun W hW ↦
    S.plaqBoundHS_regB_blockCentre_of_parent_eq hi fun x μ ν hx ↦
      hW x μ ν fun w hw ↦ (hx w hw).trans hz
  -- the radius of the mean
  have h2 : α₀ * (2 * Real.sqrt N) ≤ GaugeGroup.meanRadiusOf r :=
    (le_div_iff₀ (by positivity)).1 (hα.trans (min_le_right _ _))
  have hρ := S.sqrt_mul_le_of_mul_le (N := N) (ρ := GaugeGroup.meanRadiusOf r) hα₀
    (by linarith [mul_nonneg hsN.le hα₀])
  -- the transports to the points of upstream's block
  have hAx : ∀ x : Pts ((S.L - 1) / 2),
      RetainedGauge.blockTransport t V.toConfig (S.blockCentre i hi z) ((S.L - 1) / 2) x =
        RetainedGauge.blockTransport t V₀.toConfig (S.blockCentre i hi z) ((S.L - 1) / 2) x :=
    TransportRule.blockTransport_centreChild_congr hr hG t hi
      (parent (S.cells i (by omega)) (S.cells (i + 1) hi) z) (by positivity) (hB V hP) (hB V₀ hP₀)
      hρ fun w hw ↦ htr w (hw.trans hz)
  -- the offsets of the two ends of the bond
  have hm' := S.inM_axialOffset hi (z + unit _ ρ)
  rw [S.axialOffset_add_unit hi (hz'.trans hz.symm)] at hm'
  have key := H t V₀.toConfig V.toConfig (S.blockCentre i hi z) α₀ V₀.isGField_toConfig
    V.isGField_toConfig hα₀ (hα.trans (min_le_left _ _))
    (by rw [hα', RetainedCloseTransports.block_eq_regB]; exact hB V₀ hP₀)
    (by rw [hα', RetainedCloseTransports.block_eq_regB]; exact hB V hP) hAx
    (S.axialOffset hi z) ρ (S.inM_axialOffset hi z) hm'
  rw [S.ofs_axialOffset] at key
  exact key

end WilsonLoop

end CoreLean
