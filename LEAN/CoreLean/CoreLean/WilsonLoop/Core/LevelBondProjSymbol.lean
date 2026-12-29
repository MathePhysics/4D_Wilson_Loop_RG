module

public import CoreLean.WilsonLoop.Core.BondLocalMapOffsets
public import CoreLean.WilsonLoop.Core.LevelBlockOperators
public import CoreLean.WilsonLoop.Core.LocalFormulaSymbol
public import CoreLean.WilsonLoop.Core.UnitBondProjOne

/-!
# The projection `C(1)` of a level in the charts of the bonds

Supplement `S-sec:symbols`, "Symbols": at `U = 1` the fibres of the local operators of a step are
their infinite-volume symbols.  The projection `C(1) = 1 - h L Q̃(1)` of the level `j` (Core
`def:unit-average`(iii)), on all the bonds of the fine lattice of the step, is given at every bond
by one formula of the values of the form in a box, the same on every torus (`bondProjFormula`,
`extend_bondProj_one_apply`), read in the frame of the bond (`centralFrame`).  In the charts of the
bonds by the cells of `T^{(n+1)}` (`levelBondChart`) the frame of a bond of the cell at the origin
has integer coordinates which do not depend on the torus (`centralFrame_levelBondChart`), so
`C(1)` is a decimated stencil and its fibres have a continuous periodic symbol.

## Main statements

* `ZeroCouplingSetting.centralFrame_levelBondChart_apply` gives the frame of a bond relative to
  its cell centre. `ZeroCouplingSetting.centralFrame_levelBondChart` specialises it to the origin.
* `ZeroCouplingSetting.exists_hasFibreSymbol_extend_bondProj_levelUnitData_one`: the fibres of
  `C(1)` on all the bonds have a continuous periodic symbol along the chain.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
* Core (`BALABAN_CORE.tex`) `def:unit-average`(iii), `def:unit-walks`(iii).
-/

@[expose] public section

open AddAction Filter

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup LatticePaths
open scoped LevelAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **The frame of a bond relative to its cell centre** (Core `def:unit-average`(iii),
Supplement `S-sec:symbols`, "Cosets"). The direction, centrality and integer offset of the
base point depend only on the bond index within the cell. -/
@[simp]
theorem centralFrame_levelBondChart_apply (n m j : ℕ) (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    centralFrame L ((P.levelBondChart n m j hj).equiv (a, d)) =
      ((d.1, IsCentralCellBond L _ d), ofs (P.levelFineSiteHom n m j a)
        ((fun i ↦ blockOffset _ (d.2 i)) - Pi.single d.1 ((L / 2 : ℕ) : ℤ))) := by
  rw [levelBondChart_equiv_apply]
  refine Prod.ext (Prod.ext rfl (propext (exists_unitCentralBond_eq_iff _ _ _))) ?_
  let z := fun i ↦ blockOffset _ (d.2 i)
  let u : Fin 4 → ℤ := Pi.single d.1 ((L / 2 : ℕ) : ℤ)
  let b : Fin 4 × Site (P.levelFineSize n m j) := (d.1, ofs (P.levelFineSiteHom n m j a) z)
  apply add_right_cancel (b := fun i ↦ (u i : ZMod (P.levelFineSize n m j)))
  refine (centralFrame_snd_add b).trans ?_
  change ofs (P.levelFineSiteHom n m j a) z = ofs (ofs (P.levelFineSiteHom n m j a) (z - u)) u
  rw [LatticePaths.ofs_ofs, sub_add_cancel]

/-- **The frames of the bonds of a cell** (`centralFrame`, `exists_unitCentralBond_eq_iff`): in the
chart `levelBondChart` the bond `(μ, t)` of the cell at the origin has the direction `μ`, is a
central bond iff `IsCentralCellBond`, and has the base point `t - (L^{n+1-j} - 1)/2 - ⌊L/2⌋ e_μ`, on
every torus of the chain. -/
theorem centralFrame_levelBondChart (n m j : ℕ) (hj : j ≤ n)
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    centralFrame (P.chainScales n m).L ((P.levelBondChart n m j hj).equiv (0, d)) =
      ((d.1, IsCentralCellBond L (L ^ (n + 1 - j)) d), fun μ ↦
        ((blockOffset (L ^ (n + 1 - j)) (d.2 μ) -
          (Pi.single d.1 ((L / 2 : ℕ) : ℤ) : Fin 4 → ℤ) μ : ℤ) :
          ZMod (P.levelFineSize n m j))) := by
  simpa only [map_zero, ofs, zero_add, Pi.sub_apply] using!
    P.centralFrame_levelBondChart_apply n m j hj 0 d

/-- **The fibres of `C(1)` on all the bonds have a continuous symbol along the chain** (Supplement
`S-sec:symbols`, "Symbols"; Core `def:unit-average`(iii)): for every step `n + 1` and level
`j ≤ n`, the fibres on the cells of `T^{(n+1)}` (`levelBondChart`) of the complex extension of the
projection `C(1)` on all the bonds of the fine lattice (`UnitFormData.bondProj`) are on the tori of
the chain of large side a function of the momentum alone, continuous and periodic: `C(1)` is one
local formula on every torus (`extend_bondProj_one_apply`, `dependsOn_bondProjFormula`).  A linear
function of the values at integer offsets which reads a box only is a finite sum over the offsets
(`eq_funLeft_comp_stencilOp_of_dependsOn`), so `C(1)` is a stencil with integer shifts followed by
the map `centralFrame` of the bonds, which has integer coordinates independent of the torus in the
charts (`centralFrame_levelBondChart`), and such decimated stencils have a continuous periodic
symbol (`exists_hasFibreSymbol_of_apply_eq_formula`). -/
theorem exists_hasFibreSymbol_extend_bondProj_levelUnitData_one (n j : ℕ) (hj : j ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site ((P.chainScales n m).L *
            (P.chainScales n m).cellNum (j + 1)))).extend
          ((P.levelUnitData n m j hj 1).bondProj G.lieInput_of_compactSpace)) g := by
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  exact P.exists_hasFibreSymbol_of_apply_eq_formula n j hj
    (fun i ↦ (dependsOn_bondProjFormula (r := P.r) G.lieInput_of_compactSpace i).mono
      (setOf_inR_subset_offsetBox (L / 2)))
    (fun m ↦ centralFrame (P.chainScales n m).L) (P.centralFrame_levelBondChart n · j hj)
    fun m F b ↦ extend_bondProj_one_apply _ (P.isRealUnitAverage_levelUnitData_one n m j hj)
      P.isLogRadius.pos (P.chainScales n m).odd_L ((P.chainScales n m).two_le_cellNum _)
      (P.config_levelUnitData_one n m j hj) (P.coarse_levelSets n m j hj) F b

end CoreLean.WilsonLoop.ZeroCouplingSetting
