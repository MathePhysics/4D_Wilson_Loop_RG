module

public import CoreLean.WilsonLoop.Core.ChainReferenceStencil
public import CoreLean.WilsonLoop.Core.LevelBondProjSymbol
public import CoreLean.WilsonLoop.Core.LevelConfigAgreement
public import CoreLean.WilsonLoop.Core.UnitProjectionTransfer

/-!
# The star projection as a stencil on one reference torus

## Main statements

* `ZeroCouplingSetting.lieForm_levelStarChart_agree` transfers the extension by zero
  in a box about a cell centre from a reference chart.
* `ZeroCouplingSetting.isDecimatedBondLocalStencil_lieFormProj` reads each row of the
  varying projection at the origin of a sufficiently large reference torus.

## Implementation notes

The offsets of the cell and the boxes of its bonds fit in a fixed box at level `j`.
The base point of each frame is given by `centralFrame_levelBondChart_apply`.
Read the forms there in cell coordinates and the configuration on the larger fine box
of `GridMaps.Mpow_agree`. Only the reference torus must contain these boxes without overlap.

## References

Core `def:unit-average`(iii), `lem:unit-average-bond`, `def:unit-form` and Supplement
`S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GridMaps LatticePaths RelativeAverage

namespace ZeroCouplingSetting

open scoped LevelAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "𝔤" => LieSpace G.lieInput_of_compactSpace

/-- **The extension by zero in the cell coordinates** (Core `def:unit-average`(iii)).
The star indices are independent of the torus and the values at central indices vanish. -/
theorem lieForm_levelBondChart (hj : j ≤ n)
    (f : (P.levelSets n m j hj).starBonds → 𝔤)
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    let b := (P.levelBondChart n m j hj).equiv (a, d)
    lieForm G.lieInput_of_compactSpace _ f b.1 b.2 =
      if h : ¬IsCentralCellBond L _ d then
        LieSpace.val (f ((P.levelStarChart n m j hj).equiv (a, ⟨d, h⟩))) else 0 := by
  intro b
  have hb : b ∈ (P.levelSets n m j hj).starBonds ↔ ¬IsCentralCellBond L _ d := by
    rw [mem_starBonds_levelSets_iff, show b = _ from P.levelBondChart_equiv_apply n m j hj a d,
      exists_unitCentralBond_eq_iff]
    rfl
  split
  · exact lieForm_apply_of_mem f (hb.mpr ‹_›)
  · exact lieForm_apply_of_notMem f (mt hb.mp ‹_›)

/-- **The extension of a star field agrees on a whole box** (Core `def:unit-average`(iii)).
Read the reference cells at their signed integer representatives from the centre `a`.  The
extensions are related in the charts of the cells (`lieForm_levelBondChart`), so they agree on the
box (`levelBondChart_reference_agree`). -/
theorem lieForm_levelStarChart_agree (hj : j ≤ n) {R : ℕ}
    (hR : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1))
    {a : Site ((P.chainScales n m).cellNum (n + 1))}
    {f : (P.levelSets n m j hj).starBonds → 𝔤} {g : (P.levelSets n m' j hj).starBonds → 𝔤}
    (hg : ∀ p d, g ((P.levelStarChart n m' j hj).equiv (p, d)) =
      f ((P.levelStarChart n m j hj).equiv (ofs a (ZMod.piValMinAbs p), d)))
    (z : Fin 4 → ℤ) (hz : ∀ i, |z i| ≤ R) (μ : Fin 4) :
    lieForm G.lieInput_of_compactSpace _ f μ (ofs (P.levelFineSiteHom n m j a) z) =
      lieForm G.lieInput_of_compactSpace _ g μ (ofs (P.levelFineSiteHom n m' j 0) z) := by
  refine (P.levelBondChart_reference_agree hj hR
    (f := fun b ↦ lieForm G.lieInput_of_compactSpace _ f b.1 b.2)
    (g := fun b ↦ lieForm G.lieInput_of_compactSpace _ g b.1 b.2) (fun p d ↦ ?_) hz μ).symm
  refine (P.lieForm_levelBondChart hj g p d).trans
    (Eq.trans ?_ (P.lieForm_levelBondChart hj f (ofs a (ZMod.piValMinAbs p)) d).symm)
  split
  · rw [hg]
  · rfl

/-- The base point of the frame lies within `s + L` of the centre of a cell of side `s`
(Core `def:unit-average`(iii), Supplement `S-sec:symbols`, "Cosets"). -/
private theorem abs_centralFrame_offset_le {s : ℕ} (hs : Odd s) (L : ℕ)
    (d : Fin 4 × (Fin 4 → Fin s)) (i : Fin 4) :
    |blockOffset s (d.2 i) - (Pi.single d.1 ((L / 2 : ℕ) : ℤ) : Fin 4 → ℤ) i| ≤
      ((s + L : ℕ) : ℤ) := by
  refine (abs_sub _ _).trans ?_
  have hz := natAbs_blockOffset_le hs (d.2 i)
  rw [Int.abs_eq_natAbs]
  by_cases h : i = d.1
  · subst i
    rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]
    omega
  · rw [Pi.single_eq_of_ne h, abs_zero]
    omega

/-- The projected field on all bonds is computed by applying the full projection to the
zero extension (Core `def:unit-average`(iii)), then projecting the values onto the Lie algebra. -/
private theorem lieFormProj_levelUnitDataAt_apply (hj : j ≤ n) (U : Config N (P.levelSize n m 0))
    (f : LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds)
    (b : Fin 4 × Site (P.levelFineSize n m j)) :
    (lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj U).proj
      (P.levelSets n m j hj).starBonds f).ofLp b =
    LieSpace.proj G.lieInput_of_compactSpace
      (unitProj P.r (P.chainScales n m).L (P.levelUnitDataAt n m j hj U).config Finset.univ
        (lieForm G.lieInput_of_compactSpace _ f.ofLp) b.1 b.2) := by
  rw [lieFormProj_apply, LieSpace.compressForm1L2, LinearMap.comp_apply,
    LieSpace.ofLp_projForm1L2_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    valForm1L2_extendL2, UnitFormData.proj_apply, ← P.coarse_levelSets n m j hj]
  rfl

/-- **The varying projection is a decimated bond-local stencil** (Supplement
`S-sec:symbols`, `S-eq:vertex-symbols`, Core `def:unit-average`(iii)). The reference torus
`m'` need only contain the relevant cells and fine bonds. Its matrix entries at the origin
give the same coefficients on every target torus `m`. -/
theorem isDecimatedBondLocalStencil_lieFormProj (hj : j ≤ n) {R : ℕ}
    (hR : L ^ (n + 1 - j) + L + (3 * (L / 2) + 1) ≤ R)
    (hc : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1))
    (hf : 2 * radL ((L - 1) / 2) j R < P.levelSize n m' 0) (m : ℕ) :
    IsDecimatedBondLocalStencil (P.levelStarChart n m j hj) (P.levelBondChart n m j hj)
      id (P.towerTranslationHom n m 0) ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (P.levelStarChart n m' j hj) (P.levelBondChart n m' j hj)
        (bareMapFamily G.lieInput_of_compactSpace fun U ↦
          lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m' j hj U).proj
            (P.levelSets n m' j hj).starBonds))
      (bareMapFamily G.lieInput_of_compactSpace fun U ↦
        lieFormProj G.lieInput_of_compactSpace (P.levelUnitDataAt n m j hj U).proj
          (P.levelSets n m j hj).starBonds) := by
  apply isDecimatedBondLocalStencil_of_reference
  intro b f a d g hg
  have hV := P.levelUnitDataAt_config_agree hj (P.agreeOn_expField_reference hf b a)
  simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap', lieFormProj_levelUnitDataAt_apply]
  apply congrArg (LieSpace.proj _)
  have : NeZero L := ⟨P.odd_L.pos.ne'⟩
  apply unitProj_apply_eq_of_agree P.odd_L
    ((P.chainScales n m).two_le_cellNum _) ((P.chainScales n m').two_le_cellNum _) <;>
    simp only [centralFrame_levelBondChart_apply]
  let w := (fun i ↦ blockOffset _ (d.2 i)) - Pi.single d.1 ((L / 2 : ℕ) : ℤ)
  change Agree (L / 2) _ _ (ofs (P.levelFineSiteHom n m j a) w)
    _ _ (ofs (P.levelFineSiteHom n m' j 0) w)
  intro v hv ν
  have hb : ∀ i, |(w + v) i| ≤ (R : ℤ) := by
    intro i
    refine (abs_add_le _ _).trans ?_
    have hv' := setOf_inR_subset_offsetBox (L / 2) (a := (ν, v)) hv i
    have hw := abs_centralFrame_offset_le P.odd_L.pow L d i
    exact (add_le_add hw hv').trans (by exact_mod_cast hR)
  rw [LatticePaths.ofs_ofs, LatticePaths.ofs_ofs]
  exact ⟨(hV _ hb ν).symm, P.lieForm_levelStarChart_agree hj hc hg _ hb ν⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
