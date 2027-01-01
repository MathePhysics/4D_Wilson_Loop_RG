module

public import CoreLean.WilsonLoop.Core.StageChainImage
import CoreLean.WilsonLoop.Core.StageChainBounds

/-!
# The logarithmic coordinate at the marked stage

In the volume estimate of Supplement `eq:excess-tests`, the change of variables stops at the
stage marked by a displaced sharp test. The shell includes points where this test fails.
On the support of the soft deviation test we identify the logarithmic coordinate `B_j(b)` of
the field with the integration variable at `b ∈ D*_j`.

## Main statements

* `MinimiserConstants.IsStageNumbers.stageCoordinatePoint_eq_of_stageMap_eq` identifies the
  whole chart point over a given field on the support of the soft deviation test.
* `MinimiserConstants.IsStageNumbers.stageCoordinate_eq_of_stageMap_eq` reads its second
  component on a star bond.
* `MinimiserConstants.IsStageNumbers.stageCoordinate_eq_of_stageStep_mem` gives this
  identification for one step of the chain, including the overwrite by the kept variables.

## Implementation notes

The chart domain gives the nonvanishing of `φ_m` once the averages are identified.
Injectivity then compares the given preimage with the one constructed from the logarithm.
The argument only uses the step at the marked stage. It is independent of the later stages.

## References

* Supplement, `eq:excess-tests`, `eq:stage-jac`.
* Core, `def:preparatory-tests`(v), `lem:stage-coordinates`, `eq:preparatory-field`,
  `eq:stage-jacobian`, `lem:r-decomposition`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop.MinimiserConstants

open GaugeGroup LieSpace Label Label.IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}

/-- If a chart point gives the field `V_j` on `𝖻(D_j)` and `χ'_j ≠ 0`, it is the pair of the
averages and logarithmic coordinates of `V` (Core `lem:stage-coordinates`, `eq:preparatory-field`).
The condition `φ_m ≠ 0` follows from the first component of the chart domain. -/
theorem IsStageNumbers.stageCoordinatePoint_eq_of_stageMap_eq
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales} {p} (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V)
    (hmap : hX.stageMap hL 𝔫 m hm V p =
      GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))
    (hdev : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) :
    hX.stageCoordinatePoint hL 𝔫 hm V = p := by
  have hφ : hX.stageFactor hL 𝔫 m hm V ≠ 0 := by
    rw [hX.stageFactor_ne_zero_iff hL 𝔫,
      ← hN.fst_eq_coarseAverage_of_stageMap_eq hc hX hL hm hp hmap]
    exact hp.1
  exact hN.injOn_stageMap hc hX hL hm V
    (hN.stageCoordinatePoint_mem_stageCoordinateDomain hX hL hm hφ hdev) hp
    ((hN.stageMap_stageCoordinatePoint hc hX hL hm hφ hdev).trans hmap.symm)

/-- Where `χ'_j ≠ 0`, read the logarithmic coordinate of a field on a star bond from any
chart point giving that field (Core `def:preparatory-tests`(v), `lem:stage-coordinates`(ii)).
The unit lattice bond corresponds to `b` on the lattice of the stage. -/
theorem IsStageNumbers.stageCoordinate_eq_of_stageMap_eq
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales} {p} (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V)
    (hmap : hX.stageMap hL 𝔫 m hm V p =
      GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))
    (hdev : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm)
    (hb' : C.unitBond _ (hm.trans_le ℓ.ord_le) b ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds) :
    hX.stageCoordinate hL 𝔫 m hm V b = val (p.2 ⟨_, hb'⟩) := by
  have hg := (hN.g_pos hm).ne'
  rw [← hN.stageCoordinatePoint_eq_of_stageMap_eq hc hX hL hm hp hmap hdev]
  change _ = val ((𝔫.g (P.oldOrder n + m))⁻¹ • hX.stageScaledCoordinate hL 𝔫 m hm V ⟨_, hb'⟩)
  rw [map_smul, eq_inv_smul_iff₀ hg, ← Complex.coe_smul]
  exact (val_stageScaledCoordinate hN.κs_pos hN.κs_le (hN.δ'_le_radius hm) hg hdev hb hb').symm

/-- At the marked stage of Supplement `eq:excess-tests`, suppose a point of the step domain
maps to the fields of `V` and the chain datum agrees with `V` on the bonds read outside the
kept variables. Where the soft deviation test is nonzero, every logarithmic coordinate of
`V` on `D*_j` is the corresponding integration variable at level `j + 1` (Core
`eq:stage-jacobian`). The sharp test need not pass. -/
theorem IsStageNumbers.stageCoordinate_eq_of_stageStep_mem
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {V₀ V : Data G C.toScales}
    (hV : Set.EqOn V₀.toBond V.toBond (hX.stageDataReadBonds hL m hm))
    (w : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1)))
    (hw : w ∈ hX.stageStepSet hL 𝔫 V₀ m)
    (hz : hX.stageStep hL 𝔫 V₀ m w ∈
      ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) V)
    (hdev : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) :
    ∀ b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm, ∀ h,
      hX.stageCoordinate hL 𝔫 m hm V b =
        val (G := G) (hG := 𝔫.cubeTest.hG) (w ⟨Sum.inr ⟨P.oldOrder n + m, b⟩, h⟩) := by
  obtain ⟨⟨k, q⟩, rfl, -, hp, hmap⟩ := hX.exists_stageStep_split hL 𝔫 hm hV hw hz
  intro b hb h
  have hb' : C.unitBond _ (hm.trans_le ℓ.ord_le) b ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds := by
    rw [starBonds_stageCoordinateSets]
    exact mem_map_of_mem _ hb
  have hin : Sum.inr ⟨P.oldOrder n + m, b⟩ ∈
      ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm :=
    inr_mem_disjSum.2 (mem_map_of_mem _ hb)
  rw [hN.stageCoordinate_eq_of_stageMap_eq hc hX hL hm hp hmap hdev hb hb',
    stageInEquiv_apply_snd 𝔫 hm q hb hb',
    Equiv.piFinsetUnionSplit_symm_apply_of_mem_right _ _ _ hin h]

end CoreLean.WilsonLoop.MinimiserConstants
