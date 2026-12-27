module

public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.OperationFactors

/-!
# The functions of `V_n` in the factor of the box read the field in `X` only

The factor `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}` of the box of a small and old component `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(i)) reads the field `V_n` through
`χ_{n,Λ}`, through the configuration `U^r_0 = U_{n,X}(V^r_Λ)` of `def:box-background`(iii), whose
transform by `u₀` gives the reference data of `def:box-fluctuation`(i), and through the condition
that `U^r_0` is defined.  All three are functions of `V_n` on the bonds of `T^{(n)}` in `X`, since
the minimiser with free data `U_{n,X}` is (`CubeTestParams.IsFreeLocal`,
`Core/BoxWeightLocality.lean`).

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.IsFreeLocal.boxMinimiser_congr`,
  `CoreLean.WilsonLoop.CubeTestParams.IsFreeLocal.isBoxDefined_congr`,
  `CoreLean.WilsonLoop.CubeTestParams.IsFreeLocal.boxTest_congr`: `U^r_0`, its domain and
  `f_{n,Λ}` read the field on the bonds in `Z` only, the last with no end in `Λ`.
* `Label.boxReferenceField_congr`, `Label.boxReferenceData_congr`, `Label.isBoxDefinedAt_congr`,
  `Label.boxTestFactorAt_congr`: the case of a small and old component, all for fields which agree
  on the bonds in `X`;
  `Label.boxTestFactorAt_congr_of_notMem`: `χ_{n,Λ}` does not read the bonds with an end in `Λ_X`.

## References

* Core, `sec:free-data`, `def:box-background`(i), (iii), `def:box-fluctuation`(i),
  `def:r-operation`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ T : Finset (Site C.size)}

/-- **`f_{n,Λ}(V_n)` reads the field on the bonds in `Z` with no end in `Λ` only** (Core,
`def:box-background`(i), with `sec:free-data`). -/
theorem IsFreeLocal.boxTest_congr (hloc : P.IsFreeLocal 𝔱 n hn Z) {V V' : GField G (C.cellNum n)}
    (h : ∀ b ∈ C.bondsWithin n hn Z, b ∉ C.bondsMeeting n hn Λ → V b.1 b.2 = V' b.1 b.2) :
    P.boxTest 𝔱 n hn Z Λ T V = P.boxTest 𝔱 n hn Z Λ T V' := by
  have key {V V' : GField G (C.cellNum n)}
      (h : ∀ b ∈ C.bondsWithin n hn Z, b ∉ C.bondsMeeting n hn Λ → V b.1 b.2 = V' b.1 b.2) :
      P.boxTest 𝔱 n hn Z Λ T V' ≤ P.boxTest 𝔱 n hn Z Λ T V := by
    refine le_iInf₂ fun W hW ↦ le_iInf fun hdef ↦ ?_
    have hWW : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) W
        (GField.glue _ (GField.restrict (C.bondsMeeting n hn Λ) W) V') := fun b hb ↦ by
      by_cases hbB : (b.1, b.2) ∈ C.bondsMeeting n hn Λ
      · rw [GField.glue_of_mem hbB]
        rfl
      · rw [GField.glue_of_notMem hbB, hW b hbB, h b (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb)
          hbB]
    rw [hloc.freeMinimiser_congr hWW]
    exact boxTest_le (GField.glue_mem_extensions _ _ _) ((hloc.isFreeDefined_congr hWW).1 hdef)
  exact (key fun b hb hbΛ ↦ (h b hb hbΛ).symm).antisymm (key h)

variable {s : ℝ} {h : LatticeSymm (C.cellNum n)} {V V' : GField G (C.cellNum n)}

/-- **The background `V^r_Λ` on the bonds in `Z` reads the field there only** (Core,
`def:box-background`(iii) with `sec:free-data`): on the bonds with an end in `Λ` this is
`IsFreeLocal.boxBackground_congr`, elsewhere `V^r_Λ` is the field. -/
theorem IsFreeLocal.eqOnBondsIn_boxBackground (hloc : P.IsFreeLocal 𝔱 n hn Z)
    (hΛ : C.bondsMeeting n hn Λ ⊆ C.bondsWithin n hn Z)
    (hV : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V') :
    EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z)
      (P.boxBackground 𝔱 n hn Z Λ s h V) (P.boxBackground 𝔱 n hn Z Λ s h V') := fun b hb ↦ by
  by_cases hbΛ : b ∈ C.bondsMeeting n hn Λ
  · exact hloc.boxBackground_congr hΛ hV hbΛ
  · exact (boxBackground_mem_extensions b hbΛ).trans
      ((hV b hb).trans (boxBackground_mem_extensions b hbΛ).symm)

/-- **`U^r_0 = U_{n,Z}(V^r_Λ)` reads the field on the bonds in `Z` only** (Core,
`def:box-background`(iii) with `sec:free-data`). -/
theorem IsFreeLocal.boxMinimiser_congr (hloc : P.IsFreeLocal 𝔱 n hn Z)
    (hΛ : C.bondsMeeting n hn Λ ⊆ C.bondsWithin n hn Z)
    (hV : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V') :
    P.boxMinimiser 𝔱 n hn Z Λ s h V = P.boxMinimiser 𝔱 n hn Z Λ s h V' :=
  hloc.freeMinimiser_congr (hloc.eqOnBondsIn_boxBackground hΛ hV)

/-- **Whether `U^r_0` is defined depends on the field on the bonds in `Z` only** (Core,
`def:box-background`(iii) with `sec:free-data`). -/
theorem IsFreeLocal.isBoxDefined_congr (hloc : P.IsFreeLocal 𝔱 n hn Z)
    (hΛ : C.bondsMeeting n hn Λ ⊆ C.bondsWithin n hn Z)
    (hV : EqOnBondsIn (n := C.cellNum n) ((C.cells n hn).pointsIn Z) V V') :
    P.IsBoxDefined 𝔱 n hn Z Λ s h V ↔ P.IsBoxDefined 𝔱 n hn Z Λ s h V' :=
  and_congr (hloc.hasBoxBackground_congr hV)
    (hloc.isFreeDefined_congr (hloc.eqOnBondsIn_boxBackground hΛ hV))

end CubeTestParams

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) {𝔫 : StageNumbers C G} {V V' : GField G (C.cellNum n)}
include hX

/-- **`χ_{n,Λ}` reads the field on the bonds in `X` with no end in `Λ_X` only** (Core,
`def:box-background`(i)), for a small and old component `X`. -/
theorem boxTestFactorAt_congr_of_notMem
    (h : ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      b ∉ ℓ.treatedBoxBonds P X → V b.1 b.2 = V' b.1 b.2) :
    ℓ.boxTestFactorAt P X 𝔫 V = ℓ.boxTestFactorAt P X 𝔫 V' := by
  rw [boxTestFactorAt, boxTestFactorAt, CubeTestParams.boxTestFactor, CubeTestParams.boxTestFactor,
    (hX.isFreeLocal 𝔫.cubeTest 𝔫.𝔱).boxTest_congr h]

variable {R : SignedPerm (Fin 4)} {s : ℝ}
  (h : EqOnBondsIn (n := C.cellNum n)
    ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites X)) V V')
include h

/-- **`χ_{n,Λ}` reads the field on the bonds in `X` only** (Core, `def:box-background`(i)). -/
theorem boxTestFactorAt_congr : ℓ.boxTestFactorAt P X 𝔫 V = ℓ.boxTestFactorAt P X 𝔫 V' :=
  boxTestFactorAt_congr_of_notMem hX fun b hb _ ↦ h b (Scales.mem_bondsWithin_iff_mem_bondsIn.1 hb)

/-- **Whether `U^r_0` of the box of `X` is defined depends on the field on the bonds in `X` only**
(Core, `def:box-background`(iii)). -/
theorem isBoxDefinedAt_congr :
    ℓ.IsBoxDefinedAt P X 𝔫 R s V ↔ ℓ.IsBoxDefinedAt P X 𝔫 R s V' :=
  (hX.isFreeLocal 𝔫.cubeTest 𝔫.𝔱).isBoxDefined_congr hX.treatedBoxBonds_subset_bondsWithin h

/-- **The reference field `U^♮_0` of the box of `X` reads the field on the bonds in `X` only**
(Core, `def:box-fluctuation`(i)): it is a function of `U^r_0`. -/
theorem boxReferenceField_congr :
    ℓ.boxReferenceField P X 𝔫 R s V = ℓ.boxReferenceField P X 𝔫 R s V' := by
  rw [boxReferenceField, boxReferenceField, boxMinimiserAt, boxMinimiserAt,
    (hX.isFreeLocal 𝔫.cubeTest 𝔫.𝔱).boxMinimiser_congr hX.treatedBoxBonds_subset_bondsWithin h]

/-- **The reference data of the box of `X` read the field on the bonds in `X` only** (Core,
`def:box-fluctuation`(i)). -/
theorem boxReferenceData_congr :
    ℓ.boxReferenceData P X 𝔫 R s V = ℓ.boxReferenceData P X 𝔫 R s V' := by
  rw [boxReferenceData, boxReferenceData, boxReferenceField_congr hX h]

end Label

end WilsonLoop

end CoreLean
