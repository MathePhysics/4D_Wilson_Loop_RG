module

public import CoreLean.WilsonLoop.Core.BoxFactorCovariance
public import CoreLean.WilsonLoop.Core.BoxPairReal

/-!
# The reference field of the box of a component at a pair, at a gauge field

For a component `X` of a label `ℓ` which is small and old, with its treated box `Λ_X`, the box at a
pair of `def:box-pair` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is formed for the
regions `X ⊃ Λ_X`, with the isometry `r` a signed permutation of the axes.  At a gauge field its
reference field `V_0[U]` is the map `V_0` of `def:box-fluctuation`(i): on the bonds of `𝐁_0` it is
the averages of the transform of `U^r_0` by `u_0`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsBoxPairCentreAt`: `CubeTestParams.IsBoxPairCentre` for the regions of
  the component.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.IsBoxPairCentre.boxPairReference_eq_averages`: `V_0[U]` is
  the averages of the transform of `U^r_0` by a given `u_0`.
* `CoreLean.WilsonLoop.Label.exists_boxPairReference_eq_averages_of_mem_bondsMeeting`: the values of
  `V_0[U]` on all the bonds on which it is formed.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_boxPairReference_eq_averages`: those on `𝐁_0` and
  `T^r_0`.  The right-hand side is the form in which the test `χ'` reads the
  reference data (`Label.IsSmallOld.boxFluctuationTest_boxReferenceData_gauge`).

## References

* Core, `def:box-pair` and the remark after it, `def:box-fluctuation`(i), `prop:box-general`(iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **`V_0[U]` is the averages of the transform of `U^r_0` by `u_0`** (Core, the remark after
`def:box-pair`), for a gauge transformation `u` with values in `G` as in
`IsBoxPairCentre.exists_boxGauge` and any continuation `F` of `U^r_0` to the torus: on the bonds of
the scale `n` with an end in `Λ_X`, and on those of a lower scale in `Λ_X`. -/
theorem CubeTestParams.IsBoxPairCentre.boxPairReference_eq_averages {P : CubeTestParams C G}
    {𝔱 : TransportRule G C.toScales} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ}
    {h : LatticeSymm (C.cellNum n)} {z : BoxPairCentre C n G} {B₃ : ℝ}
    (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃) {u : Site C.size → G.carrier}
    (hu : ∀ y, (u ((C.cells n hn).centre y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      P.boxPairGauge 𝔱 n hn Z Λ s h z z.outer.toConfig y)
    (hu' : ∀ b ∈ bondsIn Λ, z.field.toConfig.gauge (fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
        b.1 b.2 = AverageHolo.moveC 1 (((C.spacing 0 : ℝ) : ℂ) •
          P.boxForm n hn Λ z.field z.boxRadius z.bound) b.1 b.2)
    {F : GField G C.size}
    (hF : SupportField.restrict Z F = P.boxMinimiser 𝔱 n hn Z Λ s h z.outer)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hin : i ≤ n)
    (hb : b ∈ C.bondsMeeting i hi Λ) (hb' : i < n → b ∈ C.bondsWithin i hi Λ) :
    P.boxPairReference 𝔱 n hn Z Λ s h z z.outer.toConfig i b.1 b.2 =
      (Data.averages P.hr (F.gauge u) i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hbZ : b ∈ C.bondsWithin i hi Z := by
    obtain rfl | hlt := hin.eq_or_lt
    · exact H.isFreeDataRegion.bondsMeeting_subset_bondsWithin hb
    · exact Scales.bondsWithin_mono H.isFreeDataRegion.subset (hb' hlt)
  have hU : fieldAverage C.toScales P.hr i hi F b.1 b.2 =
      fieldAverage C.toScales P.hr i hi z.field b.1 b.2 := by
    have hcell := C.bondCells_subset hi (H.isFreeDataRegion.isUnion.of_dvd
      ((Scales.cells_side_dvd_cells hi hn hin).trans (C.cells_side_dvd_r hn)))
        (Scales.mem_bondsWithin.1 hbZ).1 (Scales.mem_bondsWithin.1 hbZ).2
    exact fieldAverage_apply_congr_of_bondCells _ _ hi b fun μ x hx hx' ↦
      congrFun (hF.trans H.restrict_field.symm) ⟨(μ, x), mem_bondsIn.2 ⟨hcell hx, hcell hx'⟩⟩
  rw [H.boxPairReference_eq hu hu' hi hin hb hb', Data.averages_apply_of_le _ _ hi,
    fieldAverage_gauge, GField.gauge, hU]
  rfl

namespace Label

variable (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
  (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)

/-- **The centre of the box at a pair for a component `X`** (Core, before `def:box-pair`):
`CubeTestParams.IsBoxPairCentre` for the regions `X ⊃ Λ_X`, the isometry `r` the signed permutation
`R` of the axes, and the number `s` of the critical set. -/
abbrev IsBoxPairCentreAt (z : BoxPairCentre C n G) (B₃ : ℝ) : Prop :=
  𝔫.cubeTest.IsBoxPairCentre 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z B₃

variable {ℓ P X 𝔫 R s}

/-- **At a gauge field the reference field of the box at a pair is the reference field of the box**
(Core, the remark after `def:box-pair`), on all the bonds on which it is formed: there is a gauge
transformation `u_0`, equal to `1` off `Λ_X`, whose values at the points of `T^{(n)}` are
`boxPairGauge`, such that on the bonds of `T^{(i)}`, `i < n`, with both ends in `Λ_X`, and on those
of `T^{(n)}` with an end in `Λ_X`, the map `V_0[U]` is the averages of the transform of `U^r_0` by
`u_0`.  The hypothesis `hG` says that the gauge transformation of the gauged move of `1` by `𝔸_0`
has values in `G`; for a small `𝔸_0` with values in `𝔤` it follows from
`lem:admissible-explicit`. -/
theorem exists_boxPairReference_eq_averages_of_mem_bondsMeeting {z : BoxPairCentre C n G} {B₃ : ℝ}
    (H : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃)
    (hG : ∀ x ∈ ℓ.treatedBox P.toOperationParams X,
      (𝔫.cubeTest.freeSeq n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)).moveGauge
        (𝔫.cubeTest.boxForm n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z.field z.boxRadius
          z.bound) 1 x ∈ G.carrier) :
    ∃ u : Site C.size → G.carrier, (∀ x ∉ ℓ.treatedBox P.toOperationParams X, u x = 1) ∧
      (∀ y, (u ((C.cells n ℓ.ord_le).centre y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
        𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z
            z.outer.toConfig y) ∧
      ∀ i hi b, i ≤ n → b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X) →
        (i < n → b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X)) →
        𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z
              z.outer.toConfig i b.1 b.2 =
          (Data.averages 𝔫.cubeTest.hr
            (((ℓ.boxMinimiserAt P X 𝔫 R s z.outer).extend 1).gauge u) i b.1 b.2 :
              (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨u, hu₁, hu₂, hu₃, hu₄⟩ := H.exists_boxGauge
  exact ⟨fun x ↦ ⟨u x, hu₄ hG x⟩, fun x hx ↦ Subtype.ext (hu₁ x hx), hu₂, fun i hi b hin hb hb' ↦
    H.boxPairReference_eq_averages hu₂ hu₃ (SupportField.restrict_extend _ _) hi hin hb hb'⟩

@[deprecated (since := "2026-12-27")]
alias exists_boxPairReference_eq_averages :=
  exists_boxPairReference_eq_averages_of_mem_bondsMeeting

/-- The bonds of `𝐁_0` and of the tree `T^r_0` have an end in `Λ_X`. -/
theorem IsSmallOld.mem_bondsMeeting_treatedBox_of_mem (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi) :
    b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X) :=
  hb.elim (fun h ↦ hX.boxTree_subset_bondsMeeting R i hi h) fun h ↦
    Scales.bondsMeeting_mono sdiff_subset ((hX.mem_boxBonds hL).1 h).2.1

/-- The bonds of `𝐁_0` and of the tree `T^r_0` below the scale `n` have both ends in `Λ_X`. -/
theorem IsSmallOld.mem_bondsWithin_treatedBox_of_mem (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi) (hin : i < n) :
    b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X) :=
  Scales.mem_bondsWithin.2 ⟨hX.centre_mem_treatedBox_of_mem hL hb hin (Sym2.mem_mk_left _ _),
    hX.centre_mem_treatedBox_of_mem hL hb hin (Sym2.mem_mk_right _ _)⟩

/-- `exists_boxPairReference_eq_averages_of_mem_bondsMeeting` on the bonds of `𝐁_0` and of the tree
`T^r_0`, where `def:box-fluctuation` reads the reference field. -/
theorem IsSmallOld.exists_boxPairReference_eq_averages (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {z : BoxPairCentre C n G} {B₃ : ℝ}
    (H : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃)
    (hG : ∀ x ∈ ℓ.treatedBox P.toOperationParams X,
      (𝔫.cubeTest.freeSeq n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)).moveGauge
        (𝔫.cubeTest.boxForm n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z.field z.boxRadius
          z.bound) 1 x ∈ G.carrier) :
    ∃ u : Site C.size → G.carrier, (∀ x ∉ ℓ.treatedBox P.toOperationParams X, u x = 1) ∧
      (∀ y, (u ((C.cells n ℓ.ord_le).centre y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
        𝔫.cubeTest.boxPairGauge 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z
            z.outer.toConfig y) ∧
      ∀ i hi b, b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
        𝔫.cubeTest.boxPairReference 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z
              z.outer.toConfig i b.1 b.2 =
          (Data.averages 𝔫.cubeTest.hr
            (((ℓ.boxMinimiserAt P X 𝔫 R s z.outer).extend 1).gauge u) i b.1 b.2 :
              (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := exists_boxPairReference_eq_averages_of_mem_bondsMeeting H hG
  exact ⟨u, hu₁, hu₂, fun i hi b hb ↦ hu₃ i hi b (hX.le_and_mem_bondsWithin_of_mem hL hb).1
    (hX.mem_bondsMeeting_treatedBox_of_mem hL hb) (hX.mem_bondsWithin_treatedBox_of_mem hL hb)⟩

end Label

end CoreLean.WilsonLoop
