module

public import CoreLean.WilsonLoop.Core.BoxFactorCovariance
public import CoreLean.WilsonLoop.Core.CentralBondPlaquettes
public import CoreLean.WilsonLoop.Core.ChainBoxFields
public import CoreLean.WilsonLoop.Core.ChainBoxRegularData
public import CoreLean.WilsonLoop.Core.OldRegionDistance
public import CoreLean.WilsonLoop.Core.OperationLocality

/-!
# The data `𝖵^c` of the chain are regular

The four sets of data of the chain of the 𝐑-operation (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-members`) are regular; this is the step "The
four sets of data" of the proof of `prop:chain-regular`.  This file has the data `𝖵^c` of
`U_{1,2}`, for the cut sequence on `W⁺`: the field `V₀` on the bonds of `T^{(n)}` with an end in a
box, `1` on the bonds of the scales below `n` with an end in `𝒵''` and none in `𝒲₁`, and the data
`V''` of the term on the others.

A plaquette of the data whose blocks miss the boxes is one of the old sequence and `V''`.  The
others lie in one component `X`, and there are the three cases of the Core.

* In the layer `n` the datum of a bond is `V₀`, near `V^r_Λ`, or, with both ends in `Z''_n`, the
  average of trivial data, `1`, and `V^r_Λ` is near `1` there.  So the plaquette is near one of
  `V^r_Λ` continued by `V''`, the field of `prop:box-background`(i).
* In a layer `i < n` the corners lie in `Z''_n`, and if no block meets `𝒲₁` the data are `1`.
* If a block meets `𝒲₁`, then `i ≤ h` and the corners lie in `W_h^{∼2}`.  There the domains of the
  cut sequence and those of the data `D_h` of `def:box-fluctuation`(v) are those of the label, and
  the two sets of data are equal.

The same case distinction gives the regularity of the data of the inner part of the cut sequence,
which are the fields of the term on the bonds with an end in `𝒲₁` and `1` on the others
(`lem:inner-regular`, "The data").

## Main definitions

* `CoreLean.WilsonLoop.Label.chainInnerData`: the data of the inner part.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_boxHalfSeq_Ω_iff_mem_reducedΩ`: the part of
  `lem:last-tests-supports`(iv) which is used, for the first sequence of the lemma.
* `CoreLean.WilsonLoop.Label.AreSmallOld.isRegularData_chainCutData`: the regularity of `𝖵^c`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.isRegularData_chainInnerData`: the regularity of the data
  of the inner part.

## Implementation notes

The bound of the data `D_h` is a hypothesis (`hh` of `isRegularData_chainCutData`), at the data `V`
of the statement.  The Core has these data in the gauge of `def:box-fluctuation`(iv), and reads the
bound off the test of `def:box-fluctuation`(v); so does
`IsSmallOld.isRegularData_boxHalfData_of_boxHalfFactor_ne_zero`.

## References

* Core, `prop:chain-regular` and its proof ("The four sets of data"), `lem:term-data`,
  `def:chain-members`(i), `lem:chain-sequences`(ii), `lem:last-tests-supports`(iv),
  `def:box-fluctuation`(v), `prop:box-background`(i), (iv), `lem:inner-regular`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace IsSmallOld

/-- **A block next to a point of `X \ Z''_j` does not meet `W_h^{∼1}`**, for `h < j ≤ n` (Core,
`lem:reduced-regions`(i), and the proof of `prop:chain-regular`: "if a bond concerned has an end in
`𝒲₁`, then `i ≤ h`"): the points of `W_h^{∼1}` are further than `2 a_j` from the complement of
`Z''_j`. -/
theorem two_mul_pow_lt_dinf_of_notMem_reducedRegion {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {j : ℕ}
    (hj : P.oldOrder n < j) (hjn : j ≤ n) {x y : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 1) (hy : y ∉ ℓ.reducedRegion P X j) :
    2 * C.L ^ j < Blocks.dinf x y := by
  have hM : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
  have hn₀ := hX.isActive.oldOrder_lt_baseOrder
  have e : ℓ.reducedRegion P X (P.oldOrder n + 1) = ℓ.oldNbhd X (P.oldOrder n) 3 := by
    rw [reducedRegion_of_le_baseOrder (Nat.lt_add_one _) hn₀ hX.oldOrder_lt, Nat.add_sub_cancel]
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | hj'
  · rw [Nat.succ_eq_add_one, e] at hy
    have h := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 1 2 x hx y (mem_compl.2 hy)
    have h₁ := C.two_mul_pow_le_M_mul_R_mul_pow (P.oldOrder n + 1) (P.oldOrder n + 1)
    have h₂ := pow_pos C.L_pos (P.oldOrder n + 1)
    rw [Nat.succ_eq_add_one]
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hx' : x ∈ ℓ.reducedRegion P X i :=
      hX.reducedRegion_mono (Nat.le_succ _) (Nat.lt_succ_iff.1 hj')
        (e ▸ oldNbhd_mono (by norm_num) hx)
    have h := hX.distGE_reducedRegion_succ hL (by omega) (by omega) x hx' y (mem_compl.2 hy)
    have h₁ : C.L ^ (i + 1) ≤ C.M * C.L ^ i := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hM
    rw [mul_assoc] at h
    omega

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **On `W_h^{∼2}` the sequence of the data `D_h` is the old sequence `Ω''_i`** (Core,
`lem:last-tests-supports`(iv), the statement for the first sequence `Ω^h_i` of the lemma,
`Label.boxHalfSeq`): a point of `W_h^{∼2}` lies in `Ω^h_i` if and only if it lies in `Ω''_i`, for
`i ≤ h`. -/
theorem mem_boxHalfSeq_Ω_iff_mem_reducedΩ (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {i : ℕ} (hi : i ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 2) :
    x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω i ↔ x ∈ ℓ.reducedΩ P.toOperationParams X i := by
  rw [reducedΩ_of_le_oldOrder hi]
  refine ⟨fun h ↦ DomainSeq.localisedSeq_Ω_subset _ h, fun h ↦ ?_⟩
  cases i with
  | zero => exact DomainSeq.Ω_zero (ℓ.boxHalfSeq P X 𝔫) ▸ mem_univ x
  | succ i => exact hX.mem_boxHalfSeq_Ω_succ hL hi hx h

end IsSmallOld

/-- `𝖵^c` is `1` at the bonds of the scales below `n` with both ends in a subset of `𝒵''` and none
in `𝒲₁`. -/
theorem chainCutData_eq_one_of_mem_bondsWithin {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {V W₀ : Data G C.toScales} {i : ℕ} (hi : i ≤ C.k)
    (hin : i < n) {A : Finset (Site C.size)} (hA : A ⊆ ℓ.chainReducedRegion P 𝒳)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsWithin i hi A)
    (hbW : b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1)) :
    ℓ.chainCutData P 𝒳 V W₀ i b.1 b.2 = 1 :=
  chainCutData_of_mem_chainCutTrivialBonds hi (mem_chainCutTrivialBonds.2
    ⟨hin, Scales.bondsWithin_subset_bondsMeeting _ (Scales.bondsWithin_mono hA hb), hbW⟩)

/-! ### The data of the inner part -/

section InnerData

variable (ℓ) in
/-- **The data of the inner part of the cut sequence** (Core, `lem:inner-regular`): the fields `F`
of the term on the bonds with an end in `𝒲₁`, and `1` on the other bonds.  In a component `X` they
are the data `D_h` of `def:box-fluctuation`(v) (`Label.boxHalfData`), and on the bonds of the layers
of the inner part they are the data `𝖵^c` of `def:chain-members`(i). -/
def chainInnerData (P : OperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (F : Data G C.toScales) : Data G C.toScales :=
  Data.piecewise (fun i hi ↦ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1)) F 1

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {F : Data G C.toScales}
  {i : ℕ} (hi : i ≤ C.k) {μ : Fin 4} {y : Site (C.cellNum i)}

theorem chainInnerData_of_mem (h : (μ, y) ∈ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1)) :
    ℓ.chainInnerData P 𝒳 F i μ y = F i μ y :=
  Data.piecewise_apply_of_mem hi h

theorem chainInnerData_of_notMem (h : (μ, y) ∉ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1)) :
    ℓ.chainInnerData P 𝒳 F i μ y = 1 :=
  Data.piecewise_apply_of_notMem hi h

end InnerData

namespace AreSmallOld

section Regions

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
include h𝒳 hX

/-- In a component `X` the set `𝒲_q` is `W_h^{∼q}(X)`, for `q ≤ 10`. -/
theorem mem_chainNbhd_iff_of_mem_unionSites {q : ℕ} (hq : q ≤ 10) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
    x ∈ ℓ.chainNbhd P 𝒳 q ↔ x ∈ ℓ.oldNbhd X (P.oldOrder n) q := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_chainNbhd.2 ⟨X, hX, h⟩⟩
  obtain ⟨Y, hY, hxY⟩ := mem_chainNbhd.1 h
  obtain rfl : Y = X := by
    by_contra hne
    exact disjoint_left.1 ((h𝒳 Y hY).disjoint_unionSites (h𝒳 X hX) hne)
      ((h𝒳 Y hY).oldNbhd_subset_unionSites le_rfl (h𝒳 Y hY).oldOrder_lt hq hxY) hx
  exact hxY

/-- In a component `X`, the points outside `Ω''_j`, `h < j`, are those of `Z''_j`. -/
theorem notMem_chainOldΩ_iff_of_mem_unionSites {j : ℕ} (hj : P.oldOrder n < j) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
    x ∉ ℓ.chainOldΩ P 𝒳 j ↔ x ∈ ℓ.reducedRegion P X j := by
  rw [h𝒳.mem_chainOldΩ_iff hX hx, mem_reducedΩ_iff_of_mem_unionSites hj hx, not_not]

/-- **A plaquette of a layer above `h` has no block which meets `𝒲₁`** (Core, the proof of
`prop:chain-regular`: "if a bond concerned has an end in `𝒲₁`, then `i ≤ h`"). -/
theorem notMem_chainNbhd_one_of_mem_plaqCells (hL : 28 ≤ C.L) {j : ℕ} {hj : j ≤ C.k}
    (hhj : P.oldOrder n < j) (hjn : j ≤ n) {p : Site (C.cellNum j) × Fin 4 × Fin 4}
    (hp : p.2.1 ≠ p.2.2) (hpX : C.plaqCells hj p ⊆ (C.pi n ℓ.ord_le).unionSites X)
    {x₀ : Site C.size} (hx₀ : x₀ ∈ C.plaqCells hj p) (hx₀Ω : x₀ ∈ ℓ.chainOldΩ P 𝒳 j)
    {x : Site C.size} (hx : x ∈ C.plaqCells hj p) : x ∉ ℓ.chainNbhd P 𝒳 1 := fun h ↦ by
  have h₁ := (h𝒳 X hX).two_mul_pow_lt_dinf_of_notMem_reducedRegion hL hhj hjn
    ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) (hpX hx)).1 h)
    fun h' ↦ (h𝒳.notMem_chainOldΩ_iff_of_mem_unionSites hX hhj (hpX hx₀)).2 h' hx₀Ω
  exact absurd (Scales.dinf_le_two_mul_of_mem_plaqCells hp hx hx₀) (not_le.2 h₁)

end Regions

variable [CompactSpace G.carrier] [NeZero N] {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  {𝔟 : BoundaryParams C G} (hL : 28 ≤ C.L) {V W₀ : Data G C.toScales}
  {VΛ : GField G (C.cellNum n)} {a η δ : ℝ} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The plaquettes of `𝖵^c` in the layer `n`, next to a box** (Core, the proof of
`prop:chain-regular`, "The four sets of data", the case `i = n`): the datum of a bond is within `δ`
of the field equal to `V^r_Λ` on the bonds with an end in a box and to `V''` on the others. -/
theorem plaqDev_chainCutData_self_le (hX : X ∈ 𝒳) (hδ : 0 ≤ δ)
    (hΛ : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η
      (ℓ.chainBoxData P.toOperationParams 𝒳 V VΛ n))
    (hW₀ : ℓ.IsNearBoxFields P.toOperationParams 𝒳 W₀ VΛ δ)
    {p : Site (C.cellNum n) × Fin 4 × Fin 4} (hp : p ∈ cutSeq[h𝒳, hL, 𝔟].layerPlaquettes n ℓ.ord_le)
    (hpX : C.plaqCells ℓ.ord_le p ⊆ (C.pi n ℓ.ord_le).unionSites X) :
    (plaqDev (dataPlaqField 𝔟.hr cutSeq[h𝒳, hL, 𝔟] (ℓ.chainCutData P.toOperationParams 𝒳 V W₀)
      n ℓ.ord_le) p : ℝ) ≤ η + 4 * δ := by
  obtain ⟨hlt, ⟨x₀, hx₀, hx₀Ω⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hhn := (h𝒳 X hX).oldOrder_lt
  rw [chainCutSeq_Ω, chainCutΩ_of_gt hhn] at hx₀Ω
  refine (GField.plaqDev_le_add_of_bondDeviation_le hδ fun b hb ↦ ?_).trans
    (add_le_add_left (hΛ p (mem_plaquettesIn.2 ⟨hlt, fun y hy ↦
      CubeGrid.mem_pointsIn.2 (hpX (Scales.centre_mem_plaqCells hy))⟩)) _)
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have hc₁ := Scales.centre_mem_plaqCells (hj := ℓ.ord_le) hb₁
  have hc₂ := Scales.centre_mem_plaqCells (hj := ℓ.ord_le) hb₂
  by_cases hbΩ : (C.cells n ℓ.ord_le).centre b.2 ∈ cutSeq[h𝒳, hL, 𝔟].Ω n ∨
      (C.cells n ℓ.ord_le).centre (b.2 + unit _ b.1) ∈ cutSeq[h𝒳, hL, 𝔟].Ω n
  · rw [bondDeviation_congr (dataPlaqField_apply_of_mem _ _ _ _ hbΩ) rfl]
    by_cases hbΛ : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
    · rw [bondDeviation_congr (chainCutData_self_of_mem hbΛ) (chainBoxData_self_of_mem hbΛ)]
      exact hW₀.bondDeviation_reference_le b hbΛ
    · rw [bondDeviation_congr (h𝒳.chainCutData_of_notMem ℓ.ord_le hbΛ)
        (chainBoxData_of_notMem ℓ.ord_le hbΛ), bondDeviation_self]
      exact zero_le
  · -- both ends lie in `Z''_n`: the average of trivial data
    have hΩ := hbΩ
    rw [chainCutSeq_Ω, chainCutΩ_of_gt hhn, not_or] at hΩ
    have hZ := hΩ.imp (h𝒳.notMem_chainOldΩ_iff_of_mem_unionSites hX hhn (hpX hc₁)).1
      (h𝒳.notMem_chainOldΩ_iff_of_mem_unionSites hX hhn (hpX hc₂)).1
    have hbZ : C.bondCells ℓ.ord_le b ⊆ ℓ.chainReducedRegion P.toOperationParams 𝒳 :=
      (C.bondCells_subset ℓ.ord_le (((h𝒳 X hX).isUnion_reducedRegion hhn le_rfl).of_dvd
        (C.cells_side_dvd_pi _)) hZ.1 hZ.2).trans fun x hx ↦ mem_chainReducedRegion.2 ⟨X, hX, hx⟩
    have hbp : C.bondCells ℓ.ord_le b ⊆ C.plaqCells ℓ.ord_le p :=
      C.bondCells_subset ℓ.ord_le (C.isUnion_plaqCells _ p) hc₁ hc₂
    have hbΛ : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳) :=
      Scales.mem_bondsWithin.2
        ⟨h𝒳.chainReducedRegion_subset_treatedBoxRegion (hbZ (C.centre_mem_bondCells_left _ b)),
          h𝒳.chainReducedRegion_subset_treatedBoxRegion (hbZ (C.centre_mem_bondCells_right _ b))⟩
    have h1 : dataPlaqField 𝔟.hr cutSeq[h𝒳, hL, 𝔟] (ℓ.chainCutData P.toOperationParams 𝒳 V W₀)
        n ℓ.ord_le b.1 b.2 = 1 := by
      refine (dataPlaqField_apply_congr_of_eqOn_bondCells (V' := 1) (fun h ↦ absurd h hbΩ)
        fun i hi hin c hc ↦ ?_).trans (by rw [dataPlaqField_one]; rfl)
      refine chainCutData_eq_one_of_mem_bondsWithin hi hin hbZ hc fun h ↦ ?_
      obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hc
      have key {x} (hx : x ∈ C.bondCells ℓ.ord_le b) :=
        h𝒳.notMem_chainNbhd_one_of_mem_plaqCells hX hL hhn le_rfl hlt.ne hpX
          (C.plaqCornerSites_subset_plaqCells _ p hx₀) hx₀Ω (hbp hx)
      exact (Scales.mem_bondsMeeting.1 h).elim (key h₁) (key h₂)
    rw [bondDeviation_congr (V' := 1) h1 (chainBoxData_self_of_mem
      (Scales.bondsWithin_subset_bondsMeeting _ hbΛ)), bondDeviation_comm]
    refine (bondDeviation_le_ofReal_iff_norm_sub_le (W := 1) hδ).2 ?_
    exact hW₀.norm_background_sub_one_le b hbΛ

include h𝒳 hL in
omit [NeZero N] in
/-- **A plaquette with a block which meets `𝒲₁`, of data which are `D_h` near it** (Core, the proof
of `prop:chain-regular`, "The four sets of data", the last of the three cases, and that of
`lem:inner-regular`, "The data"), for any sequence `D` which has near `𝒲₁` the domains `Ω''_i`,
`i ≤ h`.  The layer of the plaquette is `j ≤ h`, and in the component `X` its corners lie in
`W_h^{∼2}`, where the domains are also those of the data `D_h` of `def:box-fluctuation`(v); if the
data equal `D_h` at the bonds within the blocks of the plaquette, it is at most `a`. -/
theorem plaqDev_le_of_eqOn_boxHalfData (hX : X ∈ 𝒳) {𝔫 : StageNumbers C G}
    {Y : Finset (Site C.size)}
    (hh : IsRegularData 𝔟.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3 ∩ Y)
      (ℓ.boxHalfData P X V) a) {e R : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
    (hD : ∀ {i x}, (∃ z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 1,
      Blocks.dinf x z ≤ 2 * C.L ^ P.oldOrder n) → i ≤ P.oldOrder n →
        (x ∈ D.Ω i ↔ x ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 i))
    {V' : Data G C.toScales} {j : ℕ} {hj : j ≤ C.k} (hjh : j ≤ P.oldOrder n)
    {p : Site (C.cellNum j) × Fin 4 × Fin 4} (hp : p ∈ D.layerPlaquettes j hj)
    (hpX : C.plaqCells hj p ⊆ (C.pi n ℓ.ord_le).unionSites X)
    (hpP : DomainSeq.plaqCornerSites j hj p ⊆ Y) {z : Site C.size}
    (hz : z ∈ C.plaqCells hj p) (hzW : z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 1)
    (hV' : ∀ i (hi : i ≤ C.k), i ≤ j → ∀ b ∈ C.bondsWithin i hi (C.plaqCells hj p),
      V' i b.1 b.2 = ℓ.chainInnerData P.toOperationParams 𝒳 V i b.1 b.2) :
    (plaqDev (dataPlaqField 𝔟.hr D V' j hj) p : ℝ) ≤ a := by
  obtain ⟨hlt, -, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hcell {x} (hx : x ∈ DomainSeq.plaqCornerSites j hj p) : x ∈ C.plaqCells hj p :=
    C.plaqCornerSites_subset_plaqCells hj p hx
  have hd {y} (hy : y ∈ C.plaqCells hj p) : Blocks.dinf y z ≤ 2 * C.L ^ P.oldOrder n :=
    (Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne hy hz).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hjh))
  have hpW₂ : C.plaqCells hj p ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 := fun y hy ↦
    (h𝒳 X hX).mem_oldNbhd_two_of_dinf_le
      ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) (hpX hz)).1 hzW) (hd hy)
  have hΩ {i : ℕ} (hi : i ≤ P.oldOrder n) {x} (hx : x ∈ DomainSeq.plaqCornerSites j hj p) :
      x ∈ D.Ω i ↔ x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω i := by
    rw [(h𝒳 X hX).mem_boxHalfSeq_Ω_iff_mem_reducedΩ hL 𝔫 hi (hpW₂ (hcell hx)),
      ← h𝒳.mem_chainOldΩ_iff hX (hpX (hcell hx))]
    exact hD ⟨z, hzW, hd (hcell hx)⟩ hi
  refine hh.plaqDev_le_of_eqOn_plaqCells hp (fun x hx ↦ mem_inter.2 ⟨oldNbhd_mono (by norm_num)
    (hpW₂ (hcell hx)), hpP hx⟩) (fun x hx ↦ hΩ hjh hx) (fun x hx hxΩ ↦ ?_) fun i hi hij b hb ↦ ?_
  · refine (hΩ (not_lt.1 fun h ↦ ?_) hx).2 hxΩ
    rw [show (ℓ.boxHalfSeq P X 𝔫).Ω (j + 1) = ∅ from DomainSeq.localisedSeq_Ω_of_lt h] at hxΩ
    exact notMem_empty _ hxΩ
  · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    have hiff : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P.toOperationParams 𝒳 1) ↔
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) := by
      rw [Scales.mem_bondsMeeting, Scales.mem_bondsMeeting,
        h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) (hpX h₁),
        h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) (hpX h₂)]
    rw [hV' i hi hij b hb]
    by_cases hbW : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P.toOperationParams 𝒳 1)
    · rw [chainInnerData_of_mem hi hbW, boxHalfData_of_mem hi (hiff.1 hbW)]
    · rw [chainInnerData_of_notMem hi hbW, boxHalfData_of_notMem hi (mt hiff.2 hbW)]

omit [NeZero N] in
/-- **The plaquettes of `𝖵^c` below the layer `n`, with a block which meets `𝒲₁`** (Core, the proof
of `prop:chain-regular`, "The four sets of data", the last of the three cases): the layer is at most
`h`, the corners lie in `W_h^{∼2}`, and there the domains and the data of the cut sequence are those
of the data `D_h` of `def:box-fluctuation`(v), which are regular with `a`. -/
theorem plaqDev_chainCutData_le_of_mem_chainNbhd_one (hX : X ∈ 𝒳) {𝔫 : StageNumbers C G}
    (hh : IsRegularData 𝔟.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
      (ℓ.boxHalfData P X V) a) {j : ℕ} {hj : j ≤ C.k} (hjn : j < n)
    {p : Site (C.cellNum j) × Fin 4 × Fin 4} (hp : p ∈ cutSeq[h𝒳, hL, 𝔟].layerPlaquettes j hj)
    (hpX : C.plaqCells hj p ⊆ (C.pi n ℓ.ord_le).unionSites X)
    (hpP : DomainSeq.plaqCornerSites j hj p ⊆ ℓ.supportPlus)
    (hpZ : C.plaqCells hj p ⊆ ℓ.chainReducedRegion P.toOperationParams 𝒳) {z : Site C.size}
    (hz : z ∈ C.plaqCells hj p) (hzW : z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 1) :
    (plaqDev (dataPlaqField 𝔟.hr cutSeq[h𝒳, hL, 𝔟] (ℓ.chainCutData P.toOperationParams 𝒳 V W₀)
      j hj) p : ℝ) ≤ a := by
  obtain ⟨hlt, ⟨x₀, hx₀, hx₀Ω⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hjh : j ≤ P.oldOrder n := not_lt.1 fun h ↦
    h𝒳.notMem_chainNbhd_one_of_mem_plaqCells hX hL h hjn.le hlt.ne hpX
      (C.plaqCornerSites_subset_plaqCells hj p hx₀) (chainCutΩ_subset_chainOldΩ j hx₀Ω) hz hzW
  refine h𝒳.plaqDev_le_of_eqOn_boxHalfData hL hX (Y := ℓ.supportPlus) hh
    (fun hx _ ↦ h𝒳.mem_chainCutΩ_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le (Or.inl hx) _) hjh hp hpX hpP hz
      hzW
    fun i hi hij b hb ↦ ?_
  by_cases hbW : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P.toOperationParams 𝒳 1)
  · rw [chainInnerData_of_mem hi hbW]
    exact chainCutData_of_notMem_of_notMem hi
      (fun h ↦ (hij.trans_lt hjn).ne (mem_chainBoxBonds.1 h).1)
      fun h ↦ (mem_chainCutTrivialBonds.1 h).2.2 hbW
  · rw [chainInnerData_of_notMem hi hbW]
    exact chainCutData_eq_one_of_mem_bondsWithin hi (hij.trans_lt hjn) hpZ hb hbW

omit [NeZero N] in
/-- **The data of the inner part are regular** (Core, the proof of `lem:inner-regular`, "The data"),
on every subset of `Y`, with the constant `a` of the data `D_h` on `W_h^{∼3} ∩ Y`.  A plaquette of
the inner part has a layer `i ≤ h`.  If none of the bonds concerned has an end in `𝒲₁`, all the data
which enter are `1`; otherwise they are `D_h`, and near `𝒲₁` the inner part has the domains of the
old sequence. -/
theorem isRegularData_chainInnerData_on {𝔫 : StageNumbers C G} {Y : Finset (Site C.size)}
    (h𝔫 : 𝔟.toCubeTestParams = 𝔫.cubeTest) (ha : 0 ≤ a)
    (hh : ∀ X ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.oldNbhd X (P.oldOrder n) 3 ∩ Y) (ℓ.boxHalfData P X V) a) {W : Finset (Site C.size)}
    (hWP : W ⊆ Y) :
    IsRegularData 𝔟.hr (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM) W
      (ℓ.chainInnerData P.toOperationParams 𝒳 V) a := by
  intro j hj p hp hpW
  obtain ⟨hlt, ⟨x₀, hx₀, hx₀Ω⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hjh : j ≤ P.oldOrder n := not_lt.1 fun h ↦ by
    rw [chainInnerSeq, DomainSeq.localisedSeq_Ω_of_lt h] at hx₀Ω
    exact notMem_empty _ hx₀Ω
  by_cases hW : ∃ z ∈ C.plaqCells hj p, z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 1
  · obtain ⟨z, hz, hzW⟩ := hW
    obtain ⟨X, hX, hzX⟩ := mem_treatedBoxRegion.1 <|
      h𝒳.chainReducedRegion_subset_treatedBoxRegion <|
        h𝒳.chainNbhd_three_subset_chainReducedRegion <| chainNbhd_mono (by norm_num) hzW
    have hhn := (h𝒳 X hX).oldOrder_lt
    refine h𝒳.plaqDev_le_of_eqOn_boxHalfData hL hX (𝔫 := 𝔫) (Y := Y) (by rw [h𝔫]; exact hh X hX)
      (fun {i x} hx _ ↦ ?_) hjh hp ((h𝒳 X hX).plaqCells_subset_unionSites (hjh.trans hhn.le)
        hlt.ne hz hzX) (fun _ hx ↦ hWP (hpW hx)) hz hzW fun _ _ _ _ _ ↦ rfl
    rcases i.eq_zero_or_pos with rfl | hi
    · simp [chainOldΩ_zero, DomainSeq.Ω_zero]
    obtain ⟨z', hz', hxz'⟩ := hx
    rw [h𝒳.chainInnerSeq_Ω hL 𝔟.eMc_le_eM hi, mem_inter, and_iff_left_of_imp]
    · exact h𝒳.mem_chainCutΩ_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le (Or.inl ⟨z', hz', hxz'⟩) i
    · obtain ⟨X', hX', hzX'⟩ := mem_chainNbhd.1 hz'
      exact fun _ ↦ mem_chainNbhd.2 ⟨X', hX', (h𝒳 X' hX').mem_oldNbhd_two_of_dinf_le hzX' hxz'⟩
  · refine ((isRegularData_one _ _ univ).mono ha).plaqDev_le_of_eqOn_plaqCells hp
      (subset_univ _) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ id) fun i hi hij b hb ↦ ?_
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    exact chainInnerData_of_notMem hi fun h ↦
      (Scales.mem_bondsMeeting.1 h).elim (hW ⟨_, h₁, ·⟩) (hW ⟨_, h₂, ·⟩)

omit [NeZero N] in
/-- Regularity on the full neighbourhood of each box gives regularity on any inner support. -/
theorem isRegularData_chainInnerData {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔟.toCubeTestParams = 𝔫.cubeTest) (ha : 0 ≤ a)
    (hh : ∀ X ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.oldNbhd X (P.oldOrder n) 3) (ℓ.boxHalfData P X V) a) (W : Finset (Site C.size)) :
    IsRegularData 𝔟.hr (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM) W
      (ℓ.chainInnerData P.toOperationParams 𝒳 V) a :=
  h𝒳.isRegularData_chainInnerData_on (𝔟 := 𝔟) hL h𝔫 ha
    (fun X hX ↦ by rw [inter_univ]; exact hh X hX) (subset_univ W)

/-- **The data `𝖵^c` are regular on `W⁺` for the cut sequence** (Core, the proof of
`prop:chain-regular`, "The four sets of data").  The hypotheses are

* `hV`: the data `V = V''` of the term are regular on `W⁺` for the old sequence, with `a`
  (`lem:term-data`);
* `hh`: the data `D_h` of `V` are regular on `W_h^{∼3} ∩ W⁺` for the sequence of the label localised
  to this set, with `a` (the condition of the test of `def:box-fluctuation`(v), for the data in the
  gauge of `def:box-fluctuation`(iv));
* `hΛ`: the field equal to `V^r_Λ` on the bonds of `T^{(n)}` with an end in a box and to `V''` on
  the others has its plaquettes in every component at most `η` (`prop:box-background`(i));
* `hW₀`: the field `V₀` of the boxes is within `δ` of `V^r_Λ`, and `V^r_Λ` within `δ` of `1`
  (`prop:box-background`(iv), `prop:box-pair`). -/
theorem isRegularData_chainCutData {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔟.toCubeTestParams = 𝔫.cubeTest) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hV : IsRegularData 𝔟.hr (h𝒳.chainOldSeq hL) ℓ.supportPlus V a)
    (hh : ∀ X ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X V) a)
    (hΛ : ∀ X ∈ 𝒳, C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) η
      (ℓ.chainBoxData P.toOperationParams 𝒳 V VΛ n))
    (hW₀ : ℓ.IsNearBoxFields P.toOperationParams 𝒳 W₀ VΛ δ) :
    IsRegularData 𝔟.hr cutSeq[h𝒳, hL, 𝔟] ℓ.supportPlus (ℓ.chainCutData P.toOperationParams 𝒳 V W₀)
      (max a (η + 4 * δ)) := by
  intro j hj p hp hpW
  obtain ⟨hlt, ⟨x₀, hx₀, hx₀Ω⟩, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hcell {x} (hx : x ∈ DomainSeq.plaqCornerSites j hj p) : x ∈ C.plaqCells hj p :=
    C.plaqCornerSites_subset_plaqCells hj p hx
  have hx₀old := chainCutΩ_subset_chainOldΩ j hx₀Ω
  have hjn : j ≤ n := not_lt.1 fun h ↦ by simp [chainOldΩ_of_gt h] at hx₀old
  by_cases hX : ∃ X ∈ 𝒳, ∃ x ∈ C.plaqCells hj p, x ∈ ℓ.treatedBox P.toOperationParams X
  swap
  · -- the blocks miss the boxes
    have hΛx {x} (hx : x ∈ C.plaqCells hj p) : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 :=
      fun h ↦ hX <| let ⟨X, hX', hxX⟩ := mem_treatedBoxRegion.1 h; ⟨X, hX', x, hx, hxX⟩
    have hΩ (i : ℕ) (x) (hx : x ∈ DomainSeq.plaqCornerSites j hj p) :
        x ∈ cutSeq[h𝒳, hL, 𝔟].Ω i ↔ x ∈ (h𝒳.chainOldSeq hL).Ω i :=
      h𝒳.mem_chainCutΩ_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le (Or.inr fun h ↦ hΛx (hcell hx)
        (h𝒳.chainReducedRegion_subset_treatedBoxRegion
          (h𝒳.chainNbhd_three_subset_chainReducedRegion h))) i
    refine (hV.plaqDev_le_of_eqOn_plaqCells hp hpW (hΩ j) (fun x hx ↦ (hΩ (j + 1) x hx).2)
      fun i hi _ b hb ↦ ?_).trans (le_max_left _ _)
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    exact h𝒳.chainCutData_of_notMem hi fun h ↦
      (Scales.mem_bondsMeeting.1 h).elim (hΛx h₁) (hΛx h₂)
  obtain ⟨X, hX, x, hx, hxΛ⟩ := hX
  have hpX := (h𝒳 X hX).plaqCells_subset_unionSites hjn hlt.ne hx hxΛ
  rcases hjn.eq_or_lt with rfl | hjn
  · exact (h𝒳.plaqDev_chainCutData_self_le hL hX hδ (hΛ X hX) hW₀ hp hpX).trans (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  have hhn := (h𝒳 X hX).oldOrder_lt
  -- the corners lie in `Z''_n`
  have hpZ : C.plaqCells hj p ⊆ ℓ.reducedRegion P.toOperationParams X n := by
    have hU := ((h𝒳 X hX).isUnion_reducedRegion hhn le_rfl).of_dvd
      ((Scales.cells_side_dvd_cells hj ℓ.ord_le hjn.le).trans (C.cells_side_dvd_pi _))
    refine (Scales.plaqCells_subset_iff hU).2 fun y hy ↦ ?_
    refine (h𝒳.notMem_chainOldΩ_iff_of_mem_unionSites hX hhn (hpX (hcell hy))).1 fun hyΩ ↦ ?_
    refine hno y hy ((h𝒳.mem_chainCutΩ_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le (Or.inr fun h ↦ ?_)
      (j + 1)).2 ((h𝒳.chainOldSeq hL).Ω_anti hjn hyΩ))
    obtain ⟨Y, hY, hyY⟩ := mem_chainReducedRegion.1 (h𝒳.chainNbhd_three_subset_chainReducedRegion h)
    exact (h𝒳.notMem_chainOldΩ_iff_of_mem_unionSites hY (h𝒳 Y hY).oldOrder_lt
      ((h𝒳 Y hY).treatedBox_subset_unionSites
        ((h𝒳 Y hY).reducedRegion_self_subset_treatedBox hyY))).2 hyY hyΩ
  have hpZ' : C.plaqCells hj p ⊆ ℓ.chainReducedRegion P.toOperationParams 𝒳 :=
    fun x hx ↦ mem_chainReducedRegion.2 ⟨X, hX, hpZ hx⟩
  by_cases hW : ∃ z ∈ C.plaqCells hj p, z ∈ ℓ.chainNbhd P.toOperationParams 𝒳 1
  · -- a block meets `𝒲₁`: the data are `D_h`
    obtain ⟨z, hz, hzW⟩ := hW
    exact h𝒳.plaqDev_chainCutData_le_of_mem_chainNbhd_one hL hX (𝔫 := 𝔫)
      (by rw [h𝔫]; exact hh X hX) hjn hp hpX hpW hpZ' hz hzW
  -- no block meets `𝒲₁`: the data are trivial
  refine ((isRegularData_one _ _ univ).mono ha).plaqDev_le_of_eqOn_plaqCells hp
    (subset_univ _) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ id) fun i hi hij b hb ↦ ?_
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  exact chainCutData_eq_one_of_mem_bondsWithin hi (hij.trans_lt hjn) hpZ' hb fun h ↦
    (Scales.mem_bondsMeeting.1 h).elim (hW ⟨_, h₁, ·⟩) (hW ⟨_, h₂, ·⟩)

end AreSmallOld

end Label

end CoreLean.WilsonLoop
