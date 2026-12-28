module

public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.LayerLocality
public import CoreLean.WilsonLoop.Core.StageInvariance

/-!
# The data of the label at the new background

`lem:label-data-background` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) says that the
recursion of `def:label-data`, at the new background and the fields of a term, gives back the data
and the configurations `U^{(m)}_{n,X}` of the stages (`def:successive-sequences`(iii)).  The proof
is a downward induction on the stage `m`, and this file proves it from its first case, the data of
the last stage: if the initial data of the recursion agree with the data of `U^{(N)}_{n,X}` on the
bonds of the layers, and the coordinates are the `g_jB_j` of `def:preparatory-tests`(v), then for
every `m` the data `𝖵^{(m)}_X` agree with the data of `U^{(m)}_{n,X}` on the bonds of the layers
with both ends in `X`, and `c^{(m)}_X = U^{(m)}_{n,X}`.

The first case is a statement on the box at a pair (`def:box-pair`, `def:label-data`(i)), whose
values at the new background are the remark after that definition.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.labelCoordinates`: the coordinates `g_jB_j` of all stages at
  the data `V` of the label.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsStageCoordinate`: the relation between the data of a stage
  and coordinates of its field.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.stageLocalData_stageNext_apply`: on the bonds common to two
  successive sequences localised to `X` the data of `U^{(m)}_{n,X}` and `U^{(m+1)}_{n,X}` agree.
* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_stageFineBonds_or_realStageStep_apply`: on these bonds
  the step from `m + 1` to `m` does not change the data; the others are the bonds of `𝖻(D_j)`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsStageCoordinate.realStageStep_eqOnLayers`: the step from
  `m + 1` to `m` with such coordinates gives the data of `U^{(m)}_{n,X}`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageFieldConstant.realStageStep_eqOnLayers`: the same
  for the coordinates `g_jB_j`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.eqOnLayers_realLabelData_of_isStageCoordinate`: the
  induction, for any coordinates of the fields of the stages.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageFieldConstant.realLabelData_eqOnLayers`,
  `.realLabelConfig_eq`: the same for the coordinates `g_jB_j`, and for the configurations.

## Implementation notes

* **The tests.**  The Core assumes that the factor `Π^Θ_X` of the operation does not vanish.  Of it
  only the factors `φ_m` and `χ'_j` of the stages are used, which are factors of `Π^Θ_X`.
* **The outer bonds.**  The data of `U^{(m)}_{n,X}` on the outer bonds of the localisation are
  `M^i(Q^{s*}_n V^{(m)}_n)`, and at the stage `j = n - 1` the fields `V^{(m)}_n` and `V^{(m+1)}_n`
  differ on `𝖼(D_{n-1})`.  An outer bond has an end outside `Ω_{i+1}(X)`, and so none in
  `D_{n-1} ⊂ W_{n-1}^{∼8}`; hence the data on it do not read `𝖼(D_{n-1})`
  (`IsSmallOld.cubeData_stageNext_apply`).

## References

* Core `lem:label-data-background`, `def:label-data`, `eq:label-data`, `eq:preparatory-field`,
  `def:successive-sequences`(ii)–(iv), `lem:stage-coordinates`(ii), `lem:preparatory-geometry`(iv).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The bonds read by the coordinates `Ψ` -/

/-- **The coordinates `Ψ(W, B̃)` read the reference field on `𝖻' ∪ 𝖿'` only** (Core,
`def:coordinate-setting`, `eq:fluctuation-coordinates`). -/
theorem fluctCoord_congr {m L : ℕ} [NeZero m] [NeZero (L * m)] {G : GaugeGroup N} (hG : G.LieInput)
    (r : ℝ) (hL : Odd L) (hm : 3 ≤ m) {S : CoordinateSets L m} {V V' : GField G (L * m)}
    (h : ∀ b ∈ S.fine, V b.1 b.2 = V' b.1 b.2) (h' : ∀ b ∈ S.fixedBonds, V b.1 b.2 = V' b.1 b.2)
    (B : S.starBonds → GaugeGroup.LieSpace hG) :
    fluctCoord hG r L S V B = fluctCoord hG r L S V' B := by
  funext b
  rw [fluctCoord_apply, fluctCoord_apply, h b.1 b.2, linearisedField, linearisedField,
    linearisedForm_apply_congr hG r hL hm (V' := V'.toConfig) (B' := B) (fun c hc _ σ w h₁ h₂ ↦ ?_)
      rfl fun _ _ _ _ _ _ _ ↦ rfl]
  exact congrArg Subtype.val ((S.mem_fine_or_mem_fixedBonds hc (b := (σ, w)) ⟨h₁, h₂⟩).elim
    (h (σ, w)) (h' (σ, w)))

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **A bond of `T^{(i)}`, `i ≤ j`, with an end in `D_j` has both ends in the domain `Ω_{i+1}(X)`**
of the minimal sequence of `X` (Core, `lem:preparatory-geometry`(iv)): it lies within
`W_j^{∼9}`. -/
theorem IsSmallOld.bondsMeeting_stageDomain_subset_minimalDomain (hL : 28 ≤ C.L) {eMc M₁ : ℕ}
    (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {i j : ℕ} (hi : i ≤ C.k)
    (hhj : P.oldOrder n ≤ j) (hjn : j < n) (hij : i ≤ j) :
    C.bondsMeeting i hi (ℓ.stageDomain P X j) ⊆ C.bondsWithin i hi
      (minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) (i + 1)) :=
  (Scales.bondsMeeting_mono (hX.stageDomain_subset_oldNbhd j)).trans
    ((bondsMeeting_oldNbhd_subset_bondsWithin hi (by omega) 8).trans
      (Scales.bondsWithin_mono (hX.oldNbhd_subset_minimalDomain le_rfl hL hM₁ heMc hhj hjn hij)))

/-- **The bonds common to two successive sequences** (Core, `def:label-data`(iii),
`def:successive-sequences`(iv)): a bond of `T^{(i)}` which, if it meets `D_j`, `j = h + m`, meets
`Ω_{j+1}`, that is, which is not a bond of `𝖻(D_j)` or `𝖼(D_j)`, is a bond of the layer `i` of the
`(m+1)`-th sequence iff it is one of the `m`-th. -/
theorem IsSmallOld.mem_layerBonds_stageSeq_succ_iff (hL : 28 ≤ C.L) (m : ℕ) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)}
    (h : i = P.oldOrder n + m ∨ i = P.oldOrder n + m + 1 →
      b ∈ C.bondsMeeting i hi (ℓ.stageDomain P X (P.oldOrder n + m)) →
        b ∈ C.bondsMeeting i hi (ℓ.Ω (P.oldOrder n + m + 1))) :
    b ∈ (hX.stageSeq hL (m + 1)).layerBonds i hi ↔ b ∈ (hX.stageSeq hL m).layerBonds i hi := by
  have e : ℓ.stageΩ P X (m + 1) (P.oldOrder n + m + 1) =
      ℓ.stageΩ P X m (P.oldOrder n + m + 1) ∪ ℓ.stageDomain P X (P.oldOrder n + m) := by
    rw [stageΩ_succ_self, hX.reducedΩ_eq_union_stageDomain, stageΩ_of_gt (Nat.lt_succ_self _)]
  have key (l : ℕ) (hl : l = P.oldOrder n + m + 1 →
      i = P.oldOrder n + m ∨ i = P.oldOrder n + m + 1) :
      b ∈ C.bondsMeeting i hi (ℓ.stageΩ P X (m + 1) l) ↔
        b ∈ C.bondsMeeting i hi (ℓ.stageΩ P X m l) := by
    rcases eq_or_ne l (P.oldOrder n + m + 1) with rfl | hl'
    · rw [e, Scales.bondsMeeting_union, mem_union]
      refine or_iff_left_of_imp fun hb ↦ ?_
      rw [stageΩ_of_gt (Nat.lt_succ_self _)]
      exact h (hl rfl) hb
    · rw [stageΩ_succ_of_ne hl']
  rw [DomainSeq.layerBonds_eq_sdiff, DomainSeq.layerBonds_eq_sdiff, mem_sdiff, mem_sdiff,
    stageSeq_Ω, stageSeq_Ω, key i (by omega), key (i + 1) (by omega)]

/-- **The domains of the sequence `𝒮^X_m` lie in those of `𝒮^X_{m+1}`** (Core, the proof of
`lem:label-data-real`(ii), `def:successive-sequences`). -/
theorem IsSmallOld.stageLocalSeq_Ω_subset_succ (hL : 28 ≤ C.L) {G : GaugeGroup N}
    (𝔫 : StageNumbers C G) (m i : ℕ) :
    (hX.stageLocalSeq hL 𝔫 m).Ω i ⊆ (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω i := by
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω]
  refine inter_subset_inter ?_ subset_rfl
  rcases eq_or_ne i (P.oldOrder n + m + 1) with rfl | hi
  · rw [stageΩ_succ_self, stageΩ_of_gt (Nat.lt_succ_self _)]
    exact hX.Ω_subset_reducedΩ _
  · rw [stageΩ_succ_of_ne hi]

/-- **The bonds of the layers of the sequence of a stage which are not bonds of `𝖻(D_j)` are bonds
of the layers of the next sequence** (Core, `def:label-data`(iii)), for the sequences localised to
`X`.  A bond of the layer `j` with an end in `D_j` which meets `Ω_{j+1}` would have an end outside
`Ω_{j+1}(X)`, but it lies within `W_j^{∼9}`. -/
theorem IsSmallOld.mem_layerBonds_stageLocalSeq_succ (hL : 28 ≤ C.L) {G : GaugeGroup N}
    (𝔫 : StageNumbers C G) {m : ℕ} (hm : P.oldOrder n + m < n) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (h : i = P.oldOrder n + m → b ∈ C.bondsMeeting i hi (ℓ.stageDomain P X (P.oldOrder n + m)) →
        b ∈ C.bondsMeeting i hi (ℓ.Ω (P.oldOrder n + m + 1))) :
    b ∈ (hX.stageLocalSeq hL 𝔫 (m + 1)).layerBonds i hi := by
  rw [DomainSeq.mem_layerBonds] at hb ⊢
  obtain ⟨h₀, h₁, h₂⟩ := hb
  have hsub := hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m i
  refine ⟨h₀.imp (@hsub _) (@hsub _), ?_⟩
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, mem_inter] at h₁ h₂ ⊢
  rcases ne_or_eq (i + 1) (P.oldOrder n + m + 1) with hij | hij
  · rw [stageΩ_succ_of_ne hij]
    exact ⟨h₁, h₂⟩
  have hij' : i = P.oldOrder n + m := by omega
  rw [hij, stageΩ_of_gt (Nat.lt_succ_self _), minimalΩ_of_le (by omega)] at h₁ h₂
  rw [hij, stageΩ_succ_self, hX.reducedΩ_eq_union_stageDomain, minimalΩ_of_le (by omega)]
  -- a bond which meets `D_j` lies within `Ω_{j+1}(X)`, and does not meet `Ω_{j+1}`
  have hD : b ∉ C.bondsMeeting i hi (ℓ.stageDomain P X (P.oldOrder n + m)) := fun hbD ↦ by
    have hw := Scales.mem_bondsWithin.1 (hX.bondsMeeting_stageDomain_subset_minimalDomain hL
      𝔫.M₁_le 𝔫.eMc_add_two_le hi (Nat.le_add_right _ _) hm hij'.le hbD)
    rw [hij] at hw
    exact (Scales.mem_bondsMeeting.1 (h hij' hbD)).elim (fun h ↦ h₁ ⟨h, hw.1⟩)
      fun h ↦ h₂ ⟨h, hw.2⟩
  rw [Scales.mem_bondsMeeting, not_or] at hD
  exact ⟨fun h ↦ h₁ ⟨(mem_union.1 h.1).resolve_right hD.1, h.2⟩,
    fun h ↦ h₂ ⟨(mem_union.1 h.1).resolve_right hD.2, h.2⟩⟩

end Geometry

section Data

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The outer data of a localisation do not read the bonds of `𝖼(D_j)`** (Core,
`def:successive-sequences`(ii), (iii)) at a bond of `T^{(i)}`, `i ≤ j`, with no end in `D_j`: the
data `M^i(Q^{s*}_nV_n)` read `V_n` at the bond of the two cells of the ends, and the passage from
`V^{(m)}` to `V^{(m+1)}` changes `V_n` only for `n = j + 1`, on `𝖼(D_j)`. -/
theorem IsSmallOld.cubeData_stageNext_apply {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {r : ℝ} (hr : G.IsLogRadius r)
    {j : ℕ} (hj : j < n) (V : Data G C.toScales) {i : ℕ} (hi : i ≤ C.k) (hij : i ≤ j)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∉ C.bondsMeeting i hi (ℓ.stageDomain P X j)) :
    cubeData C hr n ℓ.ord_le (ℓ.stageNext P X hr j hj V n) i b.1 b.2 =
      cubeData C hr n ℓ.ord_le (V n) i b.1 b.2 := by
  rcases ne_or_eq n (j + 1) with hn | rfl
  · rw [stageNext_of_ne V hn]
  have hin : i ≤ j + 1 := by omega
  have hU := (hX.isUnion_stageDomain hj).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have hb' := not_or.1 (mt Scales.mem_bondsMeeting.2 hb)
  rw [cubeData_eq_gridExt _ _ _ _ hin, cubeData_eq_gridExt _ _ _ _ hin]
  unfold gridExt
  split_ifs with hc
  · rfl
  refine stageNext_of_notMem V fun hmem ↦ ?_
  have h₁ := Scales.cubeOf_cellsOn_eq_cubeOf_centre hin ℓ.ord_le b.2
  have h₂ := Scales.cubeOf_cellsOn_eq_cubeOf_centre hin ℓ.ord_le (b.2 + unit _ b.1)
  have h₃ := ((C.cellsOn hin ℓ.ord_le).cubeOf_add_unit b.2 b.1).resolve_left (Ne.symm hc)
  rcases Scales.mem_bondsMeeting.1 (mem_stageCoarseBonds.1 hmem).1 with h | h
  · exact hb'.1 ((hU.mem_iff_centre _).2 (h₁ ▸ h))
  · exact hb'.2 ((hU.mem_iff_centre _).2 (h₂ ▸ h₃ ▸ h))

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The data of `U^{(m+1)}_{n,X}` are those of `U^{(m)}_{n,X}` on the common bonds** (Core,
`def:successive-sequences`(ii), (iii), the proof of `lem:label-data-background`): at a bond of a
layer `i` of the `m`-th sequence localised to `X` which is not a bond of `𝖻(D_j)`, the data
`V^{(m)}` and `V^{(m+1)}`, each continued by the averages of the straight extension of its field of
the scale `n`, are equal. -/
theorem IsSmallOld.stageLocalData_stageNext_apply {m : ℕ} (hm : P.oldOrder n + m < n)
    (V : Data G C.toScales) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (h : i = P.oldOrder n + m →
      b ∈ C.bondsMeeting i hi (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m)) →
        b ∈ C.bondsMeeting i hi (ℓ.Ω (P.oldOrder n + m + 1))) :
    hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm V) i b.1 b.2 =
      hX.stageLocalData hL 𝔫 m V i b.1 b.2 := by
  have hb₀ := ((hX.stageLocalSeq hL 𝔫 m).mem_layerBonds).1 hb
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, mem_inter] at hb₀
  -- a bond of the layer `j + 1` meets `Ω_{j+1}`
  have h' : i = P.oldOrder n + m ∨ i = P.oldOrder n + m + 1 →
      b ∈ C.bondsMeeting i hi (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m)) →
        b ∈ C.bondsMeeting i hi (ℓ.Ω (P.oldOrder n + m + 1)) := by
    rintro (h₁ | h₁) h₂
    · exact h h₁ h₂
    · have h₃ := hb₀.1
      rw [stageΩ_of_gt (by omega)] at h₃
      rw [Scales.mem_bondsMeeting, ← h₁]
      exact h₃.imp And.left And.left
  have hiff := hX.mem_layerBonds_stageSeq_succ_iff hL m hi h'
  by_cases hbm : b ∈ (hX.stageSeq hL m).layerBonds i hi
  · rw [hX.stageLocalData_of_mem hL 𝔫 hi (hiff.2 hbm), hX.stageLocalData_of_mem hL 𝔫 hi hbm]
    rcases eq_or_ne i (P.oldOrder n + m + 1) with rfl | hij
    · exact stageNext_of_notMem V fun hc ↦
        (mem_stageCoarseBonds.1 hc).2 (h' (.inr rfl) (mem_stageCoarseBonds.1 hc).1)
    · rw [stageNext_of_ne V hij]
  · rw [hX.stageLocalData_of_notMem hL 𝔫 hi (mt hiff.1 hbm),
      hX.stageLocalData_of_notMem hL 𝔫 hi hbm]
    -- an end of the bond lies in `Ω_{i+1}`
    have hend : ((C.cells i hi).centre b.2 ∈ (hX.stageSeq hL m).Ω (i + 1) ∨
        (C.cells i hi).centre (b.2 + unit _ b.1) ∈ (hX.stageSeq hL m).Ω (i + 1)) := by
      by_contra hne
      exact hbm ((hX.stageSeq hL m).mem_layerBonds.2 ⟨hb₀.1.imp And.left And.left, not_or.1 hne⟩)
    rw [stageSeq_Ω] at hend
    have hin : i < n := by
      by_contra hin
      rw [stageΩ_of_gt (by omega), ℓ.Ω_of_lt _ (by omega)] at hend
      simp at hend
    rcases ne_or_eq n (P.oldOrder n + m + 1) with hn | hn
    · rw [stageNext_of_ne V hn]
    -- a bond which meets `D_j` lies within `Ω_{i+1}(X)`, and does not meet `Ω_{i+1}`
    refine hX.cubeData_stageNext_apply 𝔫.cubeTest.hr hm V hi (by omega) fun hD ↦ ?_
    have hw := Scales.mem_bondsWithin.1 (hX.bondsMeeting_stageDomain_subset_minimalDomain hL
      𝔫.M₁_le 𝔫.eMc_add_two_le hi (Nat.le_add_right _ _) hm (by omega) hD)
    rw [← minimalΩ_of_le (n := n) (by omega)] at hw
    exact hend.elim (fun h ↦ hb₀.2.1 ⟨h, hw.1⟩) fun h ↦ hb₀.2.2 ⟨h, hw.2⟩

end Data

end Label

/-! ### The induction -/

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The minimiser of the sequence of a stage reads the data on the bonds of the layers with both
ends in `X` only** (Core, `def:label-data`(ii), `thm:minimiser` on a support). -/
theorem localMinimiser_congr {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ}
    {V V' : Data G C.toScales} (h : V.EqOnLayers (hX.stageLocalSeq hL 𝔫 m)
      ((C.pi n ℓ.ord_le).unionSites X) V') :
    hX.localMinimiser hL 𝔫 m V = hX.localMinimiser hL 𝔫 m V' :=
  h.measurableAxialMinimiser_eq 𝔫.two_mul_L_le_mul_pow_eMc ℓ.ord_le
    ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le))
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) DomainSeq.localisedSeq_Ω_one_subset

/-- **The data of a stage on the common bonds** (Core, `def:label-data`(iii)): a bond of a layer of
`𝒮^X_m` is a bond of `𝖻(D_j)`, `j = h + m`, or it is a bond of the same layer of `𝒮^X_{m+1}`, on
which the step from `m + 1` to `m` does not change the data.  In the second case it meets `Ω_{j+1}`
if it is a bond of `T^{(j)}` which meets `D_j`. -/
theorem mem_stageFineBonds_or_realStageStep_apply {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G)
    {m : ℕ} (hm : P.oldOrder n + m < n)
    (B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds →
      GaugeGroup.LieSpace 𝔫.cubeTest.hG)
    (V : Data G C.toScales) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) :
    (∃ h : i = P.oldOrder n + m, (h ▸ b) ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) ∨
      (i = P.oldOrder n + m →
        b ∈ C.bondsMeeting i hi (ℓ.stageDomain P X (P.oldOrder n + m)) →
          b ∈ C.bondsMeeting i hi (ℓ.Ω (P.oldOrder n + m + 1))) ∧
      b ∈ (hX.stageLocalSeq hL 𝔫 (m + 1)).layerBonds i hi ∧
        hX.realStageStep hL 𝔫 m hm B V i b.1 b.2 = V i b.1 b.2 := by
  by_cases h : i = P.oldOrder n + m →
      b ∈ C.bondsMeeting i hi (ℓ.stageDomain P X (P.oldOrder n + m)) →
        b ∈ C.bondsMeeting i hi (ℓ.Ω (P.oldOrder n + m + 1))
  · refine .inr ⟨h, hX.mem_layerBonds_stageLocalSeq_succ hL 𝔫 hm hi hb h, ?_⟩
    rcases eq_or_ne i (P.oldOrder n + m) with rfl | hij
    · refine stageFieldData_apply_of_notMem fun hmem ↦ ?_
      rw [hX.fine_stageCoordinateSets] at hmem
      have h' := mem_stageFineBonds.1 ((mem_map' _).1 hmem)
      exact h'.2 (h rfl h'.1)
    · exact congrFun₂ (stageFieldData_of_ne hij) _ _
  · simp only [Classical.not_imp] at h
    obtain ⟨rfl, h⟩ := h
    exact .inl ⟨rfl, mem_stageFineBonds.2 h⟩

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The coordinates `g_jB_j` of the stages of a component** (Core, `def:preparatory-tests`(v)) at
the data `V` of the label: those of the stage `m` are formed at the data `V^{(m)}`. -/
def labelCoordinates (V : Data G C.toScales) :
    ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG :=
  fun m hm ↦ hX.stageScaledCoordinate hL 𝔫 m hm
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)

/-- **`B = g_jB_j` are coordinates of the field of the stage `m`**, `j = h + m`, at the data
`V = V^{(m)}` (Core, `eq:preparatory-field`, `eq:label-data`): on `𝖻(D_j)` the field `V^{(m)}_j` is
the field `Ψ` of `thm:fluctuation-coordinates` with the coordinates `B` about the reference field
`V^{(j)}_X = M^j(U^{(m+1)}_{n,X})`.  This is a relation between the data and `B` and assumes no test
of the stage; where `φ_mχ'_j` does not vanish the `g_jB_j` of `stageScaledCoordinate` satisfy it
(`MinimiserConstants.IsStageFieldConstant.isStageCoordinate_stageScaledCoordinate`). -/
def IsStageCoordinate (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales)
    (B : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
      GaugeGroup.LieSpace 𝔫.cubeTest.hG) : Prop :=
  fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _
      ((hX.stageReferenceField hL 𝔫 m hm V).cast (ℓ.cellNum_eq_of_lt hm)) B =
    GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))

variable {hX hL 𝔫}

/-- **The field `Ψ` with given coordinates about `V^ref_W` and about `V^{(j)}_X`** (Core,
`lem:stage-coordinates`(i)): at `W = M(V^{(m)}_j)` they agree where `U^{(m+1)}_{n,X}` is defined.
`V^ref_W` is `V^{(j)}_X` on `𝖻(D_j)` and `V^{(m)}_j` elsewhere, and `Ψ` reads it elsewhere on bonds
on which `V^{(m)}_j` is the average of `U^{(m+1)}_{n,X}`. -/
theorem fluctCoord_stageReference_coarseAverage [NeZero N] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {m : ℕ} {hm : P.oldOrder n + m < n}
    {V : Data G C.toScales} (hreg : hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm V))
    (B : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
      GaugeGroup.LieSpace 𝔫.cubeTest.hG) :
    fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _ (hX.stageReference hL 𝔫 m hm V
        (coarseAverage 𝔫.cubeTest.hr _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)))) B =
      fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _
        ((hX.stageReferenceField hL 𝔫 m hm V).cast (ℓ.cellNum_eq_of_lt hm)) B := by
  have h3 : 3 ≤ C.cellNum (P.oldOrder n + m + 1) := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)
  have : NeZero (C.cellNum (P.oldOrder n + m + 1)) := ⟨by omega⟩
  have H := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have hpart := hX.isPartOfStep_stageLocalSeq hL 𝔫 hm
  have hU := (H.axialMinimiser_mem 𝔫.𝔱 le_rfl hreg).2
  rw [← H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq] at hU
  refine fluctCoord_congr _ _ C.odd_L h3 (fun b hb ↦ ?_) (fun b hb ↦ ?_) _
  · rw [hX.fine_stageCoordinateSets] at hb
    obtain ⟨b₀, hb₀, rfl⟩ := mem_map.1 hb
    exact (hX.stageReference_coarseAverage_apply_of_mem hL 𝔫 hb₀).trans
      (GField.cast_apply_cast (ℓ.cellNum_eq_of_lt hm) _ b₀.1 b₀.2).symm
  · refine (GField.glue_of_notMem hb.1).trans ?_
    have hd := (hX.stageLocalSeq hL 𝔫 (m + 1)).fieldAverage_cast_apply_of_mem_fixedBonds
      (hm.trans_le ℓ.ord_le) H.two_mul_L_le hU (fun c hc ↦
        H.hasCollar.bondCells_subset H.two_mul_L_le (hm.trans_le ℓ.ord_le) (by omega) le_rfl hc)
      (hpart.fixedBonds_subset hb)
    refine Eq.trans ?_ hd.symm
    rw [stageNext_eq_stageNewData]
    exact (MinimiserConstants.stageLocalData_stageNewData_apply_of_mem_fixedBonds hS hX hL hm V _
      hb).symm

/-- **The step from `m + 1` to `m` with coordinates of the field of the stage gives the data of
`U^{(m)}_{n,X}`** (Core, the proofs of `lem:label-data-background` and of `lem:operation-tests`):
let `W` agree with the data of `U^{(m+1)}_{n,X}` on the layers of the `(m+1)`-th sequence.  If `B`
are coordinates of `V^{(m)}_j` at the data `V = V^{(m)}` (`IsStageCoordinate`), then the step at `W`
and `B` agrees with the data of `U^{(m)}_{n,X}` on the layers of the `m`-th.  On `𝖻(D_j)` this is
the relation, and the other bonds are common to both sequences. -/
theorem IsStageCoordinate.realStageStep_eqOnLayers [NeZero N] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {m : ℕ} {hm : P.oldOrder n + m < n}
    {V : Data G C.toScales}
    {B : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
      GaugeGroup.LieSpace 𝔫.cubeTest.hG}
    (hB : hX.IsStageCoordinate hL 𝔫 m hm V B)
    {W : Data G C.toScales} (hW : W.EqOnLayers (hX.stageLocalSeq hL 𝔫 (m + 1))
      ((C.pi n ℓ.ord_le).unionSites X) (hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm V))) :
    (hX.realStageStep hL 𝔫 m hm B W).EqOnLayers (hX.stageLocalSeq hL 𝔫 m)
      ((C.pi n ℓ.ord_le).unionSites X) (hX.stageLocalData hL 𝔫 m V) := by
  have h3 : 3 ≤ C.cellNum (P.oldOrder n + m + 1) := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)
  have : NeZero (C.cellNum (P.oldOrder n + m + 1)) := ⟨by omega⟩
  have H := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have hpart := hX.isPartOfStep_stageLocalSeq hL 𝔫 hm
  have hj := (hm.trans_le ℓ.ord_le).le
  have hF {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
      (hb : C.bondCells hj b ⊆ (C.pi n ℓ.ord_le).unionSites X) :
      hX.localReferenceField hL 𝔫 m hm W b.1 b.2 = hX.stageReferenceField hL 𝔫 m hm V b.1 b.2 := by
    rw [localReferenceField, hX.localMinimiser_congr hL 𝔫 hW, ← stageMinimiser_eq_localMinimiser]
    exact fieldAverage_apply_congr_of_bondCells C.toScales _ hj b fun μ x hx hx' ↦
      SupportField.extend_congr _ _ _ (mem_bondsIn.2 ⟨hb hx, hb hx'⟩)
  have hcoord : fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _
      ((hX.localReferenceField hL 𝔫 m hm W).cast (ℓ.cellNum_eq_of_lt hm)) B =
        GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) := by
    refine Eq.trans (fluctCoord_congr _ _ C.odd_L h3 (fun b hb ↦ ?_) (fun b hb ↦ ?_) _) hB
    · rw [GField.cast_apply_eq, GField.cast_apply_eq]
      exact hF (hpart.bondCells_subset_of_mem_fine H.two_mul_L_le H.hasCollar hb).2
    · obtain ⟨c', hc', hbc⟩ := hb.2
      rw [GField.cast_apply_eq, GField.cast_apply_eq]
      exact hF (hpart.bondCells_subset_of_mem_bondsIn H.two_mul_L_le H.hasCollar hc' hbc).2
  refine ⟨fun i hi b hb hb₁ hb₂ ↦ ?_⟩
  rcases hX.mem_stageFineBonds_or_realStageStep_apply hL 𝔫 hm
      B W hi hb with ⟨rfl, hbf'⟩ | ⟨hbf, hb', heq⟩
  · -- the bonds of `𝖻(D_j)`
    have hfine : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
        (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine := by
      rw [hX.fine_stageCoordinateSets]
      exact mem_map_of_mem _ hbf'
    rw [hX.stageFineBonds_eq hL hm] at hbf'
    refine (stageFieldData_apply_of_mem hfine).trans ((congrFun hcoord _).trans ?_)
    refine (GField.cast_apply_cast (ℓ.cellNum_eq_of_lt hm) _ b.1 b.2).trans ?_
    exact (hX.stageLocalData_of_mem hL 𝔫 hi (mem_sdiff.1 hbf').1).symm
  · -- the common bonds
    exact heq.trans ((hW.layer i hi b hb' hb₁ hb₂).trans
      (hX.stageLocalData_stageNext_apply hL 𝔫 hm V hi hb hbf))

/-- **The data of the label from the data of the last stage, in the coordinates of the stages**
(Core, the proofs of `lem:label-data-background` and `lem:operation-tests`, "The data of the
stages"): let `B` be coordinates of the fields `V^{(m)}_j` of all stages at the data `V` of the
label.  If the initial data `W = 𝖵^{(N)}_X` agree with the data of `U^{(N)}_{n,X}`, `h + N = n`, on
the bonds of the layers with both ends in `X`, then for every `m` the data `𝖵^{(m)}_X` formed with
`W` and `B` agree there with the data of `U^{(m)}_{n,X}`.  The relation at the stage `m` may use the
conclusion for `m + 1`, which gives the regularity of the data there. -/
theorem eqOnLayers_realLabelData_of_isStageCoordinate [NeZero N] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {V W : Data G C.toScales}
    {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
    (hB : ∀ m hm, (hX.realLabelData hL 𝔫 W B (m + 1)).EqOnLayers (hX.stageLocalSeq hL 𝔫 (m + 1))
        ((C.pi n ℓ.ord_le).unionSites X) (hX.stageLocalData hL 𝔫 (m + 1)
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V (m + 1))) →
      hX.IsStageCoordinate hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (B m hm))
    (hW : ∀ m, P.oldOrder n + m = n → W.EqOnLayers (hX.stageLocalSeq hL 𝔫 m)
      ((C.pi n ℓ.ord_le).unionSites X)
      (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)))
    {m : ℕ} (hm : P.oldOrder n + m ≤ n) :
    (hX.realLabelData hL 𝔫 W B m).EqOnLayers (hX.stageLocalSeq hL 𝔫 m)
      ((C.pi n ℓ.ord_le).unionSites X)
      (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) := by
  rcases hm.eq_or_lt with hm | hm
  · rw [hX.realLabelData_of_not_lt hL 𝔫 hm.not_lt]
    exact hW m hm
  · rw [hX.realLabelData_of_lt hL 𝔫 hm]
    have h := eqOnLayers_realLabelData_of_isStageCoordinate hS hB hW (m := m + 1) hm
    refine (hB m hm h).realStageStep_eqOnLayers hS ?_
    rwa [stageData_succ hm] at h
termination_by n - m

end Label.IsSmallOld

namespace MinimiserConstants.IsStageFieldConstant

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ}
  (hc : K.IsStageFieldConstant hr hG c) {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}
  (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs)
  (hκ' : 𝔫.κs ≤ 1 / 4) {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
include hc

/-- **The coordinates `g_jB_j` of the data are coordinates of the field of the stage** (Core,
`eq:preparatory-field`), for a number `c` of that equation: at data `V = V^{(m)}` at which `φ_mχ'_j`
does not vanish. -/
theorem isStageCoordinate_stageScaledCoordinate {m : ℕ} (hm : P.oldOrder n + m < n)
    (V : Data G C.toScales) (hs : K.IsStageSettingAt hr hG eMc c 𝔫 P (P.oldOrder n + m))
    (h₁ : hX.stageFactor hL 𝔫 m hm V ≠ 0) (h₂ : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) :
    hX.IsStageCoordinate hL 𝔫 m hm V (hX.stageScaledCoordinate hL 𝔫 m hm V) := by
  have hreg : hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm V) :=
    by_contra fun h ↦ h₂ (hX.stageDeviationTest_of_not_isStageRegular hL 𝔫 h)
  exact (fluctCoord_stageReference_coarseAverage hs.minimiserSetting hreg _).symm.trans
    (hc 𝔫 hs.minimiserSetting hs.usesMeanTransports hs.κs_pos hs.κs_le hX hL hm V
      hs.two_mul_aStar_le hs.δ'_le h₁ h₂)

/-- **The step from `m + 1` to `m` gives the data of `U^{(m)}_{n,X}`** (Core, the proof of
`lem:label-data-background`), for a number `c` of `eq:preparatory-field`: at data `V = V^{(m)}` at
which `φ_m χ'_j` does not vanish, if `W` agrees with the data of `U^{(m+1)}_{n,X}` on the layers of
the `(m+1)`-th sequence, then the step at `W` and the coordinates `g_jB_j` agrees with the data of
`U^{(m)}_{n,X}` on the layers of the `m`-th.  On `𝖻(D_j)` this is `eq:preparatory-field`, with the
reference field `M^j(U^{(m+1)}_{n,X})`; the other bonds are common to both sequences. -/
theorem realStageStep_eqOnLayers {m : ℕ} (hm : P.oldOrder n + m < n) (V : Data G C.toScales)
    (hs : K.IsStageSettingAt hr hG eMc c 𝔫 P (P.oldOrder n + m))
    (h₁ : hX.stageFactor hL 𝔫 m hm V ≠ 0) (h₂ : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0)
    {W : Data G C.toScales} (hW : W.EqOnLayers (hX.stageLocalSeq hL 𝔫 (m + 1))
      ((C.pi n ℓ.ord_le).unionSites X) (hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm V))) :
    (hX.realStageStep hL 𝔫 m hm (hX.stageScaledCoordinate hL 𝔫 m hm V) W).EqOnLayers
      (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.stageLocalData hL 𝔫 m V) :=
  (hc.isStageCoordinate_stageScaledCoordinate hX hL hm V hs h₁ h₂).realStageStep_eqOnLayers
    hs.minimiserSetting hW

variable (V : Data G C.toScales) (hP : 2 * P.aStar ≤ c)
  (hδ : ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c)
  (h₁ : ∀ m hm, hX.stageFactor hL 𝔫 m hm
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0)
  (h₂ : ∀ m hm, hX.stageDeviationTest hL 𝔫 m hm
    (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0)
  {W : Data G C.toScales}
  (hW : ∀ m, P.oldOrder n + m = n → W.EqOnLayers (hX.stageLocalSeq hL 𝔫 m)
    ((C.pi n ℓ.ord_le).unionSites X)
    (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)))
include hS h𝔱 hκ hκ' hP hδ h₁ h₂ hW

/-- **The data of the label at the new background, from the data of the last stage** (Core,
`lem:label-data-background`, the induction): for a number `c` of `eq:preparatory-field`, let `V` be
data of the label at which the factors `φ_m` and `χ'_j` of all stages do not vanish.  If the initial
data `W = 𝖵^{(N)}_X` agree with the data of `U^{(N)}_{n,X}`, `h + N = n`, on the bonds of the layers
with both ends in `X`, then for every `m` the data `𝖵^{(m)}_X` formed with the coordinates `g_jB_j`
at `V` agree there with the data of `U^{(m)}_{n,X}`. -/
theorem realLabelData_eqOnLayers {m : ℕ} (hm : P.oldOrder n + m ≤ n) :
    (hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) m).EqOnLayers
      (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) := by
  have hs : K.IsStageSetting hr hG eMc c 𝔫 P n :=
    { minimiserSetting := hS
      usesMeanTransports := h𝔱
      κs_pos := hκ
      κs_le := hκ'
      two_mul_aStar_le := hP
      δ'_le := fun {_} hi ↦ hδ _ (Nat.le_add_right _ _) hi }
  exact eqOnLayers_realLabelData_of_isStageCoordinate hS (fun m hm _ ↦
    hc.isStageCoordinate_stageScaledCoordinate hX hL hm _ (hs.isStageSettingAt hm) (h₁ m hm)
      (h₂ m hm)) hW hm

/-- **The configurations of the label at the new background are those of the stages** (Core,
`lem:label-data-background`): under the hypotheses of `realLabelData_eqOnLayers`,
`c^{(m)}_X = U^{(m)}_{n,X}` for every `m`. -/
theorem realLabelConfig_eq {m : ℕ} (hm : P.oldOrder n + m ≤ n) :
    hX.realLabelConfig hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) m =
      hX.stageMinimiser hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) :=
  (hX.localMinimiser_congr hL 𝔫
    (hc.realLabelData_eqOnLayers hS h𝔱 hκ hκ' hX hL V hP hδ h₁ h₂ hW hm)).trans
      (hX.stageMinimiser_eq_localMinimiser hL 𝔫 _ _).symm

end MinimiserConstants.IsStageFieldConstant

end WilsonLoop

end CoreLean
