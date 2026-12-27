module

public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.LabelDataGauge
public import CoreLean.WilsonLoop.Core.RegularDataLayers
public import CoreLean.WilsonLoop.Core.StepBackgroundCovariance

/-!
# The gauge of the boxes, in all treated components at once

`prop:chain-regular` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) takes the fields of a
term with an operation in the gauge of `def:box-fluctuation`(iv) in every treated component `X`: in
it the data `V^{(N)}` of the last stage are the reference data `V_0` on the tree `T^r_0`.
`Core/LabelDataGauge.lean` gives, for one component, a gauge transformation `v_X` of the fine
lattice which brings the field of the label into this gauge and does not change `Π^Θ_X`.  The
components are disjoint, and `v_X` is trivial off the box `Λ_X`; here the `v_X` are joined to one
transformation `v`, and what `v` does to the two backgrounds of the chain is computed.

## Main definitions

* `CoreLean.WilsonLoop.Label.RChoice.IsGaugeOfBoxes`: the transformation `v`, trivial off `Λ_𝒳` and
  on `𝒲₁`, and in every treated component constant on the blocks of `𝐁^{(N)}`, with the same `Π^Θ_X`
  at `V^v` as at `V` and with the hypotheses of `lem:label-data-background` at `V^v`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsStageFieldConstant.exists_gauge_boxes`: there is a
  transformation into the gauge of the boxes, for one isometry `R X` in every treated component.
* `CoreLean.WilsonLoop.Label.RChoice.chainNewMember_gauge`: the new background `U_n` does not see a
  gauge transformation of the data of the term which is trivial off `𝒵`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainBoxMember_gauge`: nor does the member `U_{n,Λ}` see
  one which is trivial off the boxes.
* `CoreLean.WilsonLoop.Label.backgroundField_gauge`: the background `U^{(0)}_n` of the label for the
  data `V^v` is the transform of that for `V`, for every gauge transformation `v`.

## Implementation notes

* **The new background does not move.**  The field `V_n` after the operation, the data of `U_n` on
  the bonds of `T^{(n)}` with an end in `𝒵` (`def:chain-members`(iii)), is a variable of its own.
  A bond with one end in a box is such a bond, or, on a layer `j < n`, not a bond of the new
  sequence, whose domains `Ω^n_{j+1}` contain `𝒵`.
* **`U_{n,Λ}` does not move** under a transformation which is trivial off the boxes `Λ_𝒳`: on the
  bonds of `T^{(n)}` with an end in a box its data are `V^r_Λ` (`def:chain-members`(ii)).
* **`U_{1,2}` and `U_1` move, and are not transformed by `v`.**  The cut sequence has bonds of the
  layers `i < n` with both ends in the boxes away from `𝒲₁`, on which its data are `1` whatever
  `V''` is, and it reads `V''` on those with an end in `𝒲₁`.  (This is an observation about
  `def:chain-members`, not proved here.)  What `prop:chain-regular` says of these two members at
  the transformed fields is therefore not deduced from the same at the fields of the term; the Core
  proves it in this gauge.  The other hypotheses carry over (`Core/ChainRegularGauge.lean`).

## References

* Core, `def:box-fluctuation`(iv), `prop:chain-regular` (its proof), `prop:last-tests` (its proof,
  "The gauge"), `lem:label-data-background`, `def:chain-members`, `def:density`(i),
  `lem:problem-covariance`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The members of the new sequence -/

/-- **What the problems of the new sequence read in `𝒵`** (Core, `def:chain-members`(ii), (iii)):
the bonds of `T^{(n)}`, as a bond of a layer `j < n` of the new sequence has no end in
`𝒵 ⊆ Ω^n_{j+1}`.  Data which agree on the bonds of `T^{(n)}` with an end in `𝒵`, and at every scale
on the bonds with no end in `𝒵`, agree on the bonds of its layers. -/
theorem AreSmallOld.eqOnLayers_chainNewSeq {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (W : Finset (Site C.size)) {A A' : Data G C.toScales}
    (hself : ∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedRegion 𝒳), A n b.1 b.2 = A' n b.1 b.2)
    (hoff : ∀ j (hj : j ≤ C.k), ∀ b ∉ C.bondsMeeting j hj (ℓ.treatedRegion 𝒳),
      A j b.1 b.2 = A' j b.1 b.2) :
    A.EqOnLayers (h𝒳.chainNewSeq hL) W A' where
  layer j hj b hb _ _ := by
    by_cases h : b ∈ C.bondsMeeting j hj (ℓ.treatedRegion 𝒳)
    · rcases lt_trichotomy j n with hjn | rfl | hjn
      · have hsub : ℓ.treatedRegion 𝒳 ⊆ (h𝒳.chainNewSeq hL).Ω (j + 1) := by
          rw [AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_left (Nat.succ_le_of_lt hjn)]
          exact subset_union_right
        obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
        exact ((Scales.mem_bondsMeeting.1 h).elim (h₁ <| hsub ·) (h₂ <| hsub ·)).elim
      · exact hself b h
      · exact absurd hb
          (DomainSeq.notMem_layerBonds_of_lt AreSmallOld.chainNewSeq_Ω_succ hj hjn b)
    · exact hoff j hj b h

/-- A gauge transformation trivial off `Y` fixes the data on the bonds with no end in `Y`. -/
theorem _root_.CoreLean.WilsonLoop.Data.gauge_apply_of_notMem_bondsMeeting {S : Scales}
    {Y : Finset (Site S.size)} {v : Site S.size → G.carrier} (hv : ∀ x ∉ Y, v x = 1) (V : Data G S)
    {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)} (hb : b ∉ S.bondsMeeting j hj Y) :
    V.gauge v j b.1 b.2 = V j b.1 b.2 :=
  let ⟨h₁, h₂⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 hb)
  Data.gauge_apply_eq_self V hj (hv _ h₁) (hv _ h₂)

/-- **A gauge transformation trivial off `𝒵` changes the new data on no bond of the layers of the
new sequence** (Core, `def:chain-members`(iii)): on the bonds of `T^{(n)}` with an end in `𝒵` they
are `V_n`. -/
theorem RChoice.eqOnLayers_newData_gauge {P : OperationParams} {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld P) (hL : 28 ≤ C.L) {v : Site C.size → G.carrier}
    (hv : ∀ x ∉ ρ.region, v x = 1) (W : Finset (Site C.size)) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) :
    (ρ.newData (V.gauge v) Vn).EqOnLayers (hρ.chainNewSeq hL) W (ρ.newData V Vn) := by
  refine hρ.eqOnLayers_chainNewSeq hL W (fun b hb ↦
    (RChoice.newData_self_of_mem hb).trans (RChoice.newData_self_of_mem hb).symm)
    fun j hj b hb ↦ ?_
  have hgauge := V.gauge_apply_of_notMem_bondsMeeting hv hb
  by_cases hjn : j = n
  · subst hjn
    exact (RChoice.newData_self_of_notMem hb).trans
      (hgauge.trans (RChoice.newData_self_of_notMem hb).symm)
  · rwa [RChoice.newData_of_ne hjn, RChoice.newData_of_ne hjn]

/-- **The new background `U_n` does not see a gauge transformation of the data of the term which is
trivial off `𝒵`** (Core, `def:chain-members`(iii)), the field `V_n` after the operation being the
same.  The boxes lie in `𝒵` (`AreSmallOld.treatedBoxRegion_subset_treatedRegion`), so this covers
the transformation of `exists_gauge_boxes`.  No regularity of the data and no uniqueness of the
minimiser is used. -/
theorem RChoice.chainNewMember_gauge [CompactSpace G.carrier] {P : OperationParams} {ρ : ℓ.RChoice}
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (hρ : ρ.TreatsSmallOld P)
    {v : Site C.size → G.carrier} (hv : ∀ x ∉ ρ.region, v x = 1) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) :
    ρ.chainNewMember 𝔟 hL hρ (V.gauge v) Vn = ρ.chainNewMember 𝔟 hL hρ V Vn :=
  measurableOrConst_apply_congr <|
    (eqOnLayers_newData_gauge hρ hL hv _ V Vn).axialMinimiser_eq C.two_mul_L_le_mul_pow_eM
      (hρ.hasCollar_chainNewSupport hL) _ _ _ _

/-- **A gauge transformation trivial off the boxes changes the data `𝖵^Λ` on no bond which the
problem of `U_{n,Λ}` reads** (Core, `def:chain-members`(ii)): on the bonds of `T^{(n)}` with an end
in `Λ_𝒳` they are `V^r_Λ`, and a bond which is not a bond of `W⁺ ∪ 𝒵` has no end in `𝒵`. -/
theorem AreSmallOld.eqOnProblem_chainBoxData_gauge {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    {v : Site C.size → G.carrier} (hv : ∀ x ∉ ℓ.treatedBoxRegion P 𝒳, v x = 1)
    (V : Data G C.toScales) (VΛ : GField G (C.cellNum n)) :
    (ℓ.chainBoxData P 𝒳 (V.gauge v) VΛ).EqOnProblem (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳)
      (ℓ.chainBoxData P 𝒳 V VΛ) := by
  have hoff {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
      (hb : b ∉ C.bondsMeeting j hj (ℓ.treatedBoxRegion P 𝒳)) :
      ℓ.chainBoxData P 𝒳 (V.gauge v) VΛ j b.1 b.2 = ℓ.chainBoxData P 𝒳 V VΛ j b.1 b.2 := by
    rw [chainBoxData_of_notMem hj hb, chainBoxData_of_notMem hj hb,
      V.gauge_apply_of_notMem_bondsMeeting hv hb]
  have hsub := h𝒳.treatedBoxRegion_subset_treatedRegion
  refine ⟨h𝒳.eqOnLayers_chainNewSeq hL _ (fun b _ ↦ ?_) fun j hj b hb ↦
    hoff hj (mt (Scales.bondsMeeting_mono hsub ·) hb), fun b hb ↦ ?_⟩
  · by_cases hb : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳)
    · rw [chainBoxData_self_of_mem hb, chainBoxData_self_of_mem hb]
    · exact hoff _ hb
  · rw [Data.background_apply, Data.background_apply]
    refine hoff (b := (b.1, b.2.cast C.cellNum_zero.symm)) C.k.zero_le fun h ↦ hb ?_
    have hc := h𝒳.hasCollar_chainNewSupport hL
    have hZ {x : Site C.size} (hx : x ∈ ℓ.treatedBoxRegion P 𝒳) : x ∈ (h𝒳.chainNewSeq hL).Ω 1 := by
      obtain ⟨X, hX, -⟩ := mem_treatedBoxRegion.1 hx
      rw [h𝒳.chainNewSeq_Ω_one hL (Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt)]
      exact mem_union_right _ (hsub hx)
    by_contra hb'
    have h' := hc.notMem_Ω_one_of_notMem_bondsIn hb'
    exact (Scales.mem_bondsMeeting_zero_cast_iff.1 h).elim (h'.1 <| hZ ·) (h'.2 <| hZ ·)

/-- **The member `U_{n,Λ}` does not see a gauge transformation of the data of the term which is
trivial off the boxes** (Core, `def:chain-members`(ii)), the background `V^r_Λ` of the boxes being
the same. -/
theorem AreSmallOld.chainBoxMember_gauge [CompactSpace G.carrier] {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) {v : Site C.size → G.carrier} (hv : ∀ x ∉ ℓ.treatedBoxRegion P 𝒳, v x = 1)
    (V : Data G C.toScales) (VΛ : GField G (C.cellNum n)) :
    h𝒳.chainBoxMember 𝔟 hL (V.gauge v) VΛ = h𝒳.chainBoxMember 𝔟 hL V VΛ :=
  measurableOrConst_apply_congr <|
    (h𝒳.eqOnProblem_chainBoxData_gauge hL hv V VΛ).axialMinimiser_eq C.two_mul_L_le_mul_pow_eM
      (h𝒳.hasCollar_chainNewSupport hL) _ _ _ _

/-- The continuation of `U_{n,Λ}` by its datum off `W⁺ ∪ 𝒵` does not see it either. -/
theorem AreSmallOld.chainBoxField_gauge [CompactSpace G.carrier] {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) {v : Site C.size → G.carrier} (hv : ∀ x ∉ ℓ.treatedBoxRegion P 𝒳, v x = 1)
    (V : Data G C.toScales) (VΛ : GField G (C.cellNum n)) :
    h𝒳.chainBoxField 𝔟 hL (V.gauge v) VΛ = h𝒳.chainBoxField 𝔟 hL V VΛ := by
  rw [chainBoxField, h𝒳.chainBoxMember_gauge 𝔟 hL hv]
  exact SupportField.extend_congr_background
    (h𝒳.eqOnProblem_chainBoxData_gauge hL hv V VΛ).background _

/-! ### The background of the label -/

/-- **The background of a label is covariant under all gauge transformations** (Core,
`def:density`(i), `lem:problem-covariance`, `lem:axial-representative`): the background for the data
`V^v` is the transform of that for `V` by the function `v'` whose value on a block of the sequence
is that of `v` at its centre (`DomainSeq.cellGauge`), for data `V` regular on `W⁺` with `a^v_1`.
The data `V^v` are then regular too, for every `v` (`isRegularData_gauge_iff`).

The two transformations `v` and `v'` agree at the ends of the bonds of the layers, and `v'`, being
constant on the blocks, keeps the axial gauge.  If `v` is constant on the blocks, `v' = v`. -/
theorem backgroundField_gauge [CompactSpace G.carrier] [NeZero N] {P : CubeTestParams C G}
    {𝔱 : TransportRule G C.toScales} {B₃ : ℝ}
    (H : ℓ.toDomainSeq.MinimiserUniquenessHyp P.hr ℓ.supportPlus P.hG P.a₀v P.a₁v B₃)
    {V : Data G C.toScales} (hV : IsRegularData P.hr ℓ.toDomainSeq ℓ.supportPlus V P.a₁v)
    (v : Site C.size → G.carrier) :
    ℓ.backgroundField P 𝔱 (V.gauge v) =
      (ℓ.backgroundField P 𝔱 V).gauge (ℓ.toDomainSeq.cellGauge v) := by
  set v' := ℓ.toDomainSeq.cellGauge v
  have hcongr {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
      (h₁ : (C.cells j hj).centre b.2 ∉ ℓ.toDomainSeq.Ω (j + 1))
      (h₂ : (C.cells j hj).centre (b.2 + unit _ b.1) ∉ ℓ.toDomainSeq.Ω (j + 1)) :
      V.gauge v j b.1 b.2 = V.gauge v' j b.1 b.2 :=
    Data.gauge_apply_congr hj rfl (DomainSeq.cellGauge_centre_of_notMem v hj h₁).symm
      (DomainSeq.cellGauge_centre_of_notMem v hj h₂).symm
  have hprob : (V.gauge v).EqOnProblem ℓ.toDomainSeq ℓ.supportPlus (V.gauge v') := by
    refine ⟨⟨fun j hj b hb _ _ ↦ ?_⟩, fun b hb ↦ ?_⟩
    · obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
      exact hcongr hj h₁ h₂
    · rw [Data.background_apply, Data.background_apply]
      have h := not_or.1 (mt Scales.mem_bondsMeeting.2
        (mt Scales.mem_bondsMeeting_zero_cast_iff.1 (mt (H.containsΩOneBonds b) hb)))
      exact hcongr (b := (b.1, b.2.cast C.cellNum_zero.symm)) C.k.zero_le h.1 h.2
  rw [backgroundField_congr P 𝔱 hprob]
  rcases eq_or_ne n 0 with hn | hn
  · rw [backgroundField_of_ord_eq_zero P 𝔱 hn, backgroundField_of_ord_eq_zero P 𝔱 hn,
      Data.background_gauge]
  · rw [backgroundField, backgroundField, background_of_ord_ne_zero P 𝔱 hn,
      background_of_ord_ne_zero P 𝔱 hn, H.measurableAxialMinimiser_eq,
      H.axialMinimiser_gauge hV v' fun _ hF ↦ hF.gauge_cellGauge v, Data.background_gauge,
      SupportField.extend_gauge]

/-! ### Transformations which agree in a component -/

namespace IsSmallOld

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ} {V F : Data G C.toScales} {v w : Site C.size → G.carrier}
  (hvw : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, v x = w x)
include hvw

/-- **`Π^Θ_X` sees a gauge transformation in `X` only** (Core, `def:r-operation`(i)): it reads the
data on the bonds in `X` (`dependsOnBonds_operationProduct`). -/
theorem operationGaugeProduct_gauge_congr (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    hX.operationGaugeProduct hL 𝔫 R s (V.gauge v) A =
      hX.operationGaugeProduct hL 𝔫 R s (V.gauge w) A := by
  have h := (hX.dependsOnBonds_operationProduct hL 𝔫 (hX.dependsOnBonds_stageWeight hL 𝔫) R s
    A).mono dataBonds_subset_bondsUpTo
  exact h fun b hb ↦
    let ⟨hi, _, h₁, h₂⟩ := Scales.mem_bondsUpTo.1 hb
    Data.gauge_apply_congr (b := b.2) hi rfl (hvw _ h₁) (hvw _ h₂)

/-- **The data of a stage on the bonds with both ends in `X` see a gauge transformation in `X`
only** (Core, `def:successive-sequences`(ii)): they are covariant (`stageData_gauge`). -/
theorem stageData_gauge_congr {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) (m : ℕ) :
    ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) m i b.1 b.2 =
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge w) m i b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  rw [stageData_gauge, stageData_gauge]
  exact Data.gauge_apply_congr hi rfl (hvw _ h₁) (hvw _ h₂)

include hX hL in
/-- The case of `stageData_gauge_congr` of the bonds of the box of `X`, those of the tree `T^r_0`
and of `𝐁_0`. -/
theorem stageData_gauge_congr_of_mem {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi) (m : ℕ) :
    ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) m i b.1 b.2 =
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge w) m i b.1 b.2 :=
  stageData_gauge_congr hvw (hX.le_and_mem_bondsWithin_of_mem hL hb).2 m

omit [CompactSpace G.carrier] in
/-- The function `v'` of `v`, the value of `v` at the centre of the block of `𝐁^{(N)}`
(`DomainSeq.cellGauge`), depends in `X` on the values of `v` in `X` only: `X` is a union of cells of
`T^{(n)}`, and the blocks are of the scales up to `n`. -/
theorem cellGauge_stageSeq_congr {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
    (hX.stageSeq hL P.depth).cellGauge v x = (hX.stageSeq hL P.depth).cellGauge w x := by
  refine hvw _ ((DomainSeq.bc_toDomSeq_mem_iff ℓ.ord_le
    ((CubeGrid.isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi ℓ.ord_le))
      (DomainSeq.sc_le_of_notMem ?_)).2 hx)
  rw [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le, reducedΩ_of_gt n.lt_succ_self]
  exact notMem_empty x

/-- **The hypotheses of `lem:label-data-background` in `X` see a gauge transformation in `X`
only.** -/
theorem LabelDataHyp.gauge_congr {A : (j : ℕ) → Form1 N (C.cellNum j)}
    {V₀ : ComplexData N C.toScales}
    (h : hX.LabelDataHyp hL 𝔫 R s (V.gauge v) (F.gauge v) A V₀) :
    hX.LabelDataHyp hL 𝔫 R s (V.gauge w) (F.gauge w) A V₀ where
  operationGaugeProduct_ne_zero :=
    (hX.operationGaugeProduct_gauge_congr hL hvw A).symm.trans_ne h.operationGaugeProduct_ne_zero
  norm_sub_one_lt i hi b hb := by
    rw [← hX.stageData_gauge_congr_of_mem hL hvw (R := R) (.inr hb)]
    exact h.norm_sub_one_lt i hi b hb
  oldField_eq i hi b hb hbW :=
    Data.eqOn_gauge_iff.2 (Data.eqOn_gauge_iff.1
      (Set.eqOn_singleton (a := (⟨i, b⟩ : C.toScales.Bond)).2 (h.oldField_eq i hi b hb hbW))) rfl

end IsSmallOld

/-- **The gauge of the boxes** (Core, `def:box-fluctuation`(iv), the proofs of `prop:chain-regular`
and of `prop:last-tests`, "The gauge"): the gauge transformation `v` of the fine lattice brings the
field `V` of the label into the gauge of `def:box-fluctuation`(iv) in every treated component `X`,
for an isometry `R X`, a centre `z X` of the box at a pair and outer variables `Θ X` of each, and it
does not change the factors `Π^Θ_X`.  The new background `U_n` is the same for the data `V''^v` as
for `V''` (`Label.RChoice.chainNewMember_gauge`), and the background of the label for `V^v` is a
gauge transform of that for `V` (`Label.backgroundField_gauge`). -/
structure RChoice.IsGaugeOfBoxes [NeZero N] [CompactSpace G.carrier] {P : ROperationParams}
    {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (V : Data G C.toScales)
    (Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j))
    (v : Site C.size → G.carrier) : Prop where
  /-- `v = 1` off the boxes `Λ_𝒳`. -/
  eq_one_of_notMem : ∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams ρ.treated, v x = 1
  /-- `v = 1` on `𝒲₁`. -/
  eq_one_of_mem : ∀ x ∈ ℓ.chainNbhd P.toOperationParams ρ.treated 1, v x = 1
  /-- `v` is constant on the blocks of the determining set `𝐁^{(N)}` of `X`
  (`DomainSeq.cellGauge`). -/
  cellGauge_eq : ∀ X (hX : X ∈ ρ.treated), ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
    ((hρ X hX).stageSeq hL P.depth).cellGauge v x = v x
  /-- `Π^Θ_X` is the same at `V^v` as at `V`, also at outer variables with the same norms, as those
  transformed by `v`. -/
  operationGaugeProduct_eq : ∀ X (hX : X ∈ ρ.treated), ∀ A : (j : ℕ) → Form1 N (C.cellNum j),
    (∀ j μ y, ‖A j μ y‖ = ‖Θ X j μ y‖) →
      (hρ X hX).operationGaugeProduct hL 𝔫 (R X) s (V.gauge v) A =
        (hρ X hX).operationGaugeProduct hL 𝔫 (R X) s V (Θ X)
  /-- `V^v` has its data `V^{(N)}` in the gauge of `def:box-fluctuation`(iv): they are the reference
  data `V₀` on the tree `T^r_0`, at every configuration `Vn = M^n(U_n)` which is `V^{(N)}` on the
  bonds of `T^{(n)}` in `X` with no end in `Λ_X`. -/
  stageData_eq : ∀ X ∈ ρ.treated, ∀ Vn : Config N (C.cellNum n),
    (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2) →
    ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X (R X) i hi,
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth i b.1 b.2 =
        ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vn i b.1 b.2
  /-- The field `B'` of `V^v` is smaller than `δ'_n` on `𝐁_0`, at these configurations. -/
  norm_bondRows_lt : ∀ X (hX : X ∈ ρ.treated), ∀ Vn : Config N (C.cellNum n),
    (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2) →
    ∀ i (hi : i ≤ C.k), ∀ b ∈ (hρ X hX).boxBonds hL i hi,
      ‖(ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr
        (V.gauge v) P.depth).toComplex.bondRows (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vn)
          i b‖ < P.δ' n
  /-- `V^v` and `F^v` satisfy the hypotheses `LabelDataHyp` of `lem:label-data-background` at these
  configurations, for every field `F` which is `V` next to `W_h`. -/
  labelDataHyp : ∀ X (hX : X ∈ ρ.treated), ∀ Vn : Config N (C.cellNum n),
    (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2) →
    ∀ F : Data G C.toScales, (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = V i b.1 b.2) →
      (hρ X hX).LabelDataHyp hL 𝔫 (R X) s (V.gauge v) (F.gauge v) (Θ X)
        (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vn)

end Label

/-! ### The transformation -/

namespace MinimiserConstants.IsStageFieldConstant

open Label Label.IsSmallOld

/-- **The fields of a term in the gauge of the boxes** (Core, `def:box-fluctuation`(iv), the proofs
of `prop:chain-regular` and of `prop:last-tests`, "The gauge").  Let `V` be a field of the label at
which the factor `Π^Θ_X` of the operation does not vanish, in any treated component `X`, and let
`z X` be a centre of the box of `X` for its isometry `R X`, whose outer field is `V^{(N)}` on the
bonds of `T^{(n)}` in `X` with no end in `Λ_X`; there is one by
`HasSupportMovedMinimiser.exists_isBoxPairCentreAt`.  Then there is a gauge transformation `v` into
the gauge of the boxes in all treated components (`Label.RChoice.IsGaugeOfBoxes`). -/
theorem exists_gauge_boxes [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ}
    (hc : K.IsStageFieldConstant hr hG c) {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs)
    (hκ' : 𝔫.κs ≤ 1 / 4) {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ C.L) (hP : 2 * P.aStar ≤ c)
    (hδ : ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    (H : ∀ X ∈ ρ.treated, ℓ.IsBoxPairCentreAt P X 𝔫 (R X) s (z X) B₃)
    (hGz : ∀ X ∈ ρ.treated, 𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le
      (ℓ.treatedBox P.toOperationParams X) (z X))
    (V : Data G C.toScales)
    (hz : ∀ X ∈ ρ.treated, ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), (z X).outer b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2)
    {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
    (hΘ : ∀ X (hX : X ∈ ρ.treated),
      (hρ X hX).operationGaugeProduct hL 𝔫 (R X) s V (Θ X) ≠ 0) :
    ∃ v : Site C.size → G.carrier, RChoice.IsGaugeOfBoxes hρ hL 𝔫 R s z V Θ v := by
  classical
  choose! w hwc hwΛ hwW hwT hw using fun X (hX : X ∈ ρ.treated) ↦
    hc.exists_gauge_labelData_newBackground hS h𝔱 hκ hκ' (hρ X hX) hL hP hδ (H X hX) (hGz X hX) V
      (Θ X) (hz X hX) (hΘ X hX)
  -- `v = v_X` in `X`
  let v : Site C.size → G.carrier := fun x ↦
    if h : ∃ X ∈ ρ.treated, x ∈ (C.pi n ℓ.ord_le).unionSites X then w h.choose x else 1
  have hv {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) :
      ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, w X x = v x := fun x hx ↦ by
    have h : ∃ X ∈ ρ.treated, x ∈ (C.pi n ℓ.ord_le).unionSites X := ⟨X, hX, hx⟩
    have heq : h.choose = X := by_contra fun hne ↦ disjoint_left.1
      (ρ.disjoint_unionSites h.choose_spec.1 hX hne) h.choose_spec.2 hx
    simp only [v, dite_eq_left h, heq]
  refine ⟨v, {
    eq_one_of_notMem := fun x hx ↦ ?_
    eq_one_of_mem := fun x hx ↦ ?_
    cellGauge_eq := fun X hX x hx ↦ ?_
    operationGaugeProduct_eq := fun X hX A hA ↦ ?_
    stageData_eq := fun X hX Vn hVn i hi b hb ↦ ?_
    norm_bondRows_lt := fun X hX Vn hVn i hi b hb ↦ ?_
    labelDataHyp := fun X hX Vn hVn F hF ↦ ?_ }⟩
  · by_cases h : ∃ X ∈ ρ.treated, x ∈ (C.pi n ℓ.ord_le).unionSites X
    · obtain ⟨X, hX, hxX⟩ := h
      exact (hv hX x hxX).symm.trans
        (hwΛ X hX x fun hxΛ ↦ hx (mem_treatedBoxRegion.2 ⟨X, hX, hxΛ⟩))
    · exact dite_eq_right h
  · obtain ⟨X, hX, hxW⟩ := mem_chainNbhd.1 hx
    exact (hv hX x ((hρ X hX).oldNbhd_subset_unionSites le_rfl (hρ X hX).oldOrder_lt
      (by norm_num) hxW)).symm.trans (hwW X hX x hxW)
  · rw [← (hρ X hX).cellGauge_stageSeq_congr hL (hv hX) hx, hwc X hX, hv hX x hx]
  · exact ((hρ X hX).operationGaugeProduct_gauge_congr hL (hv hX) A).symm.trans (hwT X hX A hA)
  · rw [← (hρ X hX).stageData_gauge_congr_of_mem hL (hv hX) (.inl hb)]
    exact (hw X hX Vn hVn).1 i hi b hb
  · have h := (hw X hX Vn hVn).2.1 i hi b hb
    have e := (hρ X hX).stageData_gauge_congr_of_mem hL (hv hX) (𝔫 := 𝔫) (V := V) (R := R X)
      (.inr hb) P.depth
    rwa [ComplexData.bondRows, bondRows_congr (V' := (ℓ.stageData P.toOperationParams X
      𝔫.cubeTest.hr (V.gauge (w X)) P.depth).toComplex i) (congrArg Subtype.val e.symm) rfl]
  · exact ((hw X hX Vn hVn).2.2 F hF).1.gauge_congr (hρ X hX) hL (hv hX)

end MinimiserConstants.IsStageFieldConstant

end CoreLean.WilsonLoop
