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

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsStageFieldConstant.exists_gauge_boxes`: the
  transformation `v`, trivial off `Λ_𝒳` and on `𝒲₁`, and in every treated component constant on the
  blocks of `𝐁^{(N)}`, with the same `Π^Θ_X` at `V^v` as at `V` and with the hypotheses of
  `lem:label-data-background` at `V^v`.
* `CoreLean.WilsonLoop.Label.RChoice.chainNewMember_gauge`: the new background `U_n` does not see a
  gauge transformation of the data of the term which is trivial off `𝒵`.
* `CoreLean.WilsonLoop.Label.backgroundField_gauge`: the background `U^{(0)}_n` of the label for the
  data `V^v` is the transform of that for `V`, for every gauge transformation `v`.

## Implementation notes

* **The new background does not move.**  The field `V_n` after the operation, the data of `U_n` on
  the bonds of `T^{(n)}` with an end in `𝒵` (`def:chain-members`(iii)), is a variable of its own.
  A bond with one end in a box is such a bond, or, on a layer `j < n`, not a bond of the new
  sequence, whose domains `Ω^n_{j+1}` contain `𝒵`.
* **The other members move.**  The members `U_{1,2}`, `U_1` and `U_{n,Λ}` are formed from the data
  `V''` too.  The cut sequence has bonds of the layers `i < n` with both ends in the boxes away from
  `𝒲₁`, on which its data are `1` whatever `V''` is, so `U_{1,2}` for `V''^v` is not in general the
  transform of `U_{1,2}` by `v`.  (This is an observation about `def:chain-members`, not proved
  here.)  The hypotheses of `prop:chain-real` at the transformed fields are therefore not deduced
  from those at the fields of the term; `prop:chain-regular` proves them in this gauge.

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

/-! ### The new background -/

/-- **A gauge transformation trivial off `𝒵` changes the new data on no bond of the layers of the
new sequence** (Core, `def:chain-members`(iii)).  On `T^{(n)}` a bond with an end in
`𝒵` carries `V_n`; on a layer `j < n` it is not a bond of the new sequence, as `𝒵 ⊆ Ω^n_{j+1}`. -/
theorem RChoice.eqOnLayers_newData_gauge {P : OperationParams} {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld P) (hL : 28 ≤ C.L) {v : Site C.size → G.carrier}
    (hv : ∀ x ∉ ρ.region, v x = 1) (W : Finset (Site C.size)) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) :
    (ρ.newData (V.gauge v) Vn).EqOnLayers (hρ.chainNewSeq hL) W (ρ.newData V Vn) where
  layer j hj b hb _ _ := by
    have hgauge (h : b ∉ C.bondsMeeting j hj ρ.region) : V.gauge v j b.1 b.2 = V j b.1 b.2 :=
      let ⟨h₁, h₂⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 h)
      Data.gauge_apply_eq_self V hj (hv _ h₁) (hv _ h₂)
    rcases lt_trichotomy j n with hjn | rfl | hjn
    · rw [RChoice.newData_of_ne hjn.ne, RChoice.newData_of_ne hjn.ne]
      have hsub : ρ.region ⊆ (hρ.chainNewSeq hL).Ω (j + 1) := by
        rw [AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_left (Nat.succ_le_of_lt hjn)]
        exact subset_union_right
      obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
      exact hgauge fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (h₁ <| hsub ·) (h₂ <| hsub ·)
    · by_cases h : b ∈ C.bondsMeeting j hj ρ.region
      · exact (RChoice.newData_self_of_mem h).trans (RChoice.newData_self_of_mem h).symm
      · exact (RChoice.newData_self_of_notMem h).trans
          ((hgauge h).trans (RChoice.newData_self_of_notMem h).symm)
    · exact absurd hb
        (DomainSeq.notMem_layerBonds_of_lt AreSmallOld.chainNewSeq_Ω_succ hj hjn b)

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

end Label

/-! ### The transformation -/

namespace MinimiserConstants.IsStageFieldConstant

open Label Label.IsSmallOld

/-- **The fields of a term in the gauge of the boxes** (Core, `def:box-fluctuation`(iv), the proofs
of `prop:chain-regular` and of `prop:last-tests`, "The gauge").  Let `V` be a field of the label at
which the factor `Π^Θ_X` of the operation does not vanish, in any treated component `X`, and let
`z X` be a centre of the box of `X`, whose outer field is `V^{(N)}` on the bonds of `T^{(n)}` in `X`
with no end in `Λ_X`; there is one by `HasSupportMovedMinimiser.exists_isBoxPairCentreAt`.  There is
a gauge transformation `v`, trivial off `Λ_𝒳` and on `𝒲₁`, such that in every treated component

* `v` is constant on the blocks of the determining set `𝐁^{(N)}` of `X` (`DomainSeq.cellGauge`);
* `Π^Θ_X` is the same at `V^v` as at `V`;
* `V^v` has its data `V^{(N)}` in the gauge of `def:box-fluctuation`(iv), and its field `B'` is
  smaller than `δ'_n` on `𝐁_0`;
* `V^v` and `F^v` satisfy the hypotheses `LabelDataHyp` of `lem:label-data-background`, for every
  field `F` which is `V` next to `W_h`.

The last two hold at every configuration `Vn = M^n(U_n)` which is `V^{(N)}` on the bonds of
`T^{(n)}` in `X` with no end in `Λ_X`.

The new background `U_n` is the same for the data `V''^v` as for `V''`
(`Label.RChoice.chainNewMember_gauge`), and the background of the label for `V^v` is a gauge
transform of that for `V` (`Label.backgroundField_gauge`). -/
theorem exists_gauge_boxes [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ}
    (hc : K.IsStageFieldConstant hr hG c) {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs)
    (hκ' : 𝔫.κs ≤ 1 / 4) {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ C.L) (hP : 2 * P.aStar ≤ c)
    (hδ : ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c) {R : SignedPerm (Fin 4)} {s B₃ : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    (H : ∀ X ∈ ρ.treated, ℓ.IsBoxPairCentreAt P X 𝔫 R s (z X) B₃)
    (hGz : ∀ X ∈ ρ.treated, 𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le
      (ℓ.treatedBox P.toOperationParams X) (z X))
    (V : Data G C.toScales)
    (hz : ∀ X ∈ ρ.treated, ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), (z X).outer b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2)
    {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
    (hΘ : ∀ X (hX : X ∈ ρ.treated),
      (hρ X hX).operationGaugeProduct hL 𝔫 R s V (Θ X) ≠ 0) :
    ∃ v : Site C.size → G.carrier,
      (∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams ρ.treated, v x = 1) ∧
      (∀ x ∈ ℓ.chainNbhd P.toOperationParams ρ.treated 1, v x = 1) ∧
      ∀ X (hX : X ∈ ρ.treated),
        (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
          ((hρ X hX).stageSeq hL P.depth).cellGauge v x = v x) ∧
        (∀ A : (j : ℕ) → Form1 N (C.cellNum j), (∀ j μ y, ‖A j μ y‖ = ‖Θ X j μ y‖) →
          (hρ X hX).operationGaugeProduct hL 𝔫 R s (V.gauge v) A =
            (hρ X hX).operationGaugeProduct hL 𝔫 R s V (Θ X)) ∧
        ∀ Vn : Config N (C.cellNum n),
          (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
            (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 =
              ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2) →
          (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
            ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth i b.1 b.2 =
              ℓ.boxPairReferenceAt P X 𝔫 R s (z X) Vn i b.1 b.2) ∧
          (∀ i (hi : i ≤ C.k), ∀ b ∈ (hρ X hX).boxBonds hL i hi,
            ‖(ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr
              (V.gauge v) P.depth).toComplex.bondRows (ℓ.boxPairReferenceAt P X 𝔫 R s (z X) Vn)
                i b‖ < P.δ' n) ∧
          ∀ F : Data G C.toScales, (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
            b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
              F i b.1 b.2 = V i b.1 b.2) →
            (hρ X hX).LabelDataHyp hL 𝔫 R s (V.gauge v) (F.gauge v) (Θ X)
              (ℓ.boxPairReferenceAt P X 𝔫 R s (z X) Vn) := by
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
  refine ⟨v, fun x hx ↦ ?_, fun x hx ↦ ?_, fun X hX ↦ ⟨fun x hx ↦ ?_,
    fun A hA ↦ ?_, fun Vn hVn ↦ ⟨fun i hi b hb ↦ ?_, fun i hi b hb ↦ ?_, fun F hF ↦ ?_⟩⟩⟩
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
    have e := (hρ X hX).stageData_gauge_congr_of_mem hL (hv hX) (𝔫 := 𝔫) (V := V) (R := R)
      (.inr hb) P.depth
    rwa [ComplexData.bondRows, bondRows_congr (V' := (ℓ.stageData P.toOperationParams X
      𝔫.cubeTest.hr (V.gauge (w X)) P.depth).toComplex i) (congrArg Subtype.val e.symm) rfl]
  · exact ((hw X hX Vn hVn).2.2 F hF).1.gauge_congr (hρ X hX) hL (hv hX)

end MinimiserConstants.IsStageFieldConstant

end CoreLean.WilsonLoop
