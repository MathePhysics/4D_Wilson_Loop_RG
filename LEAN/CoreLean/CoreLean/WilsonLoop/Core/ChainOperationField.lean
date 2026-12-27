module

public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.ChainRegular

/-!
# The field after the operation on the bonds of the boxes

The chain of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:chain`) is formed at the
fields of a term and at a gauge field `V_n` on the bonds of `T^{(n)}` with an end in `𝒵`, "the field
after the operation" (the paragraph before `eq:chain-box-field`): it is `V''` on the bonds with no
end in a box, and in the boxes the weight `w^r_X` of the operation (`eq:box-weight`) does not vanish
at it.  This file proves for such a field what `prop:chain-regular` says of it: the field
`B_Λ = (1/i) log(V_n (V^r_Λ)⁻¹)` is defined, and at most `(1 + κ_s) M₀ ε_n`.

## Main definitions

* `CoreLean.WilsonLoop.Label.RChoice.IsOperationField`: `V_n` is a field after the operation.
* `CoreLean.WilsonLoop.Label.RChoice.boxesBackground`: the backgrounds `V^r_Λ` of all the treated
  components as one field, `V_Λ`.
* `CoreLean.WilsonLoop.Label.RChoice.IsChainRegularTerm`: the conclusion of `prop:chain-regular` at
  the fields of a term.

## Main statements

* `CoreLean.WilsonLoop.Label.bondDeviation_lt_one_and_norm_bondLog_lt_of_boxWeight_ne_zero`:
  where the weight of a box does not vanish, `V'` is within `1` of `1` and
  `‖(1/i) log V'(b)‖ < (1 + κ_s) M₀ ε_n` on the bonds of the box.
* `CoreLean.WilsonLoop.Label.RChoice.IsInGaugeOfBoxes.isNewFieldAtBoxes`: for data in the gauge of
  the boxes every field after the operation has the properties `Label.RChoice.IsNewFieldAtBoxes`
  which `prop:chain-regular` uses.
* `CoreLean.WilsonLoop.Label.RChoice.exists_isChainRegularTerm`: `prop:chain-regular` at the fields
  of a term, for every field after the operation.

## Implementation notes

* **The gauge of `G_r`.**  In the Core `V_n` is also `1` on the tree `G_r`.  The bounds do not use
  this, and `IsOperationField` does not ask it.
* **The outer field.**  The weight is read at `V_n`, and the boxes of `prop:chain-regular` at the
  block field of the term.  Both are `V''` on the bonds in a component with no end in its box, and
  `V^r_Λ` reads no others (`CubeTestParams.boxBackground_eq_of_mem_extensions`).

## References

* Core, the paragraph before `eq:chain-box-field`, `prop:chain-regular`, `def:box-weight`,
  `eq:box-weight`, `def:box-background`(iii), `def:box-pair`(iv).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The field of the box where its weight does not vanish** (Core, `eq:box-weight`,
`prop:chain-regular`: "since `χ̄` vanishes on `[1 + κ_s, ∞)`"): on the bonds `b` with an end in
`Λ_X` the logarithm of `V' = V_n (V^r_Λ)⁻¹` is defined and smaller than `(1 + κ_s) M₀ ε_n`. -/
theorem bondDeviation_lt_one_and_norm_bondLog_lt_of_boxWeight_ne_zero
    {X : Finset (C.pi n ℓ.ord_le).Idx}
    {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)} (hκ : 0 < 𝔫.κs)
    (hε : 0 < (𝔫.ε n).toReal) (h : ℓ.boxWeight P X 𝔫 R s V ≠ 0)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.treatedBoxBonds P X) :
    bondDeviation V (ℓ.boxBackgroundAt P X 𝔫 R s V) b < 1 ∧
      ‖bondLog V (ℓ.boxBackgroundAt P X 𝔫 R s V) b‖ < (1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal) := by
  obtain ⟨hd, hc⟩ := boxWeight_ne_zero_iff.1 h
  exact ⟨hd.bondDeviation_lt_one b hb, (div_lt_iff₀ (mul_pos P.M₀_pos hε)).1 (lt_of_not_ge
    (mt (softChiReal_eq_zero hκ) (CubeTestParams.boxWeightCutoff_ne_zero_iff.1 hc b hb)))⟩

namespace RChoice

variable (ρ : ℓ.RChoice) (𝔫) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **A field after the operation** (Core, the paragraph before `eq:chain-box-field`), at the data
`V` of the label: a gauge field `V_n` of `T^{(n)}` which is `V''` on the bonds with an end in `𝒵`
and none in a box, and at which the weights `w^r_X` of the treated components do not vanish. -/
structure IsOperationField (V : Data G C.toScales) (Vn : GField G (C.cellNum n)) : Prop where
  /-- `V_n = V''` on the bonds of `T^{(n)}` with an end in `𝒵` and none in a box. -/
  eqOffTreatedBoxes : ℓ.EqOffTreatedBoxes P.toOperationParams ρ.treated
    (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn
  /-- `w^r_X(V_n) ≠ 0` for every treated component `X`. -/
  boxWeight_ne_zero : ∀ X ∈ ρ.treated, ℓ.boxWeight P X 𝔫 (R X) s Vn ≠ 0

open Classical in
/-- **Fields of the boxes as one field**: `W X` on the bonds with an end in the box of a treated
component `X`, and `V` on the other bonds.  A bond has an end in one of the boxes at most
(`glueBoxes_of_mem`). -/
def glueBoxes (P : ROperationParams) (W : Finset (C.pi n ℓ.ord_le).Idx → GField G (C.cellNum n))
    (V : GField G (C.cellNum n)) : GField G (C.cellNum n) := fun μ y ↦
  if h : ∃ X ∈ ρ.treated, (μ, y) ∈ ℓ.treatedBoxBonds P X then W h.choose μ y else V μ y

/-- **The field `V_Λ`** (Core, `eq:chain-box-field`: "with the configuration `V^r_Λ` of
`def:box-background`(iii) in each box"): the background `V^r_Λ` of `X`, read at `Vt`, on the bonds
with an end in the box of a treated component `X`, and `Vt` on the other bonds. -/
def boxesBackground (P : ROperationParams) (Vt : GField G (C.cellNum n)) : GField G (C.cellNum n) :=
  ρ.glueBoxes P (fun X ↦ ℓ.boxBackgroundAt P X 𝔫 (R X) s Vt) Vt

variable {ρ 𝔫 R s}

omit [CompactSpace G.carrier] in
theorem glueBoxes_of_mem (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {W : Finset (C.pi n ℓ.ord_le).Idx → GField G (C.cellNum n)} {V : GField G (C.cellNum n)}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.treatedBoxBonds P X) : ρ.glueBoxes P W V b.1 b.2 = W X b.1 b.2 := by
  have h : ∃ X ∈ ρ.treated, (b.1, b.2) ∈ ℓ.treatedBoxBonds P X := ⟨X, hX, hb⟩
  have e : h.choose = X := by_contra fun hne ↦ disjoint_left.1
    ((hρ _ h.choose_spec.1).disjoint_treatedBoxBonds (hρ X hX) hne) h.choose_spec.2 hb
  rw [glueBoxes, dite_eq_left h, e]

omit [CompactSpace G.carrier] in
theorem glueBoxes_of_notMem {W : Finset (C.pi n ℓ.ord_le).Idx → GField G (C.cellNum n)}
    {V : GField G (C.cellNum n)} {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams ρ.treated)) :
    ρ.glueBoxes P W V b.1 b.2 = V b.1 b.2 :=
  dite_eq_right fun ⟨_, hX, hbX⟩ ↦
    hb (Scales.bondsMeeting_mono (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX) hbX)

/-- On the bonds of the box of `X` the field `V_Λ` is the background of `X`. -/
theorem boxesBackground_of_mem (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {Vt : GField G (C.cellNum n)} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.treatedBoxBonds P X) :
    ρ.boxesBackground 𝔫 R s P Vt b.1 b.2 = ℓ.boxBackgroundAt P X 𝔫 (R X) s Vt b.1 b.2 :=
  glueBoxes_of_mem hρ hX hb

/-- A field after the operation is one for the data transformed by a gauge transformation which is
`1` off the boxes. -/
theorem IsOperationField.gauge {V : Data G C.toScales} {Vn : GField G (C.cellNum n)}
    (H : ρ.IsOperationField (P := P) 𝔫 R s V Vn) (v : Site C.size → G.carrier)
    (hv : ∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams ρ.treated, v x = 1) :
    ρ.IsOperationField (P := P) 𝔫 R s (V.gauge v) Vn :=
  { H with
    eqOffTreatedBoxes := fun b hb hbΛ ↦ by
      rw [chainOldData_gauge, Data.gauge_apply_of_notMem_bondsMeeting hv _ hbΛ]
      exact H.eqOffTreatedBoxes b hb hbΛ }

variable [NeZero N] {hρ : ρ.TreatsSmallOld P.toOperationParams} {hL : 28 ≤ C.L}
  {B₃ ϑ εp εb α a : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
  {Vt : GField G (C.cellNum n)} {V : Data G C.toScales}

/-- **The reference data `V₀` of the boxes have values in `G`** (Core, `def:box-pair`(iv) with the
remark after it), for data in the gauge of the boxes: there are data `W₀` with values in `G` which
are `V₀` on the bonds of `T^{(n)}` with an end in a box. -/
theorem IsInGaugeOfBoxes.exists_reference_eq
    (H : IsInGaugeOfBoxes hρ hL 𝔫 R s B₃ ϑ εp εb α z Vt V a) :
    ∃ W₀ : Data G C.toScales, ∀ X ∈ ρ.treated, ∀ b ∈ ℓ.treatedBoxBonds P X,
      (W₀ n b.1 b.2 : GLN) = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig n b.1 b.2 := by
  have hW (X) (hX : X ∈ ρ.treated) : ∃ W : GField G (C.cellNum n), ∀ b ∈ ℓ.treatedBoxBonds P X,
      (W b.1 b.2 : GLN) = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig n b.1 b.2 := by
    obtain ⟨u, -, -, hu⟩ := Label.exists_boxPairReference_eq_averages_of_mem_bondsMeeting
      (H.isBoxAt X hX).isBoxPairCentreAt fun x _ ↦ (H.isBoxAt X hX).isMoveGaugeReal x
    refine ⟨Data.averages 𝔫.cubeTest.hr
      (((ℓ.boxMinimiserAt P X 𝔫 (R X) s (z X).outer).extend 1).gauge u) n, fun b hb ↦ ?_⟩
    have h := CubeTestParams.boxPairReference_apply_congr (P := 𝔫.cubeTest) (𝔱 := 𝔫.𝔱) (s := s)
      (h := LatticeSymm.ofSignedPerm (R X)) (z := z X) (W := Vt.toConfig)
      (W' := (z X).outer.toConfig)
      ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le))
      (fun c hc ↦ congrArg ((↑) : G.carrier → GLN) ((H.isBoxAt X hX).outer_eq hc).symm)
      (i := n) (hi := ℓ.ord_le) ((hρ X hX).treatedBoxBonds_subset_bondsWithin hb)
    exact (h.trans (hu n ℓ.ord_le b le_rfl hb fun h ↦ absurd h (lt_irrefl n))).symm
  choose! W hW using hW
  exact ⟨Function.update (fun _ _ _ ↦ 1) n (ρ.glueBoxes P W Vt), fun X hX b hb ↦ by
    rw [Function.update_self, glueBoxes_of_mem hρ hX hb, hW X hX b hb]⟩

/-- **The field after the operation, at data in the gauge of the boxes** (Core,
`prop:chain-regular`: "`‖B_Λ(c)‖ ≤ (1 + κ_s) M₀ ε_n`").  Every field `V_n` after the operation has
the properties `IsNewFieldAtBoxes` with `t = (1 + κ_s) M₀ ε_n`, for the background `V_Λ` of the
boxes and reference data `W₀` as in `IsInGaugeOfBoxes.exists_reference_eq`. -/
theorem IsInGaugeOfBoxes.isNewFieldAtBoxes
    (H : IsInGaugeOfBoxes hρ hL 𝔫 R s B₃ ϑ εp εb α z Vt V a) (hκ : 0 < 𝔫.κs)
    (hε : 0 < (𝔫.ε n).toReal) {W₀ : Data G C.toScales}
    (hW₀ : ∀ X ∈ ρ.treated, ∀ b ∈ ℓ.treatedBoxBonds P X,
      (W₀ n b.1 b.2 : GLN) = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig n b.1 b.2)
    {Vn : GField G (C.cellNum n)} (hVn : ρ.IsOperationField (P := P) 𝔫 R s V Vn) :
    ρ.IsNewFieldAtBoxes (P := P) 𝔫 R s z Vt V W₀ (ρ.boxesBackground 𝔫 R s P Vt) Vn
      ((1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal)) := by
  -- the background of a box is the same at `V_n` as at `Vt`
  have key (X) (hX : X ∈ ρ.treated) (b) (hb : b ∈ ℓ.treatedBoxBonds P X) :
      ρ.boxesBackground 𝔫 R s P Vt b.1 b.2 = ℓ.boxBackgroundAt P X 𝔫 (R X) s Vn b.1 b.2 := by
    rw [boxesBackground_of_mem hρ hX hb]
    refine (hρ X hX).boxBackgroundAt_congr_of_outerBonds
      (boxWeight_ne_zero_iff.1 (hVn.boxWeight_ne_zero X hX)).1.hasBoxBackground (fun c hc ↦ ?_) hb
    exact (H.field_eq X hX c hc).trans (hVn.eqOffTreatedBoxes c
      (Scales.bondsMeeting_mono (unionSites_subset_treatedRegion hX)
        (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_outerBonds.1 hc).1))
      (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX hc)).symm
  have hbond (b) (hb : b ∈ C.bondsMeeting n ℓ.ord_le
      (ℓ.treatedBoxRegion P.toOperationParams ρ.treated)) :
      bondDeviation Vn (ρ.boxesBackground 𝔫 R s P Vt) b < 1 ∧
        ‖bondLog Vn (ρ.boxesBackground 𝔫 R s P Vt) b‖ < (1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal) := by
    rw [treatedBoxRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb
    obtain ⟨X, hX, hbX⟩ := hb
    have h := bondDeviation_lt_one_and_norm_bondLog_lt_of_boxWeight_ne_zero hκ hε
      (hVn.boxWeight_ne_zero X hX) hbX
    rwa [bondDeviation, bondLog, key X hX b hbX]
  exact {
    background_eq := fun X hX b hb ↦ boxesBackground_of_mem hρ hX hb
    reference_eq := hW₀
    newField_eq := hVn.eqOffTreatedBoxes
    bondDeviation_lt_one := fun b hb ↦ (hbond b hb).1
    norm_bondLog_le := fun b hb ↦ (hbond b hb).2.le }

/-- The background `V_Λ` itself, continued by `V''` off the boxes, is a new field of the boxes with
`B_Λ = 0`. -/
theorem isNewFieldAtBoxes_glueBoxes (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {W₀ : Data G C.toScales} (hW₀ : ∀ X ∈ ρ.treated, ∀ b ∈ ℓ.treatedBoxBonds P X,
      (W₀ n b.1 b.2 : GLN) = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig n b.1 b.2)
    {t : ℝ} (ht : 0 ≤ t) :
    ρ.IsNewFieldAtBoxes (P := P) 𝔫 R s z Vt V W₀ (ρ.boxesBackground 𝔫 R s P Vt)
      (ρ.glueBoxes P (fun _ ↦ ρ.boxesBackground 𝔫 R s P Vt)
        (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V n)) t := by
  have key (b) (hb : b ∈ C.bondsMeeting n ℓ.ord_le
      (ℓ.treatedBoxRegion P.toOperationParams ρ.treated)) :
      ρ.glueBoxes P (fun _ ↦ ρ.boxesBackground 𝔫 R s P Vt)
        (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V n) b.1 b.2 =
          ρ.boxesBackground 𝔫 R s P Vt b.1 b.2 := by
    rw [treatedBoxRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb
    obtain ⟨X, hX, hbX⟩ := hb
    exact glueBoxes_of_mem hρ hX hbX
  exact {
    background_eq := fun X hX b hb ↦ boxesBackground_of_mem hρ hX hb
    reference_eq := hW₀
    newField_eq := fun b _ hb ↦ glueBoxes_of_notMem hb
    bondDeviation_lt_one := fun b hb ↦ by
      rw [bondDeviation, key b hb, ← bondDeviation, bondDeviation_self]
      exact one_pos
    norm_bondLog_le := fun b hb ↦ by
      rw [bondLog, key b hb, ← bondLog, bondLog_self, norm_zero]
      exact ht }

/-! ### The conclusion of the proposition at a term -/

variable (hρ hL 𝔫 R s B₃ ϑ εp εb α z Vt V a) in
/-- **`prop:chain-regular` at the fields of a term** (Core): the statements of the proposition on
the data `V` of the label, the block field `Vt`, centres `z` of the boxes, a gauge transformation
`v` and reference data `W₀`, with the constants `ε₁`, `α₀` of `eq:chain-constants`.

* `v` brings the data into the gauge of the boxes, where `‖B'‖ < δ'_n` on `𝐁₀`
  (`IsGaugeOfBoxes.norm_bondRows_lt`), the boxes have the bounds of `prop:box-background`(i) and
  `prop:box-pair`, and `V''` and `D_h` are regular with `a`.
* The data `V` of the label are regular with `a` on `W⁺`.
* `W₀` is the reference data `V₀` of the boxes on their bonds.
* The sources of the chain which do not see `v` have the constant `ε₁`, at every field `V_n` after
  the operation (`IsOperationField`).
* The source of `U_{1,2}`, formed at `V''^v`, has the constants `ε₁` and `α₀`.
* The four sets of data formed at `V''^v` are regular with `a`, at every field `V_n` after the
  operation.  In the Core `a = 2a_⋆`.

**What is not part of it.**
* The bound `α₁` of (H3).  It is the statement on the third link (`HasThirdLinkBound`,
  `exists_hasThirdLinkBound`).
* The last clause of the proposition, `eq:cut-trivial`: next to `∂𝒲₂` the configuration `U_{1,2}` is
  in some gauge `e^{ia₀A}` with a small form `A`.

**The frame.**  The Core states the proposition at the fields of the term and proves it in the gauge
of the boxes.  Here the source of `U_{1,2}` and the four sets of data are at `V''^v`, with the `v`
of the statement, and only what does not see `v` is at `V''`.  The conclusions at `V''^v` are not
carried back to the fields of the term, so this is not yet the proposition as it is stated. -/
structure IsChainRegularTerm (K' : MinimiserConstants G 𝔫.cubeTest.r C.L)
    (Kd : BackgroundFieldNumbers) (ε₁ α₀ : ℝ)
    (Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j))
    (v : Site C.size → G.carrier) (W₀ : Data G C.toScales) : Prop where
  /-- `v` brings the fields of the term into the gauge of the boxes. -/
  isGaugeOfBoxes : IsGaugeOfBoxes hρ hL 𝔫 R s z V Θ v
  /-- The boxes, `V''^v` and `D_h` in this gauge. -/
  isInGaugeOfBoxes : IsInGaugeOfBoxes hρ hL 𝔫 R s B₃ ϑ εp εb α z Vt (V.gauge v) a
  /-- The data of the label are regular on `W⁺`. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V a
  /-- `W₀ = V₀`, the reference data of the boxes at `Vt`, on the bonds of `T^{(n)}` with an end in a
  box: `𝖵^c` reads `W₀` there, also if there is no field `V_n` after the operation. -/
  reference_eq : ∀ X ∈ ρ.treated, ∀ b ∈ ℓ.treatedBoxBonds P X,
    (W₀ n b.1 b.2 : GLN) = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig n b.1 b.2
  /-- The field `V_n` at the boxes. -/
  isNewFieldAtBoxes : ∀ Vn : GField G (C.cellNum n), ρ.IsOperationField (P := P) 𝔫 R s V Vn →
    ρ.IsNewFieldAtBoxes (P := P) 𝔫 R s z Vt V W₀ (ρ.boxesBackground 𝔫 R s P Vt) Vn
      ((1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal))
  /-- The sources which do not see `v`. -/
  chainInvariantHyp : ∀ Vn : GField G (C.cellNum n), ρ.IsOperationField (P := P) 𝔫 R s V Vn →
    ChainInvariantHyp hρ 𝔫.toBoundaryParams hL K' Kd ε₁
      (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) W₀
      (ρ.boxesBackground 𝔫 R s P Vt) Vn
  /-- The source of `U_{1,2}`. -/
  chainCutHyp : ChainCutHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀
    ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀
  /-- The data `V''`, `𝖵^c`, `𝖵^Λ` and `𝖵^n`. -/
  isChainDataRegular : ∀ Vn : GField G (C.cellNum n), ρ.IsOperationField (P := P) 𝔫 R s V Vn →
    IsChainDataRegular hρ 𝔫.toBoundaryParams hL
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀
      (ρ.boxesBackground 𝔫 R s P Vt) Vn a

/-- **`prop:chain-regular` at the fields of a term** (Core): `exists_chainInvariantHyp_chainOldData`
with the reference data of the boxes and for every field after the operation, whose bound is
`t = (1 + κ_s) M₀ ε_n`.  The data of the term are given in the gauge of the boxes. -/
theorem exists_isChainRegularTerm {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams)
      (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → 0 < (𝔫.ε n).toReal →
      ∀ {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
        {K : CriticalExpansionNumbers} {eMc : ℕ} {c₀ Cu a₂ ϑ η ε₁ α₀ α₁ : ℝ},
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c₀ 𝔫 P n →
      𝔫.toBoundaryParams.IsOfMinimiser K' →
      K'.IsCutConstant 𝔫.cubeTest.hr 𝔫.cubeTest.hG Cu a₂ 𝔫.cubeTest.eMc →
      K'.IsChainRegularSmall Kd K 𝔫.cubeTest.eMc Cs cs Cu a₂ P.aStar ϑ η
        ((1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal)) ε₁ α₀ α₁ →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ εb α : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
        {V : Data G C.toScales} {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
        {v : Site C.size → G.carrier},
      IsGaugeOfBoxes hρ hL 𝔫 R s z V Θ v →
      IsInGaugeOfBoxes hρ hL 𝔫 R s B₃ ϑ η εb α z Vt (V.gauge v) (2 * P.aStar) →
      IsRegularData 𝔫.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V (2 * P.aStar) →
      ∃ W₀ : Data G C.toScales, IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ η εb α (2 * P.aStar) z Vt V
        K' Kd ε₁ α₀ Θ v W₀ := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_chainInvariantHyp_chainOldData hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro C n ℓ P ρ hρ hL 𝔫 h𝔫 hε K' Kd K eMc c₀ Cu a₂ ϑ η ε₁ α₀ α₁ hS hM hCu hN R s B₃ εb α z Vt V Θ
    v hv hV hreg
  obtain ⟨W₀, hW₀⟩ := hV.exists_reference_eq
  have hnew (Vn : GField G (C.cellNum n)) (hVn : ρ.IsOperationField (P := P) 𝔫 R s V Vn) :
      ρ.IsNewFieldAtBoxes (P := P) 𝔫 R s z Vt V W₀ (ρ.boxesBackground 𝔫 R s P Vt) Vn
        ((1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal)) :=
    { hV.isNewFieldAtBoxes hS.κs_pos hε hW₀ (hVn.gauge v hv.eq_one_of_notMem) with
      newField_eq := hVn.eqOffTreatedBoxes }
  have H' {Vn : GField G (C.cellNum n)} := H hρ hL h𝔫 hS hM hCu hN hv.eq_one_of_notMem hV
    (W₀ := W₀) (VΛ := ρ.boxesBackground 𝔫 R s P Vt) (Vn := Vn)
  exact ⟨W₀, {
    isGaugeOfBoxes := hv
    isInGaugeOfBoxes := hV
    isRegularData := hreg
    reference_eq := hW₀
    isNewFieldAtBoxes := hnew
    chainInvariantHyp := fun Vn hVn ↦ (H' (hnew Vn hVn)).1
    chainCutHyp := (H' (isNewFieldAtBoxes_glueBoxes hρ hW₀ hN.t_nonneg)).2.1
    isChainDataRegular := fun Vn hVn ↦ (H' (hnew Vn hVn)).2.2.2 }⟩

end RChoice

end CoreLean.WilsonLoop.Label
