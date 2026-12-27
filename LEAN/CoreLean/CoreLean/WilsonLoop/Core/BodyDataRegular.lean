module

public import CoreLean.WilsonLoop.Core.BodyConfigMove
public import CoreLean.WilsonLoop.Core.BoundaryFieldThird
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.LabelConfigRealPair
public import CoreLean.WilsonLoop.Core.PlaquetteCells
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.WilsonTailAtPair

/-!
# The data of the third configuration in the body are regular — `lem:component-hypotheses`(ii)

The data of the third configuration `c₁` on the body `𝖻_X` (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:chain-pair`(v)) are those of the label in `X^{∼-1}` and the averages
of the pair on the other bonds of the layers of the label.  On the outer bonds of the localisation
they are the averages of a small move of the second configuration, which is not given in the set
`𝒲₂` around the old region.

This file proves that these data have values in `G` and are regular on `𝖻_X`, if those of the label
are regular on `X`, and if outside `X^{∼-2}` they are near data regular on `𝖻_X ∖ 𝒲₂` for the
sequence of the second configuration.  That sequence, localised to `𝖻_X`, has off `X^{∼-2}` the
domains of the sequence of the label, so there data near regular data are regular, by
`thm:background-field`(iii).  The blocks of a plaquette of the data meet `X^{∼-2}` and then lie in
`X^{∼-1}`, or they do not.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsBodyDataRegular`: the data of `c₁` are regular data with
  values in `G`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsBodyDataNear`: outside `X^{∼-2}` they are near regular
  data for the sequence of the second configuration.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.mem_outerSeqOn_Ω_iff_labelSeqOn`: the domains of the two
  sequences, localised to `𝖻_X`, agree off `X^{∼-2}`.
* `CoreLean.WilsonLoop.exists_isRegularData_labelSeqOn_bodyDomain`: data on `𝖻_X` with two regular
  parts are regular.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isBodyDataRegular_of_isBodyDataNear`: the data of
  `c₁` are regular.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsBodyDataRegular.exists_chain`: the agreement of the data
  of the body with those of the label and the averages.

## References

* Core, `lem:component-hypotheses`(ii), `def:chain-pair`(i), (iv), (v), `def:chain-sequences`(iii),
  `thm:background-field`(iii), `def:regular-data`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

section Domains

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace Label

open scoped Label

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "Y₁" => Label.bodyDomain ℓ X 0
local notation "I₁" => Label.componentInterior ℓ X
local notation "I₂" => Label.componentInterior ℓ X 2

/-- A point of the body off `X^{∼-2}` does not lie in `𝒲₂`. -/
theorem AreSmallOld.notMem_chainNbhd_of_notMem_componentInterior (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hX : X ∈ 𝒳) {x : Site C.size} (hx : x ∈ Y₁) (hxI : x ∉ I₂) : x ∉ ℓ.chainNbhd P 𝒳 2 := by
  intro h
  obtain ⟨X', hX', hxX'⟩ := mem_chainNbhd.1 h
  have hxΩ : x ∈ ℓ.Ω n := (h𝒳 X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3)
    (mem_sdiff.2 ⟨hx, hxI⟩)
  exact (h𝒳 X' hX').notMem_Ω_of_mem_oldNbhd_three (oldNbhd_mono (by norm_num) hxX')
    (ℓ.toDomainSeq.Ω_anti (h𝒳 X' hX').oldOrder_lt hxΩ)

/-- **The sequence of the second configuration and that of the label, localised to the body, have
the same domains off `X^{∼-2}`** (Core, `def:chain-sequences`(iii)): there the sequence of the label
has the scale `n`, and so has the old sequence, which is cut at `𝒲₂` only. -/
theorem AreSmallOld.mem_outerSeqOn_Ω_iff_labelSeqOn (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (𝔟 : BoundaryParams C G) (hX : X ∈ 𝒳) {x : Site C.size} (hx : x ∈ Y₁) (hxI : x ∉ I₂) (j : ℕ) :
    x ∈ (h𝒳.outerSeqOn 𝔟 hL Y₁).Ω j ↔ x ∈ (ℓ.labelSeqOn 𝔟 Y₁).Ω j := by
  have hxΩ : x ∈ ℓ.Ω n := (h𝒳 X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3)
    (mem_sdiff.2 ⟨hx, hxI⟩)
  have hO : x ∈ outerSeq[h𝒳, hL, 𝔟].Ω n := by
    rw [h𝒳.chainOuterSeq_Ω hL _ _ (Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt),
      chainCutΩ_of_gt (h𝒳 X hX).oldOrder_lt]
    exact mem_inter.2 ⟨h𝒳.Ω_subset_chainOldΩ n hxΩ,
      mem_compl.2 (h𝒳.notMem_chainNbhd_of_notMem_componentInterior hX hx hxI)⟩
  rcases le_or_gt j n with hj | hj
  · rw [AreSmallOld.outerSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hj,
      DomainSeq.localisedSeq_Ω_of_le hj, mem_inter, mem_inter]
    exact and_congr_left fun _ ↦ iff_of_true (DomainSeq.Ω_anti _ hj hO)
      (ℓ.toDomainSeq.Ω_anti hj hxΩ)
  · rw [AreSmallOld.outerSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt hj,
      DomainSeq.localisedSeq_Ω_of_lt hj]

/-- The two sequences have the same bonds of the layers in the body with no end in `X^{∼-2}`. -/
theorem AreSmallOld.mem_layerBonds_outerSeqOn_iff_labelSeqOn (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) (hX : X ∈ 𝒳) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsWithin i hi Y₁)
    (hbI : b ∉ C.bondsMeeting i hi I₂) :
    b ∈ (h𝒳.outerSeqOn 𝔟 hL Y₁).layerBonds i hi ↔ b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  rw [Scales.mem_bondsMeeting, not_or] at hbI
  simp only [DomainSeq.mem_layerBonds, h𝒳.mem_outerSeqOn_Ω_iff_labelSeqOn hL 𝔟 hX h₁ hbI.1,
    h𝒳.mem_outerSeqOn_Ω_iff_labelSeqOn hL 𝔟 hX h₂ hbI.2]

end Label

end Domains

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size)

/-- **The data of `c₁` have values in `G` and are regular with the constant `a`** (Core, the proof
of `lem:component-hypotheses`(ii), `def:chain-pair`(v)), on the bonds which `c₁` reads.  On the
outer bonds of the localisation these data are the averages of the gauged move of the second
configuration, and on the inner bonds those of the label.  At a real pair this follows from
`prop:second-configuration`, through `IsBodyDataNear`. -/
def IsBodyDataRegular (a : ℝ) : Prop :=
  ∃ V₁ : Data G C.toScales,
    (∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) →
        h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i b.1 b.2 = V₁ i b.1 b.2) ∧
    IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) V₁ a

/-- **The data of `c₁` outside the component are near those of regular data** (Core, the proof of
`lem:component-hypotheses`(ii), the outer bonds), where the averages of `𝐔` are data `A` with values
in `G`.  There are data `V₂`, regular with the constant `ε` for the sequence of the second
configuration localised to `𝖻_X`, on the part of `𝖻_X` outside the set `𝒲₂` around the old region
and in the set `W⁺` of the label (`𝖻_X ∩ 𝒲₂ᶜ ∩ supportPlus`), such that

* `A` is within `ε` of `V₂` on the bonds of the label in `𝖻_X` with no end in `X^{∼-2}`;
* the data of `c₁` on the outer bonds of the localisation, the averages of the gauged move
  `𝒢(𝐇₁; c₂)`, have values in `G` within `ε` of `V₂`.

The first condition fixes the gauge of `V₂`: it is that of the averages of the pair on the bonds of
the label.  The averages of `𝒢(𝐇₁; c₂)` have to be near `V₂` in this gauge.

In the Core `V₂` are the averages of the second configuration `c₂`.  By
`prop:second-configuration` it is a gauge transform, with values in `G`, of a move of the gauge
field of the base by a number `τ_*` which tends to zero with `γ`.  So `cor:moved-plaquette`, (E1)
and `prop:regular-averages`(ii) bound the plaquettes of the averages by `2(ρ_{0,n} + 10τ_*)`, at
every real pair and at the new background, and `ε` is a multiple of this number. -/
def IsBodyDataNear (A : Data G C.toScales) (ε : ℝ) : Prop :=
  ∃ V₂ V₃ : Data G C.toScales,
    IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) V₂ ε ∧
    (∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
      b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
        bondDeviation (A i) (V₂ i) b ≤ ENNReal.ofReal ε) ∧
    ∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) → b ∉ ℓ.toDomainSeq.layerBonds i hi →
        h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i b.1 b.2 = V₃ i b.1 b.2 ∧
          bondDeviation (V₃ i) (V₂ i) b ≤ ENNReal.ofReal ε

variable {h𝒳 hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃}

/-- **The data of the label in the body** (Core, `def:chain-pair`(i), `def:label-data`(i), (iii)),
where the data of the component are data `V₀` with values in `G` and the averages of `𝐔` on the
layers of the new sequence in the body are data `A` with values in `G`: on the bonds of the layers
of the label in `𝖻_X` they are `V₀` in `X^{∼-1}` and `A` elsewhere.  On the bonds with an end in
`W_h^{∼1}` they are the field of the term, which `V₀` contains. -/
theorem pairLabelData_body_apply (hX : X ∈ 𝒳) {V₀ A : Data G C.toScales}
    (hV₀ : (h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
      (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X)
        (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) 0 =
          V₀.toComplex)
    (hA : ∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) → C.complexAverages U i b.1 b.2 = A i b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbY : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0)) :
    (𝒵.chainAt (f X)).pairLabelData P.toOperationParams 𝒳
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) (ℓ.bodyDomain X 0) i b.1 b.2 =
      ((if b ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i b.1 b.2 else A i b.1 b.2 :
        G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hcomp := h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3)
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt _ n.lt_succ_self) hb
  have hXs := h𝒳 X hX
  refine h𝒳.gluedLabelData_eq (hi := hi) (fun hF ↦ ?_) (fun X' hX' hI ↦ ?_) fun hI ↦ ?_
  · -- near the old region
    have hF' : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) := by
      rw [hcomp] at hF
      simpa [chainNbhd] using hF
    have hI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X) := by
      by_contra hI
      have key {y} (hy : y = b.2 ∨ y = b.2 + unit _ b.1)
          (hyW : (C.cells i hi).centre y ∈ ℓ.oldNbhd X (P.oldOrder n) 1) : False := by
        have h₂ := hXs.oldNbhd_one_subset_componentInterior_two hyW
        rw [← hXs.unionSites_sdiff_Ω_eq_componentInterior_two] at h₂
        exact (mem_sdiff.1 h₂).2 (hXs.mem_Ω_of_notMem_bondsWithin_componentInterior hin hI hy
          (mem_sdiff.1 h₂).1)
      exact (Scales.mem_bondsMeeting.1 hF').elim (key (.inl rfl)) (key (.inr rfl))
    rw [ite_eq_left hI]
    refine Eq.trans ?_ (congrFun₂ (congrFun hV₀ i) b.1 b.2)
    obtain ⟨hbN, e⟩ := hXs.pairLabelData_apply_of_mem_oldNbhd hL 𝔫 (𝒵.label X)
      ((h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s
        (𝒵.box X) (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X)
        (Nat.zero_le _) hi (hXs.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hI) hF'
    rw [e, IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi (mem_inter.2
      ⟨hbN, Scales.bondsWithin_mono (componentInterior_subset X) hI⟩),
      ComplexData.piecewise_apply_of_notMem hi fun h ↦ ((hXs.mem_boxBonds hL).1 h).2.2 hF',
      ComplexData.piecewise_apply_of_mem hi hF']
    rfl
  · rw [hcomp, mem_singleton] at hX'
    subst hX'
    rw [ite_eq_left hI]
    refine Eq.trans ?_ (congrFun₂ (congrFun hV₀ i) b.1 b.2)
    simp only [pairArguments, dite_eq_left hX]
  · rw [ite_eq_right (hI X (by simp [hcomp]))]
    exact hA i hi b (h𝒳.mem_layerBonds_of_notMem_componentInterior hL
      (h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams).unionSites_subset hb
      (Scales.bondsWithin_mono (subset_inter subset_rfl
        (h𝒳.bodyDomain_subset_chainNewSupport hX (Nat.zero_le 3))) hbY) hI).2.1 hbY

/-- **The data of the body agree with those of the label and the averages** (Core,
`def:chain-pair`(i), (v), the proof of `lem:component-hypotheses`(ii)): if the data of `c₁` have
values in `G` and are regular, there are such data `V₁` which are, as `WilsonTailDataAgree.chain`
asks, on all the bonds of the layers of the label in `𝖻_X` the data `V₀` of the component in
`X^{∼-1}` and the averages `A` elsewhere. -/
theorem IsBodyDataRegular.exists_chain {a : ℝ}
    (h : h𝒳.IsBodyDataRegular hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ a) (hX : X ∈ 𝒳) {a₀v a₁v B₃ : ℝ}
    (H : (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).MinimiserHyp 𝔫.cubeTest.hr
      (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.hG a₀v a₁v B₃) {V₀ A : Data G C.toScales}
    (hV₀ : (h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
      (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X)
        (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) 0 =
          V₀.toComplex)
    (hA : ∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) → C.complexAverages U i b.1 b.2 = A i b.1 b.2) :
    ∃ V₁ : Data G C.toScales,
      (∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) →
          h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i b.1 b.2 = V₁ i b.1 b.2) ∧
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) V₁ a ∧
      ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
        V₁ i b.1 b.2 = if b ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i b.1 b.2
          else A i b.1 b.2 := by
  classical
  obtain ⟨V, hV, hreg⟩ := h
  -- on the bonds of the layers of the label the new values, elsewhere the given data
  set V₁ : Data G C.toScales := Data.piecewise (fun i hi ↦ ℓ.toDomainSeq.layerBonds i hi ∩
    C.bondsWithin i hi (ℓ.bodyDomain X 0))
      (Data.piecewise (fun i hi ↦ C.bondsWithin i hi (ℓ.componentInterior X)) V₀ A) V with hV₁
  have hlabel (i) (hi : i ≤ C.k) (b) (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0)) :
      V₁ i b.1 b.2 = if b ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i b.1 b.2
        else A i b.1 b.2 := by
    rw [hV₁, Data.piecewise_apply_of_mem hi (mem_inter.2 ⟨hb, hbY⟩)]
    split_ifs with hI
    exacts [Data.piecewise_apply_of_mem hi hI, Data.piecewise_apply_of_notMem hi hI]
  have heq (i) (hi : i ≤ C.k) (b)
      (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi)
      (hbW : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳)) :
      V₁ i b.1 b.2 = V i b.1 b.2 := by
    have hbY := Scales.bondsWithin_mono inter_subset_left hbW
    by_cases hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi
    · refine (hlabel i hi b hbℓ hbY).trans (Subtype.ext ?_)
      rw [← hV i hi b hb hbW, bodyData, DomainSeq.linkData_of_mem hi hbℓ]
      exact (pairLabelData_body_apply hX hV₀ hA hbℓ hbY).symm
    · rw [hV₁]
      exact Data.piecewise_apply_of_notMem hi fun h ↦ hbℓ (mem_inter.1 h).1
  have hE : V₁.EqOnLayers (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) V :=
    ⟨fun i hi b hb h₁ h₂ ↦ heq i hi b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)⟩
  exact ⟨V₁, fun i hi b hb hbW ↦ (hV i hi b hb hbW).trans (congrArg _ (heq i hi b hb hbW).symm),
    (hE.isRegularData_iff_of_containsPlaquetteBlocks H.two_mul_L_le
      (H.hasCollar.containsPlaquetteBlocks H.two_mul_L_le)).2 hreg, hlabel⟩

end Label.AreSmallOld

open Label

/-- **The data of the body are regular if their two parts are** (Core, the proof of
`lem:component-hypotheses`(ii)): there are `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L`
only, with the following property at numbers `𝔟` for which `thm:minimiser` holds.  Let data `V`
agree on the bonds of the layers in `X^{∼-1}` with data `V₀`, regular on `X` with a constant `a`.
On those with no end in `X^{∼-2}` let `V` be within `ε ≤ c` of data `V₂`, regular with `ε` on
`𝖻_X ∖ 𝒲₂` for the sequence of the second configuration localised to `𝖻_X`.  If `C ε ≤ a`, then `V`
is regular on `𝖻_X` with the constant `a`. -/
theorem exists_isRegularData_labelSeqOn_bodyDomain {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c Cr : ℝ, 0 < c ∧ 1 ≤ Cr ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔟 : BoundaryParams C G}, 𝔟.r = r →
      ∀ {K : MinimiserConstants G 𝔟.r C.L}, 𝔟.IsOfMinimiser K → K.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
        {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
      ∀ {V V₀ V₂ : Data G C.toScales} {a ε : ℝ}, 0 ≤ ε → ε ≤ c → Cr * ε ≤ a →
      IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) V₀ a →
      IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) V₂ ε →
      (∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → V i b.1 b.2 = V₀ i b.1 b.2) →
      (∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
        b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
          bondDeviation (V i) (V₂ i) b ≤ ENNReal.ofReal ε) →
      IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) V a := by
  classical
  obtain ⟨c, Cr, hc, hCr, hpert⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  refine ⟨c, Cr, hc, hCr, ?_⟩
  intro C hCL 𝔟 hrr K h𝔟 hK n ℓ P 𝒳 h𝒳 hL X hX V V₀ V₂ a ε hε hεc hεa hV₀ hV₂ hin hout
  subst hCL hrr
  have hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.bodyDomain X 0 := unionSites_subset_bodyDomain
  -- the domains of the label localised to `X` and to the body agree in `X^{∼-1}`
  have hΩ {x} (hx : x ∈ ℓ.componentInterior X) (j : ℕ) :
      x ∈ (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).Ω j ↔
        x ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).Ω j := by
    rcases le_or_gt j n with hj | hj
    · have h := componentInterior_subset_minimalDomain hL 𝔟.M₁_le 𝔟.eMc_add_two_le hj hx
      rw [labelSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hj,
        DomainSeq.localisedSeq_Ω_of_le hj, mem_inter, mem_inter]
      exact and_congr_right fun _ ↦ iff_of_true (minimalDomain_mono hXY j h) h
    · rw [labelSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt hj,
        DomainSeq.localisedSeq_Ω_of_lt hj]
  -- the data of the label in `X`, with the values of `V` in `X^{∼-1}`
  have HX := h𝔟.minimiserHyp_labelSeqOn_chainNewSupport hK h𝒳 hL
    (𝔟.isUnion_grid_of_isUnion_pi (CubeGrid.isUnion_unionSites X))
  have hXW : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.chainNewSupport 𝒳 :=
    (unionSites_subset_treatedRegion hX).trans subset_union_right
  rw [inter_eq_left.2 hXW] at HX
  have h₀ : IsRegularData 𝔟.hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
      ((C.pi n ℓ.ord_le).unionSites X)
        (Data.piecewise (fun i hi ↦ C.bondsWithin i hi (ℓ.componentInterior X)) V V₀) a := by
    refine (Data.EqOnLayers.isRegularData_iff_of_containsPlaquetteBlocks ⟨fun i hi b hb _ _ ↦ ?_⟩
      HX.two_mul_L_le (HX.hasCollar.containsPlaquetteBlocks HX.two_mul_L_le)).2 hV₀
    by_cases hbI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)
    · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbI
      rw [Data.piecewise_apply_of_mem hi hbI]
      refine hin i hi b ?_ hbI
      simpa only [DomainSeq.mem_layerBonds, hΩ h₁, hΩ h₂] using hb
    · exact Data.piecewise_apply_of_notMem hi hbI
  -- the data off `X^{∼-2}`, with the values of `V₂` on the bonds which meet this set
  obtain ⟨S, hS⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  obtain ⟨S', hS'⟩ : ∃ S' : (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X 0)).Support K.eM₁ h𝔟.eM₁_le K.R₂,
      S'.sites = ℓ.bodyDomain X 0 ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) :=
    ⟨(h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h𝔟.M₁_eq.symm ▸ K.M₁_pos) h𝔟.eM₁_le_eM
      h𝔟.R₂_mul_M₁_le S).localisedInter
        (𝔟.isUnion_grid_of_isUnion_pi (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0)))
          (h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)) (h𝔟.M₁_eq.symm ▸ K.M₁_pos) h𝔟.R₂_mul_M₁_le,
      congrArg (fun T ↦ ℓ.bodyDomain X 0 ∩ (ℓ.chainOuterRegion P 𝒳 ∩ T)) hS⟩
  have h₂ : IsRegularData 𝔟.hr (h𝒳.outerSeqOn 𝔟 hL (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))
        (Data.piecewise (fun i hi ↦ C.bondsMeeting i hi (ℓ.componentInterior X 2)) V₂ V)
          (Cr * ε) := by
    have hR₂ := K.twentyOne_mul_le_R₂
    rw [← hS'] at hV₂ ⊢
    refine hpert rfl _ HX.two_mul_L_le S' (le_trans (by omega) K.two_le_eM₁)
      (by have := C.L_pos; omega) hε hεc hV₂ fun i hi b hb h₁ h₂ ↦ ?_
    by_cases hbI : b ∈ C.bondsMeeting i hi (ℓ.componentInterior X 2)
    · rw [bondDeviation_congr (Data.piecewise_apply_of_mem hi hbI) rfl, bondDeviation_self]
      exact zero_le
    · rw [hS'] at h₁ h₂
      have hbY : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) :=
        Scales.mem_bondsWithin.2 ⟨(mem_inter.1 h₁).1, (mem_inter.1 h₂).1⟩
      rw [bondDeviation_congr (Data.piecewise_apply_of_notMem hi hbI) rfl]
      exact hout i hi b ((h𝒳.mem_layerBonds_outerSeqOn_iff_labelSeqOn hL 𝔟 hX hbY hbI).1 hb) hbY hbI
  -- a plaquette of the data has its blocks in `X^{∼-1}`, or they do not meet `X^{∼-2}`
  intro j hj p hp hpY
  obtain ⟨hlt, ⟨x₀, -, hx₀⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hjn : j ≤ n := (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).le_of_mem_Ω
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hx₀
  have hcorner {x} (hx : x ∈ DomainSeq.plaqCornerSites j hj p) : x ∈ C.plaqCells hj p :=
    C.plaqCornerSites_subset_plaqCells hj p hx
  by_cases h : ∃ x ∈ C.plaqCells hj p, x ∈ ℓ.componentInterior X 2
  · obtain ⟨x, hx, hxI⟩ := h
    have hcells : C.plaqCells hj p ⊆ ℓ.componentInterior X := fun y hy ↦
      mem_componentInterior_of_dinf_le hxI
        ((Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne hx hy).trans
          ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos hjn)).trans
            (C.two_mul_pow_le_M_mul_R_mul_pow n n)))
    exact h₀.plaqDev_le_of_eqOn_plaqCells hp
      (fun y hy ↦ componentInterior_subset X (hcells (hcorner hy)))
      (fun y hy ↦ hΩ (hcells (hcorner hy)) j) (fun y hy ↦ (hΩ (hcells (hcorner hy)) (j + 1)).2)
      fun i hi _ b hb ↦ (Data.piecewise_apply_of_mem hi (Scales.bondsWithin_mono hcells hb)).symm
  · push Not at h
    have hΩ' {y} (hy : y ∈ DomainSeq.plaqCornerSites j hj p) (i : ℕ) :=
      h𝒳.mem_outerSeqOn_Ω_iff_labelSeqOn hL 𝔟 hX (mem_inter.1 (hpY hy)).1 (h y (hcorner hy)) i
    refine (h₂.plaqDev_le_of_eqOn_plaqCells hp (fun y hy ↦ ?_) (fun y hy ↦ (hΩ' hy j).symm)
      (fun y hy ↦ (hΩ' hy (j + 1)).1) fun i hi _ b hb ↦ ?_).trans hεa
    · obtain ⟨hyY, -⟩ := mem_inter.1 (hpY hy)
      exact mem_inter.2 ⟨hyY, mem_inter.2 ⟨mem_compl.2
        (h𝒳.notMem_chainNbhd_of_notMem_componentInterior hX hyY (h y (hcorner hy))),
          ℓ.Ω_self_subset_supportPlus (Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt)
            ((h𝒳 X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3)
              (mem_sdiff.2 ⟨hyY, h y (hcorner hy)⟩))⟩⟩
    · refine (Data.piecewise_apply_of_notMem hi fun hm ↦ ?_).symm
      obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
      exact (Scales.mem_bondsMeeting.1 hm).elim (h _ h₁) (h _ h₂)

/-- **The data of `c₁` are regular data with values in `G`** (Core, the proof of
`lem:component-hypotheses`(ii)): there are `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L`
only, with the following property where `thm:minimiser` holds.  Let the data of the component at the
pair be data `V₀` with values in `G`, regular on `X` with the constant `a`, and let the averages of
`𝐔` on the layers of the new sequence in the body be data `A` with values in `G`, equal to `V₀` on
the bonds of the label in `X^{∼-1}` with no end in `X^{∼-2}`.  If the data outside the component are
near regular data (`Label.AreSmallOld.IsBodyDataNear`) with `ε ≤ c` and `C ε ≤ a`, then the data of
`c₁` have values in `G` and are regular with the constant `a`. -/
theorem Label.AreSmallOld.exists_isBodyDataRegular_of_isBodyDataNear {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c Cr : ℝ, 0 < c ∧ 1 ≤ Cr ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G},
      𝔫.toBoundaryParams.r = r → ∀ {K : MinimiserConstants G 𝔫.toBoundaryParams.r C.L},
      𝔫.toBoundaryParams.IsOfMinimiser K → K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
        {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size} {V₀ A : Data G C.toScales} {a ε : ℝ},
      0 ≤ ε → ε ≤ c → Cr * ε ≤ a →
      (h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
        (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X)
          (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) 0 =
            V₀.toComplex →
      IsRegularData 𝔫.cubeTest.hr
        (ℓ.labelSeqOn 𝔫.toBoundaryParams ((C.pi n ℓ.ord_le).unionSites X))
          ((C.pi n ℓ.ord_le).unionSites X) V₀ a →
      (∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
          C.complexAverages U i b.1 b.2 = A i b.1 b.2) →
      (∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
        b ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) → V₀ i b.1 b.2 = A i b.1 b.2) →
      h𝒳.IsBodyDataNear hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ A ε →
      h𝒳.IsBodyDataRegular hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ a := by
  classical
  obtain ⟨c, Cr, hc, hCr, H⟩ := exists_isRegularData_labelSeqOn_bodyDomain hr hG L
  refine ⟨c, Cr, hc, hCr, ?_⟩
  intro C hCL 𝔫 hrr K h𝔟 hK n ℓ P 𝒳 h𝒳 hL X hX R s 𝒵 f U H₁ H₂ H₃ V₀ A a ε hε hεc hεa hV₀ hreg₀
    hA hV₀A ⟨V₂, V₃, hreg₂, hin, hout⟩
  have hsub := h𝒳.bodyDomain_subset_chainNewSupport hX (Nat.zero_le 3)
  set V : Data G C.toScales := fun i μ y ↦ if hi : i ≤ C.k then
    if (μ, y) ∈ ℓ.toDomainSeq.layerBonds i hi then
      if (μ, y) ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i μ y else A i μ y
    else V₃ i μ y else 1 with hV
  have hVin {i} {hi : i ≤ C.k} {b} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) : V i b.1 b.2 =
      if b ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i b.1 b.2 else A i b.1 b.2 := by
    simp only [hV, dite_eq_left hi, ite_eq_left hb]
  have hVout {i} {hi : i ≤ C.k} {b} (hb : b ∉ ℓ.toDomainSeq.layerBonds i hi) :
      V i b.1 b.2 = V₃ i b.1 b.2 := by
    simp only [hV, dite_eq_left hi, ite_eq_right hb]
  refine ⟨V, fun i hi b hb hbW ↦ ?_, H hCL hrr h𝔟 hK h𝒳 hL hX hε hεc hεa hreg₀ hreg₂
    (fun i hi b hb hbI ↦ ?_) fun i hi b hb hbY hbI ↦ ?_⟩
  · have hbY := Scales.bondsWithin_mono inter_subset_left hbW
    by_cases hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi
    · rw [hVin hbℓ, AreSmallOld.bodyData, DomainSeq.linkData_of_mem hi hbℓ]
      exact AreSmallOld.pairLabelData_body_apply hX hV₀ hA hbℓ hbY
    · rw [hVout hbℓ]
      exact (hout i hi b hb hbY hbℓ).1
  · have hin' : i ≤ n := DomainSeq.le_of_mem_layerBonds
      (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
    rw [hVin (DomainSeq.mem_layerBonds_of_localisedSeq (ℓ.Ω_of_lt _ n.lt_succ_self) hb
      (Scales.bondsWithin_mono ((componentInterior_subset_minimalDomain hL
        𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le le_rfl).trans
          (minimalDomain_mono unionSites_subset_bodyDomain n)) hbI)), ite_eq_left hbI]
  · by_cases hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi
    · have h₂ := hin i hi b hbℓ hbY hbI
      rwa [bondDeviation_congr (V := V i) (V' := A i) _ rfl]
      rw [hVin hbℓ]
      split_ifs with hI
      exacts [hV₀A i hi b hbℓ hI hbI, rfl]
    · rw [bondDeviation_congr (hVout hbℓ) rfl]
      exact (hout i hi b hb hbY hbℓ).2

end CoreLean.WilsonLoop
