module

public import CoreLean.WilsonLoop.Core.BoxDensityThreshold
public import CoreLean.WilsonLoop.Core.LastStageRegular
public import CoreLean.WilsonLoop.Core.StageReadBonds
public import CoreLean.WilsonLoop.Core.StageRegularStep

/-!
# A stage passes its room on — `prop:preparatory-tests`(i), (vi)

Core `prop:preparatory-tests` goes from the stage `m + 1` of the operation to the stage `m`.  Where
the data of the stage `m + 1` are regular with a constant below `2a_⋆` and its cascade function and
the test `χ'_j`, `j = h + m`, do not vanish, the data of the stage `m` are regular with *the same*
constant and its cascade function does not vanish.  So the room which the last stage has is passed
on to all the stages.

The regularity has two parts.  The plaquettes of the data of the stage `m` which contain no bond of
`𝖻(D_j)` are plaquettes of the data of the stage `m + 1`.  The others are at most `2δ̄_j` by
`prop:preparatory-tests`(vi), which is small with the couplings, for a fixed `a_⋆`.

## Main definitions

* `Label.IsSmallOld.HasStageRoomAt`: the data of a stage are regular with a given constant, and its
  cascade function does not vanish.
* `Label.IsSmallOld.PassesStageRoom`: where `χ'_j ≠ 0`, every stage has room if the one above has.
* `MinimiserConstants.IsStageRoomStepConstants`: below the bound `γ₀` of the couplings a stage
  passes the constant `3/2 a_⋆` on.

## Main statements

* `DomainSeq.IsGrowthAt.dataPlaqField_apply_eq`, `DomainSeq.IsGrowthAt.isRegularData_of_grown`: the
  data and the regularity for a sequence, from those for the sequence grown from it at one index.
* `Label.IsSmallOld.isRegularData_stageLocalData_of_stageNext`: the regularity of the data of the
  stage `m`, from that of the stage `m + 1`.
* `MinimiserConstants.IsPreparatoryConstants.exists_isStageRoomStepConstants`: the step at small
  couplings.

## Implementation notes

`DomainSeq.IsGrowthAt.isRegularData` (`Core/StageRegularStep.lean`) is the other direction.  It
compares the data of both sequences with the averages of one field, which exists for regular data of
the smaller sequence.  Here the regularity of these data is the conclusion, so the two data are
compared directly.  The hypotheses on them are those of
`DomainSeq.IsGrowthAt.fieldsWithData_subset`.

## References

* Core, `prop:preparatory-tests`, `def:successive-sequences`, `def:cascade`, `def:regular-data`,
  `def:preparatory-tests`, `sec:constants`.
-/

@[expose] public section

open Finset Filter
open scoped ENNReal Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N}

/-! ### A sequence and the sequence grown from it -/

namespace DomainSeq.IsGrowthAt

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e e' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e' he' R'} {W : Finset (Site S.size)} {j : ℕ} {V V' : Data G S}

/-- **The data on the common plaquettes of a sequence and of the sequence grown from it at the index
`j + 1`** (Core, `def:regular-data`, the proof of `prop:preparatory-tests`): let `V'` equal `V` on
the bonds of the layers of both sequences, and let it be the average `M(V_j)` on the new bonds of
the layer `j + 1`.  Then the two data agree at the bonds of a plaquette of the data of both
sequences. -/
theorem dataPlaqField_apply_eq (h : D.IsGrowthAt D' j) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hW : D.ContainsPlaquetteBlocks W)
    (hW' : D'.ContainsPlaquetteBlocks W)
    (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ D'.layerBonds i hi →
      (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
        V' i b.1 b.2 = V i b.1 b.2)
    (havg : ∀ hj : j + 1 ≤ S.k, ∀ c ∈ D'.layerBonds (j + 1) hj, c ∉ D.layerBonds (j + 1) hj →
      (S.cells (j + 1) hj).centre c.2 ∈ W → (S.cells (j + 1) hj).centre (c.2 + unit _ c.1) ∈ W →
        V' (j + 1) c.1 c.2 = stepAverage S hr j hj (V j) c.1 c.2)
    {i : ℕ} {hi : i ≤ S.k} {p : Site (S.cellNum i) × Fin 4 × Fin 4}
    (hp : p ∈ D.layerPlaquettes i hi) (hp' : p ∈ D'.layerPlaquettes i hi)
    (hpW : plaqCornerSites i hi p ⊆ W) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2)) :
    dataPlaqField hr D V i hi b.1 b.2 = dataPlaqField hr D' V' i hi b.1 b.2 := by
  have hc₁ := centre_mem_plaqCornerSites_of_mem hi (mem_bondsIn.1 hb).1
  have hc₂ := centre_mem_plaqCornerSites_of_mem hi (mem_bondsIn.1 hb).2
  have hVb (hbD : b ∈ D.layerBonds i hi) (hbD' : b ∈ D'.layerBonds i hi) :
      V i b.1 b.2 = V' i b.1 b.2 := (hV i hi b hbD hbD' (hpW hc₁) (hpW hc₂)).symm
  -- below `j + 1` the layers of `D'` lie in those of `D`
  have hlow {l : ℕ} (hl : l ≤ S.k) (hlj : l < j + 1) {c : Fin 4 × Site (S.cellNum l)}
      (hc : c ∈ D'.layerBonds l hl) (hcW : c ∈ S.bondsWithin l hl W) :
      V l c.1 c.2 = V' l c.1 c.2 :=
    (hV l hl c (h.layerBonds_subset hl hlj.ne hc) hc (Scales.mem_bondsWithin.1 hcW).1
      (Scales.mem_bondsWithin.1 hcW).2).symm
  rcases lt_trichotomy i (j + 1) with hij | rfl | hij
  · -- below `j + 1` the domains agree
    rw [← dataPlaqField_apply_congr_of_iff hr V hi (by rw [h.Ω_eq_of_ne i hij.ne])]
    refine dataPlaqField_apply_congr_of_eqOn_layerBonds hRM' hW' hp' hpW hb
      (fun hbD' ↦ hVb (h.layerBonds_subset hi hij.ne hbD') hbD')
      fun l hl hli c hc hcW _ ↦ hlow hl (hli.trans hij) hc hcW
  · by_cases hbΩ : b ∈ S.bondsMeeting (j + 1) hi (D.Ω (j + 1))
    · -- a bond of the layer `j + 1` of both
      have hbΩ' := Scales.bondsMeeting_mono h.Ω_subset hbΩ
      have hno := (D.mem_layerPlaquettes.1 hp).2.2
      have hbD : b ∈ D.layerBonds (j + 1) hi :=
        D.mem_layerBonds.2 ⟨Scales.mem_bondsMeeting.1 hbΩ, hno _ hc₁, hno _ hc₂⟩
      rw [dataPlaqField_apply_of_mem hr D V hi (Scales.mem_bondsMeeting.1 hbΩ),
        dataPlaqField_apply_of_mem hr D' V' hi (Scales.mem_bondsMeeting.1 hbΩ')]
      exact hVb hbD (h.layerBonds_succ_subset hi hbD)
    by_cases hbΩ' : b ∈ S.bondsMeeting (j + 1) hi (D'.Ω (j + 1))
    · -- a new bond
      have hno := (D'.mem_layerPlaquettes.1 hp').2.2
      rw [dataPlaqField_succ_apply_of_not_mem hr D V hi (mt Scales.mem_bondsMeeting.2 hbΩ),
        dataPlaqField_apply_of_mem hr D' V' hi (Scales.mem_bondsMeeting.1 hbΩ')]
      exact (havg hi b (D'.mem_layerBonds.2
        ⟨Scales.mem_bondsMeeting.1 hbΩ', hno _ hc₁, hno _ hc₂⟩)
        (fun hbD ↦ hbΩ (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hbD).1))
        (hpW hc₁) (hpW hc₂)).symm
    · -- both data are averages of the data below
      rw [← dataPlaqField_apply_congr_of_iff hr V hi (iff_of_false
        (mt Scales.mem_bondsMeeting.2 hbΩ') (mt Scales.mem_bondsMeeting.2 hbΩ))]
      refine dataPlaqField_apply_congr_of_eqOn_layerBonds hRM' hW' hp' hpW hb
        (fun hbD' ↦ absurd (Scales.mem_bondsMeeting.2 (D'.mem_layerBonds.1 hbD').1) hbΩ')
        fun l hl hli c hc hcW _ ↦ hlow hl hli hc hcW
  · -- above `j + 1` the data do not read the scale `j`
    have hup : dataPlaqField hr D (Function.update V' j (V j)) i hi =
        dataPlaqField hr D V' i hi := by
      obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      funext μ y
      simp only [dataPlaqField, Function.update_of_ne (by omega : l + 1 ≠ j),
        Function.update_of_ne (by omega : l ≠ j)]
    rw [dataPlaqField_apply_congr_of_iff (D := D) (D' := D') hr V' hi
      (by rw [h.Ω_eq_of_ne i hij.ne']), ← hup]
    have hD' {l : ℕ} (hl : l ≤ S.k) (hlj : l ≠ j) {c : Fin 4 × Site (S.cellNum l)}
        (hc : c ∈ D.layerBonds l hl) : c ∈ D'.layerBonds l hl := by
      rcases eq_or_ne l (j + 1) with rfl | hlj'
      · exact h.layerBonds_succ_subset hl hc
      · rwa [h.layerBonds_eq hl hlj hlj']
    refine dataPlaqField_apply_congr_of_eqOn_layerBonds hRM hW hp hpW hb (fun hbD ↦ ?_)
      fun l hl hli c hc hcW _ ↦ ?_
    · rw [Function.update_of_ne (by omega : i ≠ j)]
      exact hVb hbD (hD' hi (by omega) hbD)
    · rcases eq_or_ne l j with rfl | hlj
      · rw [Function.update_self]
      · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hcW
        rw [Function.update_of_ne hlj]
        exact (hV l hl c hc (hD' hl hlj hc) h₁ h₂).symm

/-- **The regularity for a sequence, from that for the sequence grown from it at the index `j + 1`**
(Core, the proof of `prop:preparatory-tests`): let the data `V` and `V'` be as in
`dataPlaqField_apply_eq`, let `V'` be regular with `ε`, and let the plaquettes of the data `V` of
the layer `j` with a corner in the new domain `Ω'_{j+1}` be at most `ε`.  Then `V` is regular with
`ε`. -/
theorem isRegularData_of_grown (h : D.IsGrowthAt D' j) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hW : D.ContainsPlaquetteBlocks W)
    (hW' : D'.ContainsPlaquetteBlocks W)
    (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ D'.layerBonds i hi →
      (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
        V' i b.1 b.2 = V i b.1 b.2)
    (havg : ∀ hj : j + 1 ≤ S.k, ∀ c ∈ D'.layerBonds (j + 1) hj, c ∉ D.layerBonds (j + 1) hj →
      (S.cells (j + 1) hj).centre c.2 ∈ W → (S.cells (j + 1) hj).centre (c.2 + unit _ c.1) ∈ W →
        V' (j + 1) c.1 c.2 = stepAverage S hr j hj (V j) c.1 c.2)
    {ε : ℝ} (hreg : IsRegularData hr D' W V' ε)
    (hold : ∀ hj : j ≤ S.k, ∀ p ∈ D.layerPlaquettes j hj, plaqCornerSites j hj p ⊆ W →
      (∃ x ∈ plaqCornerSites j hj p, x ∈ D'.Ω (j + 1)) →
        (plaqDev (dataPlaqField hr D V j hj) p : ℝ) ≤ ε) :
    IsRegularData hr D W V ε := by
  intro i hi p hp hpW
  by_cases hnew : ∃ x ∈ plaqCornerSites i hi p, x ∈ D'.Ω (i + 1)
  · obtain rfl : i = j := by
      by_contra hij
      obtain ⟨x, hx, hxΩ⟩ := hnew
      exact (D.mem_layerPlaquettes.1 hp).2.2 x hx (h.Ω_eq_of_ne (i + 1) (by omega) ▸ hxΩ)
    exact hold hi p hp hpW hnew
  push Not at hnew
  obtain ⟨hlt, ⟨x, hx, hxΩ⟩, -⟩ := D.mem_layerPlaquettes.1 hp
  have hsub : D.Ω i ⊆ D'.Ω i := by
    rcases eq_or_ne i (j + 1) with rfl | hij
    exacts [h.Ω_subset, (h.Ω_eq_of_ne i hij).ge]
  have hp' : p ∈ D'.layerPlaquettes i hi :=
    D'.mem_layerPlaquettes.2 ⟨hlt, ⟨x, hx, hsub hxΩ⟩, hnew⟩
  rw [plaqDev_congr fun b hb ↦ congrArg Subtype.val
    (h.dataPlaqField_apply_eq hRM hRM' hW hW' hV havg hp hp' hpW hb)]
  exact hreg i hi p hp' hpW

end DomainSeq.IsGrowthAt

/-! ### The stages -/

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- **`χ^{(j)}_cpl = 1` at the outer variable `0`** (Core, `def:preparatory-tests`(iv)), for a
positive threshold `ϑ_j`. -/
theorem stageOuterTest_zero (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝔫 : StageNumbers C G) {j : ℕ} (hj : j < n) (hϑ : 0 < 𝔫.ϑ j) :
    ℓ.stageOuterTest X 𝔫 j hj 0 = 1 := by
  classical
  exact Finset.prod_eq_one fun _ _ ↦ ite_eq_left fun _ _ ↦ by simpa using hϑ

namespace IsSmallOld

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  [CompactSpace G.carrier]

/-- **The stage `m` has room at the data `W = V^{(m)}`** (Core, `def:preparatory-tests`(i)): the
data of `U^{(m)}_{n,X}` are regular on `X` with the constant `ε₁`, and `χ^{(m)}_X(W) ≠ 0`.  With
`ε₁ = 2a_⋆` and `m + 1` for `m` this is the condition `φ_m ≠ 0` (`stageFactor`).  The room is in a
constant `ε₁ < 2a_⋆`. -/
@[mk_iff]
structure HasStageRoomAt (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (m : ℕ) (ε₁ : ℝ) (W : Data G C.toScales) : Prop where
  /-- The data of `U^{(m)}_{n,X}` are regular with `ε₁`. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
    (hX.stageLocalData hL 𝔫 m W) ε₁
  /-- `χ^{(m)}_X ≠ 0`. -/
  cascadeFunction_ne_zero : hX.cascadeFunction hL 𝔫 m W ≠ 0

/-- **Every stage passes its room on** with the constant `ε₁` (Core, `prop:preparatory-tests`(i),
(vi)), `0 ≤ m < N`, `j = h + m`: at all data `W = V^{(m)}` with `χ'_j ≠ 0`, if the stage `m + 1` has
room at `V^{(m+1)}` with the constant `ε₁`, then the stage `m` has room at `W` with the same
constant. -/
def PassesStageRoom (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (ε₁ : ℝ) : Prop :=
  ∀ (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales),
    hX.HasStageRoomAt hL 𝔫 (m + 1) ε₁
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W) →
    hX.stageDeviationTest hL 𝔫 m hm W ≠ 0 → hX.HasStageRoomAt hL 𝔫 m ε₁ W

variable {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}
  {W W' : Data G C.toScales} {ε₁ ε₂ : ℝ}

/-- Room with a constant is room with every larger one. -/
theorem HasStageRoomAt.mono (h : hX.HasStageRoomAt hL 𝔫 m ε₁ W) (hε : ε₁ ≤ ε₂) :
    hX.HasStageRoomAt hL 𝔫 m ε₂ W :=
  ⟨h.isRegularData.mono hε, h.cascadeFunction_ne_zero⟩

/-- **The room of a stage reads the data through those of `U^{(m)}_{n,X}` only.** -/
theorem hasStageRoomAt_congr (h : hX.stageLocalData hL 𝔫 m W = hX.stageLocalData hL 𝔫 m W') :
    hX.HasStageRoomAt hL 𝔫 m ε₁ W ↔ hX.HasStageRoomAt hL 𝔫 m ε₁ W' := by
  rw [hasStageRoomAt_iff, hasStageRoomAt_iff, h, hX.cascadeFunction_congr hL 𝔫 h]

/-- **The room of a stage reads the data on `stageLocalReadBonds m` only** (Core,
`def:successive-sequences`(iii)): data which agree on the bonds which the data of `U^{(m)}_{n,X}`
read have room with the same constants. -/
theorem hasStageRoomAt_congr_of_eqOn
    (h : Set.EqOn W.toBond W'.toBond (hX.stageLocalReadBonds hL m)) :
    hX.HasStageRoomAt hL 𝔫 m ε₁ W ↔ hX.HasStageRoomAt hL 𝔫 m ε₁ W' := by
  rw [hasStageRoomAt_iff, hasStageRoomAt_iff,
    hX.dependsOnBonds_cascadeFunction_stageLocalReadBonds hL 𝔫 m h]
  exact and_congr_left' (iff_of_eq
    (hX.dependsOnBonds_isRegularData_stageLocalData_stageLocalReadBonds hL 𝔫 m ε₁ h))

/-- **`φ_m ≠ 0` where the stage `m + 1` has room** with a constant of at most `2a_⋆` (Core,
`eq:stage-factors`). -/
theorem HasStageRoomAt.stageFactor_ne_zero {hm : P.oldOrder n + m < n}
    (h : hX.HasStageRoomAt hL 𝔫 (m + 1) ε₁
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W))
    (hε : ε₁ ≤ 2 * P.aStar) : hX.stageFactor hL 𝔫 m hm W ≠ 0 := by
  classical
  exact mul_ne_zero h.cascadeFunction_ne_zero
    (ite_ne_right_iff.2 ⟨h.isRegularData.mono hε, one_ne_zero⟩)

variable (hX hL 𝔫) in
/-- **The plaquettes with a bond of `𝖻(D_j)` of the data of a stage and of the localised data**
(Core, `def:successive-sequences`(iii), `def:regular-data`), `j = h + m`: a plaquette of the layer
`j` of the `m`-th sequence localised to `X` which contains a bond of `𝖻(D_j)` is a plaquette of that
layer of the `m`-th sequence, its corners lie in `Ω^{(m)}_j`, and both data on it are `W_j`. -/
theorem plaqDev_stageLocalData_eq_of_mem_stageFineBonds (hm : P.oldOrder n + m < n)
    (W : Data G C.toScales) {p : Site (C.cellNum (P.oldOrder n + m)) × Fin 4 × Fin 4}
    (hp : p ∈ (hX.stageLocalSeq hL 𝔫 m).layerPlaquettes (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2))
    (hbD : b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    p ∈ (hX.stageSeq hL m).layerPlaquettes (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le ∧
      plaqDev (dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (hX.stageLocalData hL 𝔫 m W)
          (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le) p =
        plaqDev (dataPlaqField 𝔫.cubeTest.hr (hX.stageSeq hL m) W
          (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le) p := by
  have hj := (hm.trans_le ℓ.ord_le).le
  obtain ⟨hlt, ⟨x, hx, hxΩ⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  -- no corner lies in `Ω_{j+1}`, and all of them lie in `Ω''_j`
  obtain ⟨w, hw, hwD⟩ : ∃ w ∈ DomainSeq.plaqCornerSites (P.oldOrder n + m) hj p,
      w ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) := by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hbD).1 with h | h
    exacts [⟨_, DomainSeq.centre_mem_plaqCornerSites_of_mem hj h₁, h⟩,
      ⟨_, DomainSeq.centre_mem_plaqCornerSites_of_mem hj h₂, h⟩]
  have hno := hX.notMem_Ω_of_mem_layerPlaquettes hL 𝔫 hm hp hw hwD
  have hcorn : DomainSeq.plaqCornerSites (P.oldOrder n + m) hj p ⊆
      (hX.stageSeq hL m).Ω (P.oldOrder n + m) := by
    rw [stageSeq_Ω, stageΩ_of_le le_rfl]
    exact (C.plaqCornerSites_subset_plaqCells hj p).trans
      ((hX.plaqCells_subset_cascadeLayer_of_notMem hL hm hlt.ne hno hb hbD).1.trans
        (hX.cascadeLayer_subset_reducedΩ (Nat.le_add_right _ _)))
  have hno' : ∀ x ∈ DomainSeq.plaqCornerSites (P.oldOrder n + m) hj p,
      x ∉ (hX.stageSeq hL m).Ω (P.oldOrder n + m + 1) := by
    rwa [stageSeq_Ω, stageΩ_of_gt (Nat.lt_succ_self _)]
  refine ⟨(DomainSeq.mem_layerPlaquettes _).2 ⟨hlt, ⟨x, hx, hcorn hx⟩, hno'⟩, ?_⟩
  have hcorn' : DomainSeq.plaqCornerSites (P.oldOrder n + m) hj p ⊆
      (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m) := fun z hz ↦ by
    have hmin := minimalDomain_succ_subset _ (hX.mem_minimalDomain_succ_of_dinf_stageDomain_le hL 𝔫
      (Nat.le_add_right _ m) hm hwD
      ((Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne (C.plaqCornerSites_subset_plaqCells hj p hz)
        (C.plaqCornerSites_subset_plaqCells hj p hw)).trans
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos (Nat.le_succ _)))))
    rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hm.le]
    exact mem_inter.2 ⟨hcorn hz, hmin⟩
  rw [plaqDev_dataPlaqField_of_subset _ _ _ hj hcorn',
    plaqDev_dataPlaqField_of_subset _ _ _ hj hcorn]
  refine plaqDev_congr fun c hc ↦ congrArg Subtype.val (hX.stageLocalData_of_mem hL 𝔫 hj ?_)
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hc
  replace h₁ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj h₁
  replace h₂ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj h₂
  exact (DomainSeq.mem_layerBonds _).2 ⟨.inl (hcorn h₁), hno' _ h₁, hno' _ h₂⟩

variable (hX hL 𝔫) in
/-- **The regularity of the data of the stage `m`, from that of the stage `m + 1`** (Core, the proof
of `prop:preparatory-tests`(i)), `j = h + m`: let the data of the stage `m + 1` at `V^{(m+1)}` be
regular with `ε₁`, and let the plaquettes of `W = V^{(m)}` of the layer `j` which contain a bond of
`𝖻(D_j)` be at most `ε₁` (`prop:preparatory-tests`(vi)).  Then the data of the stage `m` at `W` are
regular with `ε₁`. -/
theorem isRegularData_stageLocalData_of_stageNext (hm : P.oldOrder n + m < n)
    (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) (ℓ.componentSupport X)
      (hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm W)) ε₁)
    (hpl : ∀ p ∈ (hX.stageSeq hL m).layerPlaquettes (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le,
      (∃ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2),
        b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) →
      (plaqDev (dataPlaqField 𝔫.cubeTest.hr (hX.stageSeq hL m) W (P.oldOrder n + m)
        (hm.trans_le ℓ.ord_le).le) p : ℝ) ≤ ε₁) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
      (hX.stageLocalData hL 𝔫 m W) ε₁ := by
  have hgr : (hX.stageLocalSeq hL 𝔫 m).IsGrowthAt (hX.stageLocalSeq hL 𝔫 (m + 1))
      (P.oldOrder n + m) := hX.isGrowthAt_stageLocalSeqOn hL 𝔫 _ m
  refine hgr.isRegularData_of_grown 𝔫.two_mul_L_le_mul_pow_eMc 𝔫.two_mul_L_le_mul_pow_eMc
    (hX.containsPlaquetteBlocks_componentSupport hL 𝔫 m)
    (hX.containsPlaquetteBlocks_componentSupport hL 𝔫 (m + 1)) (fun i hi b hb hb' _ _ ↦ ?_)
    (fun _ c hc hc' _ _ ↦ (hX.stepAverage_stageLocalData_stageNext hL 𝔫 _ hm W
      (hX.mem_stageCoarseBonds_of_mem_layerBonds hL 𝔫 hm subset_rfl hc hc')).symm) hreg
    fun hj p hp _ ⟨x, hx, hxΩ⟩ ↦ ?_
  · -- a bond of `𝖻(D_j)` is not one of the layer `j` of the stage `m + 1`
    refine hX.stageLocalData_stageNext_apply hL 𝔫 hm W hi hb fun hij h ↦ ?_
    subst hij
    rw [DomainSeq.layerBonds_eq_sdiff, Finset.mem_sdiff] at hb'
    exact absurd (Scales.bondsMeeting_mono
      ((hX.stageLocalSeq_succ_Ω_sdiff hL 𝔫 hm).symm.subset.trans sdiff_subset) h) hb'.2
  · -- a plaquette with a corner in the new domain contains a bond of `𝖻(D_j)`
    obtain ⟨b, hb, hbD⟩ : ∃ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2),
        b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm := by
      by_contra hpD
      have hp' := hX.mem_layerPlaquettes_succ hL 𝔫 hm hp
        fun b hb hbD ↦ hpD ⟨b, hb, mk_mem_stageVariableBonds.1 hbD⟩
      exact ((DomainSeq.mem_layerPlaquettes _).1 hp').2.2 x hx hxΩ
    obtain ⟨hp', he⟩ := plaqDev_stageLocalData_eq_of_mem_stageFineBonds hX hL 𝔫 hm W hp hb hbD
    exact (congrArg NNReal.toReal he).trans_le (hpl p hp' ⟨b, hb, hbD⟩)

end IsSmallOld

end Label

/-! ### The step at small couplings -/

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **A stage passes its room on below the bound `γ₀` of the couplings** (Core,
`prop:preparatory-tests`(i), (vi), `sec:constants`), at the numbers `K` of `thm:minimiser`, the
block size `M_c = L^{eMc}`, and the constants `a_⋆`, `a`, `β` and `M`.  Let `S` be an admissible
system with a last coupling of at most `γ₀`, with the numbers of the operation as in
`IsPreparatoryConstants`, and let `X` be small and old.  Then every stage passes its room on with
the constant `3/2 a_⋆` (`Label.IsSmallOld.PassesStageRoom`).  As `3/2 a_⋆ < 2a_⋆`, the regularity is
the strict form of that in the factor `φ_m`. -/
def MinimiserConstants.IsStageRoomStepConstants (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (aStar : ℝ) (a : AdmissibleConstants)
    (β : ℝ) (M : ℕ) (γ₀ : ℝ) : Prop :=
  ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
  ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G),
    𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
  ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
    (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
    𝔫.HasSystemNumbers n → P.β = β → S.κs ≤ P.β / 4 → P.aStar = aStar →
    P.depth = S.depth a ĝ n → (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
    hX.PassesStageRoom hL 𝔫 (3 / 2 * P.aStar)

/-- The bound of the couplings may be lowered. -/
theorem MinimiserConstants.IsStageRoomStepConstants.mono {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {aStar : ℝ} {a : AdmissibleConstants}
    {β : ℝ} {M : ℕ} {γ₀ γ₁ : ℝ} (h : K.IsStageRoomStepConstants hr hG eMc aStar a β M γ₀)
    (hγ : γ₁ ≤ γ₀) : K.IsStageRoomStepConstants hr hG eMc aStar a β M γ₁ :=
  fun S ĝ hS hM hg ↦ h S ĝ hS hM (hg.trans hγ)

/-- **The step for some bound `γ` of the couplings in `def:admissible` gives it for every smaller
one** (`ParameterSystem.IsAdmissible.withGamma`): the depth and the thresholds `δ'_i` do not read
`γ`. -/
theorem MinimiserConstants.IsStageRoomStepConstants.withGamma {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {aStar : ℝ} {a : AdmissibleConstants}
    {β : ℝ} {M : ℕ} {γ₀ : ℝ} (h : K.IsStageRoomStepConstants hr hG eMc aStar a β M γ₀) {γ : ℝ}
    (hγ : 0 < γ) (hle : γ ≤ a.γ) :
    K.IsStageRoomStepConstants hr hG eMc aStar (a.withGamma γ hγ) β M γ₀ :=
  fun S ĝ hadm ↦ h S ĝ (hadm.withGamma a.γ_pos (hadm.ref_k_le_gamma.trans hle))

/-- **A stage passes its room on at small couplings** (Core, `prop:preparatory-tests`(i), (vi)): for
a constant `a_⋆ > 0` at which `prop:preparatory-tests` holds (`IsPreparatoryConstants`), constants
`a` of `def:admissible` with `p₀ ≥ 0` and `β > 0` there is `γ₀ > 0` with the property
`IsStageRoomStepConstants`.  It is chosen after `a_⋆`, so that `2δ̄_j ≤ 3/2 a_⋆` at all the orders.
It does not depend on the block size `M`. -/
theorem MinimiserConstants.IsPreparatoryConstants.exists_isStageRoomStepConstants
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {aStar A δ c : ℝ} (h : K.IsPreparatoryConstants hr hG eMc aStar A δ c) (hδ : 0 < δ)
    (hc : 0 < c) (hA : 0 ≤ A) (ha : 0 < aStar) (a : AdmissibleConstants) (hp₀ : 0 ≤ a.p₀) {β : ℝ}
    (hβ : 0 < β) :
    ∃ γ₀ > (0 : ℝ), ∀ M, K.IsStageRoomStepConstants hr hG eMc aStar a β M γ₀ := by
  obtain ⟨γ₁, hγ₁, hpass⟩ := h.exists_earlierTestsPass hδ hc (mul_nonneg hA ha.le) a hp₀ hβ
  obtain ⟨γ₂, hγ₂, hsmall⟩ := (eventually_mem_nhdsWithin.and (a.eventually_forall_ref
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)).and
      ((tendsto_couplingThreshold (a.cascadeCoeff L * a.A₀) (a.p₀ + a.cascadeExponent L)).eventually
        (ge_mem_nhds (by positivity : 0 < 3 / 4 * aStar)))))).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro M S ĝ hS _ hg hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hPβ hκ hPa hN hδ' m hm W hroom hχ
  have hj : P.oldOrder n + m ≤ S.k := (hm.trans_le ℓ.ord_le).le
  have hϑ : 0 < 𝔫.ϑ (P.oldOrder n + m) := by
    rw [hnum.ϑ_eq _ hm.le]
    exact ENNReal.ofReal_pos.2 (S.ϑ_pos _ hj)
  have hT := hpass S ĝ hS (hg.trans (min_le_left _ _)) hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hPβ hκ hPa hN hδ'
    m hm W 0 (hroom.stageFactor_ne_zero (by rw [hPa]; linarith)) hχ
    ((ℓ.stageOuterTest_zero X 𝔫 hm hϑ).trans_ne one_ne_zero)
  have hδbar : 2 * a.cascadeThreshold S.L ĝ (P.oldOrder n + m) ≤ 3 / 2 * P.aStar := by
    obtain ⟨hg₁, h₂⟩ := hsmall hS (hg.trans (min_le_right _ _)) _ hj
    rw [a.cascadeThreshold_eq_couplingThreshold hg₁.1 hg₁.2, h𝔫.L_eq, hPa]
    linarith
  exact ⟨hX.isRegularData_stageLocalData_of_stageNext hL 𝔫 hm hroom.isRegularData
    fun p hp hb ↦ (hT.plaqDev_le p hp hb).trans hδbar,
    hT.cascadeFunction_eq_one.trans_ne one_ne_zero⟩

end CoreLean.WilsonLoop
