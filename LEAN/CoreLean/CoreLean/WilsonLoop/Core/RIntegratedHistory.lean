module

public import CoreLean.WilsonLoop.Core.ComponentLocality
public import CoreLean.WilsonLoop.Core.RIntegratedBound

/-!
# The histories of a part of `𝐑`, the first class integrated out

The state of the part `(𝒳, 𝒳₁)` of the operation `𝐑` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) on a term `τ_t`, the old fields of
the first class integrated out (`DensityTerm.ComponentForm.ROperationData.rCoreTerm`), is read at
`basePoint`, an old field which has base values in the first class.  If the state of `τ_t` is local
component by component (`DensityTerm.ComponentForm.ComponentLocal`), this is, off `𝒵`, the state at
every old field over the new one (`agreeAt_oldPoint_basePoint`): the new data are "that of the old
label on the bonds with no end in `𝒵`" (the text after `lem:r-integrals`), whatever the old fields
in the first class are.  So the data of the new term at a field of its history set have a history
(`def:history`(iii), `def:density`(iv)).

## Main statements

All are in the namespace `DensityTerm.ComponentForm.ROperationData`.

* `agreeAt_oldPoint_basePoint`, `data_oldPoint_eq`: off `𝒵` the data of the new term are those of
  the old fields over the new one.
* `componentLocal_rCoreForm`: the state of the new term is local component by component if that of
  `τ_t` is.
* `hasHistories_rCoreTerm`, `IsConstruction.hasHistories_rCoreTerm`: the data of the new
  term at a field of its history set have a history.

## References

* Core, `def:history`(iii), `def:density`(iv), `lem:r-integrals` and the text after it,
  `thm:r-operation`(i), (v).
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P}
  {hL : 28 ≤ C.L} {ρ : t.label.RChoice}

/-! ### The old fields over a new field -/

/-- **At a bond with no end in `𝒵` the old fields over a field of the new term have the fields of
the components of `basePoint`**: the bond meets no component of the first class. -/
theorem agreeAt_oldPoint_basePoint (y : f.RSpace P hL ρ) (β : D.RCoord ρ) {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∉ C.bondsMeeting j hj ρ.region) :
    f.AgreeAt (D.oldPoint y β) (D.basePoint y) hj b := by
  intro X hbX
  have hX : X.1 ∉ ρ.first := fun h ↦ hb <| Scales.bondsMeeting_mono
    (fun x hx ↦ ρ.mem_region.2 ⟨X.1, ρ.first_subset h, hx⟩) hbX
  simp only [oldPoint, basePoint, split_fibrePoint]
  exact (RFields.joinAt_of_notMem _ _ X.2 hX).trans (RFields.joinAt_of_notMem _ _ X.2 hX).symm

/-- **The data on the layers below `n` do not depend on the old fields of the first class**, on the
bonds with no end in `Ω'_{j+1} = Ω_{j+1} ∪ 𝒵` (Core, the text after `lem:r-integrals`). -/
theorem data_oldPoint_eq (hf : f.ComponentLocal) (y : f.RSpace P hL ρ) (β : D.RCoord ρ) {j : ℕ}
    (hj : j < n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : (⟨j, b⟩ : C.toScales.Bond) ∈ t.label.termDataBonds)
    (hbZ : b ∉ C.bondsMeeting j (hj.le.trans t.label.ord_le) ρ.region) :
    t.data (D.oldPoint y β) j b.1 b.2 = t.data (D.basePoint y) j b.1 b.2 :=
  hf.data_eq _ _ j hj b hb (agreeAt_oldPoint_basePoint y β hbZ)

variable [NeZero N] {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}

/-! ### The locality of the new state -/

/-- Two fields of the new term which agree at a bond have base points which agree there: the
components of the first class have the base values. -/
theorem agreeAt_basePoint {y y' : f.RSpace P hL ρ} {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (h : (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).AgreeAt y y' hj b) :
    f.AgreeAt (D.basePoint y) (D.basePoint y') hj b := by
  intro X hbX
  simp only [basePoint, split_fibrePoint]
  by_cases hX : X.1 ∈ ρ.first
  · have e (z : f.RSpace P hL ρ) := RFields.joinAt_of_mem z.2
      (fun X hX ↦ D.base ⟨X, ρ.treated_subset (ρ.first_subset hX)⟩) X.2 hX
    exact (e y).trans (e y').symm
  · refine (RFields.joinAt_of_notMem _ _ X.2 hX).trans
      (Eq.trans ?_ (RFields.joinAt_of_notMem _ _ X.2 hX).symm)
    exact congrArg Prod.fst (h ⟨X.1, Label.mem_largeComponents_rLabel.2 ⟨X.2, hX⟩⟩ hbX)

/-- **The state of the new term is local component by component** (Core, `def:density`(iv),
`thm:r-operation`(i), (v)) if that of `τ_t` is. -/
theorem componentLocal_rCoreForm (hf : f.ComponentLocal) :
    (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).ComponentLocal := by
  refine ⟨fun (y y' : f.RSpace P hL ρ) j hj b hb h ↦ ?_,
    fun (y y' : f.RSpace P hL ρ) j hj b h ↦ ?_⟩
  · replace hb := (Label.mk_mem_termDataBonds_iff hj.le).1 hb
    rw [label_rCoreTerm, Label.rLabel_Ω_of_le _ _ hj, Scales.bondsMeeting_union, mem_union,
      not_or] at hb
    rw [data_rCoreTerm, data_rCoreTerm, Label.RChoice.newData_of_ne hj.ne,
      Label.RChoice.newData_of_ne hj.ne]
    exact hf.data_eq _ _ j hj b ((Label.mk_mem_termDataBonds_iff hj.le).2 hb.1)
      (agreeAt_basePoint h)
  · rw [outerVariables_rCoreTerm, outerVariables_rCoreTerm]
    exact hf.outerVariables_eq _ _ j hj b (agreeAt_basePoint h)

/-! ### The histories -/

/-- **The data of the new term at a field of its history set have a history** (Core,
`def:history`(iii), `def:density`(iv)), for an operation with the numbers which the histories
record, a choice which treats small and old components, integrals over the first class whose old
fields lie over `V_n` on the slabs, and a term `τ_t` whose state is local component by component,
whose data have a history on its history set, and whose datum `V_n` on the bonds with an end in
`Ω_n` is its block field.

The data `W` of the old label in (iii) are those of `τ_t` at an old field over the new one which
lies in the old history set (`exists_oldPoint_mem_history`), with its block field on the layer `n`.
(a) They have a history, with `χ_n(Ω_n) ≠ 0`.  (b) On the layers below `n` the new data are those at
`basePoint`, which are `W` by the locality (`data_oldPoint_eq`); on the layer `n` they are the new
field `V_n`, which is the old one off the boxes, and these lie in `𝒵^{∼-2}`
(`toBlock_oldPoint_eq`, `Label.IsSmallOld.treatedBox_subset_shrunkRegion`).  (c) is
`operationTestsPass_rCoreTerm`. -/
theorem hasHistories_rCoreTerm (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hP : c.op n = P)
    (hs : c.boxSmallness = s) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab) (hf : f.ComponentLocal)
    (hhist : t.HasHistories c)
    (hdata : ∀ x, ∀ b ∈ t.innerBonds, t.data x n b.1 b.2 = t.toBlock x b.1 b.2) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).HasHistories c := by
  intro (y : f.RSpace P hL ρ) hy
  obtain ⟨β, ⟨hx, hxχ⟩, hβ⟩ := exists_oldPoint_mem_history hy
  rw [formation_rCoreTerm]
  refine (Label.Formation.hasHistory_operation ..).2
    ⟨⟨Function.update (t.data (D.oldPoint y β)) n (t.toBlock (D.oldPoint y β)), ?_, ?_, ?_⟩,
      by rwa [show c.historyNumbers.op n = P from hP],
      operationTestsPass_rCoreTerm h𝔫 hP hs hρ hy⟩
  · refine (Label.Formation.hasHistory_congr _ fun j hj b hb ↦ ?_).2 (hhist _ hx)
    rcases eq_or_ne j n with rfl | hjn
    · rw [Function.update_self]
      rw [DomainSeq.layerBonds_eq_sdiff] at hb
      exact (hdata _ b (mem_sdiff.1 hb).1).symm
    · rw [Function.update_of_ne hjn]
  · rwa [Function.update_self]
  · intro j hj b hb
    obtain ⟨hb, hbZ⟩ := mem_sdiff.1 hb
    rcases lt_trichotomy j n with hjn | rfl | hnj
    · rw [DomainSeq.layerBonds_eq_sdiff] at hb
      have hbΩ : b ∉ C.bondsMeeting j hj (t.label.Ω (j + 1) ∪ ρ.region) := fun h ↦
        (mem_sdiff.1 hb).2 (Scales.bondsMeeting_mono (Label.rLabel_Ω_of_le _ _ hjn).ge h)
      rw [Scales.bondsMeeting_union, mem_union, not_or] at hbΩ
      rw [data_rCoreTerm, Label.RChoice.newData_of_ne hjn.ne, Function.update_of_ne hjn.ne]
      exact (data_oldPoint_eq hf y β hjn ((Label.mk_mem_termDataBonds_iff hjn.le).2 hbΩ.1)
        hbΩ.2).symm
    · rw [Function.update_self]
      rw [DomainSeq.layerBonds_eq_sdiff] at hb
      refine (data_eq_toBlock_rCoreTerm y hρ hdata (mem_sdiff.1 hb).1).trans
        (D.toBlock_oldPoint_eq hD y β hβ fun X hX hbX ↦ hbZ ?_).symm
      exact Scales.bondsMeeting_mono ((hρ X hX).treatedBox_subset_shrunkRegion hX) hbX
    · rw [Label.layerBonds_of_lt _ hj hnj] at hb
      exact absurd hb (notMem_empty _)

/-- **The data of the part of `𝐑` on a term of the construction have a history on its history set**
(Core, `def:history`(iii), `def:density`(iv)): `hasHistories_rCoreTerm` for the integrals of
the construction and a term of a density. -/
theorem IsConstruction.hasHistories_rCoreTerm
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (hc : D.IsConstruction S hL 𝔫 s)
    (hρS : ρ.treated ⊆ S) {g : DensityCouplings N C} {Sp : DensitySpaces N C}
    (ht : t.IsDensityTerm c g Sp)
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hP : c.op n = P) (hs : c.boxSmallness = s)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hf : f.ComponentLocal) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).HasHistories c :=
  ROperationData.hasHistories_rCoreTerm h𝔫 hP hs hρ (hc.isOverSlab_first hρS hρ) hf
    ht.hasHistories ht.data_eq_toBlock

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean
