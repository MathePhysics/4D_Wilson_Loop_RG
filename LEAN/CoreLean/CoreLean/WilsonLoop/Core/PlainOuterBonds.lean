module

public import CoreLean.WilsonLoop.Core.PlainChainAtCentre
public import CoreLean.WilsonLoop.Core.PlainOperationSources
public import CoreLean.WilsonLoop.Core.PlainStepNext

/-!
# The outer bonds of the links which start outside of the components

Core, `lem:chain-far`, "The differences of the data": the outer bonds of a link which start outside of the treated components read the configuration before the link on blocks which lie off the boxes and in the domains of their layers of the sequence before the link.

## Main definitions

* `DomainSeq.outerZone`: the sites of a support, off a region, at which the units of a sequence are at most those of another one.

## Main statements

* `Label.AreSmallOld.notMem_treatedBoxRegion_of_mem_bondCells`: a bond which starts outside of the components does not meet the boxes.
* `DomainSeq.cell_subset_outerZone`: the zone contains the blocks of its sites.
* `Label.AreSmallOld.bondCells_subset_outerZone_second`, `Label.AreSmallOld.bondCells_subset_outerZone_third`: the blocks of the outer bonds of the second and third link lie in the zone.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label Blocks

/-- **The zone of the outer bonds** (Core, `lem:chain-far`, "The differences of the data"): the sites of `W` off `Λ` which lie in every domain of `D''` of which they lie in the domain of `D`, so that the unit of `D` is at most that of `D''`. -/
def DomainSeq.outerZone {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} (D : DomainSeq S e he R) (D'' : DomainSeq S e' he' R') (W Λ : Finset (Site S.size)) : Finset (Site S.size) :=
  @Finset.filter (Site S.size) (fun x ↦ ∀ j, x ∈ D.Ω j → x ∈ D''.Ω j) (Classical.decPred _) (W \ Λ)

theorem DomainSeq.mem_outerZone {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {D : DomainSeq S e he R} {D'' : DomainSeq S e' he' R'} {W Λ : Finset (Site S.size)} {x : Site S.size} :
    x ∈ D.outerZone D'' W Λ ↔ (x ∈ W ∧ x ∉ Λ) ∧ ∀ j, x ∈ D.Ω j → x ∈ D''.Ω j := by
  rw [DomainSeq.outerZone, @Finset.mem_filter (Site S.size) (fun x ↦ ∀ j, x ∈ D.Ω j → x ∈ D''.Ω j) (Classical.decPred _), mem_sdiff]

/-- **The zone contains the blocks of its sites**, if `W` contains `Ω₁''`, the sequence `D` is of the order `n`, and `Λ` is a union of blocks of the order `n`. -/
theorem DomainSeq.cell_subset_outerZone {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} (D : DomainSeq S e he R) (D'' : DomainSeq S e' he' R') {W Λ : Finset (Site S.size)} {n : ℕ} (hn : n ≤ S.k) (hW : D''.Ω 1 ⊆ W) (hD : D.Ω (n + 1) = ∅) (hΛ : (S.cells n hn).IsUnion Λ) {x : Site S.size} (hx : x ∈ D.outerZone D'' W Λ) :
    (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).sites ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).cubeOf x) ⊆ D.outerZone D'' W Λ := by
  obtain ⟨⟨hxW, hxΛ⟩, hxD⟩ := DomainSeq.mem_outerZone.1 hx
  intro y hy
  obtain ⟨hyW, hyD⟩ := D.cell_subset_of_mem D'' hW hxW hxD y hy
  have hsc : D.toDomSeq.sc x ≤ n := DomainSeq.sc_le_of_notMem (by rw [hD]; exact notMem_empty x)
  have hun : (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).IsUnion Λ := hΛ.of_dvd (Nat.pow_dvd_pow S.L hsc)
  exact DomainSeq.mem_outerZone.2 ⟨⟨hyW, fun hyΛ ↦ hxΛ (hun y hyΛ (CubeGrid.mem_sites.2 (CubeGrid.mem_sites.1 hy).symm))⟩, hyD⟩

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {N : ℕ} {G : GaugeGroup N}

/-- **A bond which starts outside of the components does not meet the boxes** (Core, `eq:chain-regions`, `def:treated-components`): its two blocks lie off `Λ_𝒳`. -/
theorem AreSmallOld.notMem_treatedBoxRegion_of_mem_bondCells (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hin : i ≤ n) (hb : (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳) {x : Site C.size} (hx : x ∈ C.bondCells hi b) :
    x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := by
  intro hxΛ
  have hun : (C.cells i hi).IsUnion (ℓ.treatedBoxRegion P.toOperationParams 𝒳) := h𝒳.isUnion_treatedBoxRegion.of_dvd (Nat.pow_dvd_pow C.L hin)
  have hc : (C.cells i hi).centre ((C.cells i hi).cubeOf x) ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := hun x hxΛ (CubeGrid.mem_sites.2 (CubeGrid.cubeOf_centre _))
  refine hb (h𝒳.plainBox_centre (hi := hi) hin (Scales.mem_bondsMeeting.2 ?_))
  rcases Scales.mem_bondCells.1 hx with h | h
  · exact Or.inl (h ▸ hc)
  · exact Or.inr (h ▸ hc)

/-- **The blocks of the outer bonds of the second link** (Core, `def:chain-pair`: `Y_2^∼ ⊂ Y_3`), for a bond which starts outside of the components. -/
theorem AreSmallOld.bondCells_subset_outerZone_second (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {Y₂ Y₃ W₃ : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y₂ ⊆ Y₃) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hin : i ≤ n)
    (hb : (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳) (hbY : (C.cells i hi).centre b.2 ∈ Y₂) (hW : C.bondCells hi b ⊆ W₃) :
    C.bondCells hi b ⊆ outerSeq[h𝒳, hL, 𝔟].outerZone (h𝒳.newSeqOn 𝔟 hL Y₃) W₃ (ℓ.treatedBoxRegion P.toOperationParams 𝒳) := by
  intro x hx
  refine DomainSeq.mem_outerZone.2 ⟨⟨hW hx, h𝒳.notMem_treatedBoxRegion_of_mem_bondCells hin hb hx⟩, fun j hxj ↦ ?_⟩
  rcases Nat.lt_or_ge n j with hjn | hjn
  · have h₁ : x ∈ outerSeq[h𝒳, hL, 𝔟].Ω (n + 1) := outerSeq[h𝒳, hL, 𝔟].Ω_anti hjn hxj
    rw [AreSmallOld.chainOuterSeq_Ω_succ] at h₁
    exact absurd h₁ (notMem_empty x)
  rw [AreSmallOld.newSeqOn, DomainSeq.localisedSeq_Ω_of_le hjn, mem_inter]
  refine ⟨h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le j hxj, CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le 𝔟.eMc_add_two_le hY hbY ((C.dinf_centre_le_of_mem_bondCells hx (.inl rfl)).trans ?_) hjn⟩
  have h : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
  omega

/-- **The blocks of the outer bonds of the third link** (Core, `def:chain-pair`), for a bond which starts outside of the components. -/
theorem AreSmallOld.bondCells_subset_outerZone_third (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {Y₁ Y₂ Y₃ Y W₂ : Finset (Site C.size)} (hY : ℓ.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hin : i ≤ n)
    (hb : (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳) (hbY : (C.cells i hi).centre b.2 ∈ Y₁) (hW : C.bondCells hi b ⊆ W₂) :
    C.bondCells hi b ⊆ ℓ.toDomainSeq.outerZone (h𝒳.outerSeqOn 𝔟 hL Y₂) W₂ (ℓ.treatedBoxRegion P.toOperationParams 𝒳) := by
  intro x hx
  have hxΛ : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := h𝒳.notMem_treatedBoxRegion_of_mem_bondCells hin hb hx
  refine DomainSeq.mem_outerZone.2 ⟨⟨hW hx, hxΛ⟩, fun j hxj ↦ ?_⟩
  rcases Nat.lt_or_ge n j with hjn | hjn
  · have h₁ : x ∈ ℓ.toDomainSeq.Ω (n + 1) := ℓ.toDomainSeq.Ω_anti hjn hxj
    have h₂ : ℓ.toDomainSeq.Ω (n + 1) = ∅ := ℓ.Ω_of_lt (n + 1) n.lt_succ_self
    rw [h₂] at h₁
    exact absurd h₁ (notMem_empty x)
  have hnew : x ∈ (h𝒳.chainNewSeq hL).Ω j := by
    rw [AreSmallOld.chainNewSeq_Ω]
    exact chainOldΩ_subset_chainNewΩ j (h𝒳.Ω_subset_chainOldΩ j hxj)
  rw [AreSmallOld.outerSeqOn, DomainSeq.localisedSeq_Ω_of_le hjn, mem_inter]
  refine ⟨(h𝒳.mem_chainOuterSeq_Ω_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le hxΛ j).2 hnew, hY.mem_minimalDomain (by omega) hbY ((C.dinf_centre_le_of_mem_bondCells hx (.inl rfl)).trans ?_) hjn⟩
  have h : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
  omega

end Label

end CoreLean.WilsonLoop

end
