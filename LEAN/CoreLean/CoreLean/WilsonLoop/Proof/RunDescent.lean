module

public import CoreLean.WilsonLoop.Proof.HistoryVolume
public import CoreLean.WilsonLoop.Proof.StepParent
public import CoreLean.WilsonLoop.Proof.TwinBirthMap

/-!
# Descent of the large fields from the marks of a run

## Main definitions

`CubeSystem.descentSites` reads a step before its operation and removes the sites treated in
the first class at that or any subsequent order. `RunData.descentRegions` assembles these
sets into the history of a term of any run. `TubeSetting.descentRegions` applies this to a tube.

## Main statements

The regions grow, end at the last large-field region of the label, and contain the regions
of that label at every scale (`dominates_descentRegions`).

## Implementation notes

When extending a run, only the new first-class sites are subtracted from earlier regions.
In particular the new label can forget the past of a second-class relic while its marks
still count the predecessor sites once at every earlier order.

## References

[WL] `lem:matched-decomposition`, `eq:history-quantities`, Supplement `S-def:matched-terms`(iii),
Core `thm:r-operation`(i) and the new label after `lem:r-integrals`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Density CubeSystem

variable {C : CubeSystem} {n j : ℕ} {hn : n ≤ C.k}

namespace CubeSystem

/-- The sites of step `j` whose history survives to order `n`
(Supplement `S-def:matched-terms`(iii)). -/
def descentSites (𝔥 : C.HistorySlot n hn → HistoryMark) (j : ℕ) : Finset (Site C.size) :=
  stepSites 𝔥 j \ (Icc j n).biUnion (firstSites 𝔥)

variable {𝔥 : C.HistorySlot n hn → HistoryMark}

/-- A first-class treatment at either endpoint also ends descent. -/
theorem mem_descentSites {x : Site C.size} :
    x ∈ descentSites 𝔥 j ↔ x ∈ stepSites 𝔥 j ∧ ∀ i, j ≤ i → i ≤ n → x ∉ firstSites 𝔥 i := by
  simp only [descentSites, mem_sdiff, mem_biUnion, mem_Icc, not_exists, not_and, and_imp]

/-- No site has large fields at the order `0`: the orders of a run start at `1`
([WL] `eq:history-quantities`). -/
@[simp]
theorem descentSites_zero : descentSites 𝔥 0 = ∅ := by
  simp [descentSites]

variable {P : ℕ → OperationParams} {Z : Finset (Site C.size)}

/-- The final region after treatment ([WL] `lem:matched-decomposition`). -/
theorem RecordsBirths.descentSites_self (h : RecordsBirths P 𝔥 Z) : descentSites 𝔥 n = Z := by
  simpa [descentSites] using h.last

/-- Surviving sites grow up to the last order ([WL] `cor:unmatched-old`). -/
theorem RecordsBirths.descentSites_mono (h : RecordsBirths P 𝔥 Z) {i : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : descentSites 𝔥 i ⊆ descentSites 𝔥 j := by
  intro x hx
  obtain ⟨hs, hf⟩ := mem_descentSites.1 hx
  refine mem_descentSites.2 ⟨?_, fun k hk ↦ hf k (hij.trans hk)⟩
  induction j, hij using Nat.le_induction with
  | base => exact hs
  | succ k hk ih =>
    exact h.grow k hj (mem_sdiff.2 ⟨ih (Nat.le_of_succ_le hj), hf k hk (Nat.le_of_succ_le hj)⟩)

/-- Extending a history removes precisely the new first-class sites from each earlier
region (Supplement `S-def:matched-terms`(iii)). -/
theorem descentSites_castSucc {hk : n < C.k} {𝔤 : C.HistorySlot n hk.le → HistoryMark}
    {𝔥' : C.HistorySlot (n + 1) hk → HistoryMark}
    (h : ∀ q, 𝔥' (HistorySlot.castSucc q) = 𝔤 q) (hj : j ≤ n) :
    descentSites 𝔥' j = descentSites 𝔤 j \ firstSites 𝔥' (n + 1) := by
  ext x
  rw [mem_descentSites, stepSites_castSucc h hj, mem_sdiff, mem_descentSites]
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨⟨hs, fun i hi hin ↦ ?_⟩, hf _ (hj.trans n.le_succ) le_rfl⟩
    rw [← firstSites_castSucc h hin]
    exact hf i hi (hin.trans n.le_succ)
  · rintro ⟨⟨hs, hf⟩, hl⟩
    refine ⟨hs, fun i hi hin ↦ ?_⟩
    rcases hin.eq_or_lt with rfl | hi'
    · exact hl
    rw [firstSites_castSucc h (Nat.le_of_lt_succ hi')]
    exact hf _ hi (Nat.le_of_lt_succ hi')

end CubeSystem

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace RunData

section Next

variable (𝔇 : RunData C G) {hk : n < C.k} {ϱ : Density C G n}
  (f : ∀ i, (ϱ.term i).ComponentForm) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ)
  (t : (𝔇.next f hk 𝔥 a).Index)

/-- The operation of order `n + 1` leaves the marks of the orders `j ≤ n` as they are
(Core `lem:operation-gluing`). -/
theorem nextMarks_castSucc (q : C.HistorySlot n hk.le) :
    𝔇.nextMarks f hk 𝔥 a t (HistorySlot.castSucc q) =
      𝔇.freshMarks f hk 𝔥 a t.1.1 (HistorySlot.castSucc q) :=
  Label.operationIndex_castSucc .historyMark (𝔇.freshMarks f hk 𝔥 a t.1.1) t.2 q

/-- The first-class sites of the operation of order `n + 1` are those of its choice
(Core `lem:operation-gluing`). -/
theorem firstSites_nextMarks :
    firstSites (𝔇.nextMarks f hk 𝔥 a t) (n + 1) = t.2.2.choice.firstRegion :=
  firstSites_operationIndex (Density.markedOldComponents_subset t.1.1)
    (plainAt_stepOptIndex StepMarks.historyMark_mem_plain (𝔇.stepData f hk) t.1.1) t.2

end Next

variable (𝔇 : RunData C G) {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

private theorem descentSites_run (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index) (hj : j ≤ n) :
    ((𝔇.run f₀ a n hn).term t).label.Z j ⊆ descentSites (𝔇.runMarks f₀ a n hn t) j ∧
      (C.pi j (hj.trans hn)).IsUnion (descentSites (𝔇.runMarks f₀ a n hn t) j) := by
  induction n, hj using Nat.le_induction with
  | base =>
    rw [(𝔇.recordsBirths_run f₀ a j hn t).descentSites_self]
    exact ⟨Subset.rfl, Label.isUnion_Z _ le_rfl⟩
  | succ n hj ih =>
    let hk := Nat.le_of_succ_le hn
    let f := 𝔇.runForm f₀ a n hk
    let M := 𝔇.runMarks f₀ a n hk
    let σ := 𝔇.stepData f hn
    let i := t.1.1
    let u := stepOptParent (σ := σ) i
    have hz := (stepOptParent_label (σ := σ) i).2.2 j hj
    have hcast (q) : 𝔇.runMarks f₀ a (n + 1) hn t (HistorySlot.castSucc q) = M u q :=
      (𝔇.nextMarks_castSucc f M (a n) t q).trans (stepOptIndex_castSucc (σ := σ) i q)
    have hfirst : firstSites (𝔇.runMarks f₀ a (n + 1) hn t) (n + 1) =
        t.2.2.choice.firstRegion := 𝔇.firstSites_nextMarks f M (a n) t
    rw [descentSites_castSucc hcast hj, hfirst]
    obtain ⟨hs, hu⟩ := ih hk u
    refine ⟨?_, hu.sdiff (t.2.2.choice.isUnion_firstRegion.of_dvd
      (C.pi_side_dvd_pi_of_le (hj.trans n.le_succ) hn))⟩
    have hLR := C.lt_L_mul_R_of_le_L 𝔇.hL (n + 1)
    let ℓ := ((𝔇.fresh f hn (a n)).term i).label
    change (ℓ.rLabel t.2.2.choice hLR).Z j ⊆ _
    intro y hy
    have hlast := (ℓ.rLabel t.2.2.choice hLR).Z_mono (hj.trans n.le_succ) hy
    have hkeep := (Label.rLabel_Z_self t.2.2.choice hLR).subset hlast
    exact mem_sdiff.2 ⟨hs (hz.subset (Label.rLabel_Z_subset t.2.2.choice hLR j hy)),
      (mem_sdiff.1 hkeep).2⟩

/-- The label forgets at least as much as the marks, by the new label after Core
`lem:r-integrals` and [WL] `lem:matched-decomposition`. -/
theorem label_Z_subset_descentSites_run (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index) (hj : j ≤ n) :
    ((𝔇.run f₀ a n hn).term t).label.Z j ⊆ descentSites (𝔇.runMarks f₀ a n hn t) j :=
  (𝔇.descentSites_run f₀ a hn t hj).1

/-- The regions counted in [WL] `eq:history-quantities` are unions of cubes of `π_j`. -/
theorem isUnion_descentSites_run (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index) (hj : j ≤ n) :
    (C.pi j (hj.trans hn)).IsUnion (descentSites (𝔇.runMarks f₀ a n hn t) j) :=
  (𝔇.descentSites_run f₀ a hn t hj).2

/-- Descent through relics in any run, extended by the whole torus above the final order
([WL] `eq:history-quantities`, Supplement `S-def:matched-terms`(iii)). -/
noncomputable def descentRegions (n : ℕ) (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index) :
    RegionHistory C n where
  ord_le := hn
  Z j := if j ≤ n then descentSites (𝔇.runMarks f₀ a n hn t) j else univ
  Z_zero := (ite_eq_left (Nat.zero_le n)).trans descentSites_zero
  Z_mono := by
    intro i j hij
    dsimp only
    by_cases hj : j ≤ n
    · rw [ite_eq_left (hij.trans hj), ite_eq_left hj]
      exact (𝔇.recordsBirths_run f₀ a n hn t).descentSites_mono hij hj
    · rw [ite_eq_right hj]
      exact subset_univ _
  Z_of_lt _ hj := ite_eq_right hj.not_ge
  isUnion_Z j hj := by
    rw [ite_eq_left hj]
    exact 𝔇.isUnion_descentSites_run f₀ a hn t hj

/-- The region at a scale of the run reads precisely the surviving marks
(Supplement `S-def:matched-terms`(iii)). -/
theorem descentRegions_Z (n : ℕ) (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index) (hj : j ≤ n) :
    (𝔇.descentRegions f₀ a n hn t).Z j = descentSites (𝔇.runMarks f₀ a n hn t) j :=
  ite_eq_left hj

end RunData

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (n : ℕ) (hn : n ≤ S.k)
  (t : (S.historyDensity 𝔇 β x n hn).Index)

/-- Descent through relics for a history of the tube ([WL] `eq:history-quantities`). -/
noncomputable def descentRegions : RegionHistory S.cubeSystem n :=
  𝔇.descentRegions (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n hn t

/-- Up to the final order the regions of the history by descent are the sites whose history survives
([WL] `eq:history-quantities`, Supplement `S-def:matched-terms`(iii)). -/
theorem descentRegions_Z (hj : j ≤ n) :
    (S.descentRegions 𝔇 β x n hn t).Z j = descentSites (S.historyMarks 𝔇 β x n hn t) j :=
  𝔇.descentRegions_Z _ _ n hn t hj

/-- At the final order descent and the label agree ([WL] `lem:matched-decomposition`). -/
@[simp]
theorem descentRegions_Z_last :
    (S.descentRegions 𝔇 β x n hn t).Z n = ((S.historyDensity 𝔇 β x n hn).term t).label.Z n := by
  rw [S.descentRegions_Z 𝔇 β x n hn t le_rfl]
  exact (𝔇.recordsBirths_run (Density.initialForm (S.parameterSystem x).coupling)
    (historyCoeff β x) n hn t).descentSites_self

/-- The history volume by descent includes all regions of the label
([WL] `eq:history-quantities`). -/
theorem dominates_descentRegions :
    ((S.historyDensity 𝔇 β x n hn).term t).label.toRegionHistory.Dominates
      (S.descentRegions 𝔇 β x n hn t) := by
  intro j
  rcases le_or_gt j n with hj | hj
  · rw [S.descentRegions_Z 𝔇 β x n hn t hj]
    exact 𝔇.label_Z_subset_descentSites_run (Density.initialForm (S.parameterSystem x).coupling)
      (historyCoeff β x) hn t hj
  · rw [(S.descentRegions 𝔇 β x n hn t).Z_of_lt _ hj]
    exact subset_univ _

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
