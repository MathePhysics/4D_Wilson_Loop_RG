module

public import CoreLean.WilsonLoop.Core.ComponentCubes
public import CoreLean.WilsonLoop.Core.ConnectedRefinement
public import CoreLean.WilsonLoop.Core.MarkedOldComponents
public import CoreLean.WilsonLoop.Core.SeedData

/-!
# The seeds of a local density and their admissible families

The operation `𝐑` of the order `n` is exponentiated about a term `t₀` (the Core's `𝔫`) of a density
which is indexed by histories (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:operation-seeds`).
By `lem:local-density-seeds`(i) the small and old components of the terms of the density with their
marks, their bodies, and the families which may be put into `t₀` satisfy the conditions (i), (ii) of
`def:seed-data`.  This file forms them as `Cubes.SeedFamilies` in the grid `π_n`.

## Main definitions

* `CoreLean.WilsonLoop.Density.HistoryIndexing.IsSeed`, `HistoryIndexing.Seed`: the seeds, which are
  the small and old components of the terms of the density with their marks.
* `HistoryIndexing.seedFamilies`: the seeds with their bodies and the admissible families over `t₀`.

## Main statements

* `HistoryIndexing.Seed.card_body_le`: a body has at most `N = ((104 + 4c) R_n)⁴` cubes of `π_n`,
  the number of `def:seed-data`(i) in `lem:operation-seeds`.
* `HistoryIndexing.mem_admissible`, `HistoryIndexing.IsSeedFamily.exists_map_eq`: the admissible
  families are the families of `lem:local-density-seeds`.

## Implementation notes

* **The number `N`** of `def:seed-data`(i) is not in `Cubes.SeedFamilies`, but in
  `Cubes.SeedSystem.IsBounded`, with the number `τ` of (iii).
* **Finite marks.**  The Core's marks are a finite set, which makes the seeds a finite set.
* **The condition (iv)** of `def:treated-components` is that of the operation of the construction:
  the seeds are the components on which it acts (`Density.markedOldComponents`) with their marks,
  and the set `𝒮` of `HistoryIndexing.IsSeedTerm` is `CubeSystem.HistorySeed.oldSeeds`.

## References

* Core, `def:seed-data`, `lem:operation-seeds`, `lem:local-density-seeds`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid
open PolymerGrid (NotSim)

variable {N : ℕ}

/-! ### The bodies -/

namespace CubeSystem.HistorySeed

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type*}

variable {σ : C.HistorySeed n hn A}

/-- The body of a touch-connected component is connected (Core, `lem:operation-seeds`, the proof of
(i)): it is an enlargement by at least one layer (`Cubes.IsTouchConn.isConn_enlargeIter`). -/
theorem isConn_body (h : IsTouchConn σ.cubes) (w : ℕ) : IsConn (σ.body w) :=
  IsConn.refine (C.pi_side_dvd_r hn) (h.isConn_enlargeIter (by omega))

/-- **The number of cubes of a body** (Core, `lem:operation-seeds`, the proof of (i);
`lem:component-geometry`(i)): for a component in a cube of `100` cubes of `𝗋_n` per side it is at
most `((104 + 4w) R_n)⁴`. -/
theorem card_body_le (h : IsSmall 100 σ.cubes) (w : ℕ) :
    #(σ.body w) ≤ ((104 + 4 * w) * C.R n) ^ 4 := by
  refine (card_refine_enlargeIter_le (C.pi_side_dvd_r hn) h _).trans_eq ?_
  have hR : (C.r n hn).side / (C.pi n hn).side = C.R n := by
    rw [C.r_side, C.pi_side, show C.M * C.R n * C.L ^ n = C.M * C.L ^ n * C.R n by ring]
    exact Nat.mul_div_cancel_left _ (C.pi_side hn ▸ (C.pi n hn).side_pos)
  rw [hR, show 100 + 2 * (2 * w + 2) = 104 + 4 * w by ring]

end CubeSystem.HistorySeed

namespace Density.HistoryIndexing

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k} {A : Type}
  (I : ϱ.HistoryIndexing hn A)

/-! ### The seeds -/

/-- **A seed of a density** (Core, `lem:local-density-seeds`, `lem:operation-seeds`): a small and
old component of a term, (i)–(v) of `def:treated-components`, with the marks of its index at the
slots in it. -/
def IsSeed (m : OperationMarks A I.trivialMark) (P : OperationParams) (σ : C.HistorySeed n hn A) :
    Prop :=
  ∃ t, σ.component ∈ ϱ.markedOldComponents m P I.index t ∧
    ∀ q (hq : q.sites ⊆ (C.r n hn).unionSites σ.cubes), I.index t q = σ.marks ⟨q, hq⟩

/-- The type of the seeds of a density. -/
def Seed (m : OperationMarks A I.trivialMark) (P : OperationParams) : Type := {σ // I.IsSeed m P σ}

variable {I} {m : OperationMarks A I.trivialMark} {P : OperationParams} {t₀ t : ϱ.Index}

/-- The seeds of the family of a term `t_F` are seeds. -/
theorem IsSeedTerm.isSeed {F : Finset (C.HistorySeed n hn A)}
    (h : I.IsSeedTerm P (CubeSystem.HistorySeed.oldSeeds m P) t₀ F t) {σ : C.HistorySeed n hn A}
    (hσ : σ ∈ F) : I.IsSeed m P σ :=
  ⟨t, (isSeedTerm_oldSeeds_iff.1 h).2 σ hσ, h.index_of_mem σ hσ⟩

namespace Seed

instance [Finite A] : Finite (I.Seed m P) := Subtype.finite

variable (I m P) in
/-- The component with its marks of a seed. -/
def toHistorySeed : I.Seed m P ↪ C.HistorySeed n hn A := Function.Embedding.subtype _

variable (σ : I.Seed m P)

theorem isTouchConn_cubes : IsTouchConn (toHistorySeed I m P σ).cubes := by
  obtain ⟨t, h, -⟩ := σ.2
  exact CubeSystem.HistorySeed.cover_component (σ := σ.1) ▸
    (Label.mem_markedOldComponents.1 h).1.isTouchConn_cover

theorem isSmall_cubes : IsSmall 100 (toHistorySeed I m P σ).cubes := by
  obtain ⟨t, h, -⟩ := σ.2
  exact CubeSystem.HistorySeed.cover_component (σ := σ.1) ▸
    (Label.mem_markedOldComponents.1 h).1.isSmall_cover

/-- **The bodies of the seeds of an operation have at most `N = ((104 + 4c) R_n)⁴` cubes** (Core,
`def:seed-data`(i), `lem:operation-seeds`): the clause `Cubes.SeedSystem.IsBounded.card_body_le` for
the bodies of `seedFamilies`. -/
theorem card_body_le :
    #((toHistorySeed I m P σ).body P.width) ≤ ((104 + 4 * P.width) * C.R n) ^ 4 :=
  CubeSystem.HistorySeed.card_body_le σ.isSmall_cubes _

end Seed

open Seed (toHistorySeed)

/-! ### The admissible families -/

section Families

variable [Finite A] [DecidableEq (I.Seed m P)]

variable (m P t₀) in
/-- **The seeds of a local density with the admissible families over a term `t₀`** (Core,
`def:seed-data`(i), (ii), `lem:operation-seeds`), in the grid `π_n`, with the bodies
`X^{∼(2w+2)}`. -/
noncomputable def seedFamilies (hL : I.LabelsLocal P.width) (hG : I.Glues P.width) :
    SeedFamilies (C.pi n hn).num (I.Seed m P) where
  body σ := (toHistorySeed I m P σ).body P.width
  isConn_body σ := CubeSystem.HistorySeed.isConn_body σ.isTouchConn_cubes _
  admissible := (Set.toFinite {F | I.IsSeedFamily P (CubeSystem.HistorySeed.oldSeeds m P) t₀
    (F.map (toHistorySeed I m P))}).toFinset
  empty_mem := by simpa using I.isSeedFamily_empty P _ t₀
  union_mem_iff F₁ F₂ hF := by
    classical
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [← isSeedFamily_union_iff hL hG (F₁ := F₁.map _) (F₂ := F₂.map _), ← map_union]
    simpa using hF

variable {hL : I.LabelsLocal P.width} {hG : I.Glues P.width}

@[simp]
theorem seedFamilies_body (σ : I.Seed m P) :
    (seedFamilies m P t₀ hL hG).body σ = (toHistorySeed I m P σ).body P.width := rfl

@[simp]
theorem mem_admissible {F : Finset (I.Seed m P)} : F ∈ (seedFamilies m P t₀ hL hG).admissible ↔
    I.IsSeedFamily P (CubeSystem.HistorySeed.oldSeeds m P) t₀ (F.map (toHistorySeed I m P)) := by
  simp [seedFamilies]

omit [DecidableEq (I.Seed m P)] in
/-- Every admissible family of `lem:local-density-seeds` is a family of seeds of the density. -/
theorem IsSeedFamily.exists_map_eq {F : Finset (C.HistorySeed n hn A)}
    (h : I.IsSeedFamily P (CubeSystem.HistorySeed.oldSeeds m P) t₀ F) :
    ∃ F' : Finset (I.Seed m P), F'.map (toHistorySeed I m P) = F := by
  obtain ⟨t, h⟩ := h
  refine ⟨(Set.toFinite {σ | toHistorySeed I m P σ ∈ F}).toFinset, ?_⟩
  ext σ
  simp only [mem_map, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hσ, he⟩ ↦ he ▸ hσ, fun hσ ↦ ⟨⟨σ, h.isSeed hσ⟩, hσ, rfl⟩⟩

end Families

end Density.HistoryIndexing

end CoreLean.WilsonLoop
