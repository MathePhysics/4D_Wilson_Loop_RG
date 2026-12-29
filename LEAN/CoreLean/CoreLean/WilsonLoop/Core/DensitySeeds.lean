module

public import CoreLean.WilsonLoop.Core.PolymerExpansion
public import CoreLean.WilsonLoop.Core.SmallOldAgreement
public import CoreLean.WilsonLoop.Core.StepLocality

/-!
# Seeds from a local density

The seeds of the exponentiation of an operation are the small and old components with their
histories (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:local-density-seeds`).  Let a
density of the order `n` be indexed by histories, let `t₀` (the Core's `𝔫`) be one of its terms, and
let `w` (the Core's `c`) be the width.  A family `F` of small and old components with marks is
*admissible* for `t₀` if the history which has these marks in the components of `F` and is that of
`t₀` elsewhere is the index of a term `t_F` in which the components of `F` are small and old, and if
the history of `t₀` is trivial in the bodies `X^{∼(2w+2)}` of `F` and the bodies do not meet the
region of large fields of `t₀` enlarged by `w` layers.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.HistorySeed`: a union of cubes of `𝗋_n` with marks at the slots in
  it; `HistorySeed.component`, `HistorySeed.body`: the unions `X` and `X^{∼(2w+2)}` of cubes of
  `π_n`.
* `CoreLean.WilsonLoop.Density.HistoryIndexing.IsSeedTerm`,
  `CoreLean.WilsonLoop.Density.HistoryIndexing.IsSeedFamily`: the term `t_F` of a family, and the
  set `𝔉(t₀)` of the admissible families.

## Main statements

* `IsSeedTerm.mem_largeCubes_iff`: the region of large fields of `t_F` consists of the components of
  `F` and of the region of `t₀`.
* `IsSeedTerm.glue`: the gluing of the terms of two families along the bodies of a third one.
* `isSeedFamily_union_iff`: `lem:local-density-seeds`(i).
* `IsSeedTerm.nonempty_sameOn_component`, `IsSeedTerm.nonempty_sameOn_base`:
  `lem:local-density-seeds`(ii).
* `IsSeedTerm.mem_rDomains_and_sameTermAt`: `lem:local-density-seeds`(iii) for the `𝐑`-terms;
  `IsSeedTerm.mem_boundaryDomains`, `IsSeedTerm.mem_relics`: the domains of the boundary terms and
  the relic regions.
* `IsSeedTerm.agreeOn_component`, `IsSeedTerm.exists_agreeOn_base`, `IsSeedTerm.agreeOn_cover`: the
  indices agree on the sets to which the proof applies (L).

## Implementation notes

* **The hypotheses.**  Part (i) uses of the condition (L) of `def:local-density` the clause on the
  sets of the labels only, `LabelsLocal`.  The parts (ii) and (iii) take (L) in the form
  `Density.HistoryIndexing.SatisfiesL`, of which they use the clauses on the measures of the
  components, on the `𝐑`-terms and on the domains of the boundary and relic terms.  The equality of
  the functions of the boundary and relic terms, and of the collected boundary terms, is in (L)
  (`AgreeNear.fields`, `AgreeNear.collected`) but this part of (iii) is not yet derived from it.
* **Condition (iv)** of `def:treated-components`, on the operations of the lower orders, is not part
  of `Label.IsSmallOld`.  It is decided by the marks at the cubes of the component, so it is here
  the membership of a seed in a set `𝒮` of seeds.  The set of the Core is
  `CubeSystem.HistorySeed.oldSeeds` (`Core/OldOperationMarks.lean`), and with it the components of a
  family are those on which the operation acts
  (`Density.HistoryIndexing.isSeedTerm_oldSeeds_iff`, `Core/MarkedOldComponents.lean`).  The results
  here hold for every `𝒮`.  A statement which quantifies over it existentially would lose the
  condition: `𝒮 = Set.univ` admits components which do not satisfy it.
* **The components** of a family are given as unions of cubes of `𝗋_n`, which small and old
  components are (`Label.IsSmallOld.refine_cover`).

## References

* Core, `lem:local-density-seeds`, `def:local-density`, `def:seed-data`,
  `def:treated-components`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid
open PolymerGrid (NotSim)

variable {N : ℕ}

/-! ### Seeds with histories -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type*}

variable (C n hn A) in
/-- **A component with its history** (Core, `lem:local-density-seeds`): a union of cubes of `𝗋_n`
and marks at the slots `(i, □)` with `□` in it. -/
@[ext]
structure HistorySeed where
  /-- The cubes of `𝗋_n`. -/
  cubes : Finset (C.r n hn).Idx
  /-- The marks. -/
  marks : {q : C.HistorySlot n hn // q.sites ⊆ (C.r n hn).unionSites cubes} → A

namespace HistorySeed

/-- Finitely many marks give finitely many seeds. -/
instance [Finite A] : Finite (C.HistorySeed n hn A) :=
  Finite.of_injective (β := Σ K : Finset (C.r n hn).Idx,
    {q : C.HistorySlot n hn // q.sites ⊆ (C.r n hn).unionSites K} → A)
    (fun σ ↦ ⟨σ.cubes, σ.marks⟩) fun _ _ h ↦ by
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
      exact HistorySeed.ext h₁ h₂

variable (σ : C.HistorySeed n hn A)

/-- The component `X` of a seed, as a union of cubes of `π_n`. -/
def component : Finset (C.pi n hn).Idx := refine (C.pi n hn) (C.r n hn) σ.cubes

/-- **The body** `X^{∼(2w+2)}` of a seed (Core, `lem:local-density-seeds`), with the operation of
`𝗋_n`, as a union of cubes of `π_n`. -/
def body (w : ℕ) : Finset (C.pi n hn).Idx :=
  refine (C.pi n hn) (C.r n hn) (enlargeIter (2 * w + 2) σ.cubes)

variable {σ}

theorem mem_component {c : (C.pi n hn).Idx} :
    c ∈ σ.component ↔ CubeGrid.parent (C.pi n hn) (C.r n hn) c ∈ σ.cubes :=
  mem_refine

theorem cover_component : cover (C.pi n hn) (C.r n hn) σ.component = σ.cubes :=
  cover_refine (C.pi_side_dvd_r hn) _

/-- A cube of `𝗋_n` with a cube in a union `Y` which is not `≁` the body of `σ` is not in it. -/
theorem disjoint_cover_of_not_notSim {w : ℕ} {Y : Finset (C.pi n hn).Idx}
    (h : ¬NotSim Y (σ.body w)) :
    Disjoint (cover (C.pi n hn) (C.r n hn) Y) (enlargeIter (2 * w + 2) σ.cubes) :=
  disjoint_left.2 fun Q hQ hσ ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_cover.1 hQ
    exact h ⟨c, hc, c, mem_refine.2 hσ, Or.inl rfl⟩

end HistorySeed

end CubeSystem

namespace Density.HistoryIndexing

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k} {A : Type}
  (I : ϱ.HistoryIndexing hn A)

/-! ### The admissible families -/

/-- **The term `t = t_F` of a family `F` of seeds over a term `t₀`** (Core,
`lem:local-density-seeds`), for the data `P` of the operation, whose width is the Core's `c`, and a
set `𝒮` of seeds, those which satisfy the condition (iv) of `def:treated-components`.  The caller
fixes `𝒮`; it is never to be quantified existentially, since `𝒮 = Set.univ` drops the condition. -/
structure IsSeedTerm (P : OperationParams) (𝒮 : Set (C.HistorySeed n hn A)) (t₀ : ϱ.Index)
    (F : Finset (C.HistorySeed n hn A)) (t : ϱ.Index) : Prop where
  /-- The seeds belong to `𝒮`. -/
  mem_seeds : ∀ σ ∈ F, σ ∈ 𝒮
  /-- The index of `t` has the marks of the seeds at the slots in them. -/
  index_of_mem : ∀ σ ∈ F, ∀ q (hq : q.sites ⊆ (C.r n hn).unionSites σ.cubes),
    I.index t q = σ.marks ⟨q, hq⟩
  /-- The index of `t` is that of `t₀` at the other slots. -/
  index_of_notMem : ∀ q : C.HistorySlot n hn,
    (∀ σ ∈ F, ¬q.sites ⊆ (C.r n hn).unionSites σ.cubes) → I.index t q = I.index t₀ q
  /-- The components of `F` are small and old components of `Z_n` in the term `t`. -/
  isSmallOld : ∀ σ ∈ F, (ϱ.term t).label.IsSmallOld P σ.component
  /-- The index of `t₀` is trivial at the slots in the bodies. -/
  index_eq_trivialMark : ∀ σ ∈ F, ∀ q : C.HistorySlot n hn,
    q.sites ⊆ (C.pi n hn).unionSites (σ.body P.width) → I.index t₀ q = I.trivialMark
  /-- The bodies do not meet the region of large fields of `t₀` enlarged by `w` layers of cubes of
  `𝗋_n`. -/
  disjoint_large : ∀ σ ∈ F, Disjoint (σ.body P.width)
    (refine (C.pi n hn) (C.r n hn) (enlargeIter P.width
      (cover (C.pi n hn) (C.r n hn) ((ϱ.term t₀).label.largeCubes n hn))))

/-- **The set `𝔉(t₀)` of the admissible families** (Core, `lem:local-density-seeds`). -/
def IsSeedFamily (P : OperationParams) (𝒮 : Set (C.HistorySeed n hn A)) (t₀ : ϱ.Index)
    (F : Finset (C.HistorySeed n hn A)) : Prop :=
  ∃ t, I.IsSeedTerm P 𝒮 t₀ F t

variable {I} {P : OperationParams} {𝒮 : Set (C.HistorySeed n hn A)} {t₀ t t' : ϱ.Index}
  {F F₁ F₂ : Finset (C.HistorySeed n hn A)} {σ ρ : C.HistorySeed n hn A}

variable (I P 𝒮 t₀) in
/-- The term of the empty family is `t₀`. -/
theorem isSeedTerm_empty : I.IsSeedTerm P 𝒮 t₀ ∅ t₀ where
  mem_seeds _ h := absurd h (notMem_empty _)
  index_of_mem _ h := absurd h (notMem_empty _)
  index_of_notMem _ _ := rfl
  isSmallOld _ h := absurd h (notMem_empty _)
  index_eq_trivialMark _ h := absurd h (notMem_empty _)
  disjoint_large _ h := absurd h (notMem_empty _)

variable (I P 𝒮 t₀) in
/-- The empty family is admissible (Core, `lem:local-density-seeds`(i)). -/
theorem isSeedFamily_empty : I.IsSeedFamily P 𝒮 t₀ ∅ := ⟨t₀, I.isSeedTerm_empty P 𝒮 t₀⟩

namespace IsSeedTerm

/-- **The term `t_F` is determined by the family**, different terms having different indices. -/
theorem unique (h : I.IsSeedTerm P 𝒮 t₀ F t) (h' : I.IsSeedTerm P 𝒮 t₀ F t') : t = t' := by
  refine I.injective_index (funext fun q ↦ ?_)
  by_cases hq : ∃ σ ∈ F, q.sites ⊆ (C.r n hn).unionSites σ.cubes
  · obtain ⟨σ, hσ, hq⟩ := hq
    rw [h.index_of_mem σ hσ q hq, h'.index_of_mem σ hσ q hq]
  · push Not at hq
    rw [h.index_of_notMem q hq, h'.index_of_notMem q hq]

theorem index_eq (h : I.IsSeedTerm P 𝒮 t₀ F t) {q : C.HistorySlot n hn}
    (hq : ∀ σ ∈ F, q.parent ∉ σ.cubes) : I.index t q = I.index t₀ q :=
  h.index_of_notMem q fun σ hσ hs ↦ hq σ hσ (CubeSystem.HistorySlot.sites_subset_iff.1 hs)

theorem index_eq_trivialMark_of_parent_mem (h : I.IsSeedTerm P 𝒮 t₀ F t) (hσ : σ ∈ F)
    {q : C.HistorySlot n hn} (hq : q.parent ∈ enlargeIter (2 * P.width + 2) σ.cubes) :
    I.index t₀ q = I.trivialMark := by
  refine h.index_eq_trivialMark σ hσ q ?_
  rw [CubeSystem.HistorySeed.body, unionSites_refine (C.pi_side_dvd_r hn)]
  exact CubeSystem.HistorySlot.sites_subset_iff.2 hq

/-- A cube of the region of large fields of `t₀` is not within `w` layers of a body. -/
theorem notMem_of_near (h : I.IsSeedTerm P 𝒮 t₀ F t) (hσ : σ ∈ F) {c : (C.pi n hn).Idx}
    (hc : c ∈ (ϱ.term t₀).label.largeCubes n hn) {Q : (C.r n hn).Idx}
    (hQ : Near P.width (parent (C.pi n hn) (C.r n hn) c) Q) :
    Q ∉ enlargeIter (2 * P.width + 2) σ.cubes := fun hQσ ↦ by
  rw [← cover_refine (C.pi_side_dvd_r hn) (enlargeIter (2 * P.width + 2) σ.cubes)] at hQσ
  obtain ⟨d, hd, rfl⟩ := mem_cover.1 hQσ
  exact disjoint_left.1 (h.disjoint_large σ hσ) hd
    (mem_refine.2 (mem_enlargeIter.2 ⟨_, mem_cover.2 ⟨c, hc, rfl⟩, hQ⟩))

/-- The components of a family are free from one another. -/
theorem disjoint_enlargeIter (h : I.IsSeedTerm P 𝒮 t₀ F t) (hσ : σ ∈ F) (hρ : ρ ∈ F)
    (hne : ρ.component ≠ σ.component) :
    Disjoint (enlargeIter (2 * P.width + 2) σ.cubes) (enlargeIter P.width ρ.cubes) := by
  have := (h.isSmallOld σ hσ).free _ (h.isSmallOld ρ hρ).mem_largeComponents hne
  rwa [CubeSystem.HistorySeed.cover_component, CubeSystem.HistorySeed.cover_component] at this

/-- **The region of large fields of `t_F`** is the union of the components of `F` and of the region
of `t₀` (Core, the proof of `lem:local-density-seeds`). -/
theorem mem_largeCubes_iff (hL : I.LabelsLocal P.width) (h : I.IsSeedTerm P 𝒮 t₀ F t)
    (c : (C.pi n hn).Idx) :
    c ∈ (ϱ.term t).label.largeCubes n hn ↔ c ∈ (ϱ.term t₀).label.largeCubes n hn ∨
      ∃ σ ∈ F, parent (C.pi n hn) (C.r n hn) c ∈ σ.cubes := by
  by_cases hK : ∃ σ ∈ F, parent (C.pi n hn) (C.r n hn) c ∈ enlargeIter P.width σ.cubes
  · obtain ⟨σ, hσ, hcσ⟩ := hK
    have hcσ' := enlargeIter_mono_left (by omega : P.width ≤ 2 * P.width + 2) _ hcσ
    constructor
    · refine fun hc ↦ Or.inr ⟨σ, hσ, by_contra fun hcc ↦ ?_⟩
      have hfree := (h.isSmallOld σ hσ).free (touchComponent _ c)
        (mem_touchComponents.2 ⟨c, hc, rfl⟩)
        fun he ↦ hcc (CubeSystem.HistorySeed.mem_component.1 (he ▸ self_mem_touchComponent hc))
      rw [CubeSystem.HistorySeed.cover_component] at hfree
      exact disjoint_left.1 hfree hcσ' (subset_enlargeIter _ _
        (mem_cover.2 ⟨c, self_mem_touchComponent hc, rfl⟩))
    · rintro (hc | ⟨ρ, hρ, hc⟩)
      · exact absurd hcσ' (h.notMem_of_near hσ hc (near_refl _ _))
      · exact subset_of_mem_touchComponents (h.isSmallOld ρ hρ).mem_largeComponents
          (CubeSystem.HistorySeed.mem_component.2 hc)
  · push Not at hK
    have hag := hL.agreeIn_of_enlargeIter (t := t) (t' := t₀)
      (K := univ.filter fun Q ↦ ∀ σ ∈ F, Q ∉ enlargeIter P.width σ.cubes) fun q hq ↦ by
        obtain ⟨Q, hQ, hQq⟩ := mem_enlargeIter.1 hq
        exact h.index_eq fun σ hσ hqσ ↦
          (mem_filter.1 hQ).2 σ hσ (mem_enlargeIter.2 ⟨_, hqσ, hQq.symm⟩)
    rw [hag.mem_largeCubes_iff ((sites_subset_unionSites_iff (C.pi_side_dvd_r hn)).2
      (mem_filter.2 ⟨mem_univ _, hK⟩))]
    exact (or_iff_left fun ⟨σ, hσ, hc⟩ ↦ hK σ hσ (subset_enlargeIter _ _ hc)).symm

/-! ### The gluing -/

section Glue

variable [DecidableEq (C.HistorySeed n hn A)] {E E' : Finset (C.HistorySeed n hn A)} {u : ϱ.Index}

/-- **The set `K`** of the Core's proof of `lem:local-density-seeds`(i): the cubes within `w + 1`
layers of the components of `F`. -/
def gluingSet (w : ℕ) (F : Finset (C.HistorySeed n hn A)) : Finset (C.r n hn).Idx :=
  F.biUnion fun σ ↦ enlargeIter (w + 1) σ.cubes

omit [DecidableEq (C.HistorySeed n hn A)] in
/-- The cubes within `w + 1` layers of a component of the family are in `K`. -/
theorem enlargeIter_subset_gluingSet {w : ℕ} (hσ : σ ∈ F) :
    enlargeIter (w + 1) σ.cubes ⊆ gluingSet w F :=
  subset_biUnion_of_mem (fun σ : C.HistorySeed n hn A ↦ enlargeIter (w + 1) σ.cubes) hσ

omit [DecidableEq (C.HistorySeed n hn A)] in
/-- The enlargement `K^{∼w}` lies in the bodies of the family. -/
theorem exists_mem_body_of_mem_gluingSet {w : ℕ} {Q : (C.r n hn).Idx}
    (hQ : Q ∈ enlargeIter w (gluingSet w F)) : ∃ σ ∈ F, Q ∈ enlargeIter (2 * w + 2) σ.cubes := by
  obtain ⟨R, hR, hRQ⟩ := mem_enlargeIter.1 hQ
  obtain ⟨σ, hσ, hR⟩ := mem_biUnion.1 hR
  obtain ⟨S, hS, hSR⟩ := mem_enlargeIter.1 hR
  exact ⟨σ, hσ, mem_enlargeIter.2 ⟨S, hS, (hSR.trans hRQ).mono (by omega)⟩⟩

omit [DecidableEq (C.HistorySeed n hn A)] in
/-- A cube within `w` steps of the complement of `K` is in no component of the family. -/
theorem notMem_of_near_compl_gluingSet {w : ℕ} {Q R : (C.r n hn).Idx} (hR : R ∉ gluingSet w F)
    (hQR : Near w Q R) (hσ : σ ∈ F) : Q ∉ σ.cubes := fun hQ ↦
  hR (enlargeIter_subset_gluingSet hσ (mem_enlargeIter.2 ⟨_, hQ, hQR.mono (by omega)⟩))

/-- **The glued term** (Core, the proof of `lem:local-density-seeds`(i)): if `F₁ ∪ E` and `E'` are
admissible with the terms `t` and `t'`, and the bodies of `F₁` are disjoint from those of `E` and of
`E'`, there is a term `u` whose index is that of `t` in `K` and that of `t'` outside.  Its label
agrees with that of `t` in `K` and with that of `t'` outside. -/
theorem exists_glued (hL : I.LabelsLocal P.width) (hG : I.Glues P.width)
    (h : I.IsSeedTerm P 𝒮 t₀ (F₁ ∪ E) t) (h' : I.IsSeedTerm P 𝒮 t₀ E' t')
    (hd : ∀ σ ∈ F₁, ∀ ρ ∈ E ∪ E', Disjoint (enlargeIter (2 * P.width + 2) σ.cubes)
      (enlargeIter (2 * P.width + 2) ρ.cubes)) : ∃ u,
    (∀ q : C.HistorySlot n hn, q.parent ∈ gluingSet P.width F₁ → I.index u q = I.index t q) ∧
    (∀ q : C.HistorySlot n hn, q.parent ∉ gluingSet P.width F₁ → I.index u q = I.index t' q) ∧
    (ϱ.term t).label.AgreeIn (ϱ.term u).label ((C.r n hn).unionSites (gluingSet P.width F₁)) ∧
    (ϱ.term t').label.AgreeIn (ϱ.term u).label
      ((C.r n hn).unionSites (gluingSet P.width F₁)ᶜ) := by
  set w := P.width
  set K : Finset (C.r n hn).Idx := gluingSet w F₁
  have hKE : ∀ Q ∈ enlargeIter w K, ∀ ρ ∈ E ∪ E', Q ∉ ρ.cubes := fun Q hQ ρ hρ hQρ ↦ by
    obtain ⟨σ, hσ, hQσ⟩ := exists_mem_body_of_mem_gluingSet hQ
    exact disjoint_left.1 (hd σ hσ ρ hρ) hQσ (subset_enlargeIter _ _ hQρ)
  have hKK : K ⊆ enlargeIter w K := subset_enlargeIter w K
  have ht : ∀ q : C.HistorySlot n hn, q.parent ∈ enlargeIter w K →
      (∀ σ ∈ F₁, q.parent ∉ σ.cubes) → I.index t q = I.index t₀ q := fun q hq hqF ↦
    h.index_eq fun σ hσ ↦ (mem_union.1 hσ).elim (hqF σ)
      fun hσ ↦ hKE _ hq σ (mem_union_left _ hσ)
  have ht' : ∀ q : C.HistorySlot n hn, q.parent ∈ enlargeIter w K → I.index t' q = I.index t₀ q :=
    fun q hq ↦ h'.index_eq fun σ hσ ↦ hKE _ hq σ (mem_union_right _ hσ)
  obtain ⟨u, hu⟩ := hG t t' K fun q hq ↦ by
    obtain ⟨hq, hqs⟩ := mem_sdiff.1 (CubeSystem.HistorySlot.sites_subset_iff.1 hq)
    obtain ⟨σ, hσ, hqσ⟩ := exists_mem_body_of_mem_gluingSet hq
    have h0 := h.index_eq_trivialMark_of_parent_mem (mem_union_left _ hσ) hqσ
    rw [mem_shrink] at hqs
    push Not at hqs
    obtain ⟨R, hqR, hR⟩ := hqs
    exact ⟨(ht q hq fun _ ↦ notMem_of_near_compl_gluingSet hR hqR).trans h0,
      (ht' q hq).trans h0⟩
  have hin : ∀ q : C.HistorySlot n hn, q.parent ∈ K → I.index u q = I.index t q := fun q hq ↦ by
    simp only [hu, CubeSystem.HistorySlot.sites_subset_iff, hq, ↓reduceIte]
  have hout : ∀ q : C.HistorySlot n hn, q.parent ∉ K → I.index u q = I.index t' q := fun q hq ↦ by
    simp only [hu, CubeSystem.HistorySlot.sites_subset_iff, hq, ↓reduceIte]
  refine ⟨u, hin, hout, hL.agreeIn_of_enlargeIter fun q hq ↦ ?_,
    hL.agreeIn_of_enlargeIter fun q hq ↦ ?_⟩ <;> by_cases hqK : q.parent ∈ K
  · exact (hin q hqK).symm
  · rw [hout q hqK, ht' q hq,
      ht q hq fun _ ↦ notMem_of_near_compl_gluingSet hqK (near_refl _ _)]
  · obtain ⟨R, hR, hRq⟩ := mem_enlargeIter.1 hq
    rw [hin q hqK, ht' q (hKK hqK),
      ht q (hKK hqK) fun _ ↦ notMem_of_near_compl_gluingSet (mem_compl.1 hR) hRq.symm]
  · exact (hout q hqK).symm

variable (h : I.IsSeedTerm P 𝒮 t₀ (F₁ ∪ E) t) (h' : I.IsSeedTerm P 𝒮 t₀ E' t')
  (hd : ∀ σ ∈ F₁, ∀ ρ ∈ E ∪ E', Disjoint (enlargeIter (2 * P.width + 2) σ.cubes)
    (enlargeIter (2 * P.width + 2) ρ.cubes))
  (hagK : (ϱ.term t).label.AgreeIn (ϱ.term u).label
    ((C.r n hn).unionSites (gluingSet P.width F₁)))
  (hagK' : (ϱ.term t').label.AgreeIn (ϱ.term u).label
    ((C.r n hn).unionSites (gluingSet P.width F₁)ᶜ))

include h h' hd hagK hagK'

/-- **The region of large fields of the glued term** lies in the union of the components of
`F₁ ∪ E'` and of the region of `t₀` (Core, the proof of `lem:local-density-seeds`(i)). -/
theorem mem_largeCubes_glued (hL : I.LabelsLocal P.width) {c : (C.pi n hn).Idx}
    (hc : c ∈ (ϱ.term u).label.largeCubes n hn) : c ∈ (ϱ.term t₀).label.largeCubes n hn ∨
      ∃ σ ∈ F₁ ∪ E', parent (C.pi n hn) (C.r n hn) c ∈ σ.cubes := by
  have hs {X : Finset (C.r n hn).Idx} := (sites_subset_unionSites_iff (C.pi_side_dvd_r hn) (c := c)
    (X := X)).2
  by_cases hcK : parent (C.pi n hn) (C.r n hn) c ∈ gluingSet P.width F₁
  · refine ((h.mem_largeCubes_iff hL c).1
      ((hagK.mem_largeCubes_iff (hs hcK)).2 hc)).imp_right ?_
    rintro ⟨σ, hσ, hcσ⟩
    rcases mem_union.1 hσ with hσ | hσ
    · exact ⟨σ, mem_union_left _ hσ, hcσ⟩
    · obtain ⟨ρ, hρ, hcρ⟩ := exists_mem_body_of_mem_gluingSet (subset_enlargeIter P.width _ hcK)
      exact absurd (subset_enlargeIter _ _ hcσ)
        (disjoint_left.1 (hd ρ hρ σ (mem_union_left _ hσ)) hcρ)
  · refine ((h'.mem_largeCubes_iff hL c).1
      ((hagK'.mem_largeCubes_iff (hs (mem_compl.2 hcK))).2 hc)).imp_right ?_
    exact fun ⟨σ, hσ, hcσ⟩ ↦ ⟨σ, mem_union_right _ hσ, hcσ⟩

/-- **The components of `F₁ ∪ E'` are small and old** in the term `t` or in the term `t'`, and near
them the label of this term agrees with that of the glued term (Core, the proof of
`lem:local-density-seeds`(i)). -/
theorem exists_isSmallOld_agreeIn_glued (hσ : σ ∈ F₁ ∪ E') :
    ∃ s, (ϱ.term s).label.IsSmallOld P σ.component ∧
      (ϱ.term s).label.AgreeIn (ϱ.term u).label ((C.r n hn).unionSites (enlargeIter 1
        (cover (C.pi n hn) (C.r n hn) σ.component))) := by
  have hw := P.three_le_width
  rw [CubeSystem.HistorySeed.cover_component]
  rcases mem_union.1 hσ with hσ | hσ
  · exact ⟨t, h.isSmallOld σ (mem_union_left _ hσ), hagK.mono (unionSites_mono
      ((enlargeIter_mono_left (by omega) _).trans (enlargeIter_subset_gluingSet hσ)))⟩
  · refine ⟨t', h'.isSmallOld σ hσ, hagK'.mono (unionSites_mono fun Q hQ ↦ mem_compl.2
      fun hQK ↦ ?_)⟩
    obtain ⟨ρ, hρ, hQρ⟩ := exists_mem_body_of_mem_gluingSet (subset_enlargeIter P.width _ hQK)
    exact disjoint_left.1 (hd ρ hρ σ (mem_union_right _ hσ)) hQρ
      (enlargeIter_mono_left (by omega) _ hQ)

omit hagK hagK' in
/-- **The components of `F₁ ∪ E'` are free from one another** (Core, the proof of
`lem:local-density-seeds`(i)). -/
theorem disjoint_enlargeIter_glued (hσ : σ ∈ F₁ ∪ E') (hρ : ρ ∈ F₁ ∪ E')
    (hne : ρ.component ≠ σ.component) :
    Disjoint (enlargeIter (2 * P.width + 2) σ.cubes) (enlargeIter P.width ρ.cubes) := by
  have hle : enlargeIter P.width ρ.cubes ⊆ enlargeIter (2 * P.width + 2) ρ.cubes :=
    enlargeIter_mono_left (by omega) _
  rcases mem_union.1 hσ with hσ | hσ <;> rcases mem_union.1 hρ with hρ | hρ
  · exact h.disjoint_enlargeIter (mem_union_left _ hσ) (mem_union_left _ hρ) hne
  · exact (hd σ hσ ρ (mem_union_right _ hρ)).mono_right hle
  · exact (hd ρ hρ σ (mem_union_right _ hσ)).symm.mono_right hle
  · exact h'.disjoint_enlargeIter hσ hρ hne

/-- The components of `F₁ ∪ E'` are small and old components of the glued term. -/
theorem isSmallOld_glued (hL : I.LabelsLocal P.width) (hσ : σ ∈ F₁ ∪ E') :
    (ϱ.term u).label.IsSmallOld P σ.component := by
  have hcomp : ∀ ρ ∈ F₁ ∪ E', ρ.component ∈ (ϱ.term u).label.largeComponents := fun ρ hρ ↦ by
    obtain ⟨s, hs, hsu⟩ := exists_isSmallOld_agreeIn_glued h h' hd hagK hagK' hρ
    exact hsu.mem_largeComponents hs.mem_largeComponents
  obtain ⟨s, hs, hsu⟩ := exists_isSmallOld_agreeIn_glued h h' hd hagK hagK' hσ
  refine hs.of_agreeIn hsu fun X' hX' hne ↦ ?_
  rw [CubeSystem.HistorySeed.cover_component]
  refine disjoint_left.2 fun Q hQσ hQX ↦ ?_
  obtain ⟨R, hR, hRQ⟩ := mem_enlargeIter.1 hQX
  obtain ⟨c, hc, rfl⟩ := mem_cover.1 hR
  rcases mem_largeCubes_glued h h' hd hagK hagK' hL (subset_of_mem_touchComponents hX' hc) with
    hc₀ | ⟨ρ, hρ, hcρ⟩
  · exact (mem_union.1 hσ).elim (fun hσ ↦ h.notMem_of_near (mem_union_left _ hσ) hc₀ hRQ hQσ)
      fun hσ ↦ h'.notMem_of_near hσ hc₀ hRQ hQσ
  · have hXρ : X' = ρ.component := by
      by_contra hXρ
      exact disjoint_left.1 (disjoint_of_mem_touchComponents hX' (hcomp ρ hρ) hXρ) hc
        (CubeSystem.HistorySeed.mem_component.2 hcρ)
    exact disjoint_left.1 (disjoint_enlargeIter_glued h h' hd hσ hρ (hXρ ▸ hne)) hQσ
      (mem_enlargeIter.2 ⟨_, hcρ, hRQ⟩)

omit hagK hagK' in
/-- **The gluing of terms** (Core, the proof of `lem:local-density-seeds`(i)): if `F₁ ∪ E` and `E'`
are admissible and the bodies of `F₁` are disjoint from those of `E` and of `E'`, the family
`F₁ ∪ E'` is admissible. -/
theorem glue (hL : I.LabelsLocal P.width) (hG : I.Glues P.width) :
    I.IsSeedFamily P 𝒮 t₀ (F₁ ∪ E') := by
  obtain ⟨u, hin, hout, hagK, hagK'⟩ := exists_glued hL hG h h' hd
  have hKE : ∀ Q ∈ gluingSet P.width F₁, ∀ ρ ∈ E ∪ E', Q ∉ ρ.cubes := fun Q hQ ρ hρ hQρ ↦ by
    obtain ⟨σ, hσ, hQσ⟩ := exists_mem_body_of_mem_gluingSet (subset_enlargeIter P.width _ hQ)
    exact disjoint_left.1 (hd σ hσ ρ hρ) hQσ (subset_enlargeIter _ _ hQρ)
  have hlarge : ∀ σ ∈ F₁ ∪ E', ∃ s F, I.IsSeedTerm P 𝒮 t₀ F s ∧ σ ∈ F := fun σ hσ ↦
    (mem_union.1 hσ).elim (fun hσ ↦ ⟨t, _, h, mem_union_left _ hσ⟩) fun hσ ↦ ⟨t', _, h', hσ⟩
  exact ⟨u,
    { mem_seeds := fun σ hσ ↦
        let ⟨_, _, hs, hσF⟩ := hlarge σ hσ
        hs.mem_seeds σ hσF
      index_of_mem := fun σ hσ q hq ↦ by
        have hq' := CubeSystem.HistorySlot.sites_subset_iff.1 hq
        rcases mem_union.1 hσ with hσ | hσ
        · rw [hin q (enlargeIter_subset_gluingSet hσ (subset_enlargeIter _ _ hq')),
            h.index_of_mem σ (mem_union_left _ hσ) q hq]
        · rw [hout q fun hqK ↦ hKE _ hqK σ (mem_union_right _ hσ) hq', h'.index_of_mem σ hσ q hq]
      index_of_notMem := fun q hq ↦ by
        have hq' : ∀ σ ∈ F₁ ∪ E', q.parent ∉ σ.cubes := fun σ hσ hs ↦
          hq σ hσ (CubeSystem.HistorySlot.sites_subset_iff.2 hs)
        by_cases hqK : q.parent ∈ gluingSet P.width F₁
        · rw [hin q hqK, h.index_eq fun σ hσ ↦ (mem_union.1 hσ).elim
            (fun hσ ↦ hq' σ (mem_union_left _ hσ)) fun hσ ↦ hKE _ hqK σ (mem_union_left _ hσ)]
        · rw [hout q hqK, h'.index_eq fun σ hσ ↦ hq' σ (mem_union_right _ hσ)]
      isSmallOld := fun σ hσ ↦ isSmallOld_glued h h' hd hagK hagK' hL hσ
      index_eq_trivialMark := fun σ hσ ↦
        let ⟨_, _, hs, hσF⟩ := hlarge σ hσ
        hs.index_eq_trivialMark σ hσF
      disjoint_large := fun σ hσ ↦
        let ⟨_, _, hs, hσF⟩ := hlarge σ hσ
        hs.disjoint_large σ hσF }⟩

end Glue

end IsSeedTerm

/-- **The admissible families over a term of a local density** (Core,
`lem:local-density-seeds`(i)): the condition (ii) of `def:seed-data`.
If no body of `F₁` is `≁` a body of `F₂`, the family `F₁ ∪ F₂` is admissible iff `F₁` and `F₂`
are. -/
theorem isSeedFamily_union_iff [DecidableEq (C.HistorySeed n hn A)]
    (hL : I.LabelsLocal P.width) (hG : I.Glues P.width)
    (hF : ∀ σ ∈ F₁, ∀ ρ ∈ F₂, ¬NotSim (σ.body P.width) (ρ.body P.width)) :
    I.IsSeedFamily P 𝒮 t₀ (F₁ ∪ F₂) ↔ I.IsSeedFamily P 𝒮 t₀ F₁ ∧ I.IsSeedFamily P 𝒮 t₀ F₂ := by
  have hd : ∀ σ ∈ F₁, ∀ ρ ∈ F₂, Disjoint (enlargeIter (2 * P.width + 2) σ.cubes)
      (enlargeIter (2 * P.width + 2) ρ.cubes) := fun σ hσ ρ hρ ↦ by
    have := CubeSystem.HistorySeed.disjoint_cover_of_not_notSim (hF σ hσ ρ hρ)
    rwa [CubeSystem.HistorySeed.body, cover_refine (C.pi_side_dvd_r hn)] at this
  have h₀ := I.isSeedTerm_empty P 𝒮 t₀
  refine ⟨fun ⟨t, h⟩ ↦ ⟨?_, ?_⟩, fun ⟨⟨t, h⟩, ⟨t', h'⟩⟩ ↦ ?_⟩
  · simpa only [union_empty] using h.glue h₀ (by simpa only [union_empty] using hd) hL hG
  · rw [union_comm] at h
    simpa only [union_empty] using h.glue h₀
      (by simpa only [union_empty] using fun ρ hρ σ hσ ↦ (hd σ hσ ρ hρ).symm) hL hG
  · rw [← union_empty F₁] at h
    exact h.glue h' (by simpa only [empty_union] using hd) hL hG

/-! ### The agreement of the terms of the families -/

namespace IsSeedTerm

/-- The indices of `t_F` and `t_{F₁}`, `F = F₁ ∪ F₂`, agree on every union of cubes of `𝗋_n` which
is disjoint from the components of `F₂`. -/
theorem agreeOn_of_disjoint [DecidableEq (C.HistorySeed n hn A)]
    (h : I.IsSeedTerm P 𝒮 t₀ (F₁ ∪ F₂) t)
    (h₁ : I.IsSeedTerm P 𝒮 t₀ F₁ t') {K : Finset (C.r n hn).Idx}
    (hK : ∀ ρ ∈ F₂, Disjoint K ρ.cubes) :
    C.AgreeOn ((C.r n hn).unionSites K) (I.index t) (I.index t') := by
  refine CubeSystem.agreeOn_unionSites_iff.2 fun q hq ↦ ?_
  by_cases hqF : ∃ σ ∈ F₁, q.parent ∈ σ.cubes
  · obtain ⟨σ, hσ, hqσ⟩ := hqF
    have hs := CubeSystem.HistorySlot.sites_subset_iff.2 hqσ
    rw [h.index_of_mem σ (mem_union_left _ hσ) q hs, h₁.index_of_mem σ hσ q hs]
  · push Not at hqF
    rw [h₁.index_eq hqF, h.index_eq fun σ hσ ↦ (mem_union.1 hσ).elim (hqF σ)
      fun hσ ↦ disjoint_left.1 (hK σ hσ) hq]

/-- **The terms of `F₁ ∪ F₂` and of `F₁` near a component of `F₁`** (Core,
`lem:local-density-seeds`(ii), first claim): their indices agree on `(X^{∼1})^{∼w}`, so that (L)
for `X^{∼1}` gives the same measure `τ_X`. -/
theorem agreeOn_component [DecidableEq (C.HistorySeed n hn A)]
    (h : I.IsSeedTerm P 𝒮 t₀ (F₁ ∪ F₂) t) (h₁ : I.IsSeedTerm P 𝒮 t₀ F₁ t')
    (hF : ∀ σ ∈ F₁, ∀ ρ ∈ F₂, ¬NotSim (σ.body P.width) (ρ.body P.width)) (hσ : σ ∈ F₁) :
    C.AgreeOn ((C.r n hn).unionSites (enlargeIter P.width (enlargeIter 1 σ.cubes)))
      (I.index t) (I.index t') := by
  refine h.agreeOn_of_disjoint h₁ fun ρ hρ ↦ ?_
  have hd := CubeSystem.HistorySeed.disjoint_cover_of_not_notSim (hF σ hσ ρ hρ)
  rw [CubeSystem.HistorySeed.body, cover_refine (C.pi_side_dvd_r hn)] at hd
  rw [enlargeIter_enlargeIter]
  exact hd.mono (enlargeIter_mono_left (by omega) _) (subset_enlargeIter _ _)

/-- **The terms `t_F` and `t₀` near the components of `t₀`** (Core, `lem:local-density-seeds`(ii),
second claim): there is a union `K` of cubes of `𝗋_n` which contains the components of `Z_n` of `t₀`
and on whose enlargement `K^{∼w}` the indices agree, so that (L) for `K` gives the same measures. -/
theorem exists_agreeOn_base (h : I.IsSeedTerm P 𝒮 t₀ F t) : ∃ K : Finset (C.r n hn).Idx,
    (∀ X ∈ (ϱ.term t₀).label.largeComponents,
      (C.pi n hn).unionSites X ⊆ (C.r n hn).unionSites K) ∧
      C.AgreeOn ((C.r n hn).unionSites (enlargeIter P.width K)) (I.index t) (I.index t₀) := by
  classical
  refine ⟨univ.filter fun Q ↦ ∀ σ ∈ F, Q ∉ enlargeIter P.width σ.cubes, fun X hX ↦ ?_, ?_⟩
  · rw [← cover_subset_iff_unionSites (C.pi_side_dvd_r hn)]
    refine fun Q hQ ↦ mem_filter.2 ⟨mem_univ _, fun σ hσ hQσ ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_cover.1 hQ
    exact h.notMem_of_near hσ (subset_of_mem_touchComponents hX hc) (near_refl _ _)
      (enlargeIter_mono_left (by omega) _ hQσ)
  · refine CubeSystem.agreeOn_unionSites_iff.2 fun q hq ↦ h.index_eq fun σ hσ hqσ ↦ ?_
    obtain ⟨Q, hQ, hQq⟩ := mem_enlargeIter.1 hq
    exact (mem_filter.1 hQ).2 σ hσ (mem_enlargeIter.2 ⟨_, hqσ, hQq.symm⟩)

/-- **The terms of `F₁ ∪ F₂` and of `F₁` near a union `Y` which is not `≁` a body of `F₂`** (Core,
`lem:local-density-seeds`(iii)): their indices agree on `K^{∼w}` for the union `K` of the cubes of
`𝗋_n` which contain a cube of `Y`, so that (L) for `K` gives the same terms with support in `Y`. -/
theorem agreeOn_cover [DecidableEq (C.HistorySeed n hn A)]
    (h : I.IsSeedTerm P 𝒮 t₀ (F₁ ∪ F₂) t) (h₁ : I.IsSeedTerm P 𝒮 t₀ F₁ t')
    {Y : Finset (C.pi n hn).Idx} (hY : ∀ ρ ∈ F₂, ¬NotSim Y (ρ.body P.width)) :
    C.AgreeOn ((C.r n hn).unionSites (enlargeIter P.width (cover (C.pi n hn) (C.r n hn) Y)))
      (I.index t) (I.index t') := by
  refine h.agreeOn_of_disjoint h₁ fun ρ hρ ↦ disjoint_left.2 fun Q hQ hQρ ↦ ?_
  obtain ⟨R, hR, hRQ⟩ := mem_enlargeIter.1 hQ
  exact disjoint_left.1 (CubeSystem.HistorySeed.disjoint_cover_of_not_notSim (hY ρ hρ)) hR
    (mem_enlargeIter.2 ⟨Q, hQρ, hRQ.symm.mono (by omega)⟩)

/-! ### The measures and the terms near the components -/

section Local

variable [CompactSpace G.carrier] [NeZero N] {c : DensityConstants C G}
  {f : ∀ t, (ϱ.term t).ComponentForm} (hL : I.SatisfiesL c f P.width)

include hL

/-- **`lem:local-density-seeds`(ii)** (Core), the first claim: if no body of `F₁` is `≁` a body of
`F₂`, the measure `τ_X` of a component `X` of `F₁` is the same in `t_F`, `F = F₁ ∪ F₂`, and in
`t_{F₁}`.  For a component of `F₂` exchange the two families. -/
theorem nonempty_sameOn_component [DecidableEq (C.HistorySeed n hn A)]
    (h : I.IsSeedTerm P 𝒮 t₀ (F₁ ∪ F₂) t) (h₁ : I.IsSeedTerm P 𝒮 t₀ F₁ t')
    (hF : ∀ σ ∈ F₁, ∀ ρ ∈ F₂, ¬NotSim (σ.body P.width) (ρ.body P.width)) (hσ : σ ∈ F₁) :
    Nonempty ((f t).SameOn (f t') σ.component) := by
  refine hL.nonempty_sameOn (h.agreeOn_component h₁ hF hσ)
    (h.isSmallOld σ (mem_union_left _ hσ)).mem_largeComponents ?_
  rw [CubeSystem.HistorySeed.component, unionSites_refine (C.pi_side_dvd_r hn)]
  exact unionSites_mono (subset_enlargeIter _ _)

/-- **`lem:local-density-seeds`(ii)** (Core), the second claim: the measures of the components of
`Z_n` of `t₀` are the same in `t_F` and in `t₀`. -/
theorem nonempty_sameOn_base (h : I.IsSeedTerm P 𝒮 t₀ F t) {X : Finset (C.pi n hn).Idx}
    (hX : X ∈ (ϱ.term t₀).label.largeComponents) : Nonempty ((f t₀).SameOn (f t) X) :=
  let ⟨_, hK, hKt⟩ := h.exists_agreeOn_base
  hL.nonempty_sameOn hKt.symm hX (hK X hX)

/-- **`lem:local-density-seeds`(iii)** (Core) for the `𝐑`-terms: if no body of `F₂` is `≁` a union
`Y` of cubes of `π_n`, every `𝐑`-term of `t_F`, `F = F₁ ∪ F₂`, whose support `X^{∼w}` lies in `Y` is
a term of `t_{F₁}`, with the same function.  The Core takes `Y` connected, which is not needed.

**Debt**: the Core states this also for the boundary terms, the relic terms and the collected
boundary terms.  Here only their domains are carried (`mem_boundaryDomains`, `mem_relics`); the
condition (L) (`Density.HistoryIndexing.SatisfiesL`) compares their functions at fields which
correspond at the components in `Y` (`AgreeNear.fields`, `AgreeNear.collected`), from which this
part is still to be derived.  The agreement of the indices, to which (L) is applied, is
`agreeOn_cover`. -/
theorem mem_rDomains_and_sameTermAt [DecidableEq (C.HistorySeed n hn A)]
    (h : I.IsSeedTerm P 𝒮 t₀ (F₁ ∪ F₂) t) (h₁ : I.IsSeedTerm P 𝒮 t₀ F₁ t')
    {Y : Finset (C.pi n hn).Idx} (hY : ∀ ρ ∈ F₂, ¬NotSim Y (ρ.body P.width)) {j : Fin n}
    {X : Finset (C.pi ((j : ℕ) + 1) ((ϱ.term t).label.succ_le_k j)).Idx}
    (hX : X ∈ (ϱ.term t).action.rDomains (ϱ.term t).label j)
    (hXY : ((ϱ.term t).rFamily j).sites X ⊆ (C.pi n hn).unionSites Y) :
    X ∈ (ϱ.term t').action.rDomains (ϱ.term t').label j ∧
      ((ϱ.term t).rFamily j).SameTermAt ((ϱ.term t').rFamily j) X :=
  hL.mem_rDomains_and_sameTermAt (h.agreeOn_cover h₁ hY) hX
    (hXY.trans (unionSites_subset_cover (C.pi_side_dvd_r hn) Y))

/-- **`lem:local-density-seeds`(iii)** (Core) for the domains of the boundary terms: if no body of
`F₂` is `≁` a union `Y` of cubes of `π_n`, the domain of every boundary term of `t_F`,
`F = F₁ ∪ F₂`, whose support lies in `Y` is the domain of a boundary term of `t_{F₁}`.  That the
functions are the same is the debt of `mem_rDomains_and_sameTermAt`. -/
theorem mem_boundaryDomains [DecidableEq (C.HistorySeed n hn A)]
    (h : I.IsSeedTerm P 𝒮 t₀ (F₁ ∪ F₂) t) (h₁ : I.IsSeedTerm P 𝒮 t₀ F₁ t')
    {Y : Finset (C.pi n hn).Idx} (hY : ∀ ρ ∈ F₂, ¬NotSim Y (ρ.body P.width)) {j : Fin n}
    {X : Finset (C.pi ((j : ℕ) + 1) ((ϱ.term t).label.succ_le_k j)).Idx}
    (hX : X ∈ (ϱ.term t).label.boundaryDomains j)
    (hXY : ((ϱ.term t).bFamily j).support X ⊆ (C.pi n hn).unionSites Y) :
    X ∈ (ϱ.term t').label.boundaryDomains j :=
  hL.mem_boundaryDomains (h.agreeOn_cover h₁ hY) hX
    (hXY.trans (unionSites_subset_cover (C.pi_side_dvd_r hn) Y))

/-- **`lem:local-density-seeds`(iii)** (Core) for the relic regions: if no body of `F₂` is `≁` a
union `Y` of cubes of `π_n`, every relic region of `t_F`, `F = F₁ ∪ F₂`, whose relic term has its
support in `Y` is a relic region of `t_{F₁}`.  That the relic terms are the same is the debt of
`mem_rDomains_and_sameTermAt`. -/
theorem mem_relics [DecidableEq (C.HistorySeed n hn A)]
    (h : I.IsSeedTerm P 𝒮 t₀ (F₁ ∪ F₂) t) (h₁ : I.IsSeedTerm P 𝒮 t₀ F₁ t')
    {Y : Finset (C.pi n hn).Idx} (hY : ∀ ρ ∈ F₂, ¬NotSim Y (ρ.body P.width))
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ (ϱ.term t).label.relics)
    (hrY : ((ϱ.term t).relicTerm r hr).term.support {((ϱ.term t).relicTerm r hr).cube} ⊆
      (C.pi n hn).unionSites Y) :
    r ∈ (ϱ.term t').label.relics :=
  hL.mem_relics (h.agreeOn_cover h₁ hY) hr
    (hrY.trans (unionSites_subset_cover (C.pi_side_dvd_r hn) Y))

/-- **`lem:local-density-seeds`(iii)** (Core): if no body of `F₂` is `≁` a union `Y` of cubes of
`π_n`, the terms `t_F`, `F = F₁ ∪ F₂`, and `t_{F₁}` agree near the union of the cubes of `𝗋_n`
which contain a cube of `Y` (`Density.HistoryIndexing.AgreeNear`): the `𝐑`-terms, the boundary
terms, the relic terms and the collected boundary terms of `t_F` with support in `Y` are terms of
`t_{F₁}`, with the same functions. -/
theorem exists_agreeNear [DecidableEq (C.HistorySeed n hn A)]
    (h : I.IsSeedTerm P 𝒮 t₀ (F₁ ∪ F₂) t) (h₁ : I.IsSeedTerm P 𝒮 t₀ F₁ t')
    {Y : Finset (C.pi n hn).Idx} (hY : ∀ ρ ∈ F₂, ¬NotSim Y (ρ.body P.width)) :
    ∃ e : C.HistorySlot n hn → (C.HistorySlot n hn → A) → ℂ,
      (∀ q 𝔥 𝔥', C.AgreeOn (q.nbhd P.width) 𝔥 𝔥' → e q 𝔥 = e q 𝔥') ∧
        I.AgreeNear c f P.width e (cover (C.pi n hn) (C.r n hn) Y) t t' :=
  let ⟨e, he, H⟩ := hL
  ⟨e, he, H _ t t' (h.agreeOn_cover h₁ hY)⟩

end Local

end IsSeedTerm

end Density.HistoryIndexing

end CoreLean.WilsonLoop
