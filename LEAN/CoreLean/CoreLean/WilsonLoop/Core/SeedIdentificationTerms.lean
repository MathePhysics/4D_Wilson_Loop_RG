module

public import CoreLean.WilsonLoop.Core.SeedIdentification
public import CoreLean.WilsonLoop.Core.OperationSeedMeasurable

/-!
# Assigned terms at corresponding fields

Core, `prop:r-local-terms`(ii), `cor:assigned-terms`(ii), `lem:operation-seeds`(iv)–(v).
Only the fields of treated components in the support are compared. Each term
uses its own pending variables and fluctuation field. A realisation specifies
the fields in one term, independently of the other families.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label StepFrame
open PolymerGrid (NotSim)
open Density.HistoryIndexing.Seed (toHistorySeed)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn}
  {P : ROperationParams}

namespace IndexedDensity

local notation "πₙ" => CubeSystem.pi C n hn
local notation "gₙ" => CubeSystem.r C n hn
local notation "𝕊" => Density.HistoryIndexing.Seed (IndexedDensity.indexing ϱ)
  Density.OperationMarks.historyMark (ROperationParams.toOperationParams P)
local notation "ιₛ" => toHistorySeed (IndexedDensity.indexing ϱ)
  Density.OperationMarks.historyMark (ROperationParams.toOperationParams P)

/-- A component with its old fields, new bond values and orientation. Values
outside the new bonds are immaterial. -/
structure SeedValue (ϱ : IndexedDensity C G n hn) (X : Finset (C.pi n hn).Idx) where
  i : ϱ.density.Index
  mem : X ∈ (ϱ.density.term i).label.largeComponents
  old : (ϱ.form i).Φ X
  V : GField G (C.cellNum n)
  r : SignedPerm (Fin 4)

/-- The component of a history field represents a specified value. -/
def SeedValue.Fits {X : Finset (C.pi n hn).Idx} (u : ϱ.SeedValue X)
    (A : ϱ.SeedIdentification P.width) {j : ϱ.density.Index} (p : ϱ.Choice P j)
    (x : (ϱ.density.term j).Field) (V : GField G (C.cellNum n)) : Prop :=
  ∃ h : ϱ.SeedNear P.width X u.i j,
    ((ϱ.form j).split x).2 ⟨X, (A.change u.mem h).mem'⟩ = (A.change u.mem h).equiv u.old ∧
    (∀ l ∈ p.2.choice.fieldBonds P X, V l.1 l.2 = u.V l.1 l.2) ∧ p.1.extend X = u.r

/-- The domain and the value at corresponding fields of two terms. -/
def SameAtFields {U U' : Type} (D : BoundaryFamily N πₙ n U) (D' : BoundaryFamily N πₙ n U')
    (Y Y' : Finset (C.pi n hn).Idx) (F F' : ScaleForms N C.size) (p : U) (p' : U') : Prop :=
  ∃ h : D'.support Y' = D.support Y, ∀ q r z,
    ((q, r, z) ∈ D.domain Y F p ↔ (q.restrict h.subset, r, z) ∈ D'.domain Y' F' p') ∧
    ((q, r, z) ∈ D.domain Y F p →
      D Y q F p r z = D' Y' (q.restrict h.subset) F' p' r z)

/-- **Locality at fixed component identifications** (Core, `prop:r-local-terms`(ii),
`cor:assigned-terms`(ii)). The identifications are fixed for the whole density. -/
def SeedIdentification.AgreeIn (A : ϱ.SeedIdentification P.width)
    {i j : ϱ.density.Index} (p : ϱ.Choice P i) (p' : ϱ.Choice P j)
    (T : OperationTerms (ϱ.formed i) P p.2.choice)
    (T' : OperationTerms (ϱ.formed j) P p'.2.choice) (K : Finset (C.r n hn).Idx) : Prop :=
  ∀ x ∈ (ϱ.density.term i).history, ∀ x' ∈ (ϱ.density.term j).history,
  ∀ V V' : GField G (C.cellNum n),
    (∀ X (hX : X ∈ p.2.choice.treated), (C.pi n hn).unionSites X ⊆ (C.r n hn).unionSites K →
      ∃ h : ϱ.SeedNear P.width X i j,
        let s := A.change (p.2.choice.treated_subset hX) h
        ((ϱ.form j).split x').2 ⟨X, s.mem'⟩ =
          s.equiv (((ϱ.form i).split x).2 ⟨X, s.mem⟩) ∧
        ∀ l ∈ p.2.choice.fieldBonds P X ∩ p'.2.choice.fieldBonds P X,
          V l.1 l.2 = V' l.1 l.2) →
    let f := (ϱ.density.term i).fluct x
    let f' := (ϱ.density.term j).fluct x'
    let a := operationPending (ϱ.formed i) P p.2.choice x V
    let a' := operationPending (ϱ.formed j) P p'.2.choice x' V'
    (∀ Y ∈ restDomains (t := ϱ.formed i) p.2.choice, T.rest.support Y ⊆ (C.r n hn).unionSites K →
      Y ∈ restDomains (t := ϱ.formed j) p'.2.choice ∧ SameAtFields T.rest T'.rest Y Y f f' a a') ∧
    ∀ X (hX : X ∈ p.2.choice.treated) (hX' : X ∈ p'.2.choice.treated),
      let D := T.lumped ⟨X, hX⟩
      let D' := T'.lumped ⟨X, hX'⟩
      D.term.support {D.cube} ⊆ (C.r n hn).unionSites K →
        D'.cube = D.cube ∧ SameAtFields D.term D'.term {D.cube} {D'.cube} f f' a a'

/-- The comparison clause of `Run.HasLocalTerms` with `SeedIdentification.AgreeIn`. -/
def SeedIdentification.SeedLocality (A : ϱ.SeedIdentification P.width)
    (T : ∀ i (p : ϱ.Choice P i), OperationTerms (ϱ.formed i) P p.2.choice) : Prop :=
  ∀ i (p : ϱ.Choice P i) j (p' : ϱ.Choice P j) (K : Finset (C.r n hn).Idx),
    C.AgreeOn ((C.r n hn).unionSites (enlargeIter P.width K)) (ϱ.index i) (ϱ.index j) →
    (∀ X, (C.pi n hn).unionSites X ⊆ (C.r n hn).unionSites (enlargeIter P.width K) →
      (X ∈ p.2.choice.treated ↔ X ∈ p'.2.choice.treated) ∧
      (X ∈ p.2.choice.first ↔ X ∈ p'.2.choice.first) ∧
      (X ∈ p.2.choice.treated → p.1.extend X = p'.1.extend X)) →
    A.AgreeIn p p' (T i p) (T j p') K

/-- A simultaneous history realisation in `t_F` at the prescribed fields of
the second class and of the seeds. No equality of assigned terms is required. -/
structure SeedReading (A : ϱ.SeedIdentification P.width) (i₀ : ϱ.density.Index)
    {B : Finset (Finset (C.pi n hn).Idx)} (b : ∀ X ∈ B, ϱ.SeedValue X)
    {Ω : 𝕊 → Type} (d : ∀ σ : 𝕊, Ω σ → ϱ.SeedValue σ.1.component)
    (F : Finset 𝕊) (ω : ∀ σ : F, Ω σ) where
  i : ϱ.density.Index
  term : ϱ.indexing.IsSeedTerm P.toOperationParams
    (CubeSystem.HistorySeed.oldSeeds Density.OperationMarks.historyMark P.toOperationParams)
    i₀ (F.map ιₛ) i
  p : ϱ.Choice P i
  treated : ∀ X, X ∈ p.2.choice.treated ↔ X ∈ B ∨ ∃ σ ∈ F, σ.1.component = X
  first : ∀ X, X ∈ p.2.choice.first ↔ ∃ σ ∈ F, σ.1.component = X
  x : (ϱ.density.term i).Field
  history : x ∈ (ϱ.density.term i).history
  V : GField G (C.cellNum n)
  base : ∀ X hX, (b X hX).Fits A p x V
  seed : ∀ σ : F, (d σ (ω σ)).Fits A p x V

variable {A : ϱ.SeedIdentification P.width} {i₀ : ϱ.density.Index}
  {B : Finset (Finset (C.pi n hn).Idx)} {b : ∀ X ∈ B, ϱ.SeedValue X}
  {Ω : 𝕊 → Type} {d : ∀ σ : 𝕊, Ω σ → ϱ.SeedValue σ.1.component}
  {F E : Finset 𝕊}

def SeedReading.seedAssigned {A : ϱ.SeedIdentification P.width} {i₀ : ϱ.density.Index}
    {B : Finset (Finset (C.pi n hn).Idx)} {b : ∀ X ∈ B, ϱ.SeedValue X}
    {Ω : 𝕊 → Type} {d : ∀ σ : 𝕊, Ω σ → ϱ.SeedValue σ.1.component}
    {F : Finset 𝕊} {ω : ∀ σ : F, Ω σ} (u : SeedReading A i₀ b d F ω)
    (T : ∀ i (p : ϱ.Choice P i), OperationTerms (ϱ.formed i) P p.2.choice)
    (q : BdArgs N C.size n univ) (Y : Finset (C.pi n hn).Idx) : ℂ :=
  OperationTerms.seedRest (t := ϱ.formed u.i) (ρ := u.p.2.choice) (P := P) (T u.i u.p) Y ((ϱ.density.term u.i).fluct u.x)
    (operationPending (ϱ.formed u.i) P u.p.2.choice u.x u.V) q

local notation "𝕊ₒ" op => Density.HistoryIndexing.Seed (IndexedDensity.indexing ϱ)
  Density.OperationMarks.historyMark (ROperationParams.toOperationParams (op n))

/-- **Deletion of a family away from the assigned domain** (Core,
`lem:operation-seeds`(v)). This also compares the empty family with any family. -/
theorem SeedReading.seedRest_eq_of_far {Φ : StepFrame C G} {hL : 28 ≤ C.L}
    {op : ℕ → ROperationParams} {ν : LumpedNumbers} {γr α κ' : ℝ}
    {D₀ : DensityCouplings N C} {hm : n ≤ Φ.D₀.toSeqDom.k}
    {A : ϱ.SeedIdentification (op n).width}
    {T : ∀ i (p : ϱ.Choice (op n) i), OperationTerms (ϱ.formed i) (op n) p.2.choice}
    (hl : ∀ i p, (T i p).IsLocal Φ hL op ν γr D₀ p.1.extend p.2.treatsSmallOld hm α κ')
    (ha : A.SeedLocality T) (hw : 8 ≤ (op n).width)
    {Ω : (𝕊ₒ op) → Type} {d : ∀ σ : (𝕊ₒ op), Ω σ → ϱ.SeedValue σ.1.component}
    {F E : Finset (𝕊ₒ op)} {ω : ∀ σ : ↥(F ∪ E), Ω σ}
    (u : SeedReading A i₀ b d (F ∪ E) ω)
    (v : SeedReading A i₀ b d F (restrict₂ (π := Ω) subset_union_left ω))
    (q : BdArgs N C.size n univ) {Y : Finset (C.pi n hn).Idx}
    (hfar : ∀ σ ∈ E, ¬NotSim Y (σ.1.body (op n).width)) :
    u.seedAssigned T q Y = v.seedAssigned T q Y := by
  let M := toHistorySeed ϱ.indexing Density.OperationMarks.historyMark (op n).toOperationParams
  let K := seedExterior (op n).width (E.map M)
  have hu := u.term
  rw [map_union] at hu
  have hd : ∀ σ ∈ E.map M, Disjoint (enlargeIter (op n).width K) σ.cubes := by
    intro σ hσ
    refine disjoint_left.2 fun Q hQ hQσ ↦ ?_
    obtain ⟨a, ha, haQ⟩ := mem_enlargeIter.1 hQ
    exact (mem_filter.1 ha).2 σ hσ (mem_enlargeIter.2 ⟨Q, hQσ, haQ.symm⟩)
  have hkeep (X : Finset (C.pi n hn).Idx)
      (hX : (C.pi n hn).unionSites X ⊆
        (C.r n hn).unionSites (enlargeIter (op n).width K)) :
      X ∈ u.p.2.choice.first ↔ X ∈ v.p.2.choice.first := by
    rw [u.first, v.first]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨σ, (mem_union.1 hσ).resolve_right fun he ↦ ?_, rfl⟩
      have hc := (cover_subset_iff_unionSites (C.pi_side_dvd_r hn)).2 hX
      rw [CubeSystem.HistorySeed.cover_component] at hc
      obtain ⟨c, hc'⟩ := nonempty_of_mem_largeComponents
        (u.term.isSmallOld (M σ) (mem_map_of_mem M hσ)).mem_largeComponents
      have hq := CubeSystem.HistorySeed.mem_component.1 hc'
      exact disjoint_left.1 (hd (M σ) (mem_map_of_mem M he)) (hc hq) hq
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ, mem_union_left _ hσ, rfl⟩
  have ht (X : Finset (C.pi n hn).Idx)
      (hX : (C.pi n hn).unionSites X ⊆
        (C.r n hn).unionSites (enlargeIter (op n).width K)) :
      X ∈ u.p.2.choice.treated ↔ X ∈ v.p.2.choice.treated := by
    rw [u.treated, v.treated, ← u.first, ← v.first, hkeep X hX]
  have common (X : Finset (C.pi n hn).Idx) (hX : X ∈ v.p.2.choice.treated) :
      ∃ z : ϱ.SeedValue X, z.Fits A u.p u.x u.V ∧ z.Fits A v.p v.x v.V := by
    rcases (v.treated X).1 hX with hb | ⟨σ, hσ, rfl⟩
    · exact ⟨_, u.base X hb, v.base X hb⟩
    · exact ⟨_, u.seed ⟨σ, mem_union_left _ hσ⟩, v.seed ⟨σ, hσ⟩⟩
  have hag := ha u.i u.p v.i v.p K (hu.agreeOn_of_disjoint v.term hd) fun X hX ↦ by
    refine ⟨ht X hX, hkeep X hX, fun hx ↦ ?_⟩
    obtain ⟨_, ⟨_, _, _, hr⟩, ⟨_, _, _, hr'⟩⟩ := common X ((ht X hX).1 hx)
    exact hr.trans hr'.symm
  have hs := hag u.x u.history v.x v.history u.V v.V (by
    intro X hX hXK
    have hv := (ht X (hXK.trans (unionSites_mono (subset_enlargeIter _ _)))).1 hX
    obtain ⟨z, ⟨h, hx, hb, _⟩, ⟨h', hx', hb', _⟩⟩ := common X hv
    refine ⟨h.symm.trans h', ?_, fun l hl ↦
      (hb l (mem_inter.1 hl).1).trans (hb' l (mem_inter.1 hl).2).symm⟩
    dsimp only
    rw [hx, hx']
    exact (A.trans z.mem h (h.symm.trans h') z.old).symm)
  unfold SeedReading.seedAssigned
  by_cases hy : Y ∈ restDomains (t := ϱ.formed u.i) u.p.2.choice
  · have hsupp := (hl u.i u.p).restSupport_subset_seedExterior hw
      (E := E.map M) (fun σ hσ ↦ hu.isSmallOld σ (mem_union_right _ hσ)) hy (by
        intro σ hσ
        obtain ⟨τ, hτ, rfl⟩ := mem_map.1 hσ
        exact hfar τ hτ)
    obtain ⟨hy', he, hfun⟩ := hs.1 Y hy hsupp
    obtain ⟨hiff, heq⟩ := hfun (q.1.restrict (subset_univ _)) q.2.1 q.2.2
    simp only [PairOn.restrict_restrict] at hiff heq
    simp only [OperationTerms.seedRest, hy, hy', true_and]
    split_ifs with h1 h2 h2
    · exact heq h1
    · exact (h2 (hiff.1 h1)).elim
    · exact (h1 (hiff.2 h2)).elim
    · rfl
  · have hy' : Y ∉ restDomains (t := ϱ.formed v.i) v.p.2.choice := by
      intro he
      obtain ⟨hy₁, X, hX⟩ := mem_filter.1 he
      obtain ⟨hx, hXY⟩ := mem_filter.1 hX
      refine hy (mem_filter.2 ⟨hy₁, X, mem_filter.2 ⟨(u.treated X).2 ?_, hXY⟩⟩)
      exact ((v.treated X).1 hx).imp_right fun ⟨σ, hσ, he⟩ ↦ ⟨σ, mem_union_left _ hσ, he⟩
    simp only [OperationTerms.seedRest, hy, hy', false_and, ↓reduceIte]

end IndexedDensity

end CoreLean.WilsonLoop

end
