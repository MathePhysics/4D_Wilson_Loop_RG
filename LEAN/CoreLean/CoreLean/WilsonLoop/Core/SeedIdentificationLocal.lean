module

public import CoreLean.WilsonLoop.Core.SeedIdentificationTerms

/-!
# Local data of the operation at a family of history fields

Core, `def:seed-data`(iv)–(v), `lem:operation-seeds`. We allow separate
measurable sets of fields for different orientations. The subfamily comparison
is pointwise and does not use any relation between the choices of histories.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop.IndexedDensity

open Cubes CubeGrid Label StepFrame
open PolymerGrid (NotSim)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn}
  {P : ROperationParams}

local notation "𝕊" => Density.HistoryIndexing.Seed (IndexedDensity.indexing ϱ)
  Density.OperationMarks.historyMark (ROperationParams.toOperationParams P)

/-- The inputs to an assigned term, before choosing the domain. -/
abbrev SeedCoordinates (ϱ : IndexedDensity C G n hn) (P : ROperationParams) :=
  Σ i, ϱ.Choice P i × (ϱ.density.term i).Field × GField G (C.cellNum n)

/-- A reading of the pair in each admissible family (Core, `lem:operation-seeds`).
The last clause describes the fields on the orientation parts. It only refers to
the domains of the terms, and makes no comparison of their values. -/
structure SeedReadings (A : ϱ.SeedIdentification P.width) (i₀ : ϱ.density.Index)
    {B : Finset (Finset (C.pi n hn).Idx)} (b : ∀ X ∈ B, ϱ.SeedValue X)
    {Ω : 𝕊 → Type} [∀ σ, MeasurableSpace (Ω σ)]
    (d : ∀ σ : 𝕊, Ω σ → ϱ.SeedValue σ.1.component)
    (T : ∀ i (p : ϱ.Choice P i), OperationTerms (ϱ.formed i) P p.2.choice)
    (q : BdArgs N C.size n univ) (D : SeedSystem (C.pi n hn).num Ω) where
  read : ∀ F ∈ D.admissible, ∀ ω, SeedReading A i₀ b d F ω
  parts : ∀ F (hF : F ∈ D.admissible), ∃ (J : Type) (_ : Countable J)
    (S : J → Set (∀ σ : F, Ω σ)), (∀ ω, ∃ j, ω ∈ S j) ∧
    ∀ j, MeasurableSet (S j) ∧ ∃ (i : ϱ.density.Index) (p : ϱ.Choice P i)
      (x : S j → (ϱ.density.term i).Field) (V : S j → GField G (C.cellNum n)),
      Measurable (fun z ↦ ((ϱ.form i).split (x z)).2) ∧ Measurable V ∧
      (∀ ω : S j, let u := read F hF ω
        (⟨u.i, u.p, u.x, u.V⟩ : ϱ.SeedCoordinates P) = ⟨i, p, x ω, V ω⟩) ∧
      ∀ Y ∈ restDomains (t := ϱ.formed i) p.2.choice,
        (T i p).rest.IsSeedRead G Y (fun ω ↦ (ϱ.density.term i).fluct (x ω))
          (fun ω ↦ operationPending (ϱ.formed i) P p.2.choice (x ω) (V ω))
          (fun _ ↦ (q.1.restrict (subset_univ _), q.2))

omit [NeZero N] in
/-- Choosing a history in an exterior section need not be measurable. The
arguments of the assigned terms are measurable as soon as the component
fields and the new field are measurable (Core, `lem:operation-seeds`(v)). -/
theorem measurable_seedArguments {W : Type} [MeasurableSpace W] {i : ϱ.density.Index}
    (hs : (ϱ.form i).StateLocal) (p : ϱ.Choice P i)
    {x : W → (ϱ.density.term i).Field} {V : W → GField G (C.cellNum n)}
    (hx : Measurable fun z ↦ ((ϱ.form i).split (x z)).2) (hV : Measurable V) :
    (Measurable fun z ↦ (ϱ.density.term i).fluct (x z)) ∧
    Measurable fun z ↦ operationPending (ϱ.formed i) P p.2.choice (x z) (V z) := by
  let f := ϱ.form i
  let y := fun z ↦ f.fibrePoint (f.split (x z)).2 1
  have hy : Measurable y := f.measurable_fibrePoint.comp (hx.prodMk measurable_const)
  have he (z : W) : (f.split (x z)).2 = (f.split (y z)).2 := by
    rw [show y z = f.fibrePoint (f.split (x z)).2 1 from rfl, f.split_fibrePoint]
  constructor
  · convert (ϱ.density.term i).measurable_fluct.comp hy using 1
    exact funext fun z ↦ hs.fluct_eq _ _ (he z)
  · convert measurable_operationPending (t := ϱ.formed i) P p.2.choice hy hV using 1
    funext z
    exact Prod.ext (hs.pending_eq _ _ (he z))
      (funext fun X ↦ Prod.ext (congrFun (he z) ⟨X.1, p.2.choice.treated_subset X.2⟩) rfl)

namespace SeedReadings

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L}
  {op : ℕ → ROperationParams} {ν : LumpedNumbers} {γr α κ' : ℝ}
  {D₀ : DensityCouplings N C} {hm : n ≤ Φ.D₀.toSeqDom.k}
  {A : ϱ.SeedIdentification (op n).width} {i₀ : ϱ.density.Index}
  {B : Finset (Finset (C.pi n hn).Idx)} {b : ∀ X ∈ B, ϱ.SeedValue X}
  {Ω : (ϱ.indexing.Seed Density.OperationMarks.historyMark (op n).toOperationParams) → Type}
  [∀ σ, MeasurableSpace (Ω σ)]
  {d : ∀ σ : (ϱ.indexing.Seed Density.OperationMarks.historyMark (op n).toOperationParams),
    Ω σ → ϱ.SeedValue σ.1.component}
  {T : ∀ i (p : ϱ.Choice (op n) i), OperationTerms (ϱ.formed i) (op n) p.2.choice}
  {q : BdArgs N C.size n univ} {D : SeedSystem (C.pi n hn).num Ω}

/-- Subtract the term of the empty family at the fixed base fields. -/
def difference (R : SeedReadings (P := op n) (Ω := Ω) A i₀ b d T q D)
    (F : Finset (ϱ.indexing.Seed Density.OperationMarks.historyMark (op n).toOperationParams))
    (Y : Finset (C.pi n hn).Idx) (ω : ∀ σ : F, Ω σ) : ℂ :=
  if h : F ∈ D.admissible then
    (R.read F h ω).seedAssigned T q Y -
      (R.read ∅ D.empty_mem (fun σ ↦ (notMem_empty _ σ.2).elim)).seedAssigned T q Y
  else 0

/-- **The local data of an operation** (Core, `lem:operation-seeds`(iv)–(v)),
including the equality for deletion of a family in `SeedSystem.IsLocalData.term_union`. -/
theorem isLocalData (R : SeedReadings (P := op n) (Ω := Ω) A i₀ b d T q D)
    (hl : ∀ i p, (T i p).IsLocal Φ hL op ν γr D₀ p.1.extend p.2.treatsSmallOld hm α κ')
    (ha : A.SeedLocality T) (hb : ∀ i p, (T i p).IsSeedBorel)
    (hs : ∀ i, (ϱ.form i).StateLocal)
    (hw : 8 ≤ (op n).width) (hα : 0 ≤ α)
    (hbody : ∀ σ, D.body σ = σ.1.body (op n).width)
    (w : ∀ σ, Ω σ → ℂ) (hmw : ∀ σ, Measurable (w σ))
    (habs : ∀ σ z, D.majorant σ z = ‖w σ z‖₊) :
    D.IsLocalData ((C.pi n hn).seedTermBound (2 * α) κ') (seedFamilyWeight w) R.difference := by
  refine ⟨fun F _ ↦ measurable_seedFamilyWeight hmw F, ?_, seedFamilyWeight_empty w,
    fun _ _ _ hap ↦ seedFamilyWeight_union w hap.disjoint, ?_, ?_, ?_⟩
  · intro F _ ω
    rw [norm_seedFamilyWeight]
    exact le_of_eq (prod_congr rfl fun σ _ ↦ by rw [habs]; rfl)
  · intro F hF Y _
    have hmeas : Measurable fun ω ↦ (R.read F hF ω).seedAssigned T q Y := by
      obtain ⟨J, hJ, S, cover, hS⟩ := R.parts F hF
      let f := fun ω ↦ (R.read F hF ω).seedAssigned T q Y
      have hmj (j : J) : Measurable fun ω : S j ↦ f ω := by
        obtain ⟨_, i, p, x, V, hx, hV, he, hr⟩ := hS j
        let eval : ϱ.SeedCoordinates (op n) → ℂ := fun z ↦
          (T z.1 z.2.1).seedRest Y ((ϱ.density.term z.1).fluct z.2.2.1)
            (operationPending (ϱ.formed z.1) (op n) z.2.1.2.choice z.2.2.1 z.2.2.2) q
        have he' : (fun ω : S j ↦ f ω) = fun ω : S j ↦ eval ⟨i, p, x ω, V ω⟩ :=
          funext fun ω ↦ by
            have heω := congrArg eval (he ω)
            dsimp only [eval] at heω
            exact heω
        rw [he']
        obtain ⟨hfl, hpend⟩ := measurable_seedArguments (hs i) p hx hV
        exact (hb i p).measurable_seedRest Y hfl hpend q (hr Y)
      intro U hU
      change MeasurableSet (f ⁻¹' U)
      have he : f ⁻¹' U = ⋃ j, Subtype.val '' ((fun ω : S j ↦ f ω) ⁻¹' U) := by
        ext ω
        constructor
        · intro h
          obtain ⟨j, hj⟩ := cover ω
          exact Set.mem_iUnion.2 ⟨j, ⟨ω, hj⟩, h, rfl⟩
        · intro h
          obtain ⟨j, z, hz, rfl⟩ := Set.mem_iUnion.1 h
          exact hz
      rw [he]
      exact MeasurableSet.iUnion fun j ↦ (hS j).1.subtype_image (hmj j hU)
    unfold difference
    simp only [dite_eq_left hF]
    exact hmeas.sub measurable_const
  · intro F hF Y _ ω
    let u := R.read F hF ω
    let v := R.read ∅ D.empty_mem (fun σ ↦ (notMem_empty _ σ.2).elim)
    rw [difference, dite_eq_left hF]
    unfold SeedReading.seedAssigned
    exact (hl u.i u.p).norm_seedRest_sub (hl v.i v.p) hα _ _ _ _ q
  · intro F E hFE hap Y _ hfar ω
    have hF := ((D.union_mem_iff F E hap).1 hFE).1
    rw [difference, dite_eq_left hFE, difference, dite_eq_left hF]
    apply congrArg (· - _)
    apply SeedReading.seedRest_eq_of_far hl ha hw
    intro σ hσ
    rw [← hbody]
    exact hfar σ hσ

/-- Outside the bodies the comparison is with the empty family. Summing the
differences therefore recovers the full sum (Core, `lem:operation-seeds`(v)). -/
theorem sum_seedAssigned (R : SeedReadings (P := op n) (Ω := Ω) A i₀ b d T q D)
    (hl : ∀ i p, (T i p).IsLocal Φ hL op ν γr D₀ p.1.extend p.2.treatsSmallOld hm α κ')
    (ha : A.SeedLocality T) (hw : 8 ≤ (op n).width)
    (ht : ∀ F, D.terms F = (Cubes.domains (C.pi n hn).num).filter
      fun Y ↦ ∃ σ ∈ F, NotSim Y (σ.1.body (op n).width))
    (F) (hF : F ∈ D.admissible) (ω : ∀ σ : F, Ω σ) :
    let v := R.read ∅ D.empty_mem (fun σ ↦ (notMem_empty _ σ.2).elim)
    (∑ Y ∈ Cubes.domains (C.pi n hn).num, (R.read F hF ω).seedAssigned T q Y) =
      (∑ Y ∈ Cubes.domains (C.pi n hn).num, v.seedAssigned T q Y) +
      ∑ Y ∈ D.terms F, R.difference F Y ω := by
  intro v
  have far {Y : Finset (C.pi n hn).Idx} (h : ∀ σ ∈ F, ¬NotSim Y (σ.1.body (op n).width)) :
      (R.read F hF ω).seedAssigned T q Y = v.seedAssigned T q Y := by
    have aux (hU : ∅ ∪ F ∈ D.admissible) (z : ∀ σ : ↥(∅ ∪ F), Ω σ) :
        (R.read (∅ ∪ F) hU z).seedAssigned T q Y = v.seedAssigned T q Y := by
      have hz : restrict₂ (π := Ω) (subset_union_left (s₁ := ∅) (s₂ := F)) z =
          (fun σ ↦ (notMem_empty _ σ.2).elim) := by
        funext σ
        exact (notMem_empty _ σ.2).elim
      have hcomp := SeedReading.seedRest_eq_of_far hl ha hw (R.read _ hU z)
        (R.read ∅ D.empty_mem _) q h
      rw [hz] at hcomp
      exact hcomp
    rw [empty_union] at aux
    exact aux hF ω
  have he : ∑ Y ∈ D.terms F, R.difference F Y ω =
      ∑ Y ∈ Cubes.domains (C.pi n hn).num, R.difference F Y ω := by
    rw [ht]
    refine sum_filter_of_ne fun Y _ hY ↦ ?_
    by_contra! hh
    rw [difference, dite_eq_left hF] at hY
    exact hY (sub_eq_zero.2 (far hh))
  rw [he]
  simp only [difference, dite_eq_left hF, sum_sub_distrib, add_sub_cancel, v]

end SeedReadings

end CoreLean.WilsonLoop.IndexedDensity

end
