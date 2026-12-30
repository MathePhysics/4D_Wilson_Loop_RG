module

public import CoreLean.WilsonLoop.Core.DensitySeedFamilies
public import CoreLean.WilsonLoop.Core.LocalTermsTheorem
public import CoreLean.WilsonLoop.Core.OperationRelicSupport
public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts
public import CoreLean.WilsonLoop.Core.SeedExponentiation
public import CoreLean.WilsonLoop.Core.StepInnerOuter

/-!
# The assigned terms of an operation at a seed family

Core (`BALABAN_CORE.tex`), `lem:operation-seeds`(v), `cor:assigned-terms`(ii), (iii).
The exterior of the deleted seeds is a common set for the comparison of the terms.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label
open PolymerGrid (NotSim)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {n : ℕ} {hn : n ≤ C.k} {A : Type}

/-- The cubes of `𝗋_n` outside the components of `E` enlarged by the width `w` in
`lem:operation-seeds`(v). -/
def seedExterior (w : ℕ) (E : Finset (C.HistorySeed n hn A)) : Finset (C.r n hn).Idx :=
  univ.filter fun Q ↦ ∀ σ ∈ E, Q ∉ enlargeIter w σ.cubes

namespace StepFrame.OperationTerms

variable {t t' : FormedTerm C G n} {ρ : t.1.label.RChoice} {ρ' : t'.1.label.RChoice}
  {Φ : StepFrame C G} {hL : 28 ≤ C.L} {op : ℕ → ROperationParams} {ν : LumpedNumbers}
  {γr α κ' : ℝ} {D₀ : DensityCouplings N C} {r : Finset (C.pi n hn).Idx → SignedPerm (Fin 4)}
  {h𝒳 : t.1.label.AreSmallOld (op n).toOperationParams ρ.treated}
  {hm : n ≤ Φ.D₀.toSeqDom.k} {𝒯 : OperationTerms t (op n) ρ}
  {Y : Finset (C.pi n hn).Idx}

/-- The function `𝖥°(Y)` of `cor:assigned-terms`, extended by zero outside its domains. -/
def seedRest {P : ROperationParams} (T : OperationTerms t P ρ)
    (Y : Finset (C.pi n hn).Idx) (F : ScaleForms N C.size) (p : OperationPending t P ρ)
    (q : BdArgs N C.size n univ) : ℂ :=
  let u := q.1.restrict (subset_univ (T.rest.support Y))
  if Y ∈ restDomains ρ ∧ (u, q.2) ∈ T.rest.domain Y F p then T.rest Y u F p q.2.1 q.2.2 else 0

/-- **The set read by an assigned term misses the deleted components with room for
locality** (Core, `lem:operation-seeds`(v)). The width bound is `IsCreditSystem.width_ge`. -/
theorem IsLocal.restSupport_subset_seedExterior
    (h : 𝒯.IsLocal Φ hL op ν γr D₀ r h𝒳 hm α κ') (hw : 8 ≤ (op n).width)
    {E : Finset (C.HistorySeed n hn A)}
    (hE : ∀ σ ∈ E, t.1.label.IsSmallOld (op n).toOperationParams σ.component)
    (hY : Y ∈ restDomains ρ) (hfar : ∀ σ ∈ E, ¬NotSim Y (σ.body (op n).width)) :
    𝒯.rest.support Y ⊆ (C.r n hn).unionSites (seedExterior (op n).width E) := by
  let g := C.r n hn
  let π := C.pi n hn
  let w := (op n).width
  let ℓ := t.1.label
  have hw' : 8 ≤ w := hw
  have hs : 0 < g.side := g.side_pos
  have hπ : π.side ≤ g.side := Nat.le_of_dvd hs (C.pi_side_dvd_r hn)
  have hs1 : C.M * C.L ^ n ≤ g.side := ℓ.pi_side_le le_rfl
  have hs2 : C.M * C.R n * C.L ^ n ≤ g.side := ℓ.r_side_le le_rfl
  have hsum : (w + 9) * g.side ≤ (2 * w + 2) * g.side := Nat.mul_le_mul_right _ (by omega)
  rw [add_mul w] at hsum
  have hb := h.rest_isBounded.toIsBoundaryShape
  have hk : 𝒯.rest.range ≤ C.R n / 8 + 4 := hb.range_le
  rw [hb.support_eq Y hY, h.rest_width]
  intro x hx
  refine mem_unionSites.2 (mem_filter.2 ⟨mem_univ _, fun σ hσ hnear ↦ ?_⟩)
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 hnear
  obtain ⟨u, hu, hxu⟩ := g.exists_cubeOf_eq_dinf_le hcx.symm
  have huX : u ∈ π.unionSites σ.component := by
    rw [CubeSystem.HistorySeed.component, unionSites_refine (C.pi_side_dvd_r hn)]
    exact mem_unionSites.2 (hu ▸ hc)
  have hX := hE σ hσ
  have hmem : ∀ z ∈ ℓ.Z n, dinf x z ≤ 9 * g.side → z ∈ π.unionSites σ.component := by
    intro z hz hxz
    refine hX.mem_of_dinf_le huX hz ((dinf_triangle u x z).trans ?_)
    rw [dinf_comm u x]
    exact (add_le_add hxu hxz).trans hsum
  have haway : ∀ a ∈ π.unionSites (enlargeIter 3 Y), ∀ z ∈ π.unionSites σ.component,
      dinf a z ≤ (w + 5) * g.side → False := by
    intro a ha z hz haz
    obtain ⟨b, hbY, hba⟩ := mem_enlargeIter.1 (mem_unionSites.1 ha)
    obtain ⟨y, hy, hay⟩ := π.exists_cubeOf_eq_dinf_le hba.symm
    have hyz : dinf z y ≤ (2 * w + 2) * g.side := by
      rw [dinf_comm z y]
      rw [dinf_comm a y] at hay
      rw [add_mul w] at haz
      exact (dinf_triangle y a z).trans (by omega)
    have hzc : g.cubeOf z ∈ σ.cubes := by
      rw [CubeSystem.HistorySeed.component, unionSites_refine (C.pi_side_dvd_r hn)] at hz
      exact mem_unionSites.1 hz
    have hyy : π.cubeOf y ∈ Y := hy ▸ hbY
    refine disjoint_left.1 (CubeSystem.HistorySeed.disjoint_cover_of_not_notSim (hfar σ hσ))
      (mem_cover.2 ⟨_, hyy, parent_cubeOf (C.pi_side_dvd_r hn) y⟩) ?_
    exact mem_enlargeIter.2 ⟨_, hzc, near_of_dinf_le hyz⟩
  change x ∈ ℓ.boundarySupport n hn 3 𝒯.rest.range Y ∪
    (nearTreated ρ Y).biUnion (fun X ↦ ℓ.bodyDomain X 3) at hx
  rcases mem_union.1 hx with hx | hx
  · rcases ℓ.mem_boundarySupport.1 hx with h1 | h1 | ⟨q, hq, h1⟩
    · exact haway x h1 u huX (hxu.trans (Nat.mul_le_mul_right _ (by omega)))
    · obtain ⟨a, ha, hxa⟩ := (ℓ.exists_dinf_le_of_mem_largeLayers h1).1
      have h5 : 𝒯.rest.range * (C.M * C.L ^ n) ≤ 5 * g.side := by
        calc
          _ ≤ (C.R n + 4) * (C.M * C.L ^ n) := Nat.mul_le_mul_right _ (by omega)
          _ = C.M * C.R n * C.L ^ n + 4 * (C.M * C.L ^ n) := by ring
          _ ≤ _ := by omega
      refine haway a ha u huX ((dinf_triangle a x u).trans ?_)
      rw [dinf_comm a x, add_mul w]
      change dinf x u ≤ w * g.side at hxu
      omega
    · obtain ⟨hq1, hq2, hq3⟩ := ℓ.mem_nearRelics.1 hq
      have hqZ := (ℓ.relic_subset_Z hq1).trans (ℓ.Z_mono hq2)
      have h9 : ∀ b ∈ π.unionSites (enlargeIter (3 + 3) (C.relicCubes n hn q)),
          ∃ z ∈ q.2, dinf b z ≤ 9 * g.side := by
        intro b hb'
        obtain ⟨-, ⟨z, hz, hbz, -⟩, -⟩ := ℓ.exists_dinf_le_of_mem_relicLayers
          (w := 3) le_rfl hq1 hq2 hb'
        have hqle : C.M * C.R q.1 * C.L ^ q.1 ≤ g.side := ℓ.r_side_le hq2
        exact ⟨z, hz, by omega⟩
      obtain ⟨z, hz, hxz⟩ := h9 x h1
      have hzX := hmem z (hqZ hz) hxz
      unfold DistGE at hq3
      push Not at hq3
      obtain ⟨a, ha, b, hb', hab⟩ := hq3
      obtain ⟨z', hz', hbz'⟩ := h9 b (mem_unionSites.2
        (subset_enlargeIter _ _ (mem_meeting_iff_exists_cubeOf_eq.2 ⟨b, hb', rfl⟩)))
      have hz'X := (compAt_eq_iff hX.mem_largeComponents).1
        ((compAt_eq_of_isDinfPreconnected (ℓ.relic_box q hq1).isDinfPreconnected hqZ hz hz').trans
          ((compAt_eq_iff hX.mem_largeComponents).2 hzX))
      refine haway a ha z' hz'X ((dinf_triangle a b z').trans ?_)
      exact le_trans (by omega : dinf a b + dinf b z' ≤ 10 * g.side)
        (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨X, hX', hxX⟩ := mem_biUnion.1 hx
    obtain ⟨hXt, hYX⟩ := mem_filter.1 hX'
    obtain ⟨z, hz, hxz⟩ := exists_dinf_le_of_mem_enlargeSites (bodyDomain_subset_componentNbhd
      (by norm_num : 3 ≤ 3) hxX)
    have hzX := hmem z (unionSites_subset_Z_of_mem_largeComponents (ρ.treated_subset hXt) hz)
      (hxz.trans (Nat.mul_le_mul_right _ (by norm_num)))
    have heq := eq_of_mem_unionSites_of_mem_largeComponents (ρ.treated_subset hXt)
      hX.mem_largeComponents hz hzX
    rw [heq] at hYX
    obtain ⟨a, ha, haX⟩ := not_disjoint_iff.1 hYX
    obtain ⟨b, hb', hab⟩ := exists_dinf_le_of_mem_enlargeSites haX
    exact haway a (unionSites_mono (subset_enlargeIter _ _) ha) b hb'
      (hab.trans (Nat.mul_le_mul_right _ (by omega)))

theorem IsLocal.norm_seedRest (h : 𝒯.IsLocal Φ hL op ν γr D₀ r h𝒳 hm α κ')
    (hα : 0 ≤ α) (F : ScaleForms N C.size) (p : OperationPending t (op n) ρ)
    (q : BdArgs N C.size n univ) :
    ‖𝒯.seedRest Y F p q‖ ≤ (C.pi n hn).seedTermBound α κ' Y := by
  simp only [seedRest, seedTermBound]
  split_ifs with hy
  · rw [← neg_mul]
    exact h.rest_isBounded.norm_le Y hy.1 F p _ hy.2
  · rw [norm_zero]
    positivity

/-- **The bound on the difference `f_F(Y)`** (Core, `lem:operation-seeds`(v)). -/
theorem IsLocal.norm_seedRest_sub (h : 𝒯.IsLocal Φ hL op ν γr D₀ r h𝒳 hm α κ')
    {r' : Finset (C.pi n hn).Idx → SignedPerm (Fin 4)}
    {h𝒳' : t'.1.label.AreSmallOld (op n).toOperationParams ρ'.treated}
    {T' : OperationTerms t' (op n) ρ'} (h' : T'.IsLocal Φ hL op ν γr D₀ r' h𝒳' hm α κ')
    (hα : 0 ≤ α) (F F' : ScaleForms N C.size) (p : OperationPending t (op n) ρ)
    (p' : OperationPending t' (op n) ρ') (q : BdArgs N C.size n univ) :
    ‖𝒯.seedRest Y F p q - T'.seedRest Y F' p' q‖ ≤ (C.pi n hn).seedTermBound (2 * α) κ' Y := by
  refine (norm_sub_le _ _).trans ((add_le_add (h.norm_seedRest hα F p q)
    (h'.norm_seedRest hα F' p' q)).trans_eq ?_)
  unfold seedTermBound
  ring

/-- The comparison of assigned terms away from the deleted seeds at corresponding
fields, for any common fluctuation field and pair (Core, `lem:operation-seeds`(v)).
Taking the retained family empty compares with the base term. -/
theorem IsLocal.seedRest_eq (h : 𝒯.IsLocal Φ hL op ν γr D₀ r h𝒳 hm α κ')
    (hw : 8 ≤ (op n).width) {E : Finset (C.HistorySeed n hn A)}
    (hE : ∀ σ ∈ E, t.1.label.IsSmallOld (op n).toOperationParams σ.component)
    {T' : OperationTerms t' (op n) ρ'} (hsub : ρ'.treated ⊆ ρ.treated)
    (hag : 𝒯.AgreeIn T' (seedExterior (op n).width E)) :
    let K := (C.r n hn).unionSites (seedExterior (op n).width E)
    ∃ s : ∀ X ∈ t.1.label.largeComponents, (C.pi n hn).unionSites X ⊆ K → t.2.SameOn t'.2 X,
      ∀ x ∈ t.1.history, ∀ x' ∈ t'.1.history, ∀ V V' : GField G (C.cellNum n),
        (∀ X hX hXK, (t'.2.split x').2 ⟨X, (s X hX hXK).mem'⟩ =
          (s X hX hXK).equiv ((t.2.split x).2 ⟨X, hX⟩)) →
        (∀ X ∈ ρ.treated, (C.pi n hn).unionSites X ⊆ K → ∀ b ∈ ρ.fieldBonds (op n) X,
          V b.1 b.2 = V' b.1 b.2) →
        ∀ Y : Finset (C.pi n hn).Idx, (∀ σ ∈ E, ¬NotSim Y (σ.body (op n).width)) →
        ∀ F q, 𝒯.seedRest Y F (operationPending t (op n) ρ x V) q =
          T'.seedRest Y F (operationPending t' (op n) ρ' x' V') q := by
  intro K
  obtain ⟨s, hs⟩ := hag
  refine ⟨s, fun x hx x' hx' V V' hxV hV Y hfar F q ↦ ?_⟩
  by_cases hY : Y ∈ restDomains ρ
  · obtain ⟨hY', he, hfun⟩ := (hs x hx x' hx' V V' hxV hV).1 Y hY
      (h.restSupport_subset_seedExterior hw hE hY hfar)
    obtain ⟨hiff, heq⟩ := hfun F (q.1.restrict (subset_univ _)) q.2.1 q.2.2
    simp only [PairOn.restrict_restrict] at hiff heq
    simp only [seedRest, hY, hY', true_and]
    split_ifs with h1 h2 h2
    · exact heq h1
    · exact (h2 (hiff.1 h1)).elim
    · exact (h1 (hiff.2 h2)).elim
    · rfl
  · have hY' : Y ∉ restDomains ρ' := by
      intro hy
      obtain ⟨hy1, X, hX⟩ := mem_filter.1 hy
      obtain ⟨hX', hXY⟩ := mem_filter.1 hX
      exact hY (mem_filter.2 ⟨hy1, X, mem_filter.2 ⟨hsub hX', hXY⟩⟩)
    simp only [seedRest, hY, hY', false_and, ↓reduceIte]


/-- The difference `f_F(Y, ω)` of `lem:operation-seeds` at the fields of the family and
the fixed exterior fields. Here `W` is the space of the family. -/
def seedDifference {P : ROperationParams} {W : Type*}
    (T : OperationTerms t P ρ) (T' : OperationTerms t' P ρ')
    (x : W → t.1.Field) (V : W → GField G (C.cellNum n)) (x' : t'.1.Field)
    (V' : GField G (C.cellNum n)) (F : W → ScaleForms N C.size) (q : BdArgs N C.size n univ)
    (Y : Finset (C.pi n hn).Idx) (ω : W) : ℂ :=
  T.seedRest Y (F ω) (operationPending t P ρ (x ω) (V ω)) q -
    T'.seedRest Y (F ω) (operationPending t' P ρ' x' V') q

/-- The connected domains of the nonzero functions which touch a seed body in
`lem:operation-seeds`(v). -/
def seedTerms {W : Type*} (w : ℕ) (E : Finset (C.HistorySeed n hn A))
    (f : Finset (C.pi n hn).Idx → W → ℂ) : Finset (Finset (C.pi n hn).Idx) :=
  (Cubes.domains (C.pi n hn).num).filter fun Y ↦
    (∃ σ ∈ E, NotSim Y (σ.body w)) ∧ ∃ ω, f Y ω ≠ 0

/-- **The sum of the assigned terms is the base sum plus the sum of the differences**
(Core, `lem:operation-seeds`(v)). The fields at the point `ω` correspond by the
equivalences furnished by the comparison on the exterior. -/
theorem IsLocal.sum_seedDifference (h : 𝒯.IsLocal Φ hL op ν γr D₀ r h𝒳 hm α κ')
    (hw : 8 ≤ (op n).width) {E : Finset (C.HistorySeed n hn A)}
    (hE : ∀ σ ∈ E, t.1.label.IsSmallOld (op n).toOperationParams σ.component)
    {T' : OperationTerms t' (op n) ρ'} (hsub : ρ'.treated ⊆ ρ.treated)
    (hag : 𝒯.AgreeIn T' (seedExterior (op n).width E))
    {W : Type*} (x : W → t.1.Field) (V : W → GField G (C.cellNum n)) (x' : t'.1.Field)
    (V' : GField G (C.cellNum n)) (F : W → ScaleForms N C.size) (q : BdArgs N C.size n univ)
    (ω : W) (hx : x ω ∈ t.1.history) (hx' : x' ∈ t'.1.history) :
    let s := (h.seedRest_eq hw hE hsub hag).choose
    let K := (C.r n hn).unionSites (seedExterior (op n).width E)
    (∀ X hX hXK, (t'.2.split x').2 ⟨X, (s X hX hXK).mem'⟩ =
      (s X hX hXK).equiv ((t.2.split (x ω)).2 ⟨X, hX⟩)) →
    (∀ X ∈ ρ.treated, (C.pi n hn).unionSites X ⊆ K → ∀ b ∈ ρ.fieldBonds (op n) X,
      V ω b.1 b.2 = V' b.1 b.2) →
    let f := 𝒯.seedDifference T' x V x' V' F q
    ∑ Y ∈ restDomains ρ, 𝒯.seedRest Y (F ω) (operationPending t (op n) ρ (x ω) (V ω)) q =
      (∑ Y ∈ restDomains ρ', T'.seedRest Y (F ω) (operationPending t' (op n) ρ' x' V') q) +
        ∑ Y ∈ seedTerms (op n).width E f, f Y ω := by
  intro s K hfields hV f
  have hf : ∑ Y ∈ seedTerms (op n).width E f, f Y ω =
      ∑ Y ∈ Cubes.domains (C.pi n hn).num, f Y ω := by
    refine sum_filter_of_ne fun Y _ hY ↦ ⟨?_, ω, hY⟩
    by_contra hfar
    push Not at hfar
    exact hY (sub_eq_zero.2 ((h.seedRest_eq hw hE hsub hag).choose_spec
      (x ω) hx x' hx' (V ω) V' hfields hV Y hfar (F ω) q))
  have hsum {u : FormedTerm C G n} {π : u.1.label.RChoice} (T : OperationTerms u (op n) π)
      (p : OperationPending u (op n) π) :
      ∑ Y ∈ restDomains π, T.seedRest Y (F ω) p q =
        ∑ Y ∈ Cubes.domains (C.pi n hn).num, T.seedRest Y (F ω) p q := by
    refine sum_filter_of_ne fun Y hY hne ↦ ?_
    by_contra he
    have hz : Y ∉ restDomains π := fun hmem ↦ he (mem_filter.1 hmem).2
    exact hne (by simp [seedRest, hz])
  rw [hf, hsum 𝒯, hsum T']
  unfold f seedDifference
  rw [sum_sub_distrib, add_sub_cancel]

/-- The lumped term of a component of the first class reads the pair inside its seed
body (Core, `lem:operation-seeds`(iv)). -/
theorem IsLocal.lumpedSupport_subset_seedBody (h : 𝒯.IsLocal Φ hL op ν γr D₀ r h𝒳 hm α κ')
    {σ : C.HistorySeed n hn A} (hX : σ.component ∈ ρ.treated) (hf : σ.component ∈ ρ.first) :
    let B := 𝒯.lumped ⟨σ.component, hX⟩
    B.term.support {B.cube} ⊆ (C.pi n hn).unionSites (σ.body (op n).width) := by
  intro B
  have hs := (h.lumped_shape ⟨σ.component, hX⟩).support_eq _ (Set.mem_singleton _)
  simp only [lumpedGeometry, hf, ↓reduceIte] at hs
  unfold B
  rw [hs]
  refine (bodyDomain_subset_componentNbhd (by norm_num : 3 ≤ 3)).trans ?_
  rw [componentNbhd, CubeSystem.HistorySeed.component, CubeSystem.HistorySeed.body,
    unionSites_refine (C.pi_side_dvd_r hn), unionSites_refine (C.pi_side_dvd_r hn),
    enlargeSites_unionSites]
  have hw : 3 ≤ (op n).width := (op n).three_le_width
  exact unionSites_mono (enlargeIter_mono_left (by omega) _)
end StepFrame.OperationTerms

namespace IndexedDensity

variable {ϱ : IndexedDensity C G n hn} {P : ROperationParams}
  {i₀ i : ϱ.density.Index} {F : Finset (C.HistorySeed n hn Density.HistoryMark)}

omit [NeZero N] in
/-- Adding the seeds preserves the components on which the operation may act in the
base term (Core, `lem:operation-seeds`, the choice of the second class). -/
theorem oldComponents_subset_seedTerm (hL : ϱ.indexing.LabelsLocal P.width)
    (hi : ϱ.indexing.IsSeedTerm P.toOperationParams
      (CubeSystem.HistorySeed.oldSeeds Density.OperationMarks.historyMark P.toOperationParams) i₀ F i) :
    ϱ.oldComponents P i₀ ⊆ ϱ.oldComponents P i := by
  intro X hX
  have hs := mem_smallOldComponents.1 (mem_filter.1 hX).1
  obtain ⟨K, hK, hag⟩ := hi.exists_agreeOn_base
  have hk := hK X hs.mem_largeComponents
  have hc := (cover_subset_iff_unionSites (C.pi_side_dvd_r hn)).2 hk
  have hw : 3 ≤ P.width := P.three_le_width
  have hl := (hL K i₀ i hag.symm).mono
    (unionSites_mono ((enlargeIter_mono hc 1).trans (enlargeIter_mono_left
      (by omega : 1 ≤ P.width - 1) _)))
  have hs' : (ϱ.density.term i).label.IsSmallOld P.toOperationParams X := by
    refine hs.of_agreeIn hl fun X' hX' hne ↦ disjoint_left.2 fun Q hQ hQ' ↦ ?_
    obtain ⟨R, hR, hRQ⟩ := mem_enlargeIter.1 hQ'
    obtain ⟨c, hc', rfl⟩ := mem_cover.1 hR
    rcases (hi.mem_largeCubes_iff hL c).1 (subset_of_mem_touchComponents hX' hc') with
        h0 | ⟨σ, hσ, hcs⟩
    · have hne' : touchComponent ((ϱ.density.term i₀).label.largeCubes n hn) c ≠ X := by
        intro he
        have hx : c ∈ X := he ▸ self_mem_touchComponent h0
        exact disjoint_left.1 (disjoint_of_mem_touchComponents hX'
          (hl.mem_largeComponents hs.mem_largeComponents) hne) hc' hx
      exact disjoint_left.1 (hs.free _ (mem_touchComponents.2 ⟨c, h0, rfl⟩) hne') hQ
        (mem_enlargeIter.2 ⟨_, mem_cover.2 ⟨c, self_mem_touchComponent h0, rfl⟩, hRQ⟩)
    · have hd : Disjoint (enlargeIter (2 * P.width + 2) σ.cubes)
          (enlargeIter P.width (cover (C.pi n hn) (C.r n hn) X)) := by
        refine disjoint_left.2 fun b hb hb' ↦ ?_
        obtain ⟨a, ha, hab⟩ := mem_enlargeIter.1 hb'
        obtain ⟨d, hd, rfl⟩ := mem_cover.1 ha
        exact hi.notMem_of_near hσ (subset_of_mem_touchComponents hs.mem_largeComponents hd) hab hb
      have hd' := disjoint_enlargeIter_comm.1 hd
      rw [enlargeIter_enlargeIter, add_comm, ← enlargeIter_enlargeIter,
        ← disjoint_enlargeIter_comm] at hd'
      exact disjoint_left.1 hd' (mem_enlargeIter.2 ⟨_, hcs, hRQ⟩) hQ
  exact (mem_markedOldComponents_congr (m := Density.OperationMarks.historyMark) hs hs'
    (hag.symm.mono (hk.trans (unionSites_mono (subset_enlargeIter _ _))))).1 hX

/-- The choice in `t_F` of `lem:operation-seeds`. The first class consists of the components
of `F` and the second class is the prescribed set of components of the base term. -/
def seedChoice (hL : ϱ.indexing.LabelsLocal P.width)
    (hi : ϱ.indexing.IsSeedTerm P.toOperationParams
      (CubeSystem.HistorySeed.oldSeeds Density.OperationMarks.historyMark P.toOperationParams) i₀ F i)
    {B : Finset (Finset (C.pi n hn).Idx)} (hB : B ⊆ ϱ.oldComponents P i₀)
    (r : Finset (C.pi n hn).Idx → SignedPerm (Fin 4)) : ϱ.Choice P i := by
  let U := F.image CubeSystem.HistorySeed.component
  have hU : U ⊆ ϱ.oldComponents P i := by
    intro X hX
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hX
    exact (Density.HistoryIndexing.isSeedTerm_oldSeeds_iff.1 hi).2 σ hσ
  have hS := union_subset (hB.trans (oldComponents_subset_seedTerm hL hi)) hU
  have h𝒳 : (ϱ.density.term i).label.AreSmallOld P.toOperationParams (B ∪ U) :=
    fun _ hX ↦ mem_smallOldComponents.1 (mem_filter.1 (hS hX)).1
  exact ⟨fun X ↦ r X.1, RChoice.ofSmallOld P.toOperationParams _ _ U h𝒳 hS subset_union_right,
    h𝒳, rfl⟩

end IndexedDensity


namespace StepFrame.Run

variable {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L}
  {ν : LumpedNumbers} {K : StepConsts G} {hk : n < C.k} {𝓡 : Φ.Run op hL ν K n hk.le}
  {ϱ : IndexedDensity C G (n + 1) hk} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k}
  {E₁ β' CM e α κ' : ℝ}

/-- **The terms agree on the exterior of the deleted seeds** (Core, `lem:operation-seeds`
(iv), (v)). The treated components and the first class lose precisely the deleted seeds,
and the orientations of the retained components stay fixed. -/
theorem HasLocalTerms.agreeIn_seedExterior (H : 𝓡.HasLocalTerms heM₁ E₁ β' CM e α κ' ϱ)
    {i₀ i i' : ϱ.density.Index} {F E : Finset (C.HistorySeed (n + 1) hk Density.HistoryMark)}
    (hi : ϱ.indexing.IsSeedTerm (op (n + 1)).toOperationParams
      (CubeSystem.HistorySeed.oldSeeds Density.OperationMarks.historyMark (op (n + 1)).toOperationParams) i₀ (F ∪ E) i)
    (hi' : ϱ.indexing.IsSeedTerm (op (n + 1)).toOperationParams
      (CubeSystem.HistorySeed.oldSeeds Density.OperationMarks.historyMark (op (n + 1)).toOperationParams) i₀ F i')
    (hnext : 𝓡.IsNext hk ϱ)
    {B : Finset (Finset (C.pi (n + 1) hk).Idx)} (hB : B ⊆ ϱ.oldComponents (op (n + 1)) i₀)
    (r : Finset (C.pi (n + 1) hk).Idx → SignedPerm (Fin 4)) :
    let hL' := hnext.isConstructed.isLocal.2.1.labelsLocal
    let p := IndexedDensity.seedChoice hL' hi hB r
    let p' := IndexedDensity.seedChoice hL' hi' hB r
    (H.choose_spec.choose i p).AgreeIn (H.choose_spec.choose i' p')
      (seedExterior (op (n + 1)).width E) := by
  intro hL' p p'
  have ht : p.2.choice.treated = p'.2.choice.treated ∪ E.image CubeSystem.HistorySeed.component := by
    change B ∪ (F ∪ E).image CubeSystem.HistorySeed.component =
      (B ∪ F.image CubeSystem.HistorySeed.component) ∪ _
    rw [image_union, union_assoc]
  have hf : p.2.choice.first = p'.2.choice.first ∪ E.image CubeSystem.HistorySeed.component :=
    image_union (f := CubeSystem.HistorySeed.component) F E
  have hr : ∀ X ∈ p'.2.choice.treated, p.1.extend X = p'.1.extend X := by
    intro X hX
    have hX' : X ∈ p.2.choice.treated := ht.symm ▸ mem_union_left _ hX
    rw [Orientations.extend_of_mem _ (p.2.treated_subset hX'),
      Orientations.extend_of_mem _ (p'.2.treated_subset hX)]
    rfl
  let w := (op (n + 1)).width
  have hd : ∀ σ ∈ E, Disjoint (enlargeIter w (seedExterior w E)) σ.cubes := by
    intro σ hσ
    refine disjoint_left.2 fun Q hQ hQσ ↦ ?_
    obtain ⟨b, hb, hbQ⟩ := mem_enlargeIter.1 hQ
    exact (mem_filter.1 hb).2 σ hσ (mem_enlargeIter.2 ⟨Q, hQσ, hbQ.symm⟩)
  refine H.choose_spec.choose_spec.2.1 i p i' p' _ (hi.agreeOn_of_disjoint hi' hd) ?_
  intro X hX
  have hx : X ∉ E.image CubeSystem.HistorySeed.component := by
    intro hx
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hx
    obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents
      (hi.isSmallOld σ (mem_union_right _ hσ)).mem_largeComponents
    have h1 := hX (mem_unionSites.2 (by rwa [cubeOf_centre]) :
      (C.pi (n + 1) hk).centre c ∈ (C.pi (n + 1) hk).unionSites σ.component)
    have h2 := CubeSystem.HistorySeed.mem_component.1 hc
    rw [← cubeOf_centre (g := C.pi (n + 1) hk) c, parent_cubeOf (C.pi_side_dvd_r hk)] at h2
    exact disjoint_left.1 (hd σ hσ) (mem_unionSites.1 h1) h2
  rw [ht, hf, mem_union, mem_union, or_iff_left hx, or_iff_left hx]
  exact ⟨Iff.rfl, Iff.rfl, hr X⟩

end StepFrame.Run

end CoreLean.WilsonLoop

end
