module

public import CoreLean.WilsonLoop.Core.LabelAgreeFrom
public import CoreLean.WilsonLoop.Core.StepTrivialOn

/-!
# Labels and indices which agree above a scale depending on the site

Let `b` give a scale `b(x)` for every site `x`, the *birth scale* of the large fields at `x`.  Two
labels of the same order *agree above `b`* (`Label.AgreeAbove`) if at every site `x` they have the
same sets `Ω_j`, `Λ_j`, `S_j` at the scales `j ≥ b(x)`; a label is *trivial below `b`*
(`Label.IsTrivialBelowAt`) if it has no large fields at `x` at the scales `j < b(x)`.  The marks of
the indices are compared in the same way (`CubeSystem.MarksAgreeAbove`,
`CubeSystem.IsTrivialBelowAt`).  At a constant `b` these are the notions of
`Core/LabelAgreeFrom.lean`.

For the label version of [WL] `lem:matched-decomposition`, we replay a term on which an
operation of the old order `1` has acted. The twin omits these operations. The large
fields of a component on which one has acted are born later in the twin, so that the birth scale
depends on the site.  The relation therefore leaves out what such an operation adds, for a set `O`
of orders of operations:

* the relic regions of the orders in `O`;
* the parts of the marks which the operations of the orders in `O` have written
  (`Density.OperationMarks.IsPlainPart`);
* the sets `Ω_j` at the sites of a set `E j` of *exceptions*: a treatment of the second class at the
  order `j` adds the treated components to `Ω_j` and keeps their large fields (Core
  `Continuum Limit Drafts/BALABAN_CORE.tex`, the new label after `lem:r-integrals`).

**The step** keeps the relation (`Label.AgreeAbove.step`, `CubeSystem.MarksAgreeAbove.stepIndex`) if
the second label makes the step of the first one, made trivial in a union `K` of cubes of `𝗋_{n+1}`
which contains the sites whose large fields are not yet born and has no large field of the first
label about its boundary (`Label.IsUnbornRegion`).  It can do so
(`Label.AgreeAbove.exists_isTrivializedOn`): it has fewer large fields than the first label.

## Main definitions

* `Label.AgreeAbove b O E ℓ ℓ'`, `Label.IsTrivialBelowAt b ℓ`.
* `CubeSystem.MarksAgreeAbove b O m 𝔥 𝔥'`, `CubeSystem.IsTrivialBelowAt b a₀ 𝔥`.
* `Label.IsUnbornRegion b ℓ K`: the union `K` of cubes contains the sites whose large fields are
  born after the order of `ℓ`, and `ℓ` has no other large field in `K` and none about its boundary.

## Main statements

* `Label.AgreeFrom.agreeAbove`, `CubeSystem.MarksAgreeFrom.marksAgreeAbove`,
  `Label.agreeFrom_iff_agreeAbove`, `Label.isTrivialBelowAt_const_iff`,
  `CubeSystem.marksAgreeFrom_iff_marksAgreeAbove`, `CubeSystem.isTrivialBelowAt_const_iff`: the case
  of a constant scale.
* `Label.AgreeAbove.Z_inter_eq`, `Label.AgreeAbove.Z_subset`, `Label.AgreeAbove.Zp_subset`,
  `Label.AgreeAbove.largeComponents_eq`: the regions of large fields.
* `Label.AgreeAbove.eq_of_isTrivialBelowAt`: labels which agree above `b` and are trivial below `b`
  are equal.
* `Label.AgreeAbove.exists_isTrivializedOn`, `Label.AgreeAbove.step`, `Label.IsTrivialBelowAt.step`,
  `CubeSystem.MarksAgreeAbove.stepIndex`, `CubeSystem.IsTrivialBelowAt.stepIndex`: the step.

## Implementation notes

The home of `CubeGrid.mem_unionSites_iff_parent_mem` is next to
`CubeGrid.sites_subset_unionSites_iff` (`Core/CubeUnionTwoGrids.lean`), that of
`Label.step_S_of_ne` and `Label.inner_step_Λ_succ` is next to `Label.step_Λ_of_ne`
(`Core/StepRegions.lean`) and `Label.StepTermIndex.newΛ_choice` (`Core/StepTermIndex.lean`), that of
`Label.agreeIn_top_of_subset_Λ` is `Core/StepLocality.lean`, and that of
`Density.OperationMarks.IsPlainPart` is `Core/OperationIndex.lean`; they are here to spare the
dependents of those files a rebuild.

## References

* Core `def:label`, `def:step-regions`, `lem:step-gluing`, `def:local-density`, the new label after
  `lem:r-integrals`, `lem:operation-gluing`.
* [WL] `lem:matched-decomposition`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-- **A site of a cube of a grid lies in a union of cubes of a coarser grid iff the parent of the
cube is one of them.** -/
theorem CubeGrid.mem_unionSites_iff_parent_mem {n : ℕ} [NeZero n] {g G : CubeGrid n}
    (h : g.side ∣ G.side) {c : g.Idx} {x : Site n} (hx : x ∈ g.sites c)
    {X : Finset G.Idx} : x ∈ G.unionSites X ↔ parent g G c ∈ X := by
  rw [mem_unionSites, ← parent_cubeOf h, mem_sites.1 hx]

/-! ### Labels which agree above a birth scale -/

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- **Two labels of the order `n` agree above the birth scale `b`**: at every site `x` they have the
same sets `Ω_j`, `Λ_j`, `S_j` (Core `def:label`) at the scales `j ≥ b(x)`, except for `Ω_j` at the
sites of `E j`, and the relic regions of `ℓ'` are those of `ℓ` of an order which is not in `O`. -/
structure AgreeAbove (b : Site C.size → ℕ) (O : Set ℕ) (E : ℕ → Set (Site C.size))
    (ℓ ℓ' : Label C n) : Prop where
  /-- The sets `Ω_j` agree at the scales `j ≥ b(x)`, except at the sites of `E j`. -/
  mem_Ω_iff : ∀ j x, b x ≤ j → x ∉ E j → (x ∈ ℓ'.Ω j ↔ x ∈ ℓ.Ω j)
  /-- The sets `Λ_j` agree at the scales `j ≥ b(x)`. -/
  mem_Λ_iff : ∀ j x, b x ≤ j → (x ∈ ℓ'.Λ j ↔ x ∈ ℓ.Λ j)
  /-- The sets `S_j` agree at the scales `j ≥ b(x)`. -/
  mem_S_iff : ∀ j x, b x ≤ j → (x ∈ ℓ'.S j ↔ x ∈ ℓ.S j)
  /-- The relic regions of the second label are those of the first of an order outside `O`. -/
  mem_relics_iff : ∀ r, r ∈ ℓ'.relics ↔ r ∈ ℓ.relics ∧ r.1 ∉ O

/-- **A label without large fields below the birth scale `b`**: every site `x` lies in `Λ_j` at the
scales `j < b(x)` up to the order of the label.  Then it lies in `Ω_j` and not in `S_j`. -/
def IsTrivialBelowAt (b : Site C.size → ℕ) (ℓ : Label C n) : Prop :=
  ∀ j ≤ n, ∀ x, j < b x → x ∈ ℓ.Λ j

variable {b : Site C.size → ℕ} {O : Set ℕ} {E : ℕ → Set (Site C.size)} {s : ℕ} {ℓ ℓ' : Label C n}

/-- **Labels which agree from the scale `s` on agree above the constant birth scale `s`**, if the
first has no relic region of an order in `O`. -/
theorem AgreeFrom.agreeAbove (h : ℓ.AgreeFrom s ℓ') (hO : ∀ r ∈ ℓ.relics, r.1 ∉ O) :
    ℓ.AgreeAbove (fun _ ↦ s) O E ℓ' where
  mem_Ω_iff j x hj _ := by rw [h.Ω_eq j hj]
  mem_Λ_iff j x hj := by rw [h.Λ_eq j hj]
  mem_S_iff j x hj := by rw [h.S_eq j hj]
  mem_relics_iff r := by
    rw [h.relics_eq]
    exact (and_iff_left_of_imp (hO r)).symm

/-- **At a constant scale `s`, without exceptions, `AgreeAbove` is `AgreeFrom`.** -/
theorem agreeFrom_iff_agreeAbove :
    ℓ.AgreeFrom s ℓ' ↔ ℓ.AgreeAbove (fun _ ↦ s) ∅ (fun _ ↦ ∅) ℓ' :=
  ⟨fun h ↦ h.agreeAbove fun _ _ ↦ Set.notMem_empty _, fun h ↦
    { Ω_eq := fun j hj ↦ Finset.ext fun x ↦ h.mem_Ω_iff j x hj (Set.notMem_empty x)
      Λ_eq := fun j hj ↦ Finset.ext fun x ↦ h.mem_Λ_iff j x hj
      S_eq := fun j hj ↦ Finset.ext fun x ↦ h.mem_S_iff j x hj
      relics_eq := Finset.ext fun r ↦ by simp [h.mem_relics_iff r] }⟩

/-- **At a constant scale `s`** a label is trivial below `s` iff it has no large fields at the
scales `j < s`. -/
theorem isTrivialBelowAt_const_iff :
    ℓ.IsTrivialBelowAt (fun _ ↦ s) ↔ ∀ j < s, j ≤ n → ℓ.Z j = ∅ := by
  simp only [IsTrivialBelowAt, Z, compl_eq_empty_iff, eq_univ_iff_forall]
  exact ⟨fun h j hj hjn x ↦ h j hjn x hj, fun h j hjn x hj ↦ h j hj hjn x⟩

namespace AgreeAbove

variable (h : ℓ.AgreeAbove b O E ℓ')
include h

/-- The regions of large fields agree in a set whose large fields are born at the scale `j` or
before. -/
theorem Z_inter_eq {T : Finset (Site C.size)} {j : ℕ} (hT : ∀ x ∈ T, b x ≤ j) :
    ℓ'.Z j ∩ T = ℓ.Z j ∩ T := by
  ext x
  simp only [Z, mem_inter, mem_compl]
  exact and_congr_left fun hx ↦ not_congr (h.mem_Λ_iff j x (hT x hx))

/-- The regions of large fields agree at a scale at which all large fields are born. -/
theorem Z_eq {j : ℕ} (hj : ∀ x, b x ≤ j) : ℓ'.Z j = ℓ.Z j := by
  simpa using h.Z_inter_eq (T := univ) fun x _ ↦ hj x

/-- **The components of `Z_n` agree if all large fields are born at the order `n` or before.** -/
theorem largeComponents_eq (hn : ∀ x, b x ≤ n) : ℓ'.largeComponents = ℓ.largeComponents := by
  rw [largeComponents, largeComponents, largeCubes, largeCubes, h.Z_eq hn]

/-- **The second label has fewer large fields** if it is trivial below `b`. -/
theorem Z_subset (h' : ℓ'.IsTrivialBelowAt b) {j : ℕ} (hj : j ≤ n) : ℓ'.Z j ⊆ ℓ.Z j := by
  refine compl_subset_compl.2 fun x hx ↦ ?_
  rcases lt_or_ge j (b x) with hb | hb
  exacts [h' j hj x hb, (h.mem_Λ_iff j x hb).2 hx]

/-- **The second label has fewer cubes in `Z'_n`** (Core, `def:step-regions`) if it is trivial below
`b`, so that its step has all the choices of the step of the first
(`newRegions_subset_of_Zp_subset`). -/
theorem Zp_subset {hk : n < C.k} (h' : ℓ'.IsTrivialBelowAt b) : ℓ'.Zp hk ⊆ ℓ.Zp hk :=
  Zp_subset_of_Z_subset (h.Z_subset h' le_rfl)

/-- **Labels which agree above `b` and are trivial below `b` are equal**, if the sets `Ω_j` agree at
the exceptions too and the first label has no relic region of an order in `O`. -/
theorem eq_of_isTrivialBelowAt (h₀ : ℓ.IsTrivialBelowAt b) (h' : ℓ'.IsTrivialBelowAt b)
    (hE : ∀ j, ∀ x ∈ E j, x ∈ ℓ'.Ω j ↔ x ∈ ℓ.Ω j) (hO : ∀ r ∈ ℓ.relics, r.1 ∉ O) : ℓ' = ℓ := by
  have hb : ∀ j x, b x ≤ j ∨ n < j ∨ (x ∈ ℓ.Λ j ∧ x ∈ ℓ'.Λ j) := fun j x ↦ by
    rcases le_or_gt (b x) j with hb | hb
    · exact .inl hb
    · exact .inr ((lt_or_ge n j).imp_right fun hj ↦ ⟨h₀ j hj x hb, h' j hj x hb⟩)
  refine Label.ext (funext fun j ↦ Finset.ext fun x ↦ ?_) (funext fun j ↦ Finset.ext fun x ↦ ?_)
    (funext fun j ↦ Finset.ext fun x ↦ ?_) (Finset.ext fun r ↦ ?_)
  · by_cases hx : x ∈ E j
    · exact hE j x hx
    rcases hb j x with hb | hj | ⟨hΛ, hΛ'⟩
    · exact h.mem_Ω_iff j x hb hx
    · rw [ℓ.Ω_of_lt j hj, ℓ'.Ω_of_lt j hj]
    · exact iff_of_true (ℓ'.Λ_subset_Ω j hΛ') (ℓ.Λ_subset_Ω j hΛ)
  · rcases hb j x with hb | hj | ⟨hΛ, hΛ'⟩
    · exact h.mem_Λ_iff j x hb
    · rw [ℓ.Λ_of_lt j hj, ℓ'.Λ_of_lt j hj]
    · exact iff_of_true hΛ' hΛ
  · rcases hb j x with hb | hj | ⟨hΛ, hΛ'⟩
    · exact h.mem_S_iff j x hb
    · rw [ℓ.S_of_lt j hj, ℓ'.S_of_lt j hj]
    · exact iff_of_false (disjoint_right.1 (ℓ'.disjoint_S_Λ j) hΛ')
        (disjoint_right.1 (ℓ.disjoint_S_Λ j) hΛ)
  · exact (h.mem_relics_iff r).trans (and_iff_left_of_imp (hO r))

end AgreeAbove

/-! ### The region whose large fields are not yet born -/

/-- **The union `K` of cubes of `𝗋_n` separates the sites whose large fields are born after the
order `n`** for the label `ℓ` and the birth scale `b`: it contains these sites, `ℓ` has no other
large field in `K`, and none in the first layer of cubes on either side of the boundary of `K`
(`Cubes.HasFreeCollar`; Core `lem:step-gluing`).  In general `K` is larger than the set of these
sites, whose large fields in `ℓ` may reach its boundary. -/
structure IsUnbornRegion (b : Site C.size → ℕ) (ℓ : Label C n)
    (K : Finset (C.r n ℓ.ord_le).Idx) : Prop where
  /-- No large field of `ℓ` lies about the boundary of `K`. -/
  hasFreeCollar : HasFreeCollar K ((C.r n ℓ.ord_le).inner (ℓ.Λ n))ᶜ
  /-- The sites whose large fields are born later lie in `K`. -/
  mem_of_lt : ∀ x, n < b x → x ∈ (C.r n ℓ.ord_le).unionSites K
  /-- At the other sites of `K` the label `ℓ` has no large fields. -/
  mem_Λ : ∀ x ∈ (C.r n ℓ.ord_le).unionSites K, b x ≤ n → x ∈ ℓ.Λ n

/-- **At a constant birth scale there is such a region**: no cube if the large fields are born at
the order `n` or before, all cubes if they are born later. -/
theorem exists_isUnbornRegion_const (ℓ : Label C n) (s : ℕ) :
    ∃ K, ℓ.IsUnbornRegion (fun _ ↦ s) K := by
  rcases le_or_gt s n with hs | hs
  · exact ⟨∅, hasFreeCollar_empty, fun _ hx ↦ absurd hx hs.not_gt, fun x hx ↦ by simp at hx⟩
  · exact ⟨univ, hasFreeCollar_univ, fun x _ ↦ by simp, fun _ _ hx ↦ absurd hx hs.not_ge⟩

/-- A label which is trivial in `S` at its order agrees in `S` with the label without large
fields. -/
theorem agreeIn_top_of_subset_Λ {S : Finset (Site C.size)} (hS : S ⊆ ℓ.Λ n) :
    ℓ.AgreeIn (top C n ℓ.ord_le) S := fun j ↦ by
  rcases le_or_gt j n with hj | hj
  · have hΛ : S ⊆ ℓ.Λ j := hS.trans (ℓ.Λ_anti hj)
    have hS' : ℓ.S j ∩ S = ∅ := disjoint_iff_inter_eq_empty.1 ((ℓ.disjoint_S_Λ j).mono_right hΛ)
    simp [top, hj, inter_eq_right.2 hΛ, inter_eq_right.2 (hΛ.trans (ℓ.Λ_subset_Ω j)), hS']
  · simp [top, hj.not_ge, ℓ.Ω_of_lt j hj, ℓ.Λ_of_lt j hj, ℓ.S_of_lt j hj]

/-! ### The step -/

section Step

variable {hk : n < C.k} {p : ℓ.StepTermIndex hk} {p' : ℓ'.StepTermIndex hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {K : Finset (C.r (n + 1) hk).Idx}

/-- A step keeps the sets `S_j` of the earlier scales. -/
theorem step_S_of_ne (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {j : ℕ}
    (hj : j ≠ n + 1) : (ℓ.step σ hLR).S j = ℓ.S j :=
  Function.update_of_ne hj ..

/-- The cubes of the region `Λ_{n+1}` of the label of a step are those of the index. -/
theorem inner_step_Λ_succ (p : ℓ.StepTermIndex hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (C.r (n + 1) hk).inner ((ℓ.step p.choice hLR).Λ (n + 1)) = p.newΛ := by
  rw [step_Λ_succ, StepTermIndex.newΛ_choice, inner_unionSites]

/-- For the label of a step the cubes about the boundary of `K` lie in the region `Λ_{n+1}` of the
index. -/
theorem IsUnbornRegion.hasFreeCollar_newΛ (hK : (ℓ.step p.choice hLR).IsUnbornRegion b K) :
    HasFreeCollar K p.newΛᶜ := by
  simpa only [inner_step_Λ_succ] using hK.hasFreeCollar

/-- **The step of the first label, made trivial where the large fields are not yet born, is a step
of the second** (Core, `def:step-regions`, `lem:step-gluing`; [WL] `lem:matched-decomposition`):
the second label, which agrees with the first above `b` and is trivial below `b`, has fewer large
fields, so that the sets of the index `p` give an index of its step
(`StepTermIndex.exists_eq_of_Zp_subset`), and it is trivial in `K`, where that index can be made
trivial (`StepTermIndex.exists_trivialOn`). -/
theorem AgreeAbove.exists_isTrivializedOn (h : ℓ.AgreeAbove b O E ℓ') (h' : ℓ'.IsTrivialBelowAt b)
    (hK : (ℓ.step p.choice hLR).IsUnbornRegion b K) :
    ∃ p' : ℓ'.StepTermIndex hk, p.IsTrivializedOn K p' := by
  obtain ⟨q, hΩ, hR, hΛ⟩ := StepTermIndex.exists_eq_of_Zp_subset (h.Zp_subset h') p
  have hKΛ : (C.r (n + 1) hk).unionSites K ⊆ ℓ'.Λ n := fun x hx ↦ by
    rcases lt_or_ge n (b x) with hb | hb
    · exact h' n le_rfl x hb
    · have := (ℓ.step p.choice hLR).Λ_succ_subset n (hK.mem_Λ x hx (hb.trans n.le_succ))
      rw [step_Λ_of_ne _ _ n.lt_succ_self.ne] at this
      exact (h.mem_Λ_iff n x hb).2 this
  obtain ⟨p', hΩ', hR', hΛ'⟩ := q.exists_trivialOn (agreeIn_top_of_subset_Λ hKΛ)
    (hΛ ▸ hK.hasFreeCollar_newΛ)
  exact ⟨p', hΩ ▸ hΩ', hR ▸ hR', hΛ ▸ hΛ'⟩

/-- **The step keeps the agreement above `b`** (Core, `def:step-regions`), if the second label makes
the step of the first, made trivial in `K`. -/
theorem AgreeAbove.step (h : ℓ.AgreeAbove b O E ℓ')
    (hK : (ℓ.step p.choice hLR).IsUnbornRegion b K) (hp : p.IsTrivializedOn K p') :
    (ℓ.step p.choice hLR).AgreeAbove b O E (ℓ'.step p'.choice hLR) := by
  -- a site of `K` whose large fields are born lies in `Λ_{n+1}`
  have hΛ : ∀ x, b x ≤ n + 1 → x ∈ (C.r (n + 1) hk).unionSites K →
      x ∈ (ℓ.step p.choice hLR).Λ (n + 1) := fun x hb hx ↦ hK.mem_Λ x hx hb
  refine ⟨fun j x hb hx ↦ ?_, fun j x hb ↦ ?_, fun j x hb ↦ ?_, h.mem_relics_iff⟩
  all_goals rcases eq_or_ne j (n + 1) with rfl | hj
  · rw [step_Ω_succ, StepChoice.ofCascade_region, hp.region_eq, unionSites_union, mem_union,
      ← StepChoice.ofCascade_region p.region p.R p.newΛ, ← step_Ω_succ _ hLR]
    exact or_iff_left_of_imp fun hx ↦ Label.Λ_subset_Ω _ _ (hΛ x hb hx)
  · rw [step_Ω_of_ne _ _ hj, step_Ω_of_ne _ _ hj]
    exact h.mem_Ω_iff j x hb hx
  · rw [step_Λ_succ, StepTermIndex.newΛ_choice, hp.newΛ_eq, unionSites_union, mem_union,
      ← StepTermIndex.newΛ_choice p, ← step_Λ_succ _ hLR]
    exact or_iff_left_of_imp (hΛ x hb)
  · rw [step_Λ_of_ne _ _ hj, step_Λ_of_ne _ _ hj]
    exact h.mem_Λ_iff j x hb
  · rw [step_S_succ, hp.newS_choice hK.hasFreeCollar_newΛ, mem_sdiff, ← step_S_succ _ hLR]
    exact and_iff_left_of_imp fun hS hx ↦
      disjoint_left.1 (Label.disjoint_S_Λ _ _) hS (hΛ x hb hx)
  · rw [step_S_of_ne _ _ hj, step_S_of_ne _ _ hj]
    exact h.mem_S_iff j x hb

/-- **The step keeps a label trivial below `b`** if it is trivial in a set `K` of cubes which
contains the sites whose large fields are born later. -/
theorem IsTrivialBelowAt.step (h' : ℓ'.IsTrivialBelowAt b)
    (hK : ∀ x, n + 1 < b x → x ∈ (C.r (n + 1) hk).unionSites K) (hp : K ⊆ p'.newΛ) :
    (ℓ'.step p'.choice hLR).IsTrivialBelowAt b := fun j hj x hb ↦ by
  rcases eq_or_ne j (n + 1) with rfl | hjn
  · rw [step_Λ_succ, StepTermIndex.newΛ_choice]
    exact unionSites_mono hp (hK x hb)
  · rw [step_Λ_of_ne _ _ hjn]
    exact h' j (by omega) x hb

/-- **The two steps have the same answers at a cube with a site whose large fields are born**: in
`K` such a cube lies in `Λ_{n+1}`, and both answers are trivial. -/
theorem IsUnbornRegion.answers_eq (hK : (ℓ.step p.choice hLR).IsUnbornRegion b K)
    (hp : p.IsTrivializedOn K p') {c : (C.s (n + 1) hk).Idx} {x : Site C.size}
    (hx : x ∈ (C.s (n + 1) hk).sites c) (hb : b x ≤ n + 1) : p'.answers c = p.answers c := by
  by_cases hc : parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈ K
  · have hpar := fun X ↦ mem_unionSites_iff_parent_mem (C.s_side_dvd_r hk) hx (X := X)
    have hΛ := hK.mem_Λ x ((hpar K).2 hc) hb
    rw [step_Λ_succ, StepTermIndex.newΛ_choice, hpar] at hΛ
    rw [hp.answers_eq_trivial hc, p.answers_eq_trivial_of_mem_newΛ hΛ]
  · exact hp.answers_eq hc

end Step

end Label

/-! ### Indices which agree above a birth scale -/

/-- **The mark `a'` is the mark `a` without the part of an operation** (Core, `def:local-density`,
`lem:operation-gluing`): it carries none, and `a` is `a'` or `a'` joined with the answers of a
component. -/
def Density.OperationMarks.IsPlainPart {A : Type} {a₀ : A} (m : OperationMarks A a₀)
    (a' a : A) : Prop :=
  a' ∈ m.plain ∧ (a = a' ∨ ∃ o, a = m.mark a' o)

/-- A mark without the part of an operation is its own plain part. -/
theorem Density.OperationMarks.isPlainPart_self {A : Type} {a₀ : A} {m : OperationMarks A a₀}
    {a : A} (ha : a ∈ m.plain) : m.IsPlainPart a a :=
  ⟨ha, .inl rfl⟩

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type} {a₀ : A} {s : ℕ}

/-- **Two indices agree above the birth scale `b`** (Core `def:local-density`): they have the same
marks at the slots `(j, □)` for which `□` has a site `x` with `b(x) ≤ j`, and at the orders `j ∈ O`
the marks of `𝔥'` are those of `𝔥` without the part of the operation of the order `j`. -/
structure MarksAgreeAbove (b : Site C.size → ℕ) (O : Set ℕ) (m : Density.OperationMarks A a₀)
    (𝔥 𝔥' : C.HistorySlot n hn → A) : Prop where
  /-- At the orders outside `O` the marks are the same. -/
  eq : ∀ q : C.HistorySlot n hn, (q.1 : ℕ) + 1 ∉ O → ∀ x ∈ q.sites, b x ≤ (q.1 : ℕ) + 1 →
    𝔥' q = 𝔥 q
  /-- At the orders in `O` the second mark is the first without the part of the operation. -/
  isPlainPart : ∀ q : C.HistorySlot n hn, (q.1 : ℕ) + 1 ∈ O → ∀ x ∈ q.sites,
    b x ≤ (q.1 : ℕ) + 1 → m.IsPlainPart (𝔥' q) (𝔥 q)

/-- **The marks of an index are trivial below the birth scale `b`**: the slots `(j, □)` for which
`□` has a site `x` with `j < b(x)` have the trivial mark `a₀`. -/
def IsTrivialBelowAt (b : Site C.size → ℕ) (a₀ : A) (𝔥 : C.HistorySlot n hn → A) : Prop :=
  ∀ q : C.HistorySlot n hn, ∀ x ∈ q.sites, (q.1 : ℕ) + 1 < b x → 𝔥 q = a₀

variable {b : Site C.size → ℕ} {O : Set ℕ} {m : Density.OperationMarks A a₀}

/-- **Indices which agree from the scale `s` on agree above the constant birth scale `s`**, if the
first has no mark of an operation of an order in `O`. -/
theorem MarksAgreeFrom.marksAgreeAbove {𝔥 𝔥' : C.HistorySlot n hn → A}
    (h : MarksAgreeFrom s 𝔥 𝔥') (hO : m.PlainOn O 𝔥) :
    MarksAgreeAbove (fun _ ↦ s) O m 𝔥 𝔥' where
  eq q _ _ _ hq := h q hq
  isPlainPart q hqO _ _ hq := by
    rw [h q hq]
    exact Density.OperationMarks.isPlainPart_self (hO q hqO)

/-- **At a constant scale `s`, without operations left out, `MarksAgreeAbove` is
`MarksAgreeFrom`.** -/
theorem marksAgreeFrom_iff_marksAgreeAbove {𝔥 𝔥' : C.HistorySlot n hn → A} :
    MarksAgreeFrom s 𝔥 𝔥' ↔ MarksAgreeAbove (fun _ ↦ s) ∅ m 𝔥 𝔥' :=
  ⟨fun h ↦ h.marksAgreeAbove fun _ hq ↦ absurd hq (Set.notMem_empty _),
    fun h q hq ↦ q.sites_nonempty.elim fun x hx ↦ h.eq q (Set.notMem_empty _) x hx hq⟩

/-- **At a constant scale `s`, `IsTrivialBelowAt` is `IsTrivialBelow`.** -/
theorem isTrivialBelowAt_const_iff {𝔥 : C.HistorySlot n hn → A} :
    IsTrivialBelowAt (fun _ ↦ s) a₀ 𝔥 ↔ IsTrivialBelow s a₀ 𝔥 :=
  ⟨fun h q hq ↦ q.sites_nonempty.elim fun x hx ↦ h q x hx hq, fun h q _ _ hq ↦ h q hq⟩

section Step

variable {hk : n < C.k} {ℓ ℓ' : Label C n} {sm : Density.StepMarks A a₀}
  {𝔥 𝔥' : C.HistorySlot n hk.le → A} {p : ℓ.StepTermIndex hk} {p' : ℓ'.StepTermIndex hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {K : Finset (C.r (n + 1) hk).Idx}

/-- **The marks of the step keep the agreement above `b`** (Core `def:local-density`), if the second
label makes the step of the first, made trivial in `K`, and the marks of a step are plain. -/
theorem MarksAgreeAbove.stepIndex (h : MarksAgreeAbove b O m 𝔥 𝔥') (hsm : ∀ a, sm.mark a ∈ m.plain)
    (hK : (ℓ.step p.choice hLR).IsUnbornRegion b K) (hp : p.IsTrivializedOn K p') :
    MarksAgreeAbove b O m (p.index sm 𝔥) (p'.index sm 𝔥') := by
  refine ⟨HistorySlot.forall_succ_iff.2 ⟨fun q hq x hx hb ↦ ?_, fun c _ x hx hb ↦ ?_⟩,
    HistorySlot.forall_succ_iff.2 ⟨fun q hq x hx hb ↦ ?_, fun c _ x hx hb ↦ ?_⟩⟩
  · rw [p.index_castSucc, p'.index_castSucc]
    exact h.eq q hq x hx hb
  · rw [p.index_last, p'.index_last, hK.answers_eq hp (c := c) hx hb]
  · rw [p.index_castSucc, p'.index_castSucc]
    exact h.isPlainPart q hq x hx hb
  · rw [p.index_last, p'.index_last, hK.answers_eq hp (c := c) hx hb]
    exact Density.OperationMarks.isPlainPart_self (hsm _)

/-- **The marks of a step keep the trivial marks below `b`** if the step is trivial in a set `K` of
cubes which contains the sites whose large fields are born later. -/
theorem IsTrivialBelowAt.stepIndex (h : IsTrivialBelowAt b a₀ 𝔥')
    (hK : ∀ x, n + 1 < b x → x ∈ (C.r (n + 1) hk).unionSites K) (hp : K ⊆ p'.newΛ) :
    IsTrivialBelowAt b a₀ (p'.index sm 𝔥') := by
  refine HistorySlot.forall_succ_iff.2 ⟨fun q x hx hb ↦ ?_, fun c x hx hb ↦ ?_⟩
  · rw [p'.index_castSucc]
    exact h q x hx hb
  · have hc : parent (C.s (n + 1) hk) (C.r (n + 1) hk) c ∈ p'.newΛ :=
      hp ((mem_unionSites_iff_parent_mem (C.s_side_dvd_r hk) hx).1 (hK x hb))
    rw [p'.index_last, p'.answers_eq_trivial_of_mem_newΛ hc, sm.mark_trivial]

end Step

end CubeSystem

end WilsonLoop

end CoreLean
