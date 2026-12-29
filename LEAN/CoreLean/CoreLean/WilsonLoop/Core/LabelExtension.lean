module

public import CoreLean.WilsonLoop.Core.LocalDensity
public import CoreLean.WilsonLoop.Core.RLabel
public import CoreLean.WilsonLoop.Core.StepRegions

/-!
# A label which arises from an earlier label in a set

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses "the label of the order `h`" of a term of
the order `n` (`def:component-measure`): the label from which the steps and the operations of the
orders `h + 1, …, n` have formed the label of the term.  A step adds the sets of its own order and
keeps the others; an operation changes the sets in the components which it treats only.  So in a set
`S` which meets no treated component the two labels have the same sets and the same relic regions up
to the scale `h`.  This file names this relation, `Label.ExtendsIn`, and proves that it holds along
the steps and the operations.

The two orders may be different.  For two labels of one order `Label.AgreeIn` compares the sets
only; `ExtendsIn` says besides that the same relic regions meet the set (`extendsIn_iff_agreeIn`).

## Main definitions

* `CoreLean.WilsonLoop.Label.ExtendsIn`: `ℓ` extends the label `ℓ₀` of an earlier order in `S`.

## Main statements

* `CoreLean.WilsonLoop.Label.ExtendsIn.refl`, `ExtendsIn.trans`, `ExtendsIn.mono`.
* `CoreLean.WilsonLoop.Label.extendsIn_iff_agreeIn`: for labels of one order it is `Label.AgreeIn`
  and the equality of the relic regions which meet the set; so it is symmetric
  (`ExtendsIn.symm`).
* `CoreLean.WilsonLoop.Label.extendsIn_step`: the label of a step extends the old label, in every
  set.
* `CoreLean.WilsonLoop.Label.extendsIn_rLabel`: the label of an operation extends the old label in
  every set which misses the treated components.

## References

* Core, `def:label`, `def:component-measure`, `def:r-operation`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open CubeGrid

namespace Label

variable {C : CubeSystem} {n m l : ℕ}

/-- **The label `ℓ` extends the label `ℓ₀` of an earlier order `m` in the set `S`** (Core,
"the label of the order `h`" in `def:component-measure`): up to the scale `m` the sets `Ω_j`, `Λ_j`,
`S_j` of the two labels have the same intersections with `S`, and the same relic regions of these
scales meet `S`. -/
structure ExtendsIn (ℓ : Label C n) (ℓ₀ : Label C m) (S : Finset (Site C.size)) : Prop where
  /-- The order of `ℓ₀` is at most that of `ℓ`. -/
  ord_le : m ≤ n
  /-- The sets of the two labels up to the scale `m` agree in `S`. -/
  sets : ∀ j ≤ m, ℓ.Ω j ∩ S = ℓ₀.Ω j ∩ S ∧ ℓ.Λ j ∩ S = ℓ₀.Λ j ∩ S ∧ ℓ.S j ∩ S = ℓ₀.S j ∩ S
  /-- The relic regions of the scales up to `m` which meet `S` are the same. -/
  relics : ∀ r : ℕ × Finset (Site C.size), r.1 ≤ m → ¬ Disjoint r.2 S →
    (r ∈ ℓ.relics ↔ r ∈ ℓ₀.relics)

variable {ℓ : Label C n} {ℓ₀ : Label C m} {ℓ₁ : Label C l} {S S' : Finset (Site C.size)}

namespace ExtendsIn

theorem refl (ℓ : Label C n) (S : Finset (Site C.size)) : ℓ.ExtendsIn ℓ S where
  ord_le := le_rfl
  sets _ _ := ⟨rfl, rfl, rfl⟩
  relics _ _ _ := Iff.rfl

theorem trans (h : ℓ.ExtendsIn ℓ₀ S) (h₀ : ℓ₀.ExtendsIn ℓ₁ S) : ℓ.ExtendsIn ℓ₁ S where
  ord_le := h₀.ord_le.trans h.ord_le
  sets j hj := by
    obtain ⟨h₁, h₂, h₃⟩ := h.sets j (hj.trans h₀.ord_le)
    obtain ⟨h₁', h₂', h₃'⟩ := h₀.sets j hj
    exact ⟨h₁.trans h₁', h₂.trans h₂', h₃.trans h₃'⟩
  relics r hr hrS := (h.relics r (hr.trans h₀.ord_le) hrS).trans (h₀.relics r hr hrS)

theorem mono (h : ℓ.ExtendsIn ℓ₀ S) (hS : S' ⊆ S) : ℓ.ExtendsIn ℓ₀ S' where
  ord_le := h.ord_le
  sets j hj := by
    have key : ∀ {A B : Finset (Site C.size)}, A ∩ S = B ∩ S → A ∩ S' = B ∩ S' := fun h ↦ by
      simpa only [inter_assoc, inter_eq_right.2 hS] using congrArg (· ∩ S') h
    exact (h.sets j hj).imp key (And.imp key key)
  relics r hr hrS := h.relics r hr fun hd ↦ hrS (hd.mono_right hS)

theorem mem_Ω_iff (h : ℓ.ExtendsIn ℓ₀ S) {j : ℕ} (hj : j ≤ m) {x : Site C.size} (hx : x ∈ S) :
    x ∈ ℓ.Ω j ↔ x ∈ ℓ₀.Ω j := by
  have := congrArg (x ∈ ·) (h.sets j hj).1
  simpa [hx] using this

end ExtendsIn

/-- **For labels of one order** `ExtendsIn` is the agreement of the sets (`Label.AgreeIn`, Core,
`def:local-density`(L)) and of the relic regions which meet `S`: above the order all sets are
empty. -/
theorem extendsIn_iff_agreeIn {ℓ ℓ' : Label C n} : ℓ.ExtendsIn ℓ' S ↔
    ℓ.AgreeIn ℓ' S ∧ ∀ r : ℕ × Finset (Site C.size), ¬ Disjoint r.2 S →
      (r ∈ ℓ.relics ↔ r ∈ ℓ'.relics) := by
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun r hrS ↦ ?_⟩, fun h ↦ ⟨le_rfl, fun j _ ↦ h.1 j, fun r _ ↦ h.2 r⟩⟩
  · rcases le_or_gt j n with hj | hj
    · exact h.sets j hj
    · simp only [Ω_of_lt _ j hj, Λ_of_lt _ j hj, S_of_lt _ j hj, and_self]
  · by_cases hr : r.1 ≤ n
    · exact h.relics r hr hrS
    · exact iff_of_false (fun h' ↦ hr (ℓ.relic_scale r h').2) fun h' ↦ hr (ℓ'.relic_scale r h').2

theorem ExtendsIn.agreeIn {ℓ ℓ' : Label C n} (h : ℓ.ExtendsIn ℓ' S) : ℓ.AgreeIn ℓ' S :=
  (extendsIn_iff_agreeIn.1 h).1

theorem ExtendsIn.symm {ℓ ℓ' : Label C n} (h : ℓ.ExtendsIn ℓ' S) : ℓ'.ExtendsIn ℓ S :=
  extendsIn_iff_agreeIn.2 ⟨h.agreeIn.symm, fun r hrS ↦ ((extendsIn_iff_agreeIn.1 h).2 r hrS).symm⟩

/-- **A step extends its label**, in every set: it adds the sets of the order `n + 1` and no relic
region. -/
theorem extendsIn_step {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (ℓ.step σ hLR).ExtendsIn ℓ S where
  ord_le := n.le_succ
  sets j hj := by
    have hne : j ≠ n + 1 := by omega
    rw [step_Ω_of_ne _ _ hne, step_Λ_of_ne _ _ hne]
    exact ⟨rfl, rfl, congrArg (· ∩ S) (Function.update_of_ne hne ..)⟩
  relics _ _ _ := Iff.rfl

/-- **An operation extends its label in every set which misses the components it treats** (Core,
`def:r-operation`): it changes the sets in these components, removes the relic regions in them, and
its new relic regions are such components. -/
theorem extendsIn_rLabel (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) (hS : Disjoint S ρ.region) :
    (ℓ.rLabel ρ hLR).ExtendsIn ℓ S where
  ord_le := le_rfl
  sets j _ := (rLabel_agreeIn ρ hLR).mono (subset_compl_iff_disjoint_right.2 hS) j
  relics r _ hrS := by
    have hnot : ¬ r.2 ⊆ ρ.region := fun h ↦ hrS (hS.symm.mono_left h)
    rw [mem_rLabel_relics, and_iff_left hnot, or_iff_right]
    rintro ⟨X, hX, rfl⟩
    exact hnot (ρ.unionSites_subset_region (mem_sdiff.1 hX).1)

end Label

end WilsonLoop

end CoreLean
