module

public import CoreLean.ShortestPaths

/-!
# Paths of bonds whose sites have a property

`BondPathIn P m x z` says that a path of at most `m` bonds joins `x` to `z`, all sites of which have
the property `P`.  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses such paths in a union
of cubes (`prop:finer-second-order`, `prop:r-potentials`) and in the plus sites of a localised
sequence (`lem:collar-geometry`).

## Main definitions

* `CoreLean.WilsonLoop.BondPathIn`.

## Main statements

* `BondPathIn.trans`, `BondPathIn.symm`: paths can be joined and run backwards.
* `BondPathIn.exists_forall_mem`: the path, with both ends of every bond.

## Implementation notes

`BondPathIn P m x z` contains `P x`, also for the empty path.  A path which lies in a set `W` with
its translate by `d` (`LatticePaths.LadderIn`) is one for the property `y ∈ W ∧ y + d ∈ W`.

## References

* Core, `lem:collar-geometry`(iii), `prop:finer-second-order`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

open Blocks Transports

variable {n : ℕ}

/-- **`BondPathIn P m x z`: a path of at most `m` bonds from `x` to `z`, all sites of which have the
property `P`.** -/
def BondPathIn (P : Site n → Prop) (m : ℕ) (x z : Site n) : Prop :=
  P x ∧ ∃ γ : List (Bond n), IsPath x γ ∧ pend x γ = z ∧ γ.length ≤ m ∧ ∀ b ∈ γ, P b.plus

namespace BondPathIn

variable {P Q : Site n → Prop} {m m' : ℕ} {x y z : Site n}

theorem refl (h : P x) : BondPathIn P 0 x x := ⟨h, [], trivial, rfl, le_rfl, by simp⟩

theorem mono (h : BondPathIn P m x z) (hPQ : ∀ y, P y → Q y) (hm : m ≤ m') : BondPathIn Q m' x z :=
  let ⟨hx, γ, h₁, h₂, h₃, h₄⟩ := h
  ⟨hPQ _ hx, γ, h₁, h₂, h₃.trans hm, fun b hb ↦ hPQ _ (h₄ b hb)⟩

/-- A path of at most `m` bonds is one of at most `m' ≥ m` bonds. -/
theorem mono_length (h : BondPathIn P m x z) (hm : m ≤ m') : BondPathIn P m' x z :=
  h.mono (fun _ ↦ id) hm

/-- **The path, with both ends of every bond.** -/
theorem exists_forall_mem (h : BondPathIn P m x z) : ∃ γ : List (Bond n), IsPath x γ ∧
    pend x γ = z ∧ γ.length ≤ m ∧ ∀ b ∈ γ, P b.site ∧ P b.plus := by
  obtain ⟨hx, γ, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨γ, h₁, h₂, h₃, ?_⟩
  clear h₂ h₃
  induction γ generalizing x with
  | nil => simp
  | cons c γ ih =>
    obtain ⟨rfl, h₁⟩ := h₁
    have hc := List.forall_mem_cons.1 h₄
    exact List.forall_mem_cons.2 ⟨⟨hx, hc.1⟩, ih hc.1 h₁ hc.2⟩

/-- One bond. -/
theorem single (b : Bond n) (h : P b.site) (h' : P b.plus) : BondPathIn P 1 b.site b.plus :=
  ⟨h, [b], ⟨rfl, trivial⟩, rfl, le_rfl, by simpa using h'⟩

/-- The positive bond at a site. -/
theorem unit_step (κ : Fin 4) (h : P x) (h' : P (x + unit n κ)) :
    BondPathIn P 1 x (x + unit n κ) :=
  single ⟨x, κ, true⟩ h h'

variable [NeZero n]

theorem trans (h : BondPathIn P m x y) (h' : BondPathIn P m' y z) : BondPathIn P (m + m') x z := by
  obtain ⟨hx, γ, h₁, rfl, h₃, h₄⟩ := h
  obtain ⟨-, γ', h₁', h₂', h₃', h₄'⟩ := h'
  refine ⟨hx, γ ++ γ', isPath_append.2 ⟨h₁, h₁'⟩, by rw [pend_append, h₂'], ?_, fun b hb ↦ ?_⟩
  · rw [List.length_append]; omega
  · exact (List.mem_append.1 hb).elim (h₄ b) (h₄' b)

/-- A path of bonds can be run backwards. -/
theorem symm (h : BondPathIn P m x z) : BondPathIn P m z x := by
  obtain ⟨γ, h₁, h₂, h₃, h₄⟩ := h.exists_forall_mem
  refine mono_length ?_ h₃
  replace h := h.1
  clear h₃
  induction γ generalizing x with
  | nil => exact h₂ ▸ refl h
  | cons c γ ih =>
    obtain ⟨rfl, h₁⟩ := h₁
    obtain ⟨hc, h₄⟩ := List.forall_mem_cons.1 h₄
    have h₅ : BondPathIn P 1 c.plus c.site := by
      have := single (P := P) c.rev hc.2 (by rw [Bond.rev_plus]; exact hc.1)
      rwa [Bond.rev_site, Bond.rev_plus] at this
    exact (ih h₁ h₂ h₄ hc.2).trans h₅

/-- The length of the path bounds the distance of its ends. -/
theorem d1_le (h : BondPathIn P m x z) : d1 x z ≤ m := by
  obtain ⟨-, γ, h₁, rfl, h₃, -⟩ := h
  exact (d1_pend_le h₁).trans h₃

end BondPathIn

end WilsonLoop

end CoreLean
