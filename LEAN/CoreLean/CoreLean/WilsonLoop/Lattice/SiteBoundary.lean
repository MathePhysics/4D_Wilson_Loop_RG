module

public import CoreLean.Lattice
public import CoreLean.WilsonLoop.ForMathlib.Logic.Relation

/-!
# The boundary of a set of sites of the periodic lattice

The periodic lattice is connected by the steps `x ↦ x + e_μ` in the positive directions alone, since
a step taken `n - 1` times is the step back.  So a set of sites which is neither empty nor
everything is left by one of these steps.

## Main statements

* `CoreLean.Site.reflTransGen_add_unit`: every site is reached from every other one by positive
  steps.
* `CoreLean.Site.exists_boundary_bond`: a set of sites which is neither empty nor everything has a
  positive bond which starts in the set and ends outside.
-/

@[expose] public section

namespace CoreLean.Site

variable {n : ℕ} [NeZero n]

/-- **Every site is reached from every other one by steps in the positive directions.** -/
theorem reflTransGen_add_unit (a b : Site n) :
    Relation.ReflTransGen (fun x y ↦ ∃ μ, y = x + unit n μ) a b := by
  let S : AddSubmonoid (Site n) :=
    { carrier := {t | ∀ x, Relation.ReflTransGen (fun x y ↦ ∃ μ, y = x + unit n μ) x (x + t)}
      zero_mem' := fun x ↦ by rw [add_zero]
      add_mem' := fun {s t} hs ht x ↦ by
        rw [← add_assoc]
        exact (hs x).trans (ht _) }
  have h : ∑ μ, ((b - a) μ).val • unit n μ ∈ S :=
    S.sum_mem fun μ _ ↦ S.nsmul_mem (fun _ ↦ .single ⟨μ, rfl⟩) _
  rw [show ∑ μ, ((b - a) μ).val • unit n μ = b - a from ?_] at h
  · simpa using h a
  · funext σ
    simp [Finset.sum_apply, unit, Pi.single_apply, -ZMod.natCast_val, ZMod.natCast_zmod_val]

/-- **A set of sites which is neither empty nor everything has a boundary bond**: a positive bond
which starts in the set and ends outside. -/
theorem exists_boundary_bond {A : Set (Site n)} (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) :
    ∃ y μ, y ∈ A ∧ y + unit n μ ∉ A := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hA, hA'
  obtain ⟨y, _, ⟨μ, rfl⟩, hy, hy'⟩ :=
    (reflTransGen_add_unit a b).exists_boundary (p := (· ∈ A)) ha hb
  exact ⟨y, μ, hy, hy'⟩

end CoreLean.Site
