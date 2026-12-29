module

public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# Refinements of connected unions of cubes are connected

The domains of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:localisation`(i)) are the
unions of cubes of a grid which are connected through common walls.  For nested grids `g`, `G`, the
smallest union of cubes of `G` which contains a connected union of cubes of `g` is connected
(`CoreLean.WilsonLoop.CubeGrid.IsConn.cover`).  This file has the converse direction: a connected
union of cubes of `G`, as a union of cubes of `g`, is connected.  The Core uses it for the bodies
`X^{∼(2c+2)}` of the seeds (`lem:operation-seeds`, the proof of (i)), which are enlarged in the grid
`𝗋_n` and are domains of the grid `π_n`.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.isConn_refine_box`: the refinement of a nonempty box is connected.
* `CoreLean.WilsonLoop.CubeGrid.IsConn.refine`: the refinement of a connected union is connected.

## References

* Core, `def:localisation`(i), `lem:operation-seeds`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m]

/-- Two cubes which share a wall form a box. -/
theorem box_ite_two_one (c : Fin 4 → ZMod m) (μ : Fin 4) :
    (box c fun ν ↦ if ν = μ then 2 else 1) = {c, c + unit m μ} := by
  have h2 : ∀ x : ZMod m, x.val < 2 ↔ x = 0 ∨ x = 1 := fun x ↦ by
    constructor
    · intro hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | hx
      · exact Or.inl ((ZMod.val_eq_zero x).1 (Nat.lt_one_iff.1 hx))
      · exact Or.inr (by rw [← ZMod.natCast_zmod_val x, hx, Nat.cast_one])
    · rintro (rfl | rfl)
      · simp
      · rw [← Nat.cast_one, ZMod.val_natCast]
        exact (Nat.mod_le 1 m).trans_lt one_lt_two
  ext d
  simp only [mem_box, mem_arc, mem_insert, mem_singleton]
  constructor
  · intro h
    have hne : ∀ ν ≠ μ, d ν = c ν := fun ν hν ↦ by simpa [hν, sub_eq_zero] using h ν
    have hμ := (h2 _).1 (by simpa using h μ)
    refine hμ.imp (fun hμ ↦ funext fun ν ↦ ?_) fun hμ ↦ funext fun ν ↦ ?_ <;>
      rcases eq_or_ne ν μ with rfl | hν
    · exact sub_eq_zero.1 hμ
    · exact hne ν hν
    · rw [Pi.add_apply, unit, Pi.single_eq_same, ← hμ, add_sub_cancel]
    · rw [Pi.add_apply, unit, Pi.single_eq_of_ne hν, add_zero, hne ν hν]
  · intro hd ν
    split_ifs with hν
    · subst hν
      refine (h2 _).2 (hd.imp ?_ ?_) <;> rintro rfl <;> simp [unit]
    · rcases hd with rfl | rfl <;> simp [unit, hν]

end Cubes

namespace CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- The refinement of a nonempty box is connected. -/
theorem isConn_refine_box (h : g.side ∣ G.side) (b : G.Idx) {t : Fin 4 → ℕ} (ht : ∀ μ, 0 < t μ) :
    IsConn (refine g G (box b t)) := by
  obtain ⟨a, ha⟩ := exists_refine_box_eq h b t
  rw [ha]
  exact isConn_box ⟨a, mem_box.2 fun μ ↦ by
    simpa using ⟨⟨g.side_pos, Nat.le_of_dvd G.side_pos h⟩, ht μ⟩⟩

/-- **The refinement of a connected union is connected** (Core, `def:localisation`(i)): a connected
union of cubes of the coarser grid `G` is a connected union of cubes of `g`. -/
theorem IsConn.refine (h : g.side ∣ G.side) {X : Finset G.Idx} (hX : Cubes.IsConn X) :
    Cubes.IsConn (refine g G X) := by
  have hchild : ∀ Q : G.Idx, ∃ c : g.Idx, parent g G c = Q := fun Q ↦
    ⟨g.cubeOf (G.centre Q), by rw [parent_cubeOf h, cubeOf_centre]⟩
  -- two cubes which share a wall form a box
  have hpair : ∀ (Q : G.Idx) (μ : Fin 4),
      Cubes.IsConn (CubeGrid.refine g G {Q, Q + unit _ μ}) := fun Q μ ↦ by
    rw [← box_ite_two_one]
    exact isConn_refine_box h Q fun ν ↦ by split_ifs <;> omega
  have hsub : ∀ {Q Q' : G.Idx}, Q ∈ X → Q' ∈ X →
      CubeGrid.refine g G {Q, Q'} ⊆ CubeGrid.refine g G X := fun hQ hQ' ↦
    refine_mono (insert_subset hQ (singleton_subset_iff.2 hQ'))
  obtain ⟨Q₀, hQ₀⟩ := hX.nonempty
  obtain ⟨c₀, rfl⟩ := hchild Q₀
  refine isConn_of_linked (mem_refine.2 hQ₀) fun c hc ↦ ?_
  have key : ∀ Q, Linked X (parent g G c₀) Q → ∀ c, parent g G c = Q →
      Linked (CubeGrid.refine g G X) c₀ c := fun Q hQ ↦ by
    induction hQ with
    | refl =>
      intro c hc
      have hone := isConn_refine_box h (parent g G c₀) (t := fun _ ↦ 1) fun _ ↦ one_pos
      rw [box_one] at hone
      exact (hone.linked (mem_refine.2 (mem_singleton_self _))
        (mem_refine.2 (mem_singleton.2 hc))).mono (refine_mono (singleton_subset_iff.2 hQ₀))
    | @tail Q Q' _ hQQ' ih =>
      rintro c rfl
      obtain ⟨hadj, hQX, hcX⟩ := hQQ'
      obtain ⟨d, rfl⟩ := hchild Q
      refine (ih d rfl).trans (Linked.mono ?_ (hsub hQX hcX))
      obtain ⟨-, ⟨μ, s⟩, hs⟩ := hadj
      have hd : d ∈ CubeGrid.refine g G {parent g G d, parent g G c} := by simp [mem_refine]
      have hc : c ∈ CubeGrid.refine g G {parent g G d, parent g G c} := by simp [mem_refine]
      refine Cubes.IsConn.linked ?_ hd hc
      cases s
      · have he : parent g G d = parent g G c + unit _ μ := by rw [hs]; simp [wallNbr, unit]
        rw [pair_comm, he]
        exact hpair _ μ
      · have he : parent g G c = parent g G d + unit _ μ := by rw [hs]; simp [wallNbr, unit]
        rw [he]
        exact hpair _ μ
  exact key _ (hX.linked hQ₀ (mem_refine.1 hc)) c rfl

end CubeGrid

end CoreLean.WilsonLoop
