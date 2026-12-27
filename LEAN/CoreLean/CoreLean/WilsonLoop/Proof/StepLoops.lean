module

public import CoreLean.WilsonLoop.Geometry
public import CoreLean.WilsonLoop.Core.InsertionGroups
public import CoreLean.WilsonLoop.Proof.Refine

/-!
# The loops of a term read at a step

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:count`) counts the
cubes and the traversals along the loops of a term at the step `k + 1` from three properties of
the loops on the lattice of that step, which `lem:stopping-index` provides: their chord–arc
constants are at most `Λ̄`, their segments have at least `a = L² M` bonds, and two of them are at
`ℓ^∞`-distance at least `a`.  The loops of a term are read on the fine lattice, as cyclic lists
of fine bonds: the loops of the lattice of the step refined `s` times, `s = L^{k+1}`.

This file records these properties (`CoreLean.WilsonLoop.IsStepLoops`) and states the two counts
of the preamble of `sec:count` which follow from them: an arc of `n` fine bonds meets at most
`8 n / G + 16 n / (a s) + 32` cubes of side `G` (`lem:cubes-along-arc`), and a cube of side `M s`
meets at most `4 Λ̄ M` traversals (`lem:stopping-index` and `lem:square-properties`(i)).

## Main definitions

* `CoreLean.WilsonLoop.IsStepLoops`: the fine loops `γ` are the loops `ℓ` of the lattice of a
  step, refined `s` times, with chord–arc constants at most `Λ`, segments of at least `a` bonds,
  and at distances of at least `a` from each other.
* `CoreLean.WilsonLoop.placeCubes`, `CoreLean.WilsonLoop.placeTraversals`,
  `CoreLean.WilsonLoop.traversalsMeeting`: the cubes of a grid which meet a fine bond at a set of
  places, the traversals at a set of places, and the traversals which meet a cube.

## Main statements

* `CoreLean.WilsonLoop.card_le_mul_card_placeTraversals`: a traversal of `s` fine bonds holds
  at most `s` places.
* `CoreLean.WilsonLoop.IsStepLoops.two_le`: the chord–arc bound is at least `2`.
* `CoreLean.WilsonLoop.IsStepLoops.card_placeCubes_arc_le`: [WL] `lem:cubes-along-arc`
  (`sorry`).
* `CoreLean.WilsonLoop.IsStepLoops.card_traversalsMeeting_le`: a cube meets at most `4 Λ̄ M`
  traversals ([WL] `sec:count`, the preamble; `sorry`).
* `CoreLean.WilsonLoop.CyclicArc.card_image_div_le`,
  `CoreLean.WilsonLoop.IsStepLoops.card_placeTraversals_arc_le`: an arc of `N` fine bonds meets
  at most `N / s + 2` traversals.

## References

* [WL] `sec:count`, `lem:stopping-index`, `lem:square-properties`, `lem:cubes-along-arc`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {n : ℕ} {κ : Type*}

/-! ### Cubes and traversals at places of the loops -/

/-- **An arc meets at most `N / s + 2` blocks of `s` positions**, if `s` divides the number `P`
of the positions: the blocks of the positions `(start + i) mod P`, `i < N`, are the blocks of
the positions `start + i` read modulo `P / s`, and these meet at most `(N - 1) / s + 2` blocks. -/
theorem CyclicArc.card_image_div_le {P s : ℕ} (hs : s ∣ P) (A : CyclicArc P) :
    (#(A.positions.image fun p : Fin P ↦ (p : ℕ) / s) : ℝ) ≤ A.len / s + 2 := by
  obtain ⟨Q, rfl⟩ := hs
  rcases Nat.eq_zero_or_pos A.len with h0 | hlen
  · simp [CyclicArc.positions, h0]
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · exact absurd A.start.pos (by simp)
  set u := (A.start : ℕ) / s
  set v := ((A.start : ℕ) + A.len - 1) / s
  have hsub : A.positions.image (fun p : Fin _ ↦ (p : ℕ) / s) ⊆ (Icc u v).image (· % Q) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨i, hi, rfl⟩ := CyclicArc.mem_positions.1 hp
    refine mem_image.2 ⟨((A.start : ℕ) + i) / s, mem_Icc.2 ⟨Nat.div_le_div_right (by omega),
      Nat.div_le_div_right (by omega)⟩, ?_⟩
    simp [CyclicArc.pos, Nat.mod_mul_right_div_self]
  have huv : u ≤ v := Nat.div_le_div_right (by omega)
  have hcard : #(A.positions.image fun p : Fin _ ↦ (p : ℕ) / s) ≤ v + 1 - u :=
    ((card_le_card hsub).trans card_image_le).trans (by simp)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  have hv : (v : ℝ) ≤ ((A.start : ℕ) + A.len - 1 : ℕ) / s := Nat.cast_div_le
  have hu : ((A.start : ℕ) : ℝ) / s < u + 1 := by
    rw [div_lt_iff₀ hs']
    exact_mod_cast (by simpa [mul_comm] using Nat.lt_mul_div_succ (A.start : ℕ) hs0)
  have h1 : (((A.start : ℕ) + A.len - 1 : ℕ) : ℝ) = (A.start : ℕ) + A.len - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h1] at hv
  calc (#(A.positions.image fun p : Fin _ ↦ (p : ℕ) / s) : ℝ) ≤ ((v + 1 - u : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = v + 1 - u := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    _ ≤ A.len / s + 2 := by
        have : ((A.start : ℕ) + A.len - 1 : ℝ) / s = (A.start : ℕ) / s + A.len / s - 1 / s := by
          field_simp
        have : (0 : ℝ) ≤ 1 / s := by positivity
        linarith

section Places

variable (g : CubeGrid n) (γ : κ → List (Bond n))

/-- **The cubes of a grid which meet a fine bond at a set of places of the loops**: the cubes of
the ends of the bonds (`CubeGrid.bondCubes`).  `InsertionGroup.arcCubes` is the case of the places
of a group. -/
def placeCubes (S : Finset (Σ c, Fin (γ c).length)) : Finset g.Idx :=
  S.biUnion fun p ↦ g.bondCubes ((γ p.1).get p.2)

theorem InsertionGroup.arcCubes_eq_placeCubes [DecidableEq κ] (W : InsertionGroup g γ) :
    W.arcCubes = placeCubes g γ W.places :=
  rfl

variable {g γ} in
theorem placeCubes_mono {S T : Finset (Σ c, Fin (γ c).length)} (h : S ⊆ T) :
    placeCubes g γ S ⊆ placeCubes g γ T :=
  biUnion_subset_biUnion_of_subset_left _ h

variable [DecidableEq κ]

/-- **The traversals at a set of places of the loops**, for traversals of `s` fine bonds: the
traversals `(c, ⌊p / s⌋)` of the places `(c, p)`.  `InsertionGroup.traversalsAt` is the case of
the places of a group (`InsertionGroup.traversalsAt_eq_placeTraversals`). -/
def placeTraversals (s : ℕ) (S : Finset (Σ c, Fin (γ c).length)) : Finset (κ × ℕ) :=
  S.image fun p ↦ (p.1, p.2 / s)

/-- **The traversals which meet a cube** of the grid, of `s` fine bonds: those with a fine bond
which meets the cube. -/
def traversalsMeeting [Fintype κ] (s : ℕ) (Δ : g.Idx) : Finset (κ × ℕ) :=
  placeTraversals γ s (univ.filter fun p ↦ Δ ∈ g.bondCubes ((γ p.1).get p.2))

theorem InsertionGroup.traversals_eq_placeTraversals (W : InsertionGroup g γ) (M : ℕ) :
    W.traversals M = placeTraversals γ (g.side / M) W.places :=
  rfl

variable {g γ}

/-- **A traversal holds at most `s` places**: a set of places meets at least `#S / s` traversals
of `s` fine bonds. -/
theorem card_le_mul_card_placeTraversals {s : ℕ} (hs : 0 < s)
    (S : Finset (Σ c, Fin (γ c).length)) : #S ≤ s * #(placeTraversals γ s S) := by
  refine card_le_mul_card_image _ _ fun t _ ↦ ?_
  calc #{p ∈ S | (p.1, (p.2 : ℕ) / s) = t}
      ≤ #(Ico (t.2 * s) (t.2 * s + s)) := by
        refine card_le_card_of_injOn (fun p ↦ (p.2 : ℕ)) (fun p hp ↦ ?_) fun p hp q hq hpq ↦ ?_
        · obtain ⟨-, rfl⟩ := mem_filter.1 hp
          simp only [coe_Ico, Set.mem_Ico]
          constructor
          · exact Nat.div_mul_le_self _ _
          · have := Nat.lt_div_mul_add (a := (p.2 : ℕ)) hs
            linarith
        · obtain ⟨-, hp⟩ := mem_filter.1 (mem_coe.1 hp)
          obtain ⟨-, hq⟩ := mem_filter.1 (mem_coe.1 hq)
          have h1 : p.1 = q.1 := congrArg Prod.fst (hp.trans hq.symm)
          obtain ⟨c, p⟩ := p
          obtain ⟨c', q⟩ := q
          obtain rfl : c = c' := h1
          simp only at hpq
          rw [Fin.val_inj.1 hpq]
    _ = s := by simp

/-- **The traversals at a set of places meet the cubes of the places**: each of them meets a cube
of a set which contains the cubes of the places. -/
theorem placeTraversals_subset_biUnion [Fintype κ] {s : ℕ} {S : Finset (Σ c, Fin (γ c).length)}
    {Q : Finset g.Idx} (hS : placeCubes g γ S ⊆ Q) :
    placeTraversals γ s S ⊆ Q.biUnion (traversalsMeeting g γ s) := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
  obtain ⟨Δ, hΔ⟩ := g.bondCubes_nonempty ((γ p.1).get p.2)
  exact mem_biUnion.2 ⟨Δ, hS (mem_biUnion.2 ⟨p, hp, hΔ⟩),
    mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hΔ⟩)⟩

end Places

/-! ### The loops at a step -/

/-- **The loops of a term read at a step** ([WL] `sec:count`, the preamble; `lem:stopping-index`):
the fine loops `γ c` are the loops `ℓ c` of the lattice of the step, with `m` sites per side,
read on the lattice `s` times finer (`refinePath`); their chord–arc constants are at most `Λ`,
their segments have at least `a` bonds, and two of them are at `ℓ^∞`-distance at least `a` on the
torus.  In [WL] the step is `k + 1`, `s = L^{k+1}`, `Λ = Λ̄` and `a = L² M`. -/
structure IsStepLoops (γ : κ → List (Bond n)) (s m : ℕ) [NeZero m] (h : s * m = n)
    (ℓ : κ → Loop m) (Λ : ℝ) (a : ℕ) : Prop where
  eq_refinePath : ∀ c, γ c = h ▸ refinePath s (ℓ c).bonds
  chordArcLE : ∀ c, (ℓ c).ChordArcLE Λ
  le_shortestSegment : ∀ c, a ≤ (ℓ c).shortestSegment
  le_dist : ∀ c c', c ≠ c' → ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' → ∀ z z' : Fin 4 → ℤ,
    (a : ℝ) ≤ dist ((ℓ c).point t + periodShift m z) ((ℓ c').point t' + periodShift m z')

namespace IsStepLoops

variable {m s : ℕ} [NeZero m] {γ : κ → List (Bond n)} {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ}
  {a : ℕ}

/-- **The chord–arc bound is at least `2`** ([WL] `eq:torus-lengths`: `Λ(C) = max(2, …)`), if
there is a loop. -/
theorem two_le [Nonempty κ] (hγ : IsStepLoops γ s m h ℓ Λ a) : 2 ≤ Λ :=
  (hγ.chordArcLE (Classical.arbitrary κ)).1

/-- **[WL] `lem:cubes-along-arc`**, on the fine lattice (`sorry`): an arc of `N` fine bonds of a
loop meets at most `8 N / G + 16 N / (a s) + 32` cubes of a grid of side `G`, the segments having
at least `a s` fine bonds. -/
theorem card_placeCubes_arc_le (hγ : IsStepLoops γ s m h ℓ Λ a) (ha : 0 < a) (g : CubeGrid n)
    (c : κ) (A : CyclicArc (γ c).length) :
    (#(placeCubes g γ (CyclicArc.places ⟨c, A⟩)) : ℝ) ≤
      8 * A.len / g.side + 16 * A.len / (a * s) + 32 := by
  sorry

/-- **A cube meets at most `4 Λ M` traversals** ([WL] `sec:count`, the preamble, from
`lem:stopping-index` and `lem:square-properties`(i); `sorry`): for cubes of `M ≥ 1` bonds of the
lattice of the step, `M + 2 ≤ a`, a cube meets at most one loop, and at most `2 Λ (M + 1)` of its
bonds, the traversals of `s` fine bonds. -/
theorem card_traversalsMeeting_le [DecidableEq κ] [Fintype κ] (hγ : IsStepLoops γ s m h ℓ Λ a)
    (g : CubeGrid n) {M : ℕ} (hg : g.side = M * s) (hM : 1 ≤ M) (hMa : M + 2 ≤ a) (Δ : g.Idx) :
    (#(traversalsMeeting g γ s Δ) : ℝ) ≤ 4 * Λ * M := by
  sorry

/-- **An arc meets at most `N / s + 2` traversals** of `s` fine bonds: `s` divides the
length of the loop, which is the loop of the step refined `s` times (`IsStepLoops.eq_refinePath`),
so that the traversals do not straddle the end of the loop. -/
theorem card_placeTraversals_arc_le [DecidableEq κ] (hγ : IsStepLoops γ s m h ℓ Λ a) (c : κ)
    (A : CyclicArc (γ c).length) :
    (#(placeTraversals γ s (CyclicArc.places ⟨c, A⟩)) : ℝ) ≤ A.len / s + 2 := by
  have hdvd : s ∣ (γ c).length := by
    subst h
    rw [hγ.eq_refinePath c, length_refinePath]
    exact dvd_mul_right _ _
  refine le_trans ?_ (A.card_image_div_le hdvd)
  have he : placeTraversals γ s (CyclicArc.places ⟨c, A⟩) =
      (A.positions.image fun p : Fin _ ↦ (p : ℕ) / s).image (Prod.mk c) := by
    simp [placeTraversals, CyclicArc.places, map_eq_image, image_image, Function.comp_def]
    rfl
  rw [he]
  exact_mod_cast card_image_le

end IsStepLoops

end CoreLean.WilsonLoop
