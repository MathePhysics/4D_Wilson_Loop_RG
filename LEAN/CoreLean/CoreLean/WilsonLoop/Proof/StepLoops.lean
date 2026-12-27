module

public import CoreLean.WilsonLoop.Geometry
public import CoreLean.WilsonLoop.Core.InsertionGroups
public import CoreLean.WilsonLoop.Proof.Refine
public import CoreLean.WilsonLoop.Core.SiteSets
public import CoreLean.WilsonLoop.Proof.CubesAlongArc
public import CoreLean.WilsonLoop.Proof.RefineLift
public import CoreLean.WilsonLoop.Proof.RefineMul
public import CoreLean.WilsonLoop.Proof.SquareProperties
public import CoreLean.WilsonLoop.Proof.TorusDist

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
* `CoreLean.WilsonLoop.IsStepLoops.card_placeCubes_arc_le`: [WL] `lem:cubes-along-arc`.
* `CoreLean.WilsonLoop.IsStepLoops.exists_dinf_le_of_mem_placeCubes_extend`: a cube which meets
  the window of an arc lies within `e` of the arc.
* `CoreLean.WilsonLoop.IsStepLoops.card_traversalsMeeting_le`: a cube meets at most `4 Λ̄ M`
  traversals ([WL] `sec:count`, the preamble).
* `CoreLean.WilsonLoop.CyclicArc.card_image_div_le`,
  `CoreLean.WilsonLoop.IsStepLoops.card_placeTraversals_arc_le`: an arc of `N` fine bonds meets
  at most `N / s + 2` traversals.
* `CoreLean.WilsonLoop.IsStepLoops.length_eq`, `CoreLean.WilsonLoop.IsStepLoops.eq_bonds_refine`:
  the fine loops are the loops of the step refined `s` times.
* `CoreLean.WilsonLoop.IsStepLoops.mono`: a lower bound on the lengths can be weakened.
* `CoreLean.WilsonLoop.IsStepLoops.refine`: the loops at a step, read on the lattice of an
  earlier step, with the lengths of [WL] `eq:lengths-at-step`.

## References

* [WL] `sec:count`, `lem:stopping-index`, `eq:lengths-at-step`, `lem:square-properties`,
  `lem:cubes-along-arc`.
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
read on the lattice `s` times finer (`refinePath`, the bonds transported along `h : s m = n` by
`Bond.cast`); their chord–arc constants are at most `Λ`, their segments have at least `a` bonds,
and two of them are at `ℓ^∞`-distance at least `a` on the torus.  In [WL] the step is `k + 1`,
`s = L^{k+1}`, `Λ = Λ̄` and `a = L² M`. -/
structure IsStepLoops (γ : κ → List (Bond n)) (s m : ℕ) [NeZero m] (h : s * m = n)
    (ℓ : κ → Loop m) (Λ : ℝ) (a : ℕ) : Prop where
  eq_refinePath : ∀ c, γ c = (refinePath s (ℓ c).bonds).map (Bond.cast h)
  chordArcLE : ∀ c, (ℓ c).ChordArcLE Λ
  le_shortestSegment : ∀ c, a ≤ (ℓ c).shortestSegment
  le_dist : ∀ c c', c ≠ c' → ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' → ∀ z z' : Fin 4 → ℤ,
    (a : ℝ) ≤ dist ((ℓ c).point t + periodShift m z) ((ℓ c').point t' + periodShift m z')

namespace IsStepLoops

variable {m s : ℕ} [NeZero m] {γ : κ → List (Bond n)} {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ}
  {a : ℕ}

/-- **A fine loop has `s` fine bonds per bond of the loop of the step.** -/
theorem length_eq (hγ : IsStepLoops γ s m h ℓ Λ a) (c : κ) :
    (γ c).length = s * (ℓ c).perimeter := by
  rw [hγ.eq_refinePath c, List.length_map, length_refinePath, Loop.perimeter]

/-- **The fine loops are the loops of the step refined `s` times**, when the fine lattice is the
lattice `s m` itself (`h = rfl`). -/
theorem eq_bonds_refine {γ : κ → List (Bond (s * m))} (hγ : IsStepLoops γ s m rfl ℓ Λ a)
    (hs : 0 < s) (c : κ) : γ c = ((ℓ c).refine s hs).bonds :=
  (hγ.eq_refinePath c).trans (Bond.map_cast_rfl _)

end IsStepLoops

/-! ### Sites of the loops and their points -/

/-- **Two sites of a cube of side `M s` on refined loops are at most `M` apart** on the torus of
the coarse lattice: the loops refined `s` times are the loops scaled by `s`. -/
theorem Loop.torusDist_point_div_le_of_cubeOf_eq {m s : ℕ} [NeZero m] (hs : 0 < s)
    (g : CubeGrid (s * m)) {M : ℕ} (hg : g.side = M * s) {C C' : Loop m} {j j' : ℕ}
    (hj : g.cubeOf ((C.refine s hs).siteAt j) = g.cubeOf ((C'.refine s hs).siteAt j')) :
    torusDist m (C.point (j / s)) (C'.point (j' / s)) ≤ M := by
  have : NeZero (s * m) := ⟨(Nat.mul_pos hs (NeZero.pos m)).ne'⟩
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have e := Loop.torusDist_point_natCast (C.refine s hs) (C'.refine s hs) j j'
  rw [Loop.point_refine_eq C s hs (Nat.cast_nonneg j), Loop.point_refine_eq C' s hs
    (Nat.cast_nonneg j'), torusDist_smul hs] at e
  have hd : (s : ℝ) * torusDist m (C.point (j / s)) (C'.point (j' / s)) ≤ M * s := by
    rw [e]
    calc _ ≤ ((g.side - 1 : ℕ) : ℝ) := by exact_mod_cast g.dinf_le_side_sub_one hj
      _ ≤ M * s := by rw [hg]; exact_mod_cast Nat.sub_le _ _
  exact le_of_mul_le_mul_left (by linarith) hsR

/-- **A traversal which meets a cube has a site in the cube**: for the loops of a step refined
`s ≥ 1` times, a traversal `(c, t)` of `s` fine bonds which meets the cube `Δ` is a bond of the
loop of the step, `t < P(ℓ_c)`, and the cube contains the site of the refined loop at an arc
length `j ∈ [t s, t s + s]`. -/
theorem IsStepLoops.exists_cubeOf_siteAt_eq_of_mem_traversalsMeeting [DecidableEq κ]
    [Fintype κ] {m s : ℕ} [NeZero m] {γ : κ → List (Bond (s * m))} {ℓ : κ → Loop m} {Λ : ℝ}
    {a : ℕ} (hγ : IsStepLoops γ s m rfl ℓ Λ a) (hs : 0 < s) (g : CubeGrid (s * m))
    {Δ : g.Idx} {t : κ × ℕ} (ht : t ∈ traversalsMeeting g γ s Δ) :
    t.2 < (ℓ t.1).perimeter ∧ ∃ j, t.2 * s ≤ j ∧ j ≤ t.2 * s + s ∧
      g.cubeOf (((ℓ t.1).refine s hs).siteAt j) = Δ := by
  have : NeZero (s * m) := ⟨(Nat.mul_pos hs (NeZero.pos m)).ne'⟩
  obtain ⟨⟨c, p⟩, hp, rfl⟩ := mem_image.1 ht
  have hΔ : Δ ∈ g.bondCubes ((γ c).get p) := (mem_filter.1 hp).2
  clear hp ht
  have hpl : (p : ℕ) < s * (ℓ c).perimeter := hγ.length_eq c ▸ p.isLt
  refine ⟨Nat.div_lt_of_lt_mul hpl, ?_⟩
  dsimp only
  clear hpl
  revert p
  rw [hγ.eq_bonds_refine hs c]
  intro p hΔ
  obtain ⟨j, hj1, hj2, hj⟩ :=
    ((ℓ c).refine s hs).exists_cubeOf_siteAt_eq_of_mem_bondCubes g p.isLt hΔ
  have h1 := Nat.div_add_mod (p : ℕ) s
  have h2 := Nat.mod_lt (p : ℕ) hs
  refine ⟨j, ?_, ?_, hj⟩ <;> rw [mul_comm] <;> omega

namespace IsStepLoops

variable {m s : ℕ} [NeZero m] {γ : κ → List (Bond n)} {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ}
  {a : ℕ}

/-- **The chord–arc bound is at least `2`** ([WL] `eq:torus-lengths`: `Λ(C) = max(2, …)`), if
there is a loop. -/
theorem two_le [Nonempty κ] (hγ : IsStepLoops γ s m h ℓ Λ a) : 2 ≤ Λ :=
  (hγ.chordArcLE (Classical.arbitrary κ)).1

/-- **[WL] `lem:cubes-along-arc`**, on the fine lattice: an arc of `N` fine bonds of a loop meets
at most `8 N / G + 16 N / (a s) + 32` cubes of a grid of side `G`, the segments of the refined
loop having at least `a s` fine bonds (`Loop.card_biUnion_bondCubes_le` gives the sharper
`N / G + 2 N / (a s) + 4`). -/
theorem card_placeCubes_arc_le (hγ : IsStepLoops γ s m h ℓ Λ a) (ha : 0 < a) (g : CubeGrid n)
    (c : κ) (A : CyclicArc (γ c).length) :
    (#(placeCubes g γ (CyclicArc.places ⟨c, A⟩)) : ℝ) ≤
      8 * A.len / g.side + 16 * A.len / (a * s) + 32 := by
  classical
  subst h
  have hN : (0 : ℝ) ≤ A.len := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : A.len = 0 := Nat.le_zero.1 (A.len_le.trans_eq ((hγ.length_eq c).trans (zero_mul _)))
    simp [placeCubes, CyclicArc.places, CyclicArc.positions, this]
  have : NeZero (s * m) := ⟨(Nat.mul_pos hs (NeZero.pos m)).ne'⟩
  have he : placeCubes g γ (CyclicArc.places ⟨c, A⟩) =
      A.positions.biUnion fun p ↦ g.bondCubes ((γ c).get p) := by
    ext Δ
    simp [placeCubes, CyclicArc.places]
  have key : (#(A.positions.biUnion fun p ↦ g.bondCubes ((γ c).get p)) : ℝ) ≤
      A.len / g.side + 2 * A.len / (a * s) + 4 := by
    -- the loop `γ c` is the loop `ℓ c` refined `s` times
    clear he hN
    revert A
    rw [hγ.eq_bonds_refine hs c]
    intro A
    refine (((ℓ c).refine s hs).card_biUnion_bondCubes_le g A).trans ?_
    have has : (0 : ℝ) < a * s := by positivity
    have hle : (a * s : ℝ) ≤ ((ℓ c).refine s hs).shortestSegment := by
      rw [Loop.shortestSegment_refine]
      exact_mod_cast (by nlinarith [hγ.le_shortestSegment c] : a * s ≤ s * (ℓ c).shortestSegment)
    gcongr
  rw [he]
  refine key.trans ?_
  have hG : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  have hs' : (0 : ℝ) ≤ a * s := by positivity
  have h1 : (A.len : ℝ) / g.side ≤ 8 * A.len / g.side := by
    rw [mul_div_assoc]; nlinarith [div_nonneg hN hG.le]
  have h2 : 2 * (A.len : ℝ) / (a * s) ≤ 16 * A.len / (a * s) :=
    div_le_div_of_nonneg_right (by linarith) hs'
  linarith

/-- **A cube which meets the window of an arc lies near the arc** ([WL] `lem:cube-set-sizes`(i),
the window): a cube which meets a fine bond of an arc of a loop extended by `e` positions at each
end contains a site within `e` of an end site of a bond of the arc
(`Loop.exists_dinf_le_of_mem_bondCubes_extend`). -/
theorem exists_dinf_le_of_mem_placeCubes_extend [NeZero n] (hγ : IsStepLoops γ s m h ℓ Λ a)
    (g : CubeGrid n) (c : κ) {A : CyclicArc (γ c).length} (hA : 0 < A.len) (e : ℕ) {Δ : g.Idx}
    (hΔ : Δ ∈ placeCubes g γ (CyclicArc.places ⟨c, A.extend e⟩)) :
    ∃ p ∈ A.positions, ∃ x ∈ g.sites Δ,
      ∃ y ∈ ({((γ c).get p).site, ((γ c).get p).plus} : Finset (Site n)),
        Blocks.dinf x y ≤ e := by
  classical
  subst h
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact absurd (A.len_le.trans_eq ((hγ.length_eq c).trans (zero_mul _))) (by omega)
  obtain ⟨q, hq, hΔq⟩ := mem_biUnion.1 hΔ
  obtain ⟨q, hq', rfl⟩ := mem_map.1 hq
  change Fin (γ c).length at q
  change Δ ∈ g.bondCubes ((γ c).get q) at hΔq
  change q ∈ (A.extend e).positions at hq'
  clear hq hΔ
  -- the loop `γ c` is the loop `ℓ c` refined `s` times
  revert A q
  rw [hγ.eq_bonds_refine hs c]
  intro A hA q hΔ hq
  exact ((ℓ c).refine s hs).exists_dinf_le_of_mem_bondCubes_extend g hA e hq hΔ

/-- **A cube meets at most `4 Λ M` traversals** ([WL] `sec:count`, the preamble, from
`lem:stopping-index` and `lem:square-properties`(i)): for cubes of `M ≥ 1` bonds of the lattice of
the step, `M + 2 ≤ a`, a cube meets at most one loop, since two loops are `a` apart, and at most
`2 Λ (M + 1) ≤ 4 Λ M` of its bonds (`Loop.ChordArcLE.card_bonds_le`), the traversals of `s` fine
bonds.  There is a loop (`Nonempty κ`): without loops the hypotheses hold for every `Λ`, and the
bound fails for `Λ < 0`, a degenerate case. -/
theorem card_traversalsMeeting_le [DecidableEq κ] [Fintype κ] [Nonempty κ]
    (hγ : IsStepLoops γ s m h ℓ Λ a) (g : CubeGrid n) {M : ℕ} (hg : g.side = M * s) (hM : 1 ≤ M)
    (hMa : M + 2 ≤ a) (Δ : g.Idx) :
    (#(traversalsMeeting g γ s Δ) : ℝ) ≤ 4 * Λ * M := by
  classical
  have hΛ := hγ.two_le
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact absurd (hg ▸ g.odd_side) (by simp)
  subst h
  set T := traversalsMeeting g γ s Δ
  rcases T.eq_empty_or_nonempty with hT | ⟨t₀, ht₀⟩
  · rw [hT, card_empty, Nat.cast_zero]
    positivity
  have key := fun t (ht : t ∈ T) ↦ hγ.exists_cubeOf_siteAt_eq_of_mem_traversalsMeeting hs g ht
  -- the traversals which meet the cube lie on one loop
  have hone : ∀ t ∈ T, t.1 = t₀.1 := by
    intro t ht
    by_contra hne
    obtain ⟨-, j, hj1, hj2, hj⟩ := key t ht
    obtain ⟨-, j₀, hj₀1, hj₀2, hj₀⟩ := key t₀ ht₀
    have hd := Loop.torusDist_point_div_le_of_cubeOf_eq hs g hg (hj.trans hj₀.symm)
    obtain ⟨k, hk⟩ := exists_dist_le_torusDist (n := m) ((ℓ t.1).point (j / s))
      ((ℓ t₀.1).point (j₀ / s))
    have := hγ.le_dist t.1 t₀.1 hne (j / s) (j₀ / s) (by positivity) (by positivity) 0 k
    rw [periodShift_zero, add_zero] at this
    have : (a : ℝ) ≤ M := this.trans (hk.trans hd)
    have : (M + 2 : ℝ) ≤ a := by exact_mod_cast hMa
    linarith
  -- and they are bonds of that loop which meet a set of diameter `M`
  set c₀ := t₀.1
  set S := T.image Prod.snd
  have hTS : T ⊆ S.image (Prod.mk c₀) := fun t ht ↦
    mem_image.2 ⟨t.2, mem_image_of_mem _ ht, by rw [← hone t ht]⟩
  have hmem : ∀ i ∈ S, (c₀, i) ∈ T := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hi
    rwa [← hone t ht]
  let τ : ℕ → ℝ := fun i ↦ if hi : (c₀, i) ∈ T then ((key _ hi).2.choose : ℝ) / s else 0
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hτ : ∀ i ∈ S, (i : ℝ) ≤ τ i ∧ τ i ≤ i + 1 := by
    intro i hi
    have hi' := hmem i hi
    simp only [τ, hi', ↓reduceDIte]
    obtain ⟨h1, h2, -⟩ := (key _ hi').2.choose_spec
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hsR]
      exact_mod_cast h1
    · rw [div_le_iff₀ hsR]
      have : (((key _ hi').2.choose : ℕ) : ℝ) ≤ i * s + s := by exact_mod_cast h2
      linarith
  have hd : ∀ i ∈ S, ∀ i' ∈ S,
      torusDist m ((ℓ c₀).point (τ i)) ((ℓ c₀).point (τ i')) ≤ M := by
    intro i hi i' hi'
    simp only [τ, hmem i hi, hmem i' hi', ↓reduceDIte]
    exact Loop.torusDist_point_div_le_of_cubeOf_eq hs g hg
      ((key _ (hmem i hi)).2.choose_spec.2.2.trans (key _ (hmem i' hi')).2.choose_spec.2.2.symm)
  have hS : ∀ i ∈ S, i < (ℓ c₀).perimeter := fun i hi ↦ (key _ (hmem i hi)).1
  calc (#T : ℝ) ≤ #S := by exact_mod_cast (card_le_card hTS).trans card_image_le
    _ ≤ 2 * Λ * (M + 1) := (hγ.chordArcLE c₀).card_bonds_le (by positivity) S hS τ hτ hd
    _ ≤ 4 * Λ * M := by nlinarith

/-- **An arc meets at most `N / s + 2` traversals** of `s` fine bonds: `s` divides the
length of the loop, which is the loop of the step refined `s` times (`IsStepLoops.eq_refinePath`),
so that the traversals do not straddle the end of the loop. -/
theorem card_placeTraversals_arc_le [DecidableEq κ] (hγ : IsStepLoops γ s m h ℓ Λ a) (c : κ)
    (A : CyclicArc (γ c).length) :
    (#(placeTraversals γ s (CyclicArc.places ⟨c, A⟩)) : ℝ) ≤ A.len / s + 2 := by
  have hdvd : s ∣ (γ c).length := hγ.length_eq c ▸ dvd_mul_right _ _
  refine le_trans ?_ (A.card_image_div_le hdvd)
  have he : placeTraversals γ s (CyclicArc.places ⟨c, A⟩) =
      (A.positions.image fun p : Fin _ ↦ (p : ℕ) / s).image (Prod.mk c) := by
    ext t
    simp [placeTraversals, CyclicArc.places]
  rw [he]
  exact_mod_cast card_image_le

/-! ### Weaker lengths and finer lattices -/

/-- **A lower bound on the lengths can be weakened**: the loops at a step whose segments and
distances are at least `a` have them at least `a' ≤ a`. -/
theorem mono {a' : ℕ} (hγ : IsStepLoops γ s m h ℓ Λ a) (ha : a' ≤ a) :
    IsStepLoops γ s m h ℓ Λ a' where
  eq_refinePath := hγ.eq_refinePath
  chordArcLE := hγ.chordArcLE
  le_shortestSegment c := ha.trans (hγ.le_shortestSegment c)
  le_dist c c' hc t t' ht ht' z z' :=
    (Nat.cast_le.2 ha).trans (hγ.le_dist c c' hc t t' ht ht' z z')

/-- **The loops at a step, read on a finer lattice**: if the fine loops are the loops `ℓ c` of a
lattice with `m` sites per side refined `t = s r` times, they are the loops `ℓ c` refined `r`
times, on the lattice with `r m` sites per side, refined `s` times; the chord–arc bound is the
same, and the lengths `a` are `r` times as large ([WL] `eq:lengths-at-step`).  In [WL] the loops
at the step `k + 1` give those at a step `k' ≤ k + 1`, with `t = L^{k + 1}`, `s = L^{k'}` and
`r = L^{k + 1 - k'}`. -/
theorem refine {r t : ℕ} {h : t * m = n} (hγ : IsStepLoops γ t m h ℓ Λ a) (hst : s * r = t)
    (hr : 0 < r) [NeZero (r * m)] :
    IsStepLoops γ s (r * m) (by rw [← Nat.mul_assoc, hst, h]) (fun c ↦ (ℓ c).refine r hr) Λ
      (r * a) where
  eq_refinePath c :=
    (hγ.eq_refinePath c).trans (map_cast_refinePath_refinePath hst _ h _).symm
  chordArcLE c := (Loop.chordArcLE_refine_iff _ r hr).2 (hγ.chordArcLE c)
  le_shortestSegment c := by
    rw [Loop.shortestSegment_refine]
    exact Nat.mul_le_mul_left r (hγ.le_shortestSegment c)
  le_dist c c' hc t t' ht ht' z z' := by
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    rw [Loop.point_refine_eq _ r hr ht, Loop.point_refine_eq _ r hr ht', periodShift_mul,
      periodShift_mul, ← smul_add, ← smul_add, dist_smul₀, Real.norm_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hγ.le_dist c c' hc _ _ (div_nonneg ht hrR.le)
      (div_nonneg ht' hrR.le) z z') hrR.le

end IsStepLoops

end CoreLean.WilsonLoop
