module

public import CoreLean.WilsonLoop.Core.CyclicArcExtend
public import CoreLean.WilsonLoop.Core.CyclicArcHull
public import CoreLean.WilsonLoop.Core.InsertionCovariance
public import CoreLean.WilsonLoop.Core.LinfDiam
public import CoreLean.WilsonLoop.Core.TouchGraph
public import CoreLean.WilsonLoop.Proof.ChordArc
public import CoreLean.WilsonLoop.Proof.RefineLift
public import CoreLean.WilsonLoop.Proof.StepLoops

/-!
# Gaps between arcs of the fine loops — chord–arc estimate, windows, walks

The regrouping of [WL] `def:groups-of-step` adds, between the disjoint pieces of two tied
constituents on one loop, the shorter of the two arcs between them. [WL]
`lem:group-covering`(ii) bounds its length by `Λ̄ (d(c) + d(c'))` from the distance of the end
sites of the two pieces and puts it in the window of the constituent of larger diameter; (iii)
and (iv) use that its bonds join the cubes of the two pieces.  This file proves these facts for
arcs of the fine loops of a step, independently of the constituents.

## Main statements

* `CyclicArc.positions_shorterGap_subset_extend`: a gap of length at most `e` lies in the
  extension by `e` of either arc.
* `IsStepLoops.cyclicDist_le`: two bonds of a fine loop are at most `Λ̄` times the distance of
  their initial sites apart along the loop ([WL] `def:chord-arc`, `lem:arcs-around-set`(i)).
* `IsStepLoops.card_arcGap_le`: the arc added between two arcs whose start sites are within `D`
  has at most `⌊Λ̄ D⌋` bonds ([WL] `lem:group-covering`(ii)).
* `IsStepLoops.arcGap_subset_extend`: the shared estimate of [WL] `lem:group-covering`(ii):
  if the start sites of two arcs are within `r + r'`, `r' ≤ r`, the arc added between them lies
  in the first arc extended by `⌊2 Λ̄ r⌋`.
* `CyclicArc.reachableIn_cubeOf_startSite`, `CyclicArc.reachableIn_cubeOf_endSite`: the cubes
  of the bonds of an arc are joined through such cubes to the cubes of its end sites.
* `CyclicArc.exists_reachableIn_of_mem_arcGap`: the cubes of a bond of an added arc are joined,
  through the cubes of the added arc, to the cube of an end site of each of the two arcs.

## Implementation notes

Lengths are in fine bonds and distances in fine sites. The end sites of an arc are
`CyclicArc.startSite` and `CyclicArc.endSite`, as in [WL] `lem:group-covering`(i).

## References

[WL] `def:groups-of-step`, `def:chord-arc`, `lem:arcs-around-set`, `lem:group-covering`.
-/

public section

open Finset SimpleGraph

/-! ### Distances through a contact -/

namespace CoreLean.Blocks

variable {N : ℕ} [NeZero N] {B B' : Finset (Pt N)} {x y : Pt N}

/-- **Two sets with a common point**: a point of each are within the sum of the diameters
([WL] `lem:group-covering`(ii): "the two bodies have a common point, so that
`|x - x'|_∞ ≤ d(c) + d(c')`"). -/
theorem dinf_le_dinfDiam_add_of_mem (hx : x ∈ B) (hy : y ∈ B') {z : Pt N} (hz : z ∈ B)
    (hz' : z ∈ B') : dinf x y ≤ dinfDiam B + dinfDiam B' :=
  (dinf_triangle x z y).trans (add_le_add (dinf_le_dinfDiam hx hz) (dinf_le_dinfDiam hz' hy))

/-- **Two sets with neighbouring points**: a point of each are within the diameter of the
first, plus one for the contact, capped at half the period, plus the diameter of the second
([WL] `lem:group-covering`(ii), for a contact through a cube or a wall). -/
theorem dinf_le_min_add_dinfDiam_of_dinf_le_one (hx : x ∈ B) (hy : y ∈ B') {s t : Pt N}
    (hs : s ∈ B) (ht : t ∈ B') (hst : dinf s t ≤ 1) :
    dinf x y ≤ min (N / 2) (dinfDiam B + 1) + dinfDiam B' := by
  have h₁ := dinf_triangle x s t
  have h₂ := dinf_triangle x t y
  have h₃ := dinf_le_dinfDiam hx hs
  have h₄ := dinf_le_dinfDiam ht hy
  have h₅ := dinf_le_half x y
  omega

end CoreLean.Blocks

namespace CoreLean.WilsonLoop


/-! ### Gaps inside extensions -/

namespace CyclicArc

open Fin.NatCast Fin.CommRing

variable {P : ℕ} {a b : CyclicArc P} {e : ℕ}

/-- **A gap of length at most `e` lies in the extension by `e` of each of the two arcs** which
it separates ([WL] `lem:group-covering`(ii)): it begins right after the end of the first and
ends right before the start of the second. -/
theorem positions_gapAfter_subset_extend (h : (gapAfter a b).len ≤ e) :
    (gapAfter a b).positions ⊆ (a.extend e).positions ∧
      (gapAfter a b).positions ⊆ (b.extend e).positions := by
  have := a.start.neZero
  have mem (x : CyclicArc P) (q : Fin P) (i : ℕ) (hi : i < x.len + 2 * e)
      (he : (x.extend e).pos i = q) : q ∈ (x.extend e).positions := by
    rcases le_total P (x.len + 2 * e) with hl | hl
    · rw [mem_positions_iff_val_sub_lt, len_extend, min_eq_left hl]
      exact Fin.isLt _
    exact mem_positions.2 ⟨i, by rw [len_extend, min_eq_right hl]; exact hi, he⟩
  constructor
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := mem_positions.1 hq
    refine mem _ _ (a.len + i + e) (by omega) ?_
    rw [pos_extend_add, pos_eq_add, pos_eq_add, start_gapAfter, pos_eq_add, Nat.cast_add,
      add_assoc]
  intro q hq
  obtain ⟨i, hi, rfl⟩ := mem_positions.1 hq
  refine mem _ _ (e - (gapAfter a b).len + i) (by omega) ?_
  have e₁ := b.pos_extend_add e 0
  rw [zero_add, pos_zero, pos_eq_add] at e₁
  have e₂ := pos_len_gapAfter a b
  rw [pos_eq_add] at e₂
  rw [pos_eq_add, pos_eq_add, Nat.cast_add, Nat.cast_sub h, ← add_assoc, ← add_sub_assoc,
    e₁, ← e₂, add_sub_cancel_right]

/-- **The shorter gap, if of length at most `e`, lies in the extension by `e` of the first arc**
([WL] `lem:group-covering`(ii)); by `CyclicArc.shorterGap_comm` also in that of the second. -/
theorem positions_shorterGap_subset_extend (h : (shorterGap a b).len ≤ e) :
    (shorterGap a b).positions ⊆ (a.extend e).positions := by
  rcases shorterGap_eq_or a b with h' | h' <;> rw [h'] at h ⊢
  exacts [(positions_gapAfter_subset_extend h).1, (positions_gapAfter_subset_extend h).2]

/-- **An arc is added only between two arcs of one sequence.** -/
theorem exists_eq_some_of_mem_arcGap {κ : Type*} [DecidableEq κ] {P : κ → ℕ}
    {I J : Option (Σ c, CyclicArc (P c))} {p : Σ c, Fin (P c)} (hp : p ∈ arcGap I J) :
    ∃ I' J', I = some I' ∧ J = some J' := by
  rcases arcGap_eq_empty_or I J with he | ⟨c, a, b, hI, hJ, -⟩
  · rw [he] at hp
    exact absurd hp (notMem_empty _)
  exact ⟨_, _, hI, hJ⟩

end CyclicArc

/-! ### The chord–arc estimate on the fine loops -/

/-- **Two bonds of a loop are at most `Λ` times the distance of their initial sites apart along
the loop**, for a chord–arc constant at most `Λ` ([WL] `def:chord-arc`,
`lem:arcs-around-set`(i)); the distance along the loop is the shorter of the two cyclic
offsets of their positions. -/
theorem Loop.ChordArcLE.cyclicDist_le {n : ℕ} [NeZero n] {B : Loop n} {Λ : ℝ}
    (hB : B.ChordArcLE Λ) (u v : Fin B.bonds.length) :
    (min ((v - u : Fin B.bonds.length) : ℕ) ((u - v : Fin B.bonds.length) : ℕ) : ℝ) ≤
      Λ * Blocks.dinf (B.bonds.get u).site (B.bonds.get v).site := by
  have hsite (p : Fin B.bonds.length) : B.siteAt p = (B.bonds.get p).site := by
    simp [Loop.siteAt, Nat.mod_eq_of_lt p.isLt]
  have hd : torusDist n (B.point u.val) (B.point v.val) ≤
      Blocks.dinf (B.bonds.get u).site (B.bonds.get v).site := by
    rw [B.torusDist_point_natCast, hsite, hsite]
  refine le_of_eq_of_le ?_ (hB.arcDist_le u.isLt v.isLt hd)
  have hu := u.isLt
  have hv := v.isLt
  have key : (min ((v - u : Fin B.bonds.length) : ℕ) ((u - v : Fin B.bonds.length) : ℕ) : ℤ) =
      min |(u.val : ℤ) - v.val| (B.bonds.length - |(u.val : ℤ) - v.val|) := by
    rw [Fin.val_sub, Fin.val_sub, abs_eq_max_neg]
    rcases lt_trichotomy u.val v.val with hl | hl | hl
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hl, Nat.sub_add_cancel hv.le, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
  rw [Loop.arcDist, Loop.perimeter]
  exact_mod_cast key

namespace IsStepLoops

open CyclicArc

variable {n m s r₀ : ℕ} [NeZero n] [NeZero m] {κ : Type*} {γ : κ → List (Bond n)}
  {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ}

/-- **Two bonds of a fine loop are at most `Λ̄` times the distance of their initial sites apart
along the loop** ([WL] `def:chord-arc`, `lem:arcs-around-set`(i)): `Loop.ChordArcLE.cyclicDist_le`
for the loops of the step refined to the fine lattice. -/
theorem cyclicDist_le (hγ : IsStepLoops γ s m h ℓ Λ r₀) (c : κ) (u v : Fin (γ c).length) :
    (min ((v - u : Fin (γ c).length) : ℕ) ((u - v : Fin (γ c).length) : ℕ) : ℝ) ≤
      Λ * Blocks.dinf ((γ c).get u).site ((γ c).get v).site := by
  have hs : 0 < s := Nat.pos_of_mul_pos_right (h.symm ▸ NeZero.pos n : 0 < s * m)
  subst h
  have hc := (Loop.chordArcLE_refine_iff _ s hs).2 (hγ.chordArcLE c)
  generalize hL : γ c = L at u v
  obtain rfl : L = ((ℓ c).refine s hs).bonds := hL.symm.trans (hγ.eq_bonds_refine hs c)
  exact hc.cyclicDist_le u v

/-- **The shorter gap between two disjoint arcs of a fine loop is at most `Λ̄ D` long**, if a
bond of the one and a bond of the other have initial sites within `D` ([WL]
`lem:group-covering`(ii), the length bound of the added arc). -/
theorem len_shorterGap_le (hγ : IsStepLoops γ s m h ℓ Λ r₀) {c : κ}
    {a b : CyclicArc (γ c).length} (hab : Disjoint a.positions b.positions)
    {u v : Fin (γ c).length} (hu : u ∈ a.positions) (hv : v ∈ b.positions) {D : ℕ}
    (hd : Blocks.dinf ((γ c).get u).site ((γ c).get v).site ≤ D) :
    (shorterGap a b).len ≤ ⌊Λ * D⌋₊ := by
  have hΛ : 0 ≤ Λ := by linarith [(hγ.chordArcLE c).1]
  refine Nat.le_floor ?_
  calc ((shorterGap a b).len : ℝ)
      ≤ min (((v - u : Fin (γ c).length) : ℕ) : ℝ) (((u - v : Fin (γ c).length) : ℕ) : ℝ) := by
        have h := (len_shorterGap_lt hab hu hv).le
        rw [le_min_iff] at h ⊢
        exact_mod_cast h
    _ ≤ Λ * Blocks.dinf ((γ c).get u).site ((γ c).get v).site := hγ.cyclicDist_le c u v
    _ ≤ Λ * D := mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hΛ

/-- **[WL] `lem:group-covering`(ii), the length of the added arc**: if the start sites of two
nonempty arcs of the fine loops are within `D`, the arc added between them (`CyclicArc.arcGap`)
has at most `⌊Λ̄ D⌋` bonds. -/
theorem card_arcGap_le [DecidableEq κ] (hγ : IsStepLoops γ s m h ℓ Λ r₀)
    {I J : Σ c, CyclicArc (γ c).length} (hI : 0 < I.2.len) (hJ : 0 < J.2.len) {D : ℕ}
    (hd : Blocks.dinf (I.2.startSite (γ I.1)) (J.2.startSite (γ J.1)) ≤ D) :
    #(arcGap (some I) (some J)) ≤ ⌊Λ * D⌋₊ := by
  rcases arcGap_eq_empty_or (some I) (some J) with he | ⟨c, a, b, hI', hJ', hab, -⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  obtain rfl := Option.some_injective _ hI'
  obtain rfl := Option.some_injective _ hJ'
  simp only [arcGap_some_some, hab, ↓reduceIte, card_places]
  exact hγ.len_shorterGap_le hab (start_mem_positions hI) (start_mem_positions hJ) hd

/-- **The shared estimate of [WL] `lem:group-covering`(ii)**: if the start sites of two nonempty
arcs of the fine loops are within `r + r'`, with `r' ≤ r`, the arc added between them
(`CyclicArc.arcGap`) lies in the extension of the first arc by `⌊2 Λ̄ r⌋` bonds at each end. -/
theorem arcGap_subset_extend [DecidableEq κ] (hγ : IsStepLoops γ s m h ℓ Λ r₀)
    {I J : Σ c, CyclicArc (γ c).length} (hI : 0 < I.2.len) (hJ : 0 < J.2.len) {r r' : ℕ}
    (hd : Blocks.dinf (I.2.startSite (γ I.1)) (J.2.startSite (γ J.1)) ≤ r + r')
    (hr : r' ≤ r) :
    arcGap (some I) (some J) ⊆ places ⟨I.1, I.2.extend ⌊2 * Λ * r⌋₊⟩ := by
  have hlen := hγ.card_arcGap_le hI hJ hd
  rcases arcGap_eq_empty_or (some I) (some J) with he | ⟨c, a, b, hI', hJ', hab, -⟩
  · rw [he]
    exact empty_subset _
  obtain rfl := Option.some_injective _ hI'
  obtain rfl := Option.some_injective _ hJ'
  have hΛ : 0 ≤ Λ := by linarith [(hγ.chordArcLE c).1]
  simp only [arcGap_some_some, hab, ↓reduceIte, card_places] at hlen ⊢
  refine map_subset_map.2 (positions_shorterGap_subset_extend (hlen.trans (Nat.floor_mono ?_)))
  have : (r' : ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  nlinarith

/-- **The fine loops of a step are closed paths.** -/
theorem exists_isPathFromTo (hγ : IsStepLoops γ s m h ℓ Λ r₀) (c : κ) :
    ∃ x, IsPathFromTo x (γ c) x := by
  have hs : 0 < s := Nat.pos_of_mul_pos_right (h.symm ▸ NeZero.pos n : 0 < s * m)
  subst h
  rw [hγ.eq_bonds_refine hs c]
  exact ⟨_, (ℓ c).isPathFromTo_refinePath _⟩

end IsStepLoops

/-! ### Walks along arcs -/

namespace CyclicArc

open Cubes CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {γ : List (Bond n)} {x : Site n}
  {a b : CyclicArc γ.length} {X : Set g.Idx}

/-- **Along an arc, the cubes of each bond are joined to the cube of its start site** through
the cubes of its bonds ([WL] `lem:group-covering`(iii)–(iv)): consecutive bonds share a site,
and the cubes of one bond touch. -/
theorem reachableIn_cubeOf_startSite (hγ : IsPathFromTo x γ x)
    (hX : ∀ q ∈ a.positions, (g.bondCubes (γ.get q) : Set g.Idx) ⊆ X) {i : ℕ} (hi : i < a.len)
    {Δ : g.Idx} (hΔ : Δ ∈ g.bondCubes (γ.get (a.pos i))) :
    (touchGraph g.num).ReachableIn X Δ (g.cubeOf (a.startSite γ)) := by
  have join (j : ℕ) (hj : j < a.len) {d} (hd : d ∈ g.bondCubes (γ.get (a.pos j))) :
      (touchGraph g.num).ReachableIn X d (g.cubeOf (γ.get (a.pos j)).site) := by
    have hX' := hX _ (pos_mem_positions hj)
    have hs := g.cubeOf_site_mem_bondCubes (γ.get (a.pos j))
    rcases eq_or_ne d (g.cubeOf (γ.get (a.pos j)).site) with rfl | hne
    · exact .rfl
    exact (touchGraph_adj.2 ⟨hne, touch_of_adj (isClique_bondCubes _ hd hs hne)⟩).reachableIn
      (hX' hd) (hX' hs)
  induction i generalizing Δ with
  | zero => simpa only [pos_zero, startSite] using join 0 hi hΔ
  | succ i ih =>
    refine (join _ hi hΔ).trans (ih (by omega) ?_)
    rw [← plus_get_pos hγ]
    exact g.cubeOf_plus_mem_bondCubes _

/-- **Along a nonempty arc, the cubes of each bond are joined to the cube of its end site**
through the cubes of its bonds. -/
theorem reachableIn_cubeOf_endSite (hγ : IsPathFromTo x γ x)
    (hX : ∀ q ∈ a.positions, (g.bondCubes (γ.get q) : Set g.Idx) ⊆ X) {i : ℕ} (hi : i < a.len)
    {Δ : g.Idx} (hΔ : Δ ∈ g.bondCubes (γ.get (a.pos i))) :
    (touchGraph g.num).ReachableIn X Δ (g.cubeOf (a.endSite γ)) := by
  have hc := g.cubeOf_plus_mem_bondCubes (γ.get (a.pos (a.len - 1)))
  rw [← endSite_eq_plus hγ (by omega)] at hc
  exact (reachableIn_cubeOf_startSite hγ hX hi hΔ).trans
    (reachableIn_cubeOf_startSite hγ hX (by omega) hc).symm

/-- **The cubes of a bond of the gap from `a` to `b` are joined to the cubes of the end site of
`a` and of the start site of `b`** through the cubes of the gap: the gap begins where `a` ends
and ends where `b` begins. -/
theorem reachableIn_of_mem_gapAfter (hγ : IsPathFromTo x γ x)
    (hX : ∀ q ∈ (gapAfter a b).positions, (g.bondCubes (γ.get q) : Set g.Idx) ⊆ X)
    {q} (hq : q ∈ (gapAfter a b).positions) {Δ : g.Idx} (hΔ : Δ ∈ g.bondCubes (γ.get q)) :
    (touchGraph g.num).ReachableIn X Δ (g.cubeOf (a.endSite γ)) ∧
      (touchGraph g.num).ReachableIn X Δ (g.cubeOf (b.startSite γ)) := by
  obtain ⟨i, hi, rfl⟩ := mem_positions.1 hq
  refine ⟨reachableIn_cubeOf_startSite hγ hX hi hΔ, ?_⟩
  have h := reachableIn_cubeOf_endSite hγ hX hi hΔ
  rwa [endSite, pos_len_gapAfter] at h

/-- **The cubes of a bond of an added arc are joined to the cubes of an end site of each of the
two arcs** through the cubes of the added arc ([WL] `lem:group-covering`(iii)–(iv): "every arc
added between two pieces is a connected set which meets the bodies of the constituents concerned
at their end sites"). -/
theorem exists_reachableIn_of_mem_arcGap {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond n)}
    (hγ : ∀ c, ∃ x, IsPathFromTo x (γ c) x) {I J : Σ c, CyclicArc (γ c).length}
    (hX : ∀ q ∈ arcGap (some I) (some J), (g.bondCubes ((γ q.1).get q.2) : Set g.Idx) ⊆ X)
    {p} (hp : p ∈ arcGap (some I) (some J)) {Δ : g.Idx}
    (hΔ : Δ ∈ g.bondCubes ((γ p.1).get p.2)) :
    (∃ y ∈ ({I.2.startSite (γ I.1), I.2.endSite (γ I.1)} : Finset (Site n)),
        (touchGraph g.num).ReachableIn X Δ (g.cubeOf y)) ∧
      ∃ y ∈ ({J.2.startSite (γ J.1), J.2.endSite (γ J.1)} : Finset (Site n)),
        (touchGraph g.num).ReachableIn X Δ (g.cubeOf y) := by
  rcases arcGap_eq_empty_or (some I) (some J) with he | ⟨c, a, b, hI, hJ, -, hg⟩
  · rw [he] at hp
    exact absurd hp (notMem_empty _)
  obtain rfl := Option.some_injective _ hI
  obtain rfl := Option.some_injective _ hJ
  obtain ⟨x, hx⟩ := hγ c
  obtain ⟨c', q⟩ := p
  have mem {c : κ} {a : CyclicArc (γ c).length} {q : Fin (γ c).length} :
      (⟨c, q⟩ : Σ c, Fin (γ c).length) ∈ places ⟨c, a⟩ ↔ q ∈ a.positions := mem_places_mk
  rcases hg with hg | hg <;> rw [hg] at hp hX <;>
    obtain rfl : c' = c := fst_eq_of_mem_places hp
  · obtain ⟨h₁, h₂⟩ := reachableIn_of_mem_gapAfter hx (fun q hq ↦ hX ⟨c', q⟩ (mem.2 hq))
      (mem.1 hp) hΔ
    exact ⟨⟨_, by simp, h₁⟩, _, by simp, h₂⟩
  · obtain ⟨h₁, h₂⟩ := reachableIn_of_mem_gapAfter hx (fun q hq ↦ hX ⟨c', q⟩ (mem.2 hq))
      (mem.1 hp) hΔ
    exact ⟨⟨_, by simp, h₂⟩, _, by simp, h₁⟩

end CyclicArc

end CoreLean.WilsonLoop
