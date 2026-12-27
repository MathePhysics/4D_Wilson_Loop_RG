module

public import CoreLean.WilsonLoop.Core.CyclicArcExtend
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.Proof.CornerCount
public import CoreLean.WilsonLoop.Proof.ChordBelowArc

/-!
# The cubes along an arc of a loop

[WL] `lem:cubes-along-arc` bounds the number of the cubes of a partition of `ℝ⁴` into cubes of
side `M'` which an arc of `n` bonds of a loop meets: the arc consists of at most `n / s(C) + 2`
straight pieces, and a straight piece of `n_i` bonds meets at most `8 (n_i / M' + 2)` closed cubes.
This file proves the statement for the cubes of a grid of the torus
(`CoreLean.WilsonLoop.CubeGrid`), a bond meeting the cubes of its two end sites
(`CubeGrid.bondCubes`).  Since the sites of the lattice lie in exactly one cube of a grid, the
count is sharper: a straight piece of `n_i` bonds meets at most `n_i / M' + 2` cubes, and an arc
of `n` bonds at most `n / M' + 2 n / s(C) + 4`.

## Main statements

* `CoreLean.WilsonLoop.card_image_blockIdx_add_le`: `d + 1` consecutive points of the circle meet
  at most `d / s + 2` arcs of `s` points.
* `CoreLean.WilsonLoop.Loop.siteAt_eq_add_of_forall_not_isCornerAt`: along a run of bonds without
  corner the sites `x_m` move in the direction of the run.
* `CoreLean.WilsonLoop.Loop.card_image_cubeOf_siteAt_le_of_forall_not_isCornerAt`: the sites of a
  straight run of `d` bonds lie in at most `d / M' + 2` cubes.
* `CoreLean.WilsonLoop.Loop.card_image_cubeOf_siteAt_Icc_le`: the sites of an arc of `N` bonds
  with `K` corners lie in at most `N / M' + 2 (K + 1)` cubes.
* `CoreLean.WilsonLoop.Loop.card_biUnion_bondCubes_le`: [WL] `lem:cubes-along-arc`, an arc of `N`
  bonds meets at most `N / M' + 2 N / s(C) + 4` cubes.
* `CoreLean.WilsonLoop.Loop.exists_dinf_le_of_mem_bondCubes_extend`: a cube which meets a bond of
  an arc extended by `e` positions at each end lies within `e` of an end site of a bond of the arc
  ([WL] `lem:cube-set-sizes`(i), the window).

## References

* [WL] `lem:cubes-along-arc`, `prop:loops-on-torus`(v), `lem:cube-set-sizes`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Arcs of the circle met by consecutive points -/

/-- The arc of `s` points of a natural number `x`, read on the circle `ℤ / n ℤ`, `n = s m`, is
`⌊(x + (s - 1) / 2) / s⌋` modulo `m`. -/
theorem blockIdx_natCast {n m s : ℕ} [NeZero m] (h : s * m = n) (x : ℕ) :
    blockIdx s m (x : ZMod n) = (((x + (s - 1) / 2) / s : ℕ) : ZMod m) := by
  subst h
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [blockIdx]
  have hx : x + (s - 1) / 2 = (x % (s * m) + (s - 1) / 2) + s * (m * (x / (s * m))) := by
    have := Nat.mod_add_div x (s * m)
    rw [← mul_assoc]
    omega
  rw [blockIdx, ZMod.val_natCast, hx, Nat.add_mul_div_left _ _ hs]
  simp

/-- **`d + 1` consecutive points of the circle meet at most `d / s + 2` arcs of `s` points**: the
points `v + i`, `i ≤ d`, of `ℤ / n ℤ`, `n = s m`. -/
theorem card_image_blockIdx_add_le {n m s : ℕ} [NeZero n] [NeZero m] (h : s * m = n) (v : ZMod n)
    (d : ℕ) : #((range (d + 1)).image fun i : ℕ ↦ blockIdx s m (v + (i : ZMod n))) ≤ d / s + 2 := by
  set k := (s - 1) / 2
  have hsub : (range (d + 1)).image (fun i : ℕ ↦ blockIdx s m (v + (i : ZMod n))) ⊆
      (Icc ((v.val + k) / s) ((v.val + d + k) / s)).image (Nat.cast : ℕ → ZMod m) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    have hi : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
    refine mem_image.2 ⟨(v.val + i + k) / s, mem_Icc.2 ⟨Nat.div_le_div_right (by omega),
      Nat.div_le_div_right (by omega)⟩, ?_⟩
    rw [← blockIdx_natCast h, Nat.cast_add, ZMod.natCast_zmod_val]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [Nat.card_Icc]
  have := Nat.add_div_le_div_add_div_add_one (v.val + k) d s
  rw [show v.val + d + k = v.val + k + d by ring]
  generalize d / s = D at *
  omega

namespace Loop

variable {n : ℕ} [NeZero n] (C : Loop n) (g : CubeGrid n)

/-! ### The cubes of the sites along a run of bonds -/

/-- **Along a run of bonds without corner the sites move in the direction of the run**: if no
lifted site `x̃_l`, `i < l < j`, lies over a corner, the site `x_m`, `i ≤ m ≤ j`, is `x_i`
displaced by `m - i` times the orientation of the bond `i`. -/
theorem siteAt_eq_add_of_forall_not_isCornerAt {i j : ℕ}
    (h : ∀ l, i < l → l < j → ¬ C.IsCornerAt l) {m : ℕ} (him : i ≤ m) (hmj : m ≤ j)
    (μ : Fin 4) :
    C.siteAt m μ =
      C.siteAt i μ + ((m - i : ℕ) : ZMod n) * (orientVec (C.orientAt i) μ : ZMod n) := by
  rw [← C.cast_liftSite_eq_siteAt, ← C.cast_liftSite_eq_siteAt,
    liftSite_eq_of_forall_not_isCornerAt h him hmj]
  simp

/-- **The sites of a straight run of `d` bonds lie in at most `d / M' + 2` cubes** of a grid of
side `M'`: the run moves in one coordinate, through at most `d / M' + 2` arcs
(`card_image_blockIdx_add_le`), and its other coordinates are constant. -/
theorem card_image_cubeOf_siteAt_le_of_forall_not_isCornerAt {u v : ℕ}
    (h : ∀ l, u < l → l < v → ¬ C.IsCornerAt l) :
    #((Icc u v).image fun j ↦ g.cubeOf (C.siteAt j)) ≤ (v - u) / g.side + 2 := by
  classical
  set d := v - u
  set o := C.orientAt u
  -- the coordinate of the run is `w + i` with `i ≤ d`
  obtain ⟨w, hw⟩ : ∃ w : ZMod n, ∀ j ∈ Icc u v, ∃ i ≤ d, C.siteAt j o.1 = w + (i : ZMod n) := by
    rcases orientVec_apply_self o with ho | ho
    · refine ⟨C.siteAt u o.1, fun j hj ↦ ?_⟩
      obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
      refine ⟨j - u, by omega, ?_⟩
      rw [C.siteAt_eq_add_of_forall_not_isCornerAt h hj1 hj2, ho]
      simp
    · refine ⟨C.siteAt u o.1 - d, fun j hj ↦ ?_⟩
      obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
      refine ⟨d - (j - u), by omega, ?_⟩
      rw [C.siteAt_eq_add_of_forall_not_isCornerAt h hj1 hj2, ho,
        Nat.cast_sub (show j - u ≤ d by omega)]
      push_cast
      ring
  have hsub : (Icc u v).image (fun j ↦ g.cubeOf (C.siteAt j)) ⊆
      ((range (d + 1)).image fun i : ℕ ↦ blockIdx g.side g.num (w + (i : ZMod n))).image
        (Function.update (g.cubeOf (C.siteAt u)) o.1) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    obtain ⟨i, hi, hji⟩ := hw j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    refine mem_image.2 ⟨_, mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩, funext fun σ ↦ ?_⟩
    by_cases hσ : σ = o.1
    · subst hσ
      simp [CubeGrid.cubeOf, hji]
    · rw [Function.update_of_ne hσ]
      simp [CubeGrid.cubeOf, C.siteAt_eq_add_of_forall_not_isCornerAt h hj1 hj2,
        orientVec_apply_ne (C.orientAt u) hσ]
  exact (card_le_card hsub).trans (card_image_le.trans (card_image_blockIdx_add_le
    g.side_mul_num w d))

/-- **The sites of an arc lie in few cubes**: the sites `x_j`, `p ≤ j ≤ p + N`, of an arc of `N`
bonds with `K` corners `x̃_l`, `p < l < p + N`, lie in at most `N / M' + 2 (K + 1)` cubes of a grid
of side `M'`, since the corners cut the arc into `K + 1` straight runs. -/
theorem card_image_cubeOf_siteAt_Icc_le (p N : ℕ) :
    #((Icc p (p + N)).image fun j ↦ g.cubeOf (C.siteAt j)) ≤
      N / g.side + 2 * (#{l ∈ Ioo p (p + N) | C.IsCornerAt l} + 1) := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  set K := {l ∈ Ioo p (p + N) | C.IsCornerAt l}
  rcases K.eq_empty_or_nonempty with hK | hK
  · have := C.card_image_cubeOf_siteAt_le_of_forall_not_isCornerAt g (u := p) (v := p + N)
      fun l h1 h2 hl ↦ (eq_empty_iff_forall_notMem.1 hK) l (mem_filter.2 ⟨mem_Ioo.2 ⟨h1, h2⟩, hl⟩)
    rw [Nat.add_sub_cancel_left] at this
    omega
  set c := K.max' hK
  have hc : c ∈ K := K.max'_mem hK
  obtain ⟨hc1, hc2⟩ := mem_Ioo.1 (mem_filter.1 hc).1
  -- the corners before `c`
  have hK' : #{l ∈ Ioo p (p + (c - p)) | C.IsCornerAt l} + 1 ≤ #K := by
    have : {l ∈ Ioo p (p + (c - p)) | C.IsCornerAt l} ⊆ K.erase c := by
      intro l hl
      obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
      obtain ⟨hl3, hl4⟩ := mem_Ioo.1 hl1
      exact mem_erase.2 ⟨by omega, mem_filter.2 ⟨mem_Ioo.2 ⟨hl3, by omega⟩, hl2⟩⟩
    have := card_le_card this
    rw [card_erase_of_mem hc] at this
    have := card_pos.2 hK
    omega
  have h1 := ih (c - p) (by omega)
  -- the run after `c`
  have h2 := C.card_image_cubeOf_siteAt_le_of_forall_not_isCornerAt g (u := c) (v := p + N)
    fun l hl1 hl2 hl ↦ absurd (K.le_max' l (mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, hl2⟩, hl⟩))
      (by omega)
  have hsplit : Icc p (p + N) ⊆ Icc p (p + (c - p)) ∪ Icc c (p + N) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    rcases le_total j c with hjc | hjc
    · exact mem_union_left _ (mem_Icc.2 ⟨hj1, by omega⟩)
    · exact mem_union_right _ (mem_Icc.2 ⟨hjc, hj2⟩)
  have hdiv := Nat.div_add_div_le_add_div (x := c - p) (y := p + N - c) (z := g.side)
  rw [show c - p + (p + N - c) = N by omega] at hdiv
  calc _ ≤ #((Icc p (p + (c - p)) ∪ Icc c (p + N)).image fun j ↦ g.cubeOf (C.siteAt j)) :=
        card_le_card (image_subset_image hsplit)
    _ ≤ #((Icc p (p + (c - p))).image fun j ↦ g.cubeOf (C.siteAt j)) +
          #((Icc c (p + N)).image fun j ↦ g.cubeOf (C.siteAt j)) := by
        rw [image_union]
        exact card_union_le _ _
    _ ≤ _ := by omega

/-! ### The cubes which an arc meets -/

omit [NeZero n] in
/-- **The cubes of a bond of a loop** are the cubes of its two end sites `x_q` and `x_{q+1}`, the
index read modulo the perimeter. -/
theorem bondCubes_getElem_mod (q : ℕ) :
    g.bondCubes (C.bonds[q % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)) =
      {g.cubeOf (C.siteAt q), g.cubeOf (C.siteAt (q + 1))} := by
  rw [CubeGrid.bondCubes, site_getElem_mod, plus_getElem_mod]

omit [NeZero n] in
/-- **A set which contains an end of a bond of a loop contains the site of the loop at an end of
the bond**: the site at the index `p` or `p + 1`. -/
theorem exists_siteAt_mem_of_ends_mem {p : ℕ} (hp : p < C.bonds.length) {S : Finset (Site n)}
    (hS : C.bonds[p].site ∈ S ∨ C.bonds[p].plus ∈ S) :
    ∃ j, p ≤ j ∧ j ≤ p + 1 ∧ C.siteAt j ∈ S := by
  rw [C.getElem_congr hp (Nat.mod_eq_of_lt hp).symm, site_getElem_mod, plus_getElem_mod] at hS
  rcases hS with h | h
  · exact ⟨p, le_rfl, Nat.le_succ p, h⟩
  · exact ⟨p + 1, Nat.le_succ p, le_rfl, h⟩

/-- **A cube which meets a bond of a loop contains the site of the loop at an end of the
bond**: the site at the index `p` or `p + 1`. -/
theorem exists_cubeOf_siteAt_eq_of_mem_bondCubes {p : ℕ} (hp : p < C.bonds.length)
    {Δ : g.Idx} (hΔ : Δ ∈ g.bondCubes C.bonds[p]) :
    ∃ j, p ≤ j ∧ j ≤ p + 1 ∧ g.cubeOf (C.siteAt j) = Δ := by
  obtain ⟨j, hj1, hj2, hj⟩ := C.exists_siteAt_mem_of_ends_mem hp (S := g.sites Δ) <| by
    rcases CubeGrid.mem_bondCubes.1 hΔ with h | h
    · exact .inl (CubeGrid.mem_sites.2 h.symm)
    · exact .inr (CubeGrid.mem_sites.2 h.symm)
  exact ⟨j, hj1, hj2, CubeGrid.mem_sites.1 hj⟩

/-- **[WL] `lem:cubes-along-arc`**, for the cubes of a grid of side `M'`: an arc of `N` bonds of a
loop meets at most `N / M' + 2 N / s(C) + 4` cubes.  This is sharper than [WL]'s
`8 N / M' + 16 N / s(C) + 32`, because a bond meets the cubes of its end sites and a site lies in
one cube of the grid (in [WL] the closed cubes of `ℝ⁴` overlap on their faces). -/
theorem card_biUnion_bondCubes_le (A : CyclicArc C.bonds.length) :
    (#(A.positions.biUnion fun p ↦ g.bondCubes (C.bonds.get p)) : ℝ) ≤
      A.len / g.side + 2 * A.len / C.shortestSegment + 4 := by
  classical
  set p := (A.start : ℕ)
  set N := A.len
  set K := {l ∈ Ioo p (p + N) | C.IsCornerAt l}
  have hsub : A.positions.biUnion (fun q ↦ g.bondCubes (C.bonds.get q)) ⊆
      (Icc p (p + N)).image fun j ↦ g.cubeOf (C.siteAt j) := by
    intro Δ hΔ
    obtain ⟨q, hq, hΔ⟩ := mem_biUnion.1 hΔ
    obtain ⟨i, hi, rfl⟩ := CyclicArc.mem_positions.1 hq
    have e : C.bonds.get (A.pos i) = C.bonds[(p + i) % C.bonds.length]'(Nat.mod_lt _
        C.perimeter_pos) := rfl
    rw [e, bondCubes_getElem_mod] at hΔ
    rcases mem_insert.1 hΔ with rfl | hΔ
    · exact mem_image.2 ⟨p + i, mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
    · exact mem_image.2 ⟨p + i + 1, mem_Icc.2 ⟨by omega, by omega⟩, (mem_singleton.1 hΔ).symm⟩
  have hcount := C.card_image_cubeOf_siteAt_Icc_le g p N
  have hcorner := C.card_corners_sub_one_mul_le K fun l hl ↦ by
    obtain ⟨hl1, hl2⟩ := mem_filter.1 hl
    obtain ⟨hl3, hl4⟩ := mem_Ioo.1 hl1
    exact ⟨hl2, hl3.le, hl4.le⟩
  have hs : (0 : ℝ) < C.shortestSegment := by exact_mod_cast C.shortestSegment_pos
  have hK : (#K : ℝ) ≤ N / C.shortestSegment + 1 := by
    rw [div_add_one hs.ne', le_div_iff₀ hs]
    rw [Nat.sub_mul, one_mul] at hcorner
    have : #K * C.shortestSegment ≤ N + C.shortestSegment := by omega
    exact_mod_cast this
  have hN : ((N / g.side : ℕ) : ℝ) ≤ N / g.side := Nat.cast_div_le
  calc (#(A.positions.biUnion fun q ↦ g.bondCubes (C.bonds.get q)) : ℝ)
      ≤ #((Icc p (p + N)).image fun j ↦ g.cubeOf (C.siteAt j)) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ((N / g.side + 2 * (#K + 1) : ℕ) : ℝ) := by exact_mod_cast hcount
    _ ≤ N / g.side + 2 * N / C.shortestSegment + 4 := by
        push_cast
        rw [mul_div_assoc]
        linarith

/-- **A cube which meets a bond of an extended arc lies near the arc** ([WL]
`lem:cube-set-sizes`(i), the window): if the arc `A` has a bond, a cube which meets a bond of its
extension `A.extend e` by `e` positions at each end contains a site within `e` of an end site of a
bond of `A`. -/
theorem exists_dinf_le_of_mem_bondCubes_extend {A : CyclicArc C.bonds.length} (hA : 0 < A.len)
    (e : ℕ) {q : Fin C.bonds.length} (hq : q ∈ (A.extend e).positions) {Δ : g.Idx}
    (hΔ : Δ ∈ g.bondCubes (C.bonds.get q)) :
    ∃ p ∈ A.positions, ∃ x ∈ g.sites Δ,
      ∃ y ∈ ({(C.bonds.get p).site, (C.bonds.get p).plus} : Finset (Site n)),
        Blocks.dinf x y ≤ e := by
  set B := A.extend e
  obtain ⟨i, hi, rfl⟩ := CyclicArc.mem_positions.1 hq
  -- the cube contains the site `x_{b + i + δ}`, `b` the start of the extension
  have e1 : C.bonds.get (B.pos i) =
      C.bonds[((B.start : ℕ) + i) % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos) := rfl
  rw [e1, bondCubes_getElem_mod] at hΔ
  obtain ⟨δ, hδ, hx⟩ : ∃ δ ≤ 1, g.cubeOf (C.siteAt (B.start + i + δ)) = Δ := by
    rcases mem_insert.1 hΔ with h | h
    · exact ⟨0, zero_le_one, h.symm⟩
    · exact ⟨1, le_rfl, (mem_singleton.1 h).symm⟩
  -- an end `δ'` of a bond `j` of the arc within `e` positions of it
  have hB : B.len ≤ A.len + 2 * e := A.len_extend_le e
  obtain ⟨j, hj, δ', hδ', hd⟩ : ∃ j < A.len, ∃ δ' ≤ 1,
      (i + δ ≤ j + e + δ' ∧ j + e + δ' ≤ i + δ + e) ∨
        (j + e + δ' ≤ i + δ ∧ i + δ ≤ j + e + δ' + e) := by
    by_cases h1 : i + δ ≤ e
    · exact ⟨0, hA, 0, zero_le_one, Or.inl ⟨by omega, by omega⟩⟩
    by_cases h2 : i + δ < e + A.len
    · exact ⟨i + δ - e, by omega, 0, zero_le_one, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨A.len - 1, by omega, 1, le_rfl, Or.inr ⟨by omega, by omega⟩⟩
  have e2 : C.bonds.get (A.pos j) =
      C.bonds[((B.start : ℕ) + (j + e)) % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos) := by
    rw [← A.pos_extend_add e j]
    rfl
  refine ⟨A.pos j, CyclicArc.pos_mem_positions hj, _, CubeGrid.mem_sites.2 hx,
    C.siteAt (B.start + (j + e) + δ'), ?_, ?_⟩
  · rw [e2, site_getElem_mod, plus_getElem_mod]
    interval_cases δ' <;> simp
  · rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (C.dinf_siteAt_le (by omega)).trans (by omega)
    · rw [Blocks.dinf_comm]
      exact (C.dinf_siteAt_le (by omega)).trans (by omega)

end Loop

end CoreLean.WilsonLoop
