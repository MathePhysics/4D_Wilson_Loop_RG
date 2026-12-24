module

public import CoreLean.WilsonLoop.Geometry

@[expose] public section

/-!
# The corners of a loop

This file proves [WL] `lem:corners`(i) and (ii) for the loops of `CoreLean.WilsonLoop.Loop`: a
loop which does not wind has as many bonds of an orientation as of the opposite one, and at
every corner the incoming and the outgoing orientation are perpendicular.  A loop on the torus
may wind around it, but the argument of [WL] applies as it stands: two consecutive bonds of
opposite orientations would make the loop visit a site twice.

## Main results

* `CoreLean.WilsonLoop.Loop.plus_getElem`: consecutive bonds of a loop, the indices being read
  modulo the perimeter.
* `CoreLean.WilsonLoop.Loop.dir_ne_of_orient_ne`: two consecutive bonds of different
  orientations have different directions.
* `CoreLean.WilsonLoop.Loop.dir_ne_of_mem_corners`: [WL] `lem:corners`(ii).
* `CoreLean.WilsonLoop.Loop.liftSite_perimeter_sub`: the displacement of the lift after one turn,
  which is `n` times the winding vector, in terms of the numbers of bonds of each orientation.
* `CoreLean.WilsonLoop.Loop.count_orients_eq`: [WL] `lem:corners`(i), for a loop which does not
  wind.
-/

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

namespace Loop

variable (C : Loop n)

/-- A loop has a bond.  The statement is about the list of the bonds, whose length is the
perimeter `C.perimeter` by definition. -/
theorem perimeter_pos : 0 < C.bonds.length := lt_of_lt_of_le (by norm_num) C.three_le

/-- There are as many orientations as bonds. -/
@[simp]
theorem length_orients : C.orients.length = C.perimeter := by
  simp [orients, perimeter]

/-- There are as many sites as bonds. -/
@[simp]
theorem length_sites : C.sites.length = C.perimeter := by
  simp [sites, perimeter]

/-- The bond `i` of a loop ends where the bond `i + 1` begins, the indices being read modulo the
perimeter. -/
theorem plus_getElem (i : ℕ) (hi : i < C.bonds.length) :
    (C.bonds[i]).plus =
      (C.bonds[(i + 1) % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).site := by
  have hi' : i < (C.bonds.rotate 1).length := by simpa using hi
  have hmem : (C.bonds[i], (C.bonds.rotate 1)[i]) ∈ C.bonds.zip (C.bonds.rotate 1) := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp⟩
  have h := C.closed _ hmem
  simpa [List.getElem_rotate] using h

/-- The initial sites of the bonds with different indices are different. -/
theorem site_getElem_ne {i j : ℕ} (hi : i < C.bonds.length) (hj : j < C.bonds.length)
    (hij : i ≠ j) : (C.bonds[i]).site ≠ (C.bonds[j]).site := by
  intro h
  have hnd := C.nodup
  rw [List.nodup_iff_injective_getElem] at hnd
  have := @hnd ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using h)
  exact hij (by simpa using this)

/-- Two consecutive bonds of a loop do not have opposite orientations, because the loop visits
no site twice and has at least three bonds: if their orientations differ, then so do their
directions ([WL] `lem:corners`(ii)). -/
theorem dir_ne_of_orient_ne (i : ℕ) (hi : i < C.bonds.length)
    (h : (C.bonds[i]).orient ≠
      (C.bonds[(i + 1) % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).orient) :
    (C.bonds[i]).dir ≠
      (C.bonds[(i + 1) % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).dir := by
  intro hdir
  have hP := C.three_le
  have hlt1 : (i + 1) % C.bonds.length < C.bonds.length := Nat.mod_lt _ C.perimeter_pos
  have hlt2 : ((i + 1) % C.bonds.length + 1) % C.bonds.length < C.bonds.length :=
    Nat.mod_lt _ C.perimeter_pos
  have h1 := C.plus_getElem i hi
  have h2 := C.plus_getElem ((i + 1) % C.bonds.length) hlt1
  -- the bond `i + 1` is the reverse of the bond `i`, so that it ends where the bond `i` begins
  have hback : (C.bonds[(i + 1) % C.bonds.length]).plus = (C.bonds[i]).site := by
    have hpos : (C.bonds[i]).pos ≠ (C.bonds[(i + 1) % C.bonds.length]).pos := by
      intro hpos
      exact h (Prod.ext hdir hpos)
    unfold Bond.plus at h1 ⊢
    rw [← h1, ← hdir]
    cases hb : (C.bonds[i]).pos <;> cases hb' : (C.bonds[(i + 1) % C.bonds.length]).pos
    · exact absurd (hb.trans hb'.symm) hpos
    · simp
    · simp
    · exact absurd (hb.trans hb'.symm) hpos
  refine C.site_getElem_ne hlt2 hi ?_ (by rw [← h2, hback])
  rcases Nat.lt_or_ge (i + 1) C.bonds.length with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    rcases Nat.lt_or_ge (i + 2) C.bonds.length with hlt' | hge'
    · rw [Nat.mod_eq_of_lt hlt']
      omega
    · have : i + 1 + 1 = C.bonds.length := by omega
      rw [this, Nat.mod_self]
      omega
  · have : i + 1 = C.bonds.length := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
    omega

/-- **[WL] `lem:corners`(ii)**: at every corner of a loop the incoming and the outgoing
orientation are perpendicular, that is, their directions differ. -/
theorem dir_ne_of_mem_corners {c : (Fin 4 × Bool) × (Fin 4 × Bool)}
    (hc : c ∈ C.corners) : c.1.1 ≠ c.2.1 := by
  obtain ⟨hzip, hne⟩ := List.mem_filter.1 hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hzip
  have hi' : i < C.bonds.length := by simpa [Loop.orients] using hi
  have hne' : (C.bonds[i]).orient ≠
      (C.bonds[(i + 1) % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).orient := by
    simpa [Loop.orients, List.getElem_rotate] using hne
  simpa [Loop.orients, List.getElem_rotate, Bond.orient] using C.dir_ne_of_orient_ne i hi' hne'

/-! ### The orientations of a loop whose lift is closed ([WL] `lem:corners`(i)) -/

/-- A sum over the indices of a list is the sum of the list. -/
theorem sum_range_getD {α M : Type*} [AddCommMonoid M] (l : List α) (g : α → M) (d : α) :
    ∑ j ∈ Finset.range l.length, g (l.getD j d) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm, ← ih]
    simp

/-- The component `μ` of the sum of the displacements of a list of orientations is the number of
the orientations `e_μ` minus the number of the orientations `-e_μ`. -/
theorem sum_orientVec_apply (l : List (Fin 4 × Bool)) (μ : Fin 4) :
    (l.map orientVec).sum μ = (l.count (μ, true) : ℤ) - l.count (μ, false) := by
  induction l with
  | nil => simp
  | cons o l ih =>
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons, List.count_cons]
    obtain ⟨ν, b⟩ := o
    by_cases hν : ν = μ
    · subst hν
      cases b <;> simp [orientVec] <;> ring
    · have h1 : ((ν, b) == (μ, true)) = false := by simp [hν]
      have h2 : ((ν, b) == (μ, false)) = false := by simp [hν]
      have h3 : orientVec (ν, b) μ = 0 := by
        unfold orientVec
        cases b <;> simp [Ne.symm hν]
      rw [h1, h2, h3]
      simp

/-- The lift of a loop after one turn: the sum of the displacements of its bonds. -/
theorem liftSite_perimeter_sub (μ : Fin 4) :
    C.liftSite C.perimeter μ - C.liftSite 0 μ =
      (C.orients.count (μ, true) : ℤ) - C.orients.count (μ, false) := by
  have hlen := C.length_orients
  have h : ∑ j ∈ Finset.range C.perimeter, orientVec (C.orientAt j) =
      (C.orients.map orientVec).sum := by
    rw [← sum_range_getD C.orients orientVec (0, true), hlen]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [orientAt, Nat.mod_eq_of_lt (Finset.mem_range.1 hj)]
  simp only [liftSite, Finset.range_zero, Finset.sum_empty, Pi.add_apply]
  rw [h, sum_orientVec_apply]
  simp

/-- **[WL] `lem:corners`(i)**: a loop whose lift is closed, that is, which does not wind around
the torus, has as many bonds of orientation `e_μ` as of orientation `-e_μ`. -/
theorem count_orients_eq (h : C.liftSite C.perimeter = C.liftSite 0) (μ : Fin 4) :
    C.orients.count (μ, true) = C.orients.count (μ, false) := by
  have h1 := C.liftSite_perimeter_sub μ
  rw [h, sub_self] at h1
  exact_mod_cast (sub_eq_zero.1 h1.symm)

end Loop

end WilsonLoop

end CoreLean
