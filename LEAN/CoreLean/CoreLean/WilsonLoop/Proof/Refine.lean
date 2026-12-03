import CoreLean.WilsonLoop.Sanity.Gauge
import CoreLean.WilsonLoop.Proof.Corners

/-!
# A loop read on a finer lattice

Since the lattices `𝕋_K` are nested, a loop at level `q` is also a loop of every finer lattice
([WL] l.102).  This file proves that the path `CoreLean.WilsonLoop.refinePath r C.bonds` of the
lattice with `r n` sites per side visits no site twice, and defines the loop
`CoreLean.WilsonLoop.Loop.refine` which it forms.

## Main definitions

* `CoreLean.WilsonLoop.fineSite`: the sites of a bond read on the finer lattice.
* `CoreLean.WilsonLoop.Loop.refine`: a loop read on the lattice with `r` times as many sites per
  side.

## Main results

* `CoreLean.WilsonLoop.fineSite_eq_cases`: when two sites of bonds read on the finer lattice
  agree.
* `CoreLean.WilsonLoop.Loop.nodup_refinePath`: a loop read on the finer lattice visits no site
  twice.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- The site number `j` of a bond with the initial site `x`, the direction `μ`, and the sign
`pos`, read on the lattice with `r` times as many sites per side. -/
def fineSite (r : ℕ) (x : Site n) (μ : Fin 4) (pos : Bool) (j : ℕ) : Site (r * n) :=
  scaleSite r x + (if pos then (j : ℤ) else -(j : ℤ)) • unit (r * n) μ

/-- The inclusion of a lattice in a finer one is injective. -/
theorem scaleSite_injective [NeZero n] {r : ℕ} (hr : 0 < r) :
    Function.Injective (scaleSite r : Site n → Site (r * n)) := by
  intro x y h
  funext μ
  have h1 := congrFun h μ
  simp only [scaleSite] at h1
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  have hx : r * (x μ).val < r * n := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hr
  have hy : r * (y μ).val < r * n := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hr
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  exact ZMod.val_injective n (Nat.eq_of_mul_eq_mul_left hr h1)

/-- The coordinates of a site of the finer lattice on a bond, reduced modulo `r`. -/
theorem castHom_fineSite (r : ℕ) (x : Site n) (μ : Fin 4) (pos : Bool) (j : ℕ) (ν : Fin 4) :
    ZMod.castHom (dvd_mul_right r n) (ZMod r) (fineSite r x μ pos j ν) =
      if ν = μ then (if pos then (j : ZMod r) else -(j : ZMod r)) else 0 := by
  unfold fineSite scaleSite unit
  by_cases hν : ν = μ <;> cases pos <;> simp [hν]

/-- A natural number below `r` which vanishes modulo `r` is zero. -/
theorem eq_zero_of_natCast_eq_zero {r j : ℕ} (hj : j < r) (h : (j : ZMod r) = 0) : j = 0 :=
  Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff j r).1 h) hj

/-- When two sites of bonds read on the finer lattice agree: both are the images of one site of
the coarse lattice; or the two bonds have the same initial site and orientation, and the sites
have the same number; or the two bonds have opposite orientations and the initial site of one of
them is the final site of the other. -/
theorem fineSite_eq_cases [NeZero n] {r : ℕ} (hr : 0 < r) {x x' : Site n} {μ μ' : Fin 4}
    {p p' : Bool} {j j' : ℕ} (hj : j < r) (hj' : j' < r)
    (h : fineSite r x μ p j = fineSite r x' μ' p' j') :
    (j = 0 ∧ j' = 0 ∧ x = x') ∨ (μ = μ' ∧ p = p' ∧ j = j' ∧ x = x') ∨
      (μ = μ' ∧ p = true ∧ p' = false ∧ x' = x + unit n μ) ∨
      (μ = μ' ∧ p = false ∧ p' = true ∧ x = x' + unit n μ) := by
  have hcast : ∀ ν : Fin 4,
      (if ν = μ then (if p then (j : ZMod r) else -(j : ZMod r)) else 0) =
        if ν = μ' then (if p' then (j' : ZMod r) else -(j' : ZMod r)) else 0 := by
    intro ν
    rw [← castHom_fineSite, ← castHom_fineSite, h]
  have hzero : ∀ {i : ℕ}, i < r → (if p then (i : ZMod r) else -(i : ZMod r)) = 0 → i = 0 := by
    intro i hi h0
    cases p <;> simp at h0 <;> exact eq_zero_of_natCast_eq_zero hi h0
  have hzero' : ∀ {i : ℕ}, i < r →
      (if p' then (i : ZMod r) else -(i : ZMod r)) = 0 → i = 0 := by
    intro i hi h0
    cases p' <;> simp at h0 <;> exact eq_zero_of_natCast_eq_zero hi h0
  by_cases hj0 : j = 0
  · -- the first site is the image of a site of the coarse lattice
    subst hj0
    have hj'0 : j' = 0 := by
      have := hcast μ'
      simp only [if_true] at this
      refine hzero' hj' ?_
      rw [← this]
      split_ifs <;> simp
    subst hj'0
    refine Or.inl ⟨rfl, rfl, scaleSite_injective hr ?_⟩
    simpa [fineSite] using h
  · have hμ : μ = μ' := by
      by_contra hne
      have := hcast μ
      simp only [if_true, if_neg hne] at this
      exact hj0 (hzero hj this)
    subst hμ
    have hμ := hcast μ
    simp only [if_true] at hμ
    have hj'0 : j' ≠ 0 := by
      rintro rfl
      exact hj0 (hzero hj (by rw [hμ]; split_ifs <;> simp))
    right
    by_cases hp : p = p'
    · -- the same orientation
      subst hp
      have hjj' : j = j' := by
        have h1 : (j : ZMod r) = (j' : ZMod r) := by
          cases p <;> simpa using hμ
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h1
        exact h1
      subst hjj'
      refine Or.inl ⟨rfl, rfl, rfl, scaleSite_injective hr ?_⟩
      simpa [fineSite] using h
    · -- opposite orientations: `j + j' = r`
      have hsum : j + j' = r := by
        have h1 : ((j + j' : ℕ) : ZMod r) = 0 := by
          push_cast
          rcases p with _ | _ <;> rcases p' with _ | _
          · exact absurd rfl hp
          · have h' : -(j : ZMod r) = j' := by simpa using hμ
            rw [← h']
            ring
          · have h' : (j : ZMod r) = -j' := by simpa using hμ
            rw [h']
            ring
          · exact absurd rfl hp
        have h2 := (ZMod.natCast_eq_zero_iff (j + j') r).1 h1
        have h3 : 0 < j + j' := by omega
        have h4 := Nat.le_of_dvd h3 h2
        obtain ⟨c, hc⟩ := h2
        have : c = 1 := by
          rcases c with _ | _ | c
          · omega
          · rfl
          · nlinarith
        rw [this, mul_one] at hc
        exact hc
      have hr' : ((j : ℤ) + j') • unit (r * n) μ = scaleSite r (unit n μ) := by
        rw [scaleSite_unit]
        have : ((j : ℤ) + j') = ((r : ℕ) : ℤ) := by exact_mod_cast hsum
        rw [this, natCast_zsmul]
      right
      rcases p with _ | _ <;> rcases p' with _ | _
      · exact absurd rfl hp
      · -- `p = false`, `p' = true`
        refine Or.inr ⟨rfl, rfl, rfl, scaleSite_injective hr ?_⟩
        rw [scaleSite_add, ← hr']
        simp only [fineSite, Bool.false_eq_true, ite_false, ite_true] at h
        linear_combination (norm := module) h
      · -- `p = true`, `p' = false`
        refine Or.inl ⟨rfl, rfl, rfl, scaleSite_injective hr ?_⟩
        rw [scaleSite_add, ← hr']
        simp only [fineSite, Bool.false_eq_true, ite_false, ite_true] at h
        linear_combination (norm := module) (-1 : ℤ) • h
      · exact absurd rfl hp

/-- The initial sites of the bonds of a bond read on the finer lattice. -/
theorem map_site_refineBond (r : ℕ) (b : Bond n) :
    (refineBond r b).map Bond.site = (List.range r).map (fineSite r b.site b.dir b.pos) := by
  simp [refineBond, fineSite, Function.comp_def]

/-- A path read on the finer lattice has `r` times as many bonds. -/
@[simp]
theorem length_refinePath (r : ℕ) (γ : List (Bond n)) :
    (refinePath r γ).length = r * γ.length := by
  induction γ with
  | nil => simp
  | cons b γ ih =>
    rw [refinePath_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
    simp [refineBond]

namespace Loop

variable (C : Loop n)

/-- A loop does not turn back: a bond which begins where another one ends does not have the
opposite orientation. -/
theorem not_backtrack {i i' : ℕ} (hi : i < C.bonds.length) (hi' : i' < C.bonds.length)
    (hs : (C.bonds[i']).site = (C.bonds[i]).plus) (hd : (C.bonds[i]).dir = (C.bonds[i']).dir)
    (hp : (C.bonds[i]).pos ≠ (C.bonds[i']).pos) : False := by
  have hplus := C.plus_getElem i hi
  have hidx : i' = (i + 1) % C.bonds.length := by
    by_contra hne
    exact C.site_getElem_ne hi' (Nat.mod_lt _ C.perimeter_pos) hne (hs.trans hplus)
  subst hidx
  exact C.dir_ne_of_orient_ne i hi (fun ho ↦ hp (congrArg Prod.snd ho)) hd

/-- A loop read on the lattice with `r ≥ 1` times as many sites per side visits no site twice
([WL] l.102). -/
theorem nodup_refinePath [NeZero n] {r : ℕ} (hr : 0 < r) :
    ((refinePath r C.bonds).map Bond.site).Nodup := by
  rw [refinePath, List.map_flatMap, List.nodup_flatMap]
  constructor
  · intro b _
    rw [map_site_refineBond]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro j hj j' hj' h
    rcases fineSite_eq_cases hr (List.mem_range.1 hj) (List.mem_range.1 hj') h with
      ⟨rfl, rfl, -⟩ | ⟨-, -, hjj, -⟩ | ⟨-, hp, hp', -⟩ | ⟨-, hp, hp', -⟩
    · rfl
    · exact hjj
    · exact absurd (hp.symm.trans hp') (by simp)
    · exact absurd (hp.symm.trans hp') (by simp)
  · rw [List.pairwise_iff_getElem]
    intro i i' hi hi' hii' y hy hy'
    simp only [map_site_refineBond, List.mem_map] at hy hy'
    obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨j', hj', h⟩ := hy'
    have hne : (C.bonds[i]).site ≠ (C.bonds[i']).site := C.site_getElem_ne hi hi' hii'.ne
    rcases fineSite_eq_cases hr (List.mem_range.1 hj') (List.mem_range.1 hj) h with
      ⟨-, -, hx⟩ | ⟨-, -, -, hx⟩ | ⟨hμ, hp, hp', hx⟩ | ⟨hμ, hp, hp', hx⟩
    · exact hne hx.symm
    · exact hne hx.symm
    · -- the bond `i` begins where the bond `i'` ends, with the opposite orientation
      refine C.not_backtrack hi' hi ?_ hμ (by rw [hp, hp']; simp)
      rw [hx]
      simp [Bond.plus, hp]
    · -- the bond `i'` begins where the bond `i` ends, with the opposite orientation
      refine C.not_backtrack hi hi' ?_ hμ.symm (by rw [hp, hp']; simp)
      rw [hx, hμ]
      simp [Bond.plus, hp']

/-- A loop read on the lattice with `r ≥ 1` times as many sites per side: each bond is replaced
by `r` consecutive bonds of the same orientation ([WL] l.102). -/
def refine [NeZero n] (r : ℕ) (hr : 0 < r) : Loop (r * n) where
  bonds := refinePath r C.bonds
  three_le := by
    rw [length_refinePath]
    exact C.three_le.trans (Nat.le_mul_of_pos_left _ hr)
  closed := C.closed_refinePath r
  nodup := C.nodup_refinePath hr

/-- The perimeter of a loop read on the finer lattice: `P_K(C) = r P_q(C)`
([WL] `eq:lengths-at-step`). -/
@[simp]
theorem perimeter_refine [NeZero n] (r : ℕ) (hr : 0 < r) :
    (C.refine r hr).perimeter = r * C.perimeter :=
  length_refinePath r C.bonds

end Loop

end WilsonLoop

end CoreLean
