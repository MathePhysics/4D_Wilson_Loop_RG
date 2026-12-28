module

public import CoreLean.PolarisationCoeff
public import CoreLean.ContractedComps
public import CoreLean.GridU17
public import CoreLean.WilsonLoop.Core.LinearGauge
public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Core.WallConnectedSets
public import CoreLean.LAConn5
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-!
# Paths and coordinates in a connected union of cubes

The geometry of the set `Z` in `prop:finer-second-order` and `prop:r-potentials` (Core, `BALABAN_CORE.tex`): the positive
bonds of one direction of a connected union of cubes of a grid are joined by chains of translations by bonds, of a length
of at most the side of the cubes times the number of the cubes and one; the coordinates about the centre of a cube are those
of `LinChart` if this length is less than half the period; and a cube of the enlargement `X^{∼k}` is joined to `X` by a
chain of at most `4k + 1` cubes.
-/

open Finset

namespace CoreLean.WilsonLoop

open Lattices Transports LatticePaths SequenceOperators Cubes

section Reach

variable {n : ℕ} [NeZero n]

/-- `x` and `y` are joined by a path of at most `ℓ` bonds, which lies in `W` with its translate by `d`. -/
def LReach (W : Set (Site n)) (d : Site n) (ℓ : ℕ) (x y : Site n) : Prop :=
  ∃ γ : List (Bond n), IsPath x γ ∧ pend x γ = y ∧ LadderIn W d γ ∧ γ.length ≤ ℓ

variable {W : Set (Site n)} {d x y z : Site n} {ℓ ℓ' : ℕ}

theorem LReach.refl (x : Site n) : LReach W d 0 x x := ⟨[], trivial, rfl, fun _ h => absurd h List.not_mem_nil, le_rfl⟩

theorem LReach.mono (h : LReach W d ℓ x y) (hl : ℓ ≤ ℓ') : LReach W d ℓ' x y := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  exact ⟨γ, h1, h2, h3, h4.trans hl⟩

theorem LReach.trans (h : LReach W d ℓ x y) (h' : LReach W d ℓ' y z) : LReach W d (ℓ + ℓ') x z := by
  obtain ⟨γ, h1, rfl, h3, h4⟩ := h
  obtain ⟨δ, h1', rfl, h3', h4'⟩ := h'
  refine ⟨γ ++ δ, isPath_append.2 ⟨h1, h1'⟩, pend_append _ _ _, fun t ht => ?_, ?_⟩
  · exact (List.mem_append.1 ht).elim (h3 t) (h3' t)
  · rw [List.length_append]; exact Nat.add_le_add h4 h4'

/-- The bond `b` as a path. -/
theorem LReach.bond (b : Bond n) (h : b.site ∈ W ∧ b.site + d ∈ W) (h' : b.plus ∈ W ∧ b.plus + d ∈ W) :
    LReach W d 1 b.site b.plus :=
  ⟨[b], ⟨rfl, trivial⟩, rfl, fun t ht => by
    rw [List.mem_singleton.1 ht]; exact ⟨h.1, h'.1, h.2, h'.2⟩, le_rfl⟩

theorem LReach.symm (h : LReach W d ℓ x y) : LReach W d ℓ y x := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  suffices ∀ (γ : List (Bond n)) (x : Site n), IsPath x γ → LadderIn W d γ → LReach W d γ.length (pend x γ) x by
    rw [← h2]; exact (this γ x h1 h3).mono h4
  intro γ
  induction γ with
  | nil => exact fun x _ _ => LReach.refl x
  | cons b γ ih =>
    rintro x ⟨rfl, hp⟩ hl
    have hb := hl b List.mem_cons_self
    have h5 := ih b.plus hp fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have h6 : LReach W d 1 b.plus b.site := by
      have := LReach.bond (W := W) (d := d) b.rev ⟨hb.2.1, hb.2.2.2⟩ (by rw [Bond.rev_plus]; exact ⟨hb.1, hb.2.2.1⟩)
      rwa [Bond.rev_site, Bond.rev_plus] at this
    exact h5.trans h6

theorem LReach.unit_step (κ : Fin 4) (h : x ∈ W ∧ x + d ∈ W) (h' : x + unit n κ ∈ W ∧ x + unit n κ + d ∈ W) :
    LReach W d 1 x (x + unit n κ) :=
  LReach.bond ⟨x, κ, true⟩ h h'

theorem LReach.d1_le (h : LReach W d ℓ x y) : Blocks.d1 x y ≤ ℓ := by
  obtain ⟨γ, h1, rfl, -, h4⟩ := h
  exact (d1_pend_le h1).trans h4

end Reach

/-! ### Points of the cubes of a grid -/

section Points

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

/-- The site with the offsets `k` from the centre of the cube `c`. -/
def pt (g : CubeGrid n) (c : g.Idx) (k : Fin 4 → ℤ) : Site n := fun μ => g.centre c μ + ((k μ : ℤ) : ZMod n)

omit [NeZero n] in
theorem pt_zero (c : g.Idx) : pt g c 0 = g.centre c := funext fun μ => by simp [pt]

omit [NeZero n] in
theorem pt_add (c : g.Idx) (k l : Fin 4 → ℤ) : pt g c (k + l) = pt g c k + fun μ => ((l μ : ℤ) : ZMod n) :=
  funext fun μ => by simp only [pt, Pi.add_apply, Int.cast_add, add_assoc]

omit [NeZero n] in
theorem intCast_single (μ : Fin 4) : (fun κ => (((Pi.single μ 1 : Fin 4 → ℤ) κ : ℤ) : ZMod n)) = unit n μ := by
  funext κ
  by_cases h : κ = μ
  · subst h; simp [unit]
  · simp [unit, h]

omit [NeZero n] in
theorem pt_add_single (c : g.Idx) (k : Fin 4 → ℤ) (μ : Fin 4) : pt g c (k + Pi.single μ 1) = pt g c k + unit n μ := by
  rw [pt_add, intCast_single]

theorem cubeOf_pt (c : g.Idx) {k : Fin 4 → ℤ} (hk : ∀ μ, (k μ).natAbs ≤ (g.side - 1) / 2) : g.cubeOf (pt g c k) = c :=
  funext fun μ => blockIdx_blockCtr_add_intCast g.side_mul_num g.odd_side (c μ) (hk μ)

/-- Every site of the cube `c` is a point with offsets of at most half the side. -/
theorem exists_pt (x : Site n) : ∃ k : Fin 4 → ℤ, (∀ μ, (k μ).natAbs ≤ (g.side - 1) / 2) ∧ pt g (g.cubeOf x) k = x := by
  refine ⟨fun μ => (x μ - g.centre (g.cubeOf x) μ).valMinAbs, fun μ => ?_, funext fun μ => ?_⟩
  · exact cd_sub_blockCtr_blockIdx_le g.side_mul_num g.odd_side (x μ)
  · show g.centre _ μ + (((x μ - g.centre (g.cubeOf x) μ).valMinAbs : ℤ) : ZMod n) = x μ
    rw [ZMod.coe_valMinAbs, add_sub_cancel]

/-- The centre of a neighbouring cube. -/
theorem centre_add_unit (c : g.Idx) (μ : Fin 4) :
    g.centre (c + unit g.num μ) = pt g c (Pi.single μ (g.side : ℤ)) := by
  have h : ∀ κ, (blockCtr g.side (c κ + unit g.num μ κ) : ZMod n) = blockCtr g.side (c κ) +
      ((Pi.single μ (g.side : ℤ) : Fin 4 → ℤ) κ : ZMod n) := fun κ => by
    rw [blockCtr_add g.side_mul_num]
    congr 1
    by_cases hκ : κ = μ
    · subst hκ
      have h1 := blockCtr_eq_intCast g.side_mul_num (u := (1 : ZMod g.num)) (t := 1) (by simp)
      simpa [unit] using h1
    · simp [unit, hκ, blockCtr_zero]
  exact funext h

theorem pt_add_unit (c : g.Idx) (μ : Fin 4) (k : Fin 4 → ℤ) :
    pt g (c + unit g.num μ) k = pt g c (Pi.single μ (g.side : ℤ) + k) := by
  rw [pt_add, ← centre_add_unit]; rfl

variable {X : Finset g.Idx}

/-- The points of a cube of `X`, or of two neighbouring cubes of `X`. -/
theorem cubeOf_pt_mem {c : g.Idx} (hc : c ∈ X) {k : Fin 4 → ℤ} (hk : ∀ μ, (k μ).natAbs ≤ (g.side - 1) / 2) :
    g.cubeOf (pt g c k) ∈ X := by rwa [cubeOf_pt c hk]

theorem cubeOf_pt_mem_two {c : g.Idx} {μ : Fin 4} (hc : c ∈ X) (hc' : c + unit g.num μ ∈ X) {k : Fin 4 → ℤ}
    (hk : ∀ κ ≠ μ, (k κ).natAbs ≤ (g.side - 1) / 2) (h1 : -(((g.side - 1) / 2 : ℕ) : ℤ) ≤ k μ)
    (h2 : k μ ≤ g.side + ((g.side - 1) / 2 : ℕ)) : g.cubeOf (pt g c k) ∈ X := by
  obtain ⟨h, hh⟩ := g.odd_side
  have hh2 : (g.side - 1) / 2 = h := by omega
  rw [hh2] at hk h1 h2
  by_cases h3 : k μ ≤ h
  · refine cubeOf_pt_mem hc fun κ => ?_
    rw [hh2]
    by_cases hκ : κ = μ
    · subst hκ; omega
    · exact hk κ hκ
  · have e : k = Pi.single μ (g.side : ℤ) + (k - Pi.single μ (g.side : ℤ)) := (add_sub_cancel _ _).symm
    rw [e, ← pt_add_unit]
    refine cubeOf_pt_mem hc' fun κ => ?_
    rw [hh2]
    by_cases hκ : κ = μ
    · subst hκ
      rw [Pi.sub_apply, Pi.single_eq_same]; omega
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hκ, sub_zero]; exact hk κ hκ

/-! ### Paths -/

/-- The sites of the union of the cubes of `X`. -/
def cubeSet (g : CubeGrid n) (X : Finset g.Idx) : Set (Site n) := {x | g.cubeOf x ∈ X}

variable (hs : 3 ≤ g.side)
include hs

/-- In a cube, from the centre to a point at which the bond of the direction `ν` lies in the cube. -/
theorem lreach_in_cube {c : g.Idx} (hc : c ∈ X) (ν : Fin 4) : ∀ (m : ℕ) (k : Fin 4 → ℤ), ∑ μ, (k μ).natAbs = m →
    (∀ μ, (k μ).natAbs ≤ (g.side - 1) / 2) → k ν + 1 ≤ ((g.side - 1) / 2 : ℕ) →
    LReach (cubeSet g X) (unit n ν) m (g.centre c) (pt g c k) := by
  have key : ∀ k : Fin 4 → ℤ, (∀ μ, (k μ).natAbs ≤ (g.side - 1) / 2) → k ν + 1 ≤ ((g.side - 1) / 2 : ℕ) →
      pt g c k ∈ cubeSet g X ∧ pt g c k + unit n ν ∈ cubeSet g X := fun k hk hν => by
    refine ⟨cubeOf_pt_mem hc hk, ?_⟩
    rw [← pt_add_single]
    refine cubeOf_pt_mem hc fun μ => ?_
    by_cases hμ : μ = ν
    · subst hμ
      have := hk μ
      rw [Pi.add_apply, Pi.single_eq_same]; omega
    · rw [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero]; exact hk μ
  intro m
  induction m with
  | zero =>
    intro k hk _ _
    have h0 : k = 0 := funext fun μ => Int.natAbs_eq_zero.1 (Finset.sum_eq_zero_iff.1 hk μ (mem_univ μ))
    rw [h0, pt_zero]; exact LReach.refl _
  | succ m ih =>
    intro k hk hb hν
    obtain ⟨μ, hμ⟩ : ∃ μ, k μ ≠ 0 := by
      by_contra h
      have h0 : ∀ μ, k μ = 0 := fun μ => by_contra fun h1 => h ⟨μ, h1⟩
      simp [h0] at hk
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · -- the last step in the negative direction
      set k' := k + Pi.single μ 1 with hk'
      have e : ∀ κ, k' κ = k κ + if κ = μ then 1 else 0 := fun κ => by
        rw [hk', Pi.add_apply, Pi.single_apply]
      have hsum : ∑ κ, (k' κ).natAbs = m := by
        have h1 : ∀ κ, (k κ).natAbs = (k' κ).natAbs + if κ = μ then 1 else 0 := fun κ => by
          rw [e]; split_ifs with h
          · subst h; omega
          · simp
        rw [Finset.sum_congr rfl fun κ _ => h1 κ, Finset.sum_add_distrib, Finset.sum_ite_eq' univ μ] at hk
        simpa using hk
      have hb' : ∀ κ, (k' κ).natAbs ≤ (g.side - 1) / 2 := fun κ => by
        have := hb κ
        rw [e]; split_ifs with h
        · subst h; omega
        · simpa using this
      have hν' : k' ν + 1 ≤ ((g.side - 1) / 2 : ℕ) := by
        rw [e]; split_ifs with h
        · subst h; omega
        · simpa using hν
      have h2 := ih k' hsum hb' hν'
      have h3 := key k hb hν
      have h4 := key k' hb' hν'
      rw [hk', pt_add_single] at h4 h2
      exact h2.trans (LReach.unit_step μ h3 h4).symm
    · set k' := k - Pi.single μ 1 with hk'
      have e : ∀ κ, k' κ = k κ - if κ = μ then 1 else 0 := fun κ => by
        rw [hk', Pi.sub_apply, Pi.single_apply]
      have hsum : ∑ κ, (k' κ).natAbs = m := by
        have h1 : ∀ κ, (k κ).natAbs = (k' κ).natAbs + if κ = μ then 1 else 0 := fun κ => by
          rw [e]; split_ifs with h
          · subst h; omega
          · simp
        rw [Finset.sum_congr rfl fun κ _ => h1 κ, Finset.sum_add_distrib, Finset.sum_ite_eq' univ μ] at hk
        simpa using hk
      have hb' : ∀ κ, (k' κ).natAbs ≤ (g.side - 1) / 2 := fun κ => by
        have := hb κ
        rw [e]; split_ifs with h
        · subst h; omega
        · simpa using this
      have hν' : k' ν + 1 ≤ ((g.side - 1) / 2 : ℕ) := by
        rw [e]; split_ifs with h
        · subst h; omega
        · simpa using hν
      have h2 := ih k' hsum hb' hν'
      have h3 := key k hb hν
      have h4 := key k' hb' hν'
      have e2 : pt g c k = pt g c k' + unit n μ := by rw [← pt_add_single, hk', sub_add_cancel]
      rw [e2] at h3 ⊢
      exact h2.trans (LReach.unit_step μ h4 h3)

/-- From the centre of a cube to the centre of a neighbouring cube. -/
theorem lreach_centre {c : g.Idx} {μ : Fin 4} (hc : c ∈ X) (hc' : c + unit g.num μ ∈ X) (ν : Fin 4) :
    LReach (cubeSet g X) (unit n ν) g.side (g.centre c) (g.centre (c + unit g.num μ)) := by
  obtain ⟨h, hh⟩ := g.odd_side
  have hh2 : (g.side - 1) / 2 = h := by omega
  have key : ∀ i : ℕ, i ≤ g.side → pt g c (Pi.single μ (i : ℤ)) ∈ cubeSet g X ∧
      pt g c (Pi.single μ (i : ℤ)) + unit n ν ∈ cubeSet g X := fun i hi => by
    refine ⟨cubeOf_pt_mem_two hc hc' (fun κ hκ => ?_) ?_ ?_, ?_⟩
    · rw [Pi.single_eq_of_ne hκ]; simp
    · rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_same]; omega
    · rw [← pt_add_single]
      refine cubeOf_pt_mem_two hc hc' (fun κ hκ => ?_) ?_ ?_
      · rw [Pi.add_apply, Pi.single_eq_of_ne hκ, zero_add, Pi.single_apply]
        split_ifs
        · rw [hh2]; show 1 ≤ h; omega
        · simp
      · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_apply]; split_ifs <;> omega
      · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_apply]; split_ifs <;> omega
  have h1 : ∀ i : ℕ, i ≤ g.side → LReach (cubeSet g X) (unit n ν) i (g.centre c) (pt g c (Pi.single μ (i : ℤ))) := by
    intro i
    induction i with
    | zero =>
      intro _
      have e : (Pi.single μ ((0 : ℕ) : ℤ) : Fin 4 → ℤ) = 0 := by simp
      rw [e, pt_zero]; exact LReach.refl _
    | succ i ih =>
      intro hi
      have e : (Pi.single μ ((i + 1 : ℕ) : ℤ) : Fin 4 → ℤ) = Pi.single μ (i : ℤ) + Pi.single μ 1 := by
        rw [← Pi.single_add]; push_cast; rfl
      have h2 := key (i + 1) hi
      rw [e, pt_add_single] at h2 ⊢
      exact (ih (Nat.le_of_succ_le hi)).trans (LReach.unit_step μ (key i (Nat.le_of_succ_le hi)) h2)
  rw [centre_add_unit]
  exact h1 g.side le_rfl

/-- **The bonds of a direction in a connected union of cubes** are joined to the bond at the centre of a cube. -/
theorem lreach_of_isConn (hX : IsConn X) {c₀ : g.Idx} (hc₀ : c₀ ∈ X) (ν : Fin 4) {x : Site n}
    (hx : x ∈ bondsOf (cubeSet g X) ν) :
    LReach (cubeSet g X) (unit n ν) (g.side * (#X + 1)) (g.centre c₀) x := by
  obtain ⟨h, hh⟩ := g.odd_side
  have hh2 : (g.side - 1) / 2 = h := by omega
  -- between the centres
  have h1 : ∀ (a b : (X : Set (Fin 4 → ZMod g.num)))
      (p : ((wallGraph (ZMod g.num)).induce (X : Set (Fin 4 → ZMod g.num))).Walk a b),
      LReach (cubeSet g X) (unit n ν) (g.side * p.length) (g.centre a.1) (g.centre b.1) := fun a b p => by
    induction p with
    | nil => exact (LReach.refl _).mono (Nat.zero_le _)
    | @cons a b c hab p ih =>
      have h2 : LReach (cubeSet g X) (unit n ν) g.side (g.centre a.1) (g.centre b.1) := by
        obtain ⟨-, ⟨μ, s⟩, hb⟩ := (SimpleGraph.induce_adj.1 hab)
        cases s with
        | true =>
          have e : b.1 = a.1 + unit g.num μ := hb
          have hb2 := Finset.mem_coe.1 b.2
          rw [e] at hb2 ⊢
          exact lreach_centre hs (Finset.mem_coe.1 a.2) hb2 ν
        | false =>
          have e : a.1 = b.1 + unit g.num μ := by
            have h3 : b.1 = a.1 - unit g.num μ := hb
            rw [h3, sub_add_cancel]
          have ha2 := Finset.mem_coe.1 a.2
          rw [e] at ha2 ⊢
          exact (lreach_centre hs (Finset.mem_coe.1 b.2) ha2 ν).symm
      refine (h2.trans ih).mono ?_
      rw [SimpleGraph.Walk.length_cons]; ring_nf; exact le_rfl
  -- from the centre of the cube of `x`
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨k, hk, hkx⟩ := exists_pt (g := g) x
  set c := g.cubeOf x with hc
  have hcX : c ∈ X := hx1
  have hsum : ∀ l : Fin 4 → ℤ, (∀ μ, (l μ).natAbs ≤ h) → ∑ μ, (l μ).natAbs ≤ 4 * h := fun l hl =>
    (Finset.sum_le_card_nsmul univ _ h fun μ _ => hl μ).trans_eq (by simp)
  have h2 : LReach (cubeSet g X) (unit n ν) (4 * h + 1) (g.centre c) x := by
    rw [hh2] at hk
    by_cases h3 : k ν + 1 ≤ h
    · rw [← hkx]
      exact (lreach_in_cube hs hcX ν _ k rfl (by rw [hh2]; exact hk) (by rw [hh2]; exact h3)).mono
        ((hsum k hk).trans (Nat.le_succ _))
    · set l := k - Pi.single ν 1 with hl
      have hl1 : ∀ μ, (l μ).natAbs ≤ h := fun μ => by
        have := hk μ
        rw [hl, Pi.sub_apply, Pi.single_apply]; split_ifs with h4
        · subst h4; omega
        · simpa using this
      have hl2 : l ν + 1 ≤ h := by
        have := hk ν
        rw [hl, Pi.sub_apply, Pi.single_eq_same]; omega
      have h5 := (lreach_in_cube hs hcX ν _ l rfl (by rw [hh2]; exact hl1) (by rw [hh2]; exact hl2)).mono (hsum l hl1)
      have e : pt g c l + unit n ν = x := by rw [← pt_add_single, hl, sub_add_cancel, hkx]
      have h6 : pt g c l ∈ cubeSet g X := cubeOf_pt_mem hcX (by rw [hh2]; exact hl1)
      have h7 := LReach.unit_step (W := cubeSet g X) (d := unit n ν) (x := pt g c l) ν ⟨h6, by rw [e]; exact hx1⟩
        ⟨by rw [e]; exact hx1, by rw [e]; exact hx2⟩
      rw [e] at h7
      exact h5.trans h7
  obtain ⟨p⟩ := SimpleGraph.Connected.preconnected hX ⟨c₀, hc₀⟩ ⟨c, hcX⟩
  classical
  have h8 := (p.toPath.2).length_lt
  have h10 : Fintype.card (X : Set (Fin 4 → ZMod g.num)) = #X := by simp
  rw [h10] at h8
  refine ((h1 _ _ p.toPath.1).trans h2).mono ?_
  have h9 : g.side * p.toPath.1.length + g.side * 2 ≤ g.side * (#X + 1) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Every site of the union is within `side · (#X + 1) + 1` of the centre of a cube. -/
theorem d1_centre_le (hX : IsConn X) {c₀ : g.Idx} (hc₀ : c₀ ∈ X) {x : Site n} (hx : x ∈ cubeSet g X) :
    Blocks.d1 (g.centre c₀) x ≤ g.side * (#X + 1) + 1 := by
  obtain ⟨h, hh⟩ := g.odd_side
  have hh2 : (g.side - 1) / 2 = h := by omega
  obtain ⟨k, hk, hkx⟩ := exists_pt (g := g) x
  rw [hh2] at hk
  by_cases h3 : k 0 + 1 ≤ h
  · refine ((lreach_of_isConn hs hX hc₀ 0 (x := x) ⟨hx, ?_⟩).d1_le).trans (Nat.le_succ _)
    rw [← hkx, ← pt_add_single]
    refine cubeOf_pt_mem hx fun μ => ?_
    have := hk μ
    rw [hh2, Pi.add_apply, Pi.single_apply]; split_ifs with h4
    · subst h4; omega
    · simpa using this
  · have e : pt g (g.cubeOf x) (k - Pi.single 0 1) + unit n 0 = x := by rw [← pt_add_single, sub_add_cancel, hkx]
    have h6 : pt g (g.cubeOf x) (k - Pi.single 0 1) ∈ cubeSet g X := cubeOf_pt_mem hx fun μ => by
      have := hk μ
      rw [hh2, Pi.sub_apply, Pi.single_apply]; split_ifs with h4
      · subst h4; omega
      · simpa using this
    have h7 := (lreach_of_isConn hs hX hc₀ 0 (x := pt g (g.cubeOf x) (k - Pi.single 0 1)) ⟨h6, by rw [e]; exact hx⟩).d1_le
    have h8 := d1_plus ⟨pt g (g.cubeOf x) (k - Pi.single 0 1), 0, true⟩
    have h9 : Bond.plus ⟨pt g (g.cubeOf x) (k - Pi.single 0 1), 0, true⟩ = x := e
    rw [h9] at h8
    exact (d1_triangle _ _ _).trans (Nat.add_le_add h7 h8)

end Points

/-! ### Coordinates -/

section Chart

variable {n : ℕ} [NeZero n]

/-- The coordinates about `x₀`. -/
def crdAt (x₀ x : Site n) (ν : Fin 4) : ℤ := (x ν - x₀ ν).valMinAbs

theorem linChart_crdAt {W : Set (Site n)} {x₀ : Site n} {D : ℕ} (hD : 2 * (D + 1) < n)
    (hW : ∀ x ∈ W, Blocks.d1 x₀ x ≤ D) : LinChart W x₀ (crdAt x₀) (D : ℝ) where
  zero := funext fun ν => by simp [crdAt]
  step κ x hx := by
    funext ν
    show (x ν + unit n κ ν - x₀ ν).valMinAbs = (x ν - x₀ ν).valMinAbs + (Pi.single κ 1 : Fin 4 → ℤ) ν
    by_cases hν : ν = κ
    · subst hν
      have h1 : (x ν - x₀ ν).valMinAbs.natAbs ≤ D := by
        have h2 : Blocks.cd (x₀ ν - x ν) ≤ Blocks.d1 x₀ x :=
          Finset.single_le_sum (f := fun κ => Blocks.cd (x₀ κ - x κ)) (fun _ _ => Nat.zero_le _) (mem_univ ν)
        rw [Blocks.cd_sub_comm] at h2
        exact h2.trans (hW x hx.1)
      rw [Pi.single_eq_same]
      refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_⟩
      · push_cast; rw [unit, Pi.single_eq_same]; ring
      · constructor <;> omega
    · simp [unit, hν]
  bound x hx := by
    have h1 : ∑ ν, |((crdAt x₀ x ν : ℤ) : ℝ)| = (Blocks.d1 x₀ x : ℝ) := by
      rw [Blocks.d1, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Blocks.cd_sub_comm, ← Int.cast_abs, Int.abs_eq_natAbs]
      rfl
    rw [h1]
    exact_mod_cast hW x hx

end Chart

/-! ### Chains of cubes -/

section Chains

variable {m : ℕ} [NeZero m] {c c' : Fin 4 → ZMod m}

/-- Two cubes with a distance of at most `r` in every coordinate are joined by a chain of at most `4r + 1` cubes which are
as near to the first. -/
theorem exists_chain_of_near {r : ℕ} (h : Near r c c') :
    ∃ W : Finset (Fin 4 → ZMod m), IsConn W ∧ c ∈ W ∧ c' ∈ W ∧ #W ≤ 4 * r + 1 ∧ ∀ a ∈ W, Near r c a := by
  suffices key : ∀ (k : ℕ) (δ : Fin 4 → ℤ), ∑ μ, (δ μ).natAbs = k → (∀ μ, (δ μ).natAbs ≤ r) →
      ∃ W : Finset (Fin 4 → ZMod m), IsConn W ∧ c ∈ W ∧ (c + fun μ => ((δ μ : ℤ) : ZMod m)) ∈ W ∧ #W ≤ k + 1 ∧
        ∀ a ∈ W, Near r c a by
    obtain ⟨W, h1, h2, h3, h4, h5⟩ := key _ (fun μ => (c' μ - c μ).valMinAbs) rfl (near_iff'.1 h)
    refine ⟨W, h1, h2, ?_, h4.trans (Nat.succ_le_succ ?_), h5⟩
    · convert h3 using 1
      funext μ
      simp [ZMod.coe_valMinAbs]
    · exact (Finset.sum_le_card_nsmul univ _ r fun μ _ => near_iff'.1 h μ).trans_eq (by simp)
  intro k
  induction k with
  | zero =>
    intro δ hδ _
    have h0 : δ = 0 := funext fun μ => Int.natAbs_eq_zero.1 (Finset.sum_eq_zero_iff.1 hδ μ (mem_univ μ))
    refine ⟨{c}, isConn_singleton c, mem_singleton_self c, ?_, by simp, fun a ha => ?_⟩
    · rw [h0, mem_singleton]; funext μ; simp
    · rw [mem_singleton.1 ha]; exact near_refl r c
  | succ k ih =>
    intro δ hδ hr
    obtain ⟨μ, hμ⟩ : ∃ μ, δ μ ≠ 0 := by
      by_contra h
      have h0 : ∀ μ, δ μ = 0 := fun μ => by_contra fun h1 => h ⟨μ, h1⟩
      simp [h0] at hδ
    -- the last step
    set ε : ℤ := if 0 < δ μ then 1 else -1 with hε
    set δ' := δ - Pi.single μ ε with hδ'
    have e : ∀ κ, δ' κ = δ κ - if κ = μ then ε else 0 := fun κ => by rw [hδ', Pi.sub_apply, Pi.single_apply]
    have h1 : ∀ κ, (δ κ).natAbs = (δ' κ).natAbs + if κ = μ then 1 else 0 := fun κ => by
      rw [e, hε]; split_ifs with h h2
      · subst h; omega
      · subst h; omega
      · simp
    have hsum : ∑ κ, (δ' κ).natAbs = k := by
      rw [Finset.sum_congr rfl fun κ _ => h1 κ, Finset.sum_add_distrib, Finset.sum_ite_eq' univ μ] at hδ
      simpa using hδ
    obtain ⟨W, w1, w2, w3, w4, w5⟩ := ih δ' hsum fun κ => (Nat.le_add_right _ _).trans ((h1 κ).symm.trans_le (hr κ))
    set a := c + fun κ => ((δ' κ : ℤ) : ZMod m) with ha
    set b := c + fun κ => ((δ κ : ℤ) : ZMod m) with hb
    have hab : IsConn {a, b} := by
      by_cases h2 : 0 < δ μ
      · have e2 : b = a + unit m μ := by
          funext κ
          simp only [ha, hb, Pi.add_apply, e, hε, ite_eq_left h2, unit, Pi.single_apply]
          split_ifs <;> push_cast <;> ring
        rw [e2]; exact isConn_pair_add_unit a μ
      · have e2 : a = b + unit m μ := by
          funext κ
          simp only [ha, hb, Pi.add_apply, e, hε, ite_eq_right h2, unit, Pi.single_apply]
          split_ifs <;> push_cast <;> ring
        rw [e2, Finset.pair_comm]; exact isConn_pair_add_unit b μ
    have hu : W ∪ {a, b} = insert b W := by
      ext x
      simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro (h | rfl | rfl)
        · exact Or.inr h
        · exact Or.inr w3
        · exact Or.inl rfl
      · rintro (rfl | h)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl h
    refine ⟨insert b W, ?_, mem_insert_of_mem w2, mem_insert_self _ _, (card_insert_le _ _).trans (Nat.succ_le_succ w4),
      fun x hx => ?_⟩
    · rw [← hu]
      exact IsConn.union w1 hab ⟨a, mem_inter.2 ⟨w3, mem_insert_self _ _⟩⟩
    · rcases mem_insert.1 hx with rfl | hx
      · refine near_iff'.2 fun κ => ?_
        have e3 : b κ - c κ = ((δ κ : ℤ) : ZMod m) := by simp [hb]
        rw [e3]
        exact (Blocks.cd_intCast_le _).trans (hr κ)
      · exact w5 x hx

/-- **The enlargement `X^{∼k}` has at most `(2(k + 1))⁴ #X` cubes.** -/
theorem card_enlargeIter_le (k : ℕ) (X : Finset (Fin 4 → ZMod m)) : #(enlargeIter k X) ≤ (2 * (k + 1)) ^ 4 * #X := by
  classical
  have h1 : enlargeIter k X ⊆ X.biUnion fun c => Fintype.piFinset fun μ => univ.filter fun t => Blocks.cd (t - c μ) < k + 1 :=
    fun c' hc' => by
      obtain ⟨c, hc, h⟩ := mem_enlargeIter.1 hc'
      exact mem_biUnion.2 ⟨c, hc, Fintype.mem_piFinset.2 fun μ => mem_filter.2 ⟨mem_univ _, Nat.lt_succ_of_le (near_iff'.1 h μ)⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ _ fun c _ => ?_).trans_eq (mul_comm _ _))
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod fun μ _ => card_cd_lt (c μ) (k + 1)).trans_eq ?_
  simp

end Chains

end CoreLean.WilsonLoop
