module

public import CoreLean.WilsonLoop.Core.ArcIndex
public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# Chains of cubes and the cubes of a coarser grid which they meet

The chains of the proof of `lem:boundary-geometry`(i) (Core, `BALABAN_CORE.tex`): two cubes of a grid are joined by a chain
which changes one coordinate at a time and stays between them in every coordinate, and the cubes of a coarser grid, whose
sides are `Λ` times as long, which contain a cube of the chain are at most `4 (D/Λ + 2)`, `D` the largest distance of the
coordinates.

* `segCubes`, `isConn_segCubes`, `card_cover_segCubes_le`: the cubes on a segment.
* `exists_coordinate_chain`: the chain between two cubes with given integer coordinates.
* `exists_chain_cover_of_near`: the chain between two cubes with a distance of at most `r`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

section Segment

variable {m : ℕ} [NeZero m]

/-- The cubes `p, p + e_μ, …, p + l e_μ`. -/
def segCubes (m : ℕ) (p : Fin 4 → ℤ) (μ : Fin 4) (l : ℕ) : Finset (Fin 4 → ZMod m) :=
  (range (l + 1)).image fun (s : ℕ) κ => ((Function.update p μ (p μ + (s : ℤ)) κ : ℤ) : ZMod m)

omit [NeZero m] in
theorem mem_segCubes {p : Fin 4 → ℤ} {μ : Fin 4} {l s : ℕ} (hs : s ≤ l) :
    (fun κ => ((Function.update p μ (p μ + s) κ : ℤ) : ZMod m)) ∈ segCubes m p μ l :=
  mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le hs))

theorem isConn_segCubes (p : Fin 4 → ℤ) (μ : Fin 4) (l : ℕ) : IsConn (segCubes m p μ l) := by
  induction l with
  | zero =>
    have e : segCubes m p μ 0 = {fun κ => ((Function.update p μ (p μ + (0 : ℕ)) κ : ℤ) : ZMod m)} := by
      unfold segCubes; rw [zero_add, range_one, image_singleton]
    rw [e]; exact isConn_singleton _
  | succ l ih =>
    set a : Fin 4 → ZMod m := fun κ => ((Function.update p μ (p μ + (l : ℕ)) κ : ℤ) : ZMod m) with ha
    have hb : (fun κ => ((Function.update p μ (p μ + ((l + 1 : ℕ) : ℤ)) κ : ℤ) : ZMod m)) = a + unit m μ := by
      funext κ
      by_cases h : κ = μ
      · subst h; simp [ha, unit, add_assoc]
      · simp [ha, unit, h]
    have e : segCubes m p μ (l + 1) = segCubes m p μ l ∪ {a, a + unit m μ} := by
      have h1 : segCubes m p μ (l + 1) = insert (a + unit m μ) (segCubes m p μ l) := by
        rw [← hb]; unfold segCubes; rw [range_add_one, image_insert]
      have h2 : a ∈ segCubes m p μ l := mem_segCubes le_rfl
      rw [h1]
      ext x
      simp only [mem_insert, mem_union, mem_singleton]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · rintro (h | rfl | h)
        · exact Or.inr h
        · exact Or.inr h2
        · exact Or.inl h
    rw [e]
    exact IsConn.union ih (isConn_pair_add_unit a μ) ⟨a, mem_inter.2 ⟨mem_segCubes le_rfl, mem_insert_self _ _⟩⟩

end Segment

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The cubes of the coarser grid on a segment** of `l + 1` cubes are at most `l/Λ + 2`. -/
theorem card_cover_segCubes_le (h : g.side ∣ G.side) (p : Fin 4 → ℤ) (μ : Fin 4) (l : ℕ) :
    #(CubeGrid.cover g G (segCubes g.num p μ l)) ≤ l / (G.side / g.side) + 2 := by
  set Λ := G.side / g.side with hΛ
  have hΛ0 : 0 < Λ := Nat.div_pos (Nat.le_of_dvd G.side_pos h) g.side_pos
  set f : ℤ → G.Idx := fun z κ => ((Function.update (fun κ => arcIdx Λ (p κ)) μ z κ : ℤ) : ZMod G.num) with hf
  have hsub : CubeGrid.cover g G (segCubes g.num p μ l) ⊆
      (Finset.Icc (arcIdx Λ (p μ)) (arcIdx Λ (p μ) + (l / Λ : ℕ) + 1)).image f := fun Q hQ => by
    obtain ⟨c, hc, rfl⟩ := CubeGrid.mem_cover.1 hQ
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hc
    have hs' : s ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hs)
    refine mem_image.2 ⟨arcIdx Λ (p μ + s), Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · unfold arcIdx
      exact Int.ediv_le_ediv (by exact_mod_cast hΛ0) (by omega)
    · unfold arcIdx
      have h1 : ((s : ℤ)) < ((l / Λ : ℕ) + 1) * Λ := by
        have := Nat.lt_div_mul_add (a := l) hΛ0
        have h2 : s < (l / Λ + 1) * Λ := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact_mod_cast h2
      have h3 : (p μ + s + ((Λ : ℤ) - 1) / 2) ≤ (p μ + ((Λ : ℤ) - 1) / 2) + ((l / Λ : ℕ) + 1) * Λ := by linarith only [h1]
      refine (Int.ediv_le_ediv (by exact_mod_cast hΛ0) h3).trans_eq ?_
      rw [Int.add_mul_ediv_right _ _ (by exact_mod_cast hΛ0.ne'), add_assoc]
    · funext κ
      show _ = blockIdx Λ G.num _
      rw [blockIdx_intCast (CubeGrid.div_side_mul_num h) (CubeGrid.odd_div_side h)]
      show ((Function.update (fun κ => arcIdx Λ (p κ)) μ (arcIdx Λ (p μ + s)) κ : ℤ) : ZMod G.num) =
        ((arcIdx Λ (Function.update p μ (p μ + (s : ℤ)) κ) : ℤ) : ZMod G.num)
      by_cases hκ : κ = μ
      · subst hκ; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hκ, Function.update_of_ne hκ]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [Int.card_Icc]
  have e : (arcIdx Λ (p μ) + ((l / Λ : ℕ) : ℤ) + 1 + 1 - arcIdx Λ (p μ)).toNat = l / Λ + 2 := by
    rw [show arcIdx Λ (p μ) + ((l / Λ : ℕ) : ℤ) + 1 + 1 - arcIdx Λ (p μ) = ((l / Λ + 2 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  exact e.le

/-- **The chain between two cubes with given integer coordinates**: it changes one coordinate at a time, its cubes lie
between the two in every coordinate, and the cubes of the coarser grid on it are at most `4 (D/Λ + 2)`. -/
theorem exists_coordinate_chain (h : g.side ∣ G.side) (t t' : Fin 4 → ℤ) {D : ℕ} (hD : ∀ μ, (t' μ - t μ).natAbs ≤ D) :
    ∃ W : Finset g.Idx, IsConn W ∧ (fun μ => ((t μ : ℤ) : ZMod g.num)) ∈ W ∧ (fun μ => ((t' μ : ℤ) : ZMod g.num)) ∈ W ∧
      (∀ a ∈ W, ∃ u : Fin 4 → ℤ, (∀ μ, min (t μ) (t' μ) ≤ u μ ∧ u μ ≤ max (t μ) (t' μ)) ∧
        a = fun μ => ((u μ : ℤ) : ZMod g.num)) ∧
      #(CubeGrid.cover g G W) ≤ 4 * (D / (G.side / g.side) + 2) := by
  suffices key : ∀ s : Finset (Fin 4), ∃ W : Finset g.Idx, IsConn W ∧ (fun μ => ((t μ : ℤ) : ZMod g.num)) ∈ W ∧
      (s.Nonempty → (fun μ => (((if μ ∈ s then t' μ else t μ) : ℤ) : ZMod g.num)) ∈ W) ∧
      (∀ a ∈ W, ∃ u : Fin 4 → ℤ, (∀ μ, min (t μ) (t' μ) ≤ u μ ∧ u μ ≤ max (t μ) (t' μ)) ∧
        a = fun μ => ((u μ : ℤ) : ZMod g.num)) ∧
      (s.Nonempty → #(CubeGrid.cover g G W) ≤ #s * (D / (G.side / g.side) + 2)) by
    obtain ⟨W, h1, h2, h3, h4, h5⟩ := key univ
    exact ⟨W, h1, h2, by simpa using h3 univ_nonempty, h4, by simpa using h5 univ_nonempty⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{fun μ => ((t μ : ℤ) : ZMod g.num)}, isConn_singleton _, mem_singleton_self _, fun h => absurd h (by simp),
      fun a ha => ⟨t, fun μ => ⟨min_le_left _ _, le_max_left _ _⟩, mem_singleton.1 ha⟩, fun h => absurd h (by simp)⟩
  | insert ν s hν ih =>
    obtain ⟨W, w1, w2, w3, w4, w5⟩ := ih
    -- the segment in the direction `ν`
    set q : Fin 4 → ℤ := fun μ => if μ ∈ s then t' μ else t μ with hq
    have hqν : q ν = t ν := ite_eq_right hν
    set p : Fin 4 → ℤ := Function.update q ν (min (t ν) (t' ν)) with hp
    have hpν : p ν = min (t ν) (t' ν) := Function.update_self _ _ _
    set l : ℕ := (t' ν - t ν).natAbs with hl
    have hseg : ∀ z : ℤ, min (t ν) (t' ν) ≤ z → z ≤ max (t ν) (t' ν) →
        (fun κ => ((Function.update q ν z κ : ℤ) : ZMod g.num)) ∈ segCubes g.num p ν l := fun z h1 h2 => by
      have h3 : ((z - min (t ν) (t' ν)).toNat : ℤ) = z - min (t ν) (t' ν) := Int.toNat_of_nonneg (by omega)
      have h4 := mem_segCubes (m := g.num) (p := p) (μ := ν) (l := l) (s := (z - min (t ν) (t' ν)).toNat) (by omega)
      rw [h3, hpν, add_sub_cancel, hp, Function.update_idem] at h4
      exact h4
    have hstart : (fun κ => ((q κ : ℤ) : ZMod g.num)) ∈ segCubes g.num p ν l := by
      have h1 := hseg (t ν) (min_le_left _ _) (le_max_left _ _)
      rwa [← hqν, Function.update_eq_self] at h1
    have hend : (fun κ => (((if κ ∈ insert ν s then t' κ else t κ) : ℤ) : ZMod g.num)) ∈ segCubes g.num p ν l := by
      have h1 := hseg (t' ν) (min_le_right _ _) (le_max_right _ _)
      convert h1 using 3 with κ
      by_cases hκ : κ = ν
      · subst hκ; simp
      · simp [hq, hκ]
    have hbetween : ∀ a ∈ segCubes g.num p ν l, ∃ u : Fin 4 → ℤ,
        (∀ μ, min (t μ) (t' μ) ≤ u μ ∧ u μ ≤ max (t μ) (t' μ)) ∧ a = fun μ => ((u μ : ℤ) : ZMod g.num) := fun a ha => by
      obtain ⟨r, hr, rfl⟩ := mem_image.1 ha
      have hr' : r ≤ l := Nat.lt_succ_iff.1 (mem_range.1 hr)
      refine ⟨_, fun μ => ?_, rfl⟩
      by_cases hμ : μ = ν
      · subst hμ
        rw [Function.update_self, hpν]
        omega
      · rw [Function.update_of_ne hμ, hp, Function.update_of_ne hμ]
        simp only [hq]
        split_ifs <;> omega
    have hcard : #(CubeGrid.cover g G (segCubes g.num p ν l)) ≤ D / (G.side / g.side) + 2 :=
      (card_cover_segCubes_le h p ν l).trans (Nat.add_le_add_right (Nat.div_le_div_right (hD ν)) 2)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨segCubes g.num p ν l, isConn_segCubes _ _ _, ?_, fun _ => hend, hbetween, fun _ => by simpa using hcard⟩
      simpa [hq] using hstart
    · refine ⟨W ∪ segCubes g.num p ν l, IsConn.union w1 (isConn_segCubes _ _ _) ⟨_, mem_inter.2 ⟨w3 hs, hstart⟩⟩,
        mem_union_left _ w2, fun _ => mem_union_right _ hend, fun a ha => ?_, fun _ => ?_⟩
      · rcases mem_union.1 ha with h1 | h1
        · exact w4 a h1
        · exact hbetween a h1
      · have e : CubeGrid.cover g G (W ∪ segCubes g.num p ν l) =
            CubeGrid.cover g G W ∪ CubeGrid.cover g G (segCubes g.num p ν l) := image_union _ _
        rw [e, card_insert_of_notMem hν, Nat.add_mul, Nat.one_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add (w5 hs) hcard)

/-- **The chain between two cubes with a distance of at most `r`**: its cubes are as near to the first, and the cubes of
the coarser grid on it are at most `4 (r/Λ + 2)`. -/
theorem exists_chain_cover_of_near (h : g.side ∣ G.side) {r : ℕ} {c c' : g.Idx} (hcc : Near r c c') :
    ∃ W : Finset g.Idx, IsConn W ∧ c ∈ W ∧ c' ∈ W ∧ (∀ a ∈ W, Near r c a) ∧
      #(CubeGrid.cover g G W) ≤ 4 * (r / (G.side / g.side) + 2) := by
  set δ : Fin 4 → ℤ := fun μ => (c' μ - c μ).valMinAbs with hδ
  have hr : ∀ μ, (δ μ).natAbs ≤ r := near_iff'.1 hcc
  set t : Fin 4 → ℤ := fun μ => ((c μ).val : ℤ) with ht
  have hc : (fun μ => ((t μ : ℤ) : ZMod g.num)) = c := funext fun μ => by simp [ht]
  have hc' : (fun μ => (((t μ + δ μ : ℤ)) : ZMod g.num)) = c' := funext fun μ => by simp [ht, hδ, ZMod.coe_valMinAbs]
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_coordinate_chain h t (fun μ => t μ + δ μ) (D := r) fun μ => by
    simpa using hr μ
  rw [hc] at w2
  rw [hc'] at w3
  refine ⟨W, w1, w2, w3, fun a ha => near_iff'.2 fun μ => ?_, w5⟩
  obtain ⟨u, hu, rfl⟩ := w4 a ha
  have e : ((u μ : ℤ) : ZMod g.num) - c μ = ((u μ - t μ : ℤ) : ZMod g.num) := by simp [ht]
  show Blocks.cd (((u μ : ℤ) : ZMod g.num) - c μ) ≤ r
  rw [e]
  refine (Blocks.cd_intCast_le _).trans (le_trans ?_ (hr μ))
  have := hu μ
  omega

end CoreLean.WilsonLoop

end
