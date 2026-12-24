module

public import CoreLean.LAIII8

@[expose] public section

/-! # `prop:localised-action`(iii): the counts

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds":
"`#(X) ⩽ 2⁹e^{d_j(X)}` by `eq:cube-count`. Likewise `#(X̂) ⩽ 2⁹(1 + d_j(X))`".

* `card_coord_near`: on a circle of the length `qs`, at most `B + 1` of the points `(t + ½)s`, `t < q`, lie within the
  distance `Rs` of a point, for `2R ⩽ B`.
* `two_add_le_exp`: `2 + d ⩽ 2e^d` for `d ⩾ 0`, so `2⁸(2 + d) ⩽ 2⁹e^d` and `2⁸(2 + d) ⩽ 2⁹(1 + d)`.
* `card_cubes_le_exp`, `card_hat_le`: `#(X) ⩽ 2⁹e^{d_j(X)}` for a domain `X ∈ 𝐃_j` (`card_le_size`), and
  `#(X̂) ⩽ #(X) ⩽ 2⁹(1 + d_j(X))`: each cube of `X̂` contains a cube of `X` (`hatCells_cover`), distinct cubes of
  `X̂` distinct ones. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean

/-- **The points `(t + ½)s` of a circle near a point** (see the module documentation). -/
theorem card_coord_near {p s R : ℝ} [Fact (0 < p)] (hs : 0 < s) {q : ℕ} (hq : 0 < q) (hp : p = q * s)
    (y : AddCircle p) {B : ℕ} (hRB : 2 * R ≤ B) :
    (Finset.univ.filter fun t : Fin q =>
      dist (((s * (((t : ℕ) : ℝ) + 1 / 2) : ℝ)) : AddCircle p) y < R * s).card ≤ B + 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  set a := ⌈x / s - 1 / 2 - R⌉
  set b := ⌊x / s - 1 / 2 + R⌋
  have hsub : (Finset.univ.filter fun t : Fin q =>
      dist (((s * (((t : ℕ) : ℝ) + 1 / 2) : ℝ)) : AddCircle p) (x : AddCircle p) < R * s) ⊆
      (Finset.Icc a b).image (fun j : ℤ => (⟨(j % q).toNat, by
        have h1 : 0 ≤ j % q := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
        have h2 : j % q < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
        omega⟩ : Fin q)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have hd := ht.2
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at hd
    set m := round (p⁻¹ * (s * (((t : ℕ) : ℝ) + 1 / 2) - x))
    set j : ℤ := ((t : ℕ) : ℤ) - m * q
    have hj : |s * ((j : ℝ) + 1 / 2) - x| < R * s := by
      have : s * ((j : ℝ) + 1 / 2) - x = s * (((t : ℕ) : ℝ) + 1 / 2) - x - m * p := by
        simp only [j, hp]; push_cast; ring
      rw [this]; exact hd
    rw [abs_lt] at hj
    refine Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · rw [Int.ceil_le]
      have : x / s - 1 / 2 - R < (j : ℝ) := by
        rw [div_sub' hs.ne', div_sub' hs.ne', div_lt_iff₀ hs]; linarith
      exact this.le
    · rw [Int.le_floor]
      have : (j : ℝ) < x / s - 1 / 2 + R := by
        rw [div_sub' hs.ne', div_add' _ _ _ hs.ne', lt_div_iff₀ hs]; linarith
      exact this.le
    · ext
      simp only [j]
      have hq' : ((q : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
      have h3 : (((t : ℕ) : ℤ) - m * q) % q = ((t : ℕ) : ℤ) := by
        rw [Int.sub_emod, Int.mul_emod_left, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl _)]
        exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast t.isLt)
      simp [h3]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  have ha : x / s - 1 / 2 - R ≤ a := Int.le_ceil _
  have hb : (b : ℝ) ≤ x / s - 1 / 2 + R := Int.floor_le _
  have hab : ((b - a : ℤ) : ℝ) ≤ B := by push_cast; linarith
  have : b - a ≤ B := by exact_mod_cast hab
  omega

/-- `2 + d ⩽ 2e^d` for `d ⩾ 0`. -/
theorem two_add_le_exp {d : ℝ} (hd : 0 ≤ d) : 2 + d ≤ 2 * Real.exp d := by
  have := Real.add_one_le_exp d
  linarith

/-- **The lattice points of a circle near a point**: at most `B + 1` of the points `s·t`, `t ∈ ℤ/N`, of the circle of
the length `sN` lie within the distance `Rs` of a point, for `2R ⩽ B`. -/
theorem card_lat_near {s R : ℝ} {N : ℕ} [NeZero N] (hs : 0 < s) (y : AddCircle (s * N)) {B : ℕ} (hRB : 2 * R ≤ B) :
    (Finset.univ.filter fun k : ZMod N =>
      dist ((s * (k.val : ℝ) : ℝ) : AddCircle (s * N)) y ≤ R * s).card ≤ B + 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  set a := ⌈x / s - R⌉
  set b := ⌊x / s + R⌋
  have hsub : (Finset.univ.filter fun k : ZMod N =>
      dist ((s * (k.val : ℝ) : ℝ) : AddCircle (s * N)) (x : AddCircle (s * N)) ≤ R * s) ⊆
      (Finset.Icc a b).image (Int.cast : ℤ → ZMod N) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hd := hk.2
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at hd
    set m := round ((s * N)⁻¹ * (s * (k.val : ℝ) - x))
    set j : ℤ := (k.val : ℤ) - m * N
    have hj : |s * (j : ℝ) - x| ≤ R * s := by
      have : s * (j : ℝ) - x = s * (k.val : ℝ) - x - m * (s * N) := by
        simp only [j]; push_cast; ring
      rw [this]; exact hd
    rw [abs_le] at hj
    refine Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ hs]
      linarith
    · rw [Int.le_floor, ← sub_le_iff_le_add, le_div_iff₀ hs]
      linarith
    · simp only [j]; push_cast; simp
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  have ha : x / s - R ≤ a := Int.le_ceil _
  have hb : (b : ℝ) ≤ x / s + R := Int.floor_le _
  have hab : ((b - a : ℤ) : ℝ) ≤ B := by push_cast; linarith
  have : b - a ≤ B := by exact_mod_cast hab
  omega

/-- **The cubes of a grid with their centres in a cube of side `Bs`**, `B` odd: at most `(B + 1)⁴`. -/
theorem card_centres_in_cell {s : ℝ} {N B : ℕ} [NeZero N] (hs : 0 < s) (y : Torus s N) :
    (Finset.univ.filter fun k : Fin 4 → ZMod N => centre s N k ∈ Lattices.cell ((B : ℝ) * s) y).card ≤
      (B + 1) ^ 4 := by
  have hsub : (Finset.univ.filter fun k : Fin 4 → ZMod N => centre s N k ∈ Lattices.cell ((B : ℝ) * s) y) ⊆
      Fintype.piFinset fun ν => Finset.univ.filter fun t : ZMod N =>
        dist ((s * (t.val : ℝ) : ℝ) : AddCircle (s * N)) (y ν) ≤ ((B : ℝ) / 2) * s := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Fintype.mem_piFinset]
    intro ν
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := Lattices.mem_cell.1 hk.2
    have hν := (norm_le_pi_norm (centre s N k - y) ν).trans h
    rw [dist_eq_norm]
    calc ‖((s * ((k ν).val : ℝ) : ℝ) : AddCircle (s * N)) - y ν‖ = ‖(centre s N k - y) ν‖ := rfl
      _ ≤ (B : ℝ) * s / 2 := hν
      _ = (B : ℝ) / 2 * s := by ring
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc ∏ ν : Fin 4, (Finset.univ.filter fun t : ZMod N =>
        dist ((s * (t.val : ℝ) : ℝ) : AddCircle (s * N)) (y ν) ≤ ((B : ℝ) / 2) * s).card
      ≤ ∏ _ν : Fin 4, (B + 1) :=
        Finset.prod_le_prod' fun ν _ => card_lat_near hs (y ν) (by ring_nf; exact le_refl _)
    _ = (B + 1) ^ 4 := by simp

section Generic

open Lattices DomainGrid

variable {s p : ℝ} {N : ℕ} [NeZero N]

theorem castP_mem_cell_iff (h : s * N = p) (x : Torus s N) (r : ℝ) (c : Tor p) :
    castP h x ∈ cell r c ↔ x ∈ cell r (castP h.symm c) := by
  subst h; rfl

/-- **A set of lattice points has at most as many points as its union has cubes.** -/
theorem card_le_card_cubesIn (hs : 0 < s) (h : s * N = p) {C : Finset (Tor p)} (hC : (C : Set (Tor p)) ⊆ Lat p s) :
    C.card ≤ (cubesIn h (⋃ c ∈ C, cell s c)).card := by
  choose f hf using fun c : Tor p => fun (hc : c ∈ Lat p s) => exists_castP_centre (N := N) h hc
  refine Finset.card_le_card_of_injOn (fun c => if hc : c ∈ Lat p s then f c hc else 0) (fun c hc => ?_) ?_
  · have hcL := hC hc
    simp only [dif_pos hcL]
    refine Finset.mem_coe.2 ((mem_cubesIn_castP h _ _).2 ?_)
    rw [castP_image_cube h, hf c hcL]
    exact fun y hy => mem_iUnion₂.2 ⟨c, hc, hy⟩
  · intro c hc c' hc' e
    have hcL := hC hc
    have hcL' := hC hc'
    simp only [dif_pos hcL, dif_pos hcL'] at e
    rw [← hf c hcL, ← hf c' hcL', e]

/-- **The cubes of the grid of side `s` in a union of cells of side `Bs`**: at most `#(Y)(B + 1)⁴`. -/
theorem card_cubesIn_union_le (hs : 0 < s) (h : s * N = p) (Y : Finset (Tor p)) (B : ℕ) :
    (cubesIn h (⋃ c ∈ Y, cell ((B : ℝ) * s) c)).card ≤ Y.card * (B + 1) ^ 4 := by
  have hsub : cubesIn h (⋃ c ∈ Y, cell ((B : ℝ) * s) c) ⊆
      Y.biUnion fun c => Finset.univ.filter fun k : Fin 4 → ZMod N =>
        centre s N k ∈ cell ((B : ℝ) * s) (castP h.symm c) := by
    intro k hk
    have h1 := (mem_cubesIn_castP h _ k).1 hk
    have h2 : castP h (centre s N k) ∈ ⋃ c ∈ Y, cell ((B : ℝ) * s) c :=
      h1 (mem_image_of_mem _ (Metric.mem_closedBall_self (by linarith)))
    obtain ⟨c, hc, hkc⟩ := mem_iUnion₂.1 h2
    exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (castP_mem_cell_iff h _ _ _).1 hkc⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ c ∈ Y, (Finset.univ.filter fun k : Fin 4 → ZMod N =>
        centre s N k ∈ cell ((B : ℝ) * s) (castP h.symm c)).card
      ≤ ∑ _c ∈ Y, (B + 1) ^ 4 := Finset.sum_le_sum fun c _ => card_centres_in_cell hs _
    _ = Y.card * (B + 1) ^ 4 := by rw [Finset.sum_const, smul_eq_mul]

end Generic

open Lattices DomainGrid

namespace RetainedUnit

open SeqDom SequenceAverages WalkFamilies

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`eq:cube-count`: `#(X) ⩽ 2⁹e^{d_j(X)}`** for a domain `X ∈ 𝐃_j` which is not empty, `#(X)` the number of its cubes
of `π_j` (`card_le_size`). -/
theorem card_cubes_le_exp {j : ℕ} (hjk : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    (hX : RetainedSmallField.IsLocDomain S j X) (hne : X.Nonempty) :
    ((cubesIn (RetainedSmallField.scale_period S hjk) X).card : ℝ) ≤
      2 ^ 8 * (2 + RetainedSmallField.linearSize S j X) := by
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) j := RetainedSmallField.gridSide_pos S S.mM j
  rw [RetainedSmallField.linearSize_eq_size S hjk]
  exact card_le_size hs (connected_cubesIn hs (RetainedSmallField.scale_period S hjk) hX hne)

/-- **`#(X̂) ⩽ #(X)`**: the cubes of `π_n` in `X̂` are the images of those of `X` under `K` (`cubesIn_hat_eq`). -/
theorem card_hat_le (hmn : S.mM + n ≤ (TT).mT + (TT).k) {j : ℕ} (hjn : j ≤ n) (hnk : n ≤ S.k)
    {X : Set (Tor (ellT S.L S.mT))} (hX : RetainedSmallField.IsLocDomain S j X) :
    (hatCells S n mw hmw' hC hmn X).card ≤
      (cubesIn (RetainedSmallField.scale_period S (le_trans hjn hnk)) X).card := by
  obtain ⟨h₀, hN, hE⟩ := cubesIn_hat_eq S n mw hmw' hC hmn hjn hnk hX
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) n := RetainedSmallField.gridSide_pos S S.mM n
  have : NeZero (RetainedSmallField.scaleCells S n) := ⟨by unfold RetainedSmallField.scaleCells; have := S.Lpos; positivity⟩
  have h1 := card_le_card_cubesIn (N := RetainedSmallField.scaleCells S n) hs (RetainedSmallField.scale_period S hnk)
    (C := hatCells S n mw hmw' hC hmn X)
    (fun c hc => (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (Finset.mem_filter.1 hc).1)
  have h2 : (cubesIn (RetainedSmallField.scale_period S hnk)
      (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X))).card ≤
      (cubesIn (RetainedSmallField.scale_period S (le_trans hjn hnk)) X).card := by
    erw [hE]
    exact Finset.card_image_le
  exact h1.trans h2

/-- **The cubes of `π_j` in `Y`**: at most `#(Y)(L^{n−j} + 1)⁴`. -/
theorem card_cubes_centreYc_le {j : ℕ} (hjn : j ≤ n) (hnk : n ≤ S.k) (Y : Finset (Tor (ellT (TT).L (TT).mT))) :
    (cubesIn (RetainedSmallField.scale_period S (le_trans hjn hnk)) (centreYc S n mw hmw' hC Y)).card ≤
      Y.card * (S.L ^ (n - j) + 1) ^ 4 := by
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) j := RetainedSmallField.gridSide_pos S S.mM j
  have hside : RetainedSmallField.gridSide S (S.L ^ S.mM) n =
      ((S.L ^ (n - j) : ℕ) : ℝ) * RetainedSmallField.gridSide S (S.L ^ S.mM) j := by
    rw [GridMaps.gridSide_eq_piSide (S := S), GridMaps.gridSide_eq_piSide (S := S), WalkFamilies.piSide_eq (S := S),
      WalkFamilies.piSide_eq (S := S)]
    have e : S.mM + n = (n - j) + (S.mM + j) := by omega
    rw [e, pow_add]
    push_cast
    ring
  have e : centreYc S n mw hmw' hC Y =
      ⋃ c ∈ Y, cell (((S.L ^ (n - j) : ℕ) : ℝ) * RetainedSmallField.gridSide S (S.L ^ S.mM) j) c := by
    show (⋃ c ∈ Y, cell (RetainedSmallField.gridSide S (S.L ^ S.mM) n) c) = _
    rw [hside]
  rw [e]
  exact card_cubesIn_union_le hs _ Y (S.L ^ (n - j))

end RetainedUnit

end CoreLean
