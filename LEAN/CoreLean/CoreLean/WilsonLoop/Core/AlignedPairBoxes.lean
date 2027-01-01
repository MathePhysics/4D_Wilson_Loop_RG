module

public import CoreLean.WilsonLoop.Core.PairBoxHull
public import CoreLean.WilsonLoop.Core.RegularRealPoints
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunFineBase

/-!
# The real box of a pair of sites near a set of centres of blocks

The Hölder numbers of Core `def:local-divergence-form` count a pair of sites when the smallest
rectangular box containing the two cells, a set of real points of the torus
(`RetainedSmallField.pairBox`), lies in the domain.  The set `X⁺` of Supplement
`def:regular-families` is the closed `ℓ^∞`-neighbourhood of radius `6a₀` of `X`, and
`lem:change-of-base` reads the lattice `T^{(-1)}` within a multiple of `a₀ = L a_{-1}` of centres of
blocks.  This file passes from the sites of the box to all its real points: if the sites of the box
hull lie within `rL` lattice units of a set `Z` of sites whose coordinates are multiples of `L`, the
real box lies within `rL` lattice units of the points of `Z`.

## Main statements

* `pairBox_subset_cthickening_of_aligned`: the inclusion for a sequence of domains.
* `dvd_val_up_zero`: the coordinates of the centre of a block are multiples of `L`.
* `IsLocalShift.siteNbhd_blockCentres_subset_fineSet_plusDomain`,
  `IsLocalShift.pairBox_subset_plusDomain`: the sites within `6L` of the centres of the blocks of
  sites of `X` (`IsLocalShift.blockCentres`) lie in `X⁺`, and so do the real boxes whose hulls
  consist of such sites.

## Implementation notes

* The centres are aligned because the statement fails without it: the sites of two unit-separated
  cubes can fill a box whose real points between the cubes are in neither.  With aligned centres, a
  coordinate that is not an integer is rounded to an integer that is not a multiple of `L`.  Its
  distance to a multiple of `L` is not `rL`, hence is at most `rL - 1`, and the rounding error is
  less than `1`.
* One centre serves the four coordinates: the vector is rounded first, and the centre is chosen for
  the rounded site.
* The box may wrap around the torus, and no convexity of the set of centres is assumed.

## References

Supplement `def:regular-families`, `lem:regular-real-points`, `lem:change-of-base`. Core
`def:local-divergence-form`.
-/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages MultiscaleAverages RetainedSmallField LatticePaths Blocks

/-- A real number between two integers is an integer, or is within a distance less than `1` of an
integer between them which is not a multiple of `L ≥ 2`. -/
private theorem exists_int_mem_Icc_eq_or_not_dvd {L : ℤ} (hL : 2 ≤ L) {lo hi : ℤ} {u : ℝ}
    (h₁ : (lo : ℝ) ≤ u) (h₂ : u ≤ hi) :
    ∃ m ∈ Set.Icc lo hi, u = m ∨ |u - m| < 1 ∧ ¬ L ∣ m := by
  have hf : lo ≤ ⌊u⌋ := Int.le_floor.2 h₁
  have hf' := Int.floor_le u
  have hf'' := Int.lt_floor_add_one u
  rcases hf'.eq_or_lt with h | h
  · exact ⟨⌊u⌋, ⟨hf, by exact_mod_cast hf'.trans h₂⟩, .inl h.symm⟩
  have hc : ⌊u⌋ + 1 ≤ hi := Int.add_one_le_iff.2 (by exact_mod_cast h.trans_le h₂)
  by_cases hd : L ∣ ⌊u⌋
  · refine ⟨⌊u⌋ + 1, ⟨by omega, hc⟩, .inr ⟨?_, fun hd' ↦ ?_⟩⟩
    · push_cast
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have := Int.le_of_dvd one_pos ((Int.dvd_add_right hd).1 hd')
      omega
  · exact ⟨⌊u⌋, ⟨hf, by omega⟩, .inr ⟨abs_lt.2 ⟨by linarith, by linarith⟩, hd⟩⟩

/-- An integer `m` within `rL` of a multiple `c` of `L` stands for the real numbers `u` that round
to it as in `exists_int_mem_Icc_eq_or_not_dvd`: they are within `rL` of `c` too. -/
private theorem abs_sub_le_of_eq_or_not_dvd {L m c : ℤ} {r : ℕ} {u : ℝ} (hc : L ∣ c)
    (hmc : |m - c| ≤ r * L) (h : u = m ∨ |u - m| < 1 ∧ ¬ L ∣ m) : |u - c| ≤ r * L := by
  rcases h with rfl | ⟨hu, hm⟩
  · exact_mod_cast hmc
  have hne : |m - c| ≠ r * L := fun he ↦
    hm ((dvd_sub_left hc).1 ((dvd_abs L _).1 (he ▸ dvd_mul_left L _)))
  have hlt : ((|m - c| + 1 : ℤ) : ℝ) ≤ (r * L : ℤ) :=
    Int.cast_le.2 (Int.add_one_le_iff.2 (hmc.lt_of_ne hne))
  push_cast at hlt
  linarith [abs_sub_le u m c]

/-- A site `m` of the covering space whose reduction is within `d` of a site `y` with coordinates
divisible by a divisor `L` of the size of the torus is within `d` of a representative of `y` with
coordinates divisible by `L`. -/
private theorem exists_lift_dvd_abs_sub_le {n L d : ℕ} [NeZero n] (hn : L ∣ n) {y : Site n}
    (hy : ∀ i, L ∣ (y i).val) {m : Fin 4 → ℤ} (hd : dinf (ofs 0 m) y ≤ d) :
    ∃ c : Fin 4 → ℤ, ofs 0 c = y ∧ ∀ i, (L : ℤ) ∣ c i ∧ |m i - c i| ≤ d := by
  have hc (i : Fin 4) : ((m i - ((m i : ZMod n) - y i).valMinAbs : ℤ) : ZMod n) = y i := by
    simp
  refine ⟨fun i ↦ m i - ((m i : ZMod n) - y i).valMinAbs, funext fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · simp [ofs]
  · have h : (n : ℤ) ∣ (m i - ((m i : ZMod n) - y i).valMinAbs) - (y i).val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hc]
      simp
    exact (dvd_sub_left (Int.natCast_dvd_natCast.2 (hy i))).1
      ((Int.natCast_dvd_natCast.2 hn).trans h)
  · rw [sub_sub_cancel, Int.abs_eq_natAbs]
    have := dinf_le_iff.1 hd i
    simp only [ofs, Pi.add_apply, Pi.zero_apply, zero_add] at this
    exact_mod_cast this

variable {S : SeqDom}

/-- The point of the torus over `a₀u` is within `a₀d` of the point of the site `c` if every
coordinate of `u` is within `d` of that of `c`. -/
private theorem dist_coe_mul_ef_ofs_le {u : Fin 4 → ℝ} {c : Fin 4 → ℤ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, |u i - c i| ≤ d) :
    dist (fun i ↦ ((a0 S * u i : ℝ) : AddCircle (ellT S.L S.mT))) (S.ef (ofs 0 c)) ≤ d * a0 S := by
  have ha := a0_pos S
  refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
  rw [SeqDom.ef, Lattices.emb,
    coe_val_mul_eta (m := S.mT) S.Lpos (N0_eq S) (t := c i) (by simp [ofs]), dist_eq_norm,
    ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [mul_comm, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_right (h i) ha.le

/-- **The real box of a pair of sites near aligned centres** (Supplement `def:regular-families`,
`lem:regular-real-points`; Core `def:local-divergence-form`): if the sites of the box hull of the
cells with the offsets `O` at `x` and `x'` are within `rL` lattice units of a set `Z` of sites whose
coordinates are multiples of `L`, the smallest real box containing the two cells lies in the closed
neighbourhood of radius `rL a₀` of the points of `Z`. -/
theorem pairBox_subset_cthickening_of_aligned (S : SeqDom)
    (Z : Finset (Site (SequenceAverages.N0 S))) (r : ℕ) (O : Finset (Fin 4 → ℤ)) (ho : O.Nonempty)
    (x x' : Site (SequenceAverages.N0 S)) (hZ : ∀ y ∈ Z, ∀ i, S.L ∣ (y i).val)
    (h : ∀ z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ)))),
      ofs x z ∈ siteNbhd Z (r * S.L)) :
    pairBox S O ho x x' ⊆
      Metric.cthickening ((r : ℝ) * (S.L : ℝ) * a0 S) (S.ef '' (Z : Set _)) := by
  have ha := a0_pos S
  rintro _ ⟨t, ht, rfl⟩
  -- round the coordinates, in the unit `a₀`, to integers `m` of the box
  have hround (i : Fin 4) : ∃ m ∈ Set.Icc
      ((x i).val + (min 0 (displacement x x' i) + O.inf' ho (fun o ↦ o i)))
      ((x i).val + (max 0 (displacement x x' i) + O.sup' ho (fun o ↦ o i))),
      t i / a0 S = m ∨ |t i / a0 S - m| < 1 ∧ ¬ (S.L : ℤ) ∣ m := by
    obtain ⟨h₁, h₂⟩ := ht i
    refine exists_int_mem_Icc_eq_or_not_dvd (by have := S.three_le_L; omega) ?_ ?_
    · rw [le_div_iff₀' ha, Int.cast_add, Int.cast_natCast]
      exact h₁
    · rw [div_le_iff₀' ha, Int.cast_add, Int.cast_natCast]
      exact h₂
  choose m hm hmt using hround
  -- one centre `y` for the rounded site, and its representative `c` near `m`
  have hsite : ofs 0 m = ofs x (fun i ↦ m i - (x i).val) := by
    funext i
    simp [ofs]
  obtain ⟨y, hyZ, hy⟩ := mem_siteNbhd.1 (h (fun i ↦ m i - (x i).val)
    (mem_boxHull_union_vadd_of_forall_mem_Icc ho fun i ↦
      ⟨le_sub_iff_add_le'.2 (hm i).1, sub_le_iff_le_add'.2 (hm i).2⟩))
  have hL : S.L ∣ SequenceAverages.N0 S := by
    rw [N0_eq]
    exact (dvd_pow_self _ (by have := S.one_le_mT; omega)).mul_left 2
  obtain ⟨c, rfl, hc⟩ := exists_lift_dvd_abs_sub_le hL (hZ y hyZ) (hsite ▸ hy)
  refine Metric.mem_cthickening_of_dist_le _ _ _ _ (Set.mem_image_of_mem _ hyZ) ?_
  have hd := dist_coe_mul_ef_ofs_le (S := S) (u := fun i ↦ t i / a0 S) (c := c)
    (d := r * S.L) (by positivity) fun i ↦ by
      exact_mod_cast abs_sub_le_of_eq_or_not_dvd (hc i).1 (by exact_mod_cast (hc i).2) (hmt i)
  simpa only [mul_div_cancel₀ _ ha.ne'] using hd

/-- **The coordinates of the centre of a block are multiples of `L = 2h + 1`**: the site `Ly` of
`T^{(-1)}` of a site `y` of `T^{(0)}` (Supplement `def:two-local-sequences`). -/
theorem dvd_val_up_zero (h m k : ℕ) (y : Site (nn h m (k + 1) 1)) (i : Fin 4) :
    (2 * h + 1) ∣ (up h m (k + 1) 0 y i).val := by
  rw [up, ZMod.val_natCast, Nat.dvd_mod_iff (nn_succ h m (k + 1) 0 k.succ_pos ▸ dvd_mul_right _ _)]
  exact dvd_mul_right _ _

end CoreLean.WilsonLoop

namespace CoreLean.Lattices.SeqDom.IsLocalShift

open SequenceAverages MultiscaleAverages RetainedSmallField LatticePaths WilsonLoop

variable {A : SeqDom} (s : A.IsLocalShift)

/-- **The centres in `T^{(-1)}` of the blocks of a set `Y` of sites of `T^{(0)}`**: the sites `Ly`,
`y ∈ Y` (Supplement `def:two-local-sequences`), which are the points of `Y` on the finer lattice
(`ef_image_blockCentres`). -/
def blockCentres (Y : Finset (Site (SequenceAverages.N0 A))) :
    Finset (Site (SequenceAverages.N0 s.fine)) :=
  Y.image s.fineBase

variable {s} {X : Set (Tor (ellT A.L A.mT))} {Y : Finset (Site (SequenceAverages.N0 A))}

theorem mem_blockCentres {z : Site (SequenceAverages.N0 s.fine)} :
    z ∈ s.blockCentres Y ↔ ∃ y ∈ Y, s.fineBase y = z :=
  Finset.mem_image

/-- The coordinates of the centres of blocks are multiples of `L`. -/
theorem dvd_val_of_mem_blockCentres {z : Site (SequenceAverages.N0 s.fine)}
    (hz : z ∈ s.blockCentres Y) (i : Fin 4) : A.L ∣ (z i).val := by
  obtain ⟨y, -, rfl⟩ := mem_blockCentres.1 hz
  exact (L_eq A).symm ▸ dvd_val_up_zero (hS A) A.mT A.k _ i

variable (s Y) in
/-- The centres of the blocks of the sites of `Y` are the points of `Y`. -/
theorem ef_image_blockCentres :
    s.fine.ef '' (s.blockCentres Y : Set (Site (SequenceAverages.N0 s.fine))) =
      A.ef '' (Y : Set (Site (SequenceAverages.N0 A))) := by
  simp only [blockCentres, Finset.coe_image, Set.image_image, ef_fineBase]

/-- The radius `6a₀` of `X⁺` is `6L` in the unit `a_{-1}`. -/
private theorem six_mul_a0 : 6 * a0 A = ((6 : ℕ) : ℝ) * (s.fine.L : ℝ) * a0 s.fine := by
  rw [mul_assoc, fine_L, L_mul_a0_fine, Nat.cast_ofNat]

/-- **The sites of `T^{(-1)}` within `6L` lattice units of the centres of the blocks of sites of
`X` lie in `X⁺`** (Supplement `def:regular-families`). -/
theorem siteNbhd_blockCentres_subset_fineSet_plusDomain (hY : ∀ y ∈ Y, A.ef y ∈ X) :
    (siteNbhd (s.blockCentres Y) (6 * A.L) : Set (Site (SequenceAverages.N0 s.fine))) ⊆
      fineSet s.fine (plusDomain A X) := by
  intro z hz
  obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 (Finset.mem_coe.1 hz)
  have hwX : s.fine.ef w ∈ X :=
    Set.image_subset_iff.2 hY (ef_image_blockCentres s Y ▸ Set.mem_image_of_mem _ hw)
  refine Metric.mem_cthickening_of_dist_le _ _ _ _ hwX ?_
  rw [dist_eq_norm, GridMaps.norm_ef_sub, six_mul_a0 (s := s)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hzw) (a0_pos _).le

/-- **The real boxes of the Hölder numbers on `X⁺`** (Supplement `lem:regular-real-points`,
`def:regular-families`): if the sites of the box hull of the cells with the offsets `O` at two sites
of `T^{(-1)}` are within `6L` lattice units of the centres of the blocks of sites of `X`, the
smallest real box containing the two cells lies in `X⁺`. -/
theorem pairBox_subset_plusDomain (hY : ∀ y ∈ Y, A.ef y ∈ X)
    {O : Finset (Fin 4 → ℤ)} (ho : O.Nonempty) {x x' : Site (SequenceAverages.N0 s.fine)}
    (h : ∀ z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ)))),
      ofs x z ∈ siteNbhd (s.blockCentres Y) (6 * A.L)) :
    pairBox s.fine O ho x x' ⊆ plusDomain A X := by
  refine (pairBox_subset_cthickening_of_aligned s.fine _ 6 O ho x x'
    (fun _ ↦ dvd_val_of_mem_blockCentres) h).trans ?_
  rw [plusDomain, six_mul_a0 (s := s), ef_image_blockCentres]
  exact Metric.cthickening_subset_of_subset _ (Set.image_subset_iff.2 hY)

end CoreLean.Lattices.SeqDom.IsLocalShift
