module

public import CoreLean.CubeField6
public import CoreLean.LAIII9
public import CoreLean.PairTerms10
public import CoreLean.StepActGridSet
public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.FinerNumbers
public import CoreLean.WilsonLoop.Core.StepGrid

/-!
# The cubes of the terms of finer scales

The geometry in the proof of `prop:r-potentials` (Core, `BALABAN_CORE.tex`), in the coordinates of the sequence of the
step: the domain `X^{∼3}` of a term at scale `j` as the set `Z` of `prop:finer-second-order`, the `2⁴` cubes of `π_n`
which contain it if its diameter is at most `Ma_n`, and the number of the functions `ζ_□` which do not vanish on it.
-/

@[expose] public section

open Finset Set

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField WalkFamilies WalkBridge GridMaps RetainedUnit
  Cubes StepCubes

variable {S : SeqDom} {n : ℕ}

/-- **A site lies in a union of cubes of `π_n`** if and only if its cube is one of them. -/
theorem ef_mem_gset_iff (hn : n ≤ S.k) {X : Finset (scaleGrid S n).Idx} {x : Site (SequenceAverages.N0 S)} :
    S.ef x ∈ gset S n X ↔ (stepGrid S hn).cubeOf x ∈ X := by
  have h1 : ∀ c : (scaleGrid S n).Idx, S.ef x ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c) ↔
      (stepGrid S hn).cubeOf x = c := fun c => by
    have hc : gctr S n c ∈ Lat (ellT S.L S.mT) (piSide (S := S) S.mM n) :=
      gcells_subset_lat hn {c} (mem_coe.2 (mem_image_of_mem _ (mem_singleton_self c)))
    have e : refSite (N := SequenceAverages.N0 S) S.L S.mM n c = (stepGrid S hn).centre c := funext fun μ => by
      show (((c μ).val * S.L ^ (S.mM + n) : ℕ) : ZMod (SequenceAverages.N0 S)) = ((S.L ^ (S.mM + n) * (c μ).val : ℕ) : ZMod (SequenceAverages.N0 S))
      rw [mul_comm]
    rw [gridSide_eq_piSide, PairTerms.mem_cell_iff_dinf hc, crd_gctr, e]
    exact mem_siteBox.symm.trans (CubeGrid.mem_sites (g := stepGrid S hn) (c := c))
  unfold gset
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨c, hc, h⟩
    rwa [(h1 c).1 h]
  · exact fun h => ⟨_, h, (h1 _).2 rfl⟩

theorem fineSet_gset (hn : n ≤ S.k) (X : Finset (scaleGrid S n).Idx) :
    RetainedSmallField.fineSet S (gset S n X) = cubeSet (stepGrid S hn) X :=
  Set.ext fun _ => ef_mem_gset_iff hn

theorem side_eq (hn : n ≤ S.k) : (((stepGrid S hn).side : ℕ) : ℝ) = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n := by
  show ((S.L ^ (S.mM + n) : ℕ) : ℝ) = _
  rw [Nat.cast_pow, pow_add]

/-- The centre of a cube as the base point of the coordinates. -/
def cubeBase (hn : n ≤ S.k) (c : (scaleGrid S n).Idx) : Site (SequenceAverages.N0 S) := (stepGrid S hn).centre c

theorem centre_mem_bondsOf {N : ℕ} [NeZero N] {g : CubeGrid N} (hs : 3 ≤ g.side) {X : Finset g.Idx} {c₀ : g.Idx}
    (hc₀ : c₀ ∈ X) (ν : Fin 4) : g.centre c₀ ∈ bondsOf (cubeSet g X) ν := by
  obtain ⟨h, hh⟩ := g.odd_side
  refine ⟨?_, ?_⟩
  · show g.cubeOf (g.centre c₀) ∈ X
    rwa [CubeGrid.cubeOf_centre]
  · show g.cubeOf (g.centre c₀ + unit _ ν) ∈ X
    rw [← pt_zero, ← pt_add_single]
    refine cubeOf_pt_mem hc₀ fun μ => ?_
    rw [zero_add, Pi.single_apply]
    split_ifs
    · show 1 ≤ _; omega
    · simp

/-- **The set `Z` of a connected union `X` of cubes of `π_j`**, with `δ_Z = M(#X + 2)`. -/
theorem boxGeom_gset (hn : n ≤ S.k) (hs : 3 ≤ (stepGrid S hn).side) {X : Finset (scaleGrid S n).Idx} (hX : IsConn X)
    {c₀ : (scaleGrid S n).Idx} (hc₀ : c₀ ∈ X)
    (hN : 2 * ((stepGrid S hn).side * (#X + 2)) < SequenceAverages.N0 S) :
    BoxGeom S (gset S n X) n ((S.L : ℝ) ^ S.mM * (#X + 2)) (cubeBase hn c₀) (crdAt (cubeBase hn c₀)) where
  one_le := by
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 : (1 : ℝ) ≤ (#X : ℝ) + 2 := by have : (0 : ℝ) ≤ (#X : ℝ) := Nat.cast_nonneg _; linarith only [this]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  chart := by
    have e : (S.L : ℝ) ^ S.mM * (#X + 2) * (S.L : ℝ) ^ n = (((stepGrid S hn).side * (#X + 2) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, side_eq]; push_cast; ring
    have h1 : (stepGrid S hn).side * (#X + 1) + 1 ≤ (stepGrid S hn).side * (#X + 2) := by
      rw [mul_add, mul_add]; omega
    have h2 : (stepGrid S hn).side * (#X + 1) + 1 + 1 ≤ (stepGrid S hn).side * (#X + 2) := by
      rw [mul_add, mul_add]; omega
    have h3 : LinChart (RetainedSmallField.fineSet S (gset S n X)) (cubeBase hn c₀) (crdAt (cubeBase hn c₀))
        (((stepGrid S hn).side * (#X + 1) + 1 : ℕ) : ℝ) :=
      linChart_crdAt (by omega) fun x hx => d1_centre_le hs hX hc₀ (by rwa [← fineSet_gset hn])
    refine ⟨h3.zero, h3.step, fun x hx => (h3.bound x hx).trans ?_⟩
    rw [e]; exact_mod_cast h1
  base ν := by
    rw [fineSet_gset hn]
    exact centre_mem_bondsOf hs hc₀ ν
  chain ν x hx := by
    rw [fineSet_gset hn] at hx ⊢
    obtain ⟨γ, h1, h2, h4, h3⟩ := (bondPathIn_of_isConn hs hX hc₀ ν hx).exists_forall_mem
    refine ⟨γ, h1, h2, fun b hb => ⟨(h3 b hb).1.1, (h3 b hb).2.1, (h3 b hb).1.2, (h3 b hb).2.2⟩, ?_⟩
    have e : (S.L : ℝ) ^ S.mM * (#X + 2) * (S.L : ℝ) ^ n = (((stepGrid S hn).side * (#X + 2) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, side_eq]; push_cast; ring
    rw [e]
    exact_mod_cast h4.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-! ### The cubes of the side `2Ma_n` -/

/-- The `2⁴` cubes about a corner of the grid. -/
def octant {m : ℕ} [NeZero m] (q : Fin 4 → ZMod m) : Finset (Fin 4 → ZMod m) :=
  univ.filter fun c => ∀ μ, c μ = q μ ∨ c μ = q μ + 1

/-- A set of sites within the distance of half the side of a site lies in `2⁴` cubes about a corner. -/
theorem exists_octant {N : ℕ} [NeZero N] (g : CubeGrid N) {D : ℕ} (hD : 2 * D ≤ g.side) (x₀ : Site N) :
    ∃ q : g.Idx, ∀ x, Blocks.d1 x₀ x ≤ D → g.cubeOf x ∈ octant q := by
  obtain ⟨h, hh⟩ := g.odd_side
  have hh2 : (g.side - 1) / 2 = h := by omega
  obtain ⟨k, hk, hkx⟩ := exists_pt (g := g) x₀
  rw [hh2] at hk
  set c := g.cubeOf x₀ with hc
  refine ⟨fun μ => if 0 ≤ k μ then c μ else c μ - 1, fun x hx => mem_filter.2 ⟨mem_univ _, fun μ => ?_⟩⟩
  set t : ℤ := (x μ - x₀ μ).valMinAbs with ht
  have ht1 : t.natAbs ≤ D := by
    have h2 : Blocks.cd (x₀ μ - x μ) ≤ Blocks.d1 x₀ x :=
      Finset.single_le_sum (f := fun κ => Blocks.cd (x₀ κ - x κ)) (fun _ _ => Nat.zero_le _) (mem_univ μ)
    rw [Blocks.cd_sub_comm] at h2
    exact h2.trans hx
  have hkμ := hk μ
  have ex : x μ = blockCtr g.side (c μ) + ((k μ + t : ℤ) : ZMod N) := by
    have h3 : x₀ μ = blockCtr g.side (c μ) + ((k μ : ℤ) : ZMod N) := (congrFun hkx μ).symm
    rw [Int.cast_add, ← add_assoc, ← h3, ht, ZMod.coe_valMinAbs, add_sub_cancel]
  have hone : (blockCtr g.side (1 : ZMod g.num) : ZMod N) = ((g.side : ℤ) : ZMod N) := by
    have := blockCtr_eq_intCast g.side_mul_num (u := (1 : ZMod g.num)) (t := 1) (by simp)
    simpa using this
  have key : ∀ (u : ZMod g.num) (r : ℤ), r.natAbs ≤ h → x μ = blockCtr g.side u + (r : ZMod N) → g.cubeOf x μ = u :=
    fun u r hr he => by
      show blockIdx g.side g.num (x μ) = u
      rw [he]; exact blockIdx_blockCtr_add_intCast g.side_mul_num g.odd_side u (by rw [hh2]; exact hr)
  show g.cubeOf x μ = (if 0 ≤ k μ then c μ else c μ - 1) ∨ g.cubeOf x μ = (if 0 ≤ k μ then c μ else c μ - 1) + 1
  by_cases h0 : 0 ≤ k μ
  · rw [ite_eq_left h0]
    by_cases h1 : k μ + t ≤ h
    · exact Or.inl (key _ (k μ + t) (by omega) ex)
    · refine Or.inr (key _ (k μ + t - g.side) (by omega) ?_)
      rw [ex, blockCtr_add g.side_mul_num, hone]; push_cast; ring
  · rw [ite_eq_right h0, sub_add_cancel]
    by_cases h1 : -(h : ℤ) ≤ k μ + t
    · exact Or.inr (key _ (k μ + t) (by omega) ex)
    · refine Or.inl (key _ (k μ + t + g.side) (by omega) ?_)
      rw [ex, blockCtr_sub g.side_mul_num, hone]; push_cast; ring

/-! ### The functions of the cubes of the step -/

/-- The cubes of the step whose function does not vanish at some site of the union of the cubes of `Y`. -/
noncomputable def stepActive (S : SeqDom) (n : ℕ) (Y : Finset (scaleGrid S n).Idx) : Finset (Fin 4 → Fin (stepQ S n)) := by
  classical
  exact univ.filter fun k => ∃ x, S.ef x ∈ gset S n Y ∧ stepZeta S n k x ≠ 0

/-- They sum to one on these cubes. -/
theorem sum_stepActive (hn : n ≤ S.k) (Y : Finset (scaleGrid S n).Idx) {x : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ gset S n Y) : ∑ k ∈ stepActive S n Y, stepZeta S n k x = 1 := by
  classical
  refine (sum_subset (subset_univ _) fun k _ hk => ?_).trans (scaleZeta_sum hn (S.ef x))
  by_contra h
  exact hk (mem_filter.2 ⟨mem_univ _, x, hx, h⟩)

/-- **At most `4⁴` of the functions do not vanish on a given cube.** -/
theorem card_stepActive_le (hn : n ≤ S.k) (Y : Finset (scaleGrid S n).Idx) : #(stepActive S n Y) ≤ 4 ^ 4 * #Y := by
  classical
  have hs := StepCubes.stepSide_pos S n
  have hq : 0 < stepQ S n := zero_lt_two.trans_le (two_le_stepQ S n)
  have hp : ellT S.L S.mT = stepQ S n * stepSide S n := ellT_eq_stepQ S hn
  set B : (scaleGrid S n).Idx → Finset (Fin 4 → Fin (stepQ S n)) := fun c => Fintype.piFinset fun ν =>
    univ.filter fun t : Fin (stepQ S n) =>
      dist (((stepSide S n * (((t : ℕ) : ℝ) + 1 / 2) : ℝ)) : AddCircle (ellT S.L S.mT)) (gctr S n c ν) <
        7 / 6 * stepSide S n with hB
  have h1 : stepActive S n Y ⊆ Y.biUnion B := fun k hk => by
    obtain ⟨-, x, hx, hkx⟩ := mem_filter.1 hk
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    refine mem_biUnion.2 ⟨c, hc, Fintype.mem_piFinset.2 fun ν => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have h2 := scaleZeta_near n k (y := S.ef x) hkx
    rw [mem_cell, gridSide_eq_stepSide] at hxc
    have h3 := (norm_le_pi_norm (S.ef x - cornerPt S n k) ν).trans_lt h2
    have h4 := (norm_le_pi_norm (S.ef x - gctr S n c) ν).trans hxc
    rw [Pi.sub_apply] at h3 h4
    have h5 : dist (cornerPt S n k ν) (gctr S n c ν) ≤ ‖S.ef x ν - cornerPt S n k ν‖ + ‖S.ef x ν - gctr S n c ν‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (S.ef x ν) (cornerPt S n k ν)]
      exact dist_triangle _ _ _
    refine h5.trans_lt ?_
    linarith only [h3, h4]
  refine (Finset.card_le_card h1).trans ((card_biUnion_le_card_mul _ _ _ fun c _ => ?_).trans_eq (mul_comm _ _))
  rw [hB, Fintype.card_piFinset]
  refine (Finset.prod_le_prod fun ν _ => card_coord_near (R := 7 / 6) (B := 3) hs hq hp _ (by norm_num)).trans_eq ?_
  simp

end CoreLean.WilsonLoop
