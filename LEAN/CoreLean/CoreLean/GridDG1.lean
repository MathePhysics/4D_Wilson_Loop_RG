module

public import CoreLean.DetPolymers
public import CoreLean.GridAdj
public import CoreLean.PermCov
public import CoreLean.WilsonLoop.Lattice.PlaqIn

@[expose] public section

/-! # `lem:derived-grid-maps`, DG1–DG2: offsets near `X` and distances of grid cubes from a complement

* DG1. A grid map keeps the offsets between the sites of `X` (`GridMap.valMinAbs_sub`), so that for `A ⊂ X`, a site of
  `X` and a small offset `w`, `x₀ + w ∈ A` iff `τx₀ + w ∈ τ(A)` (`GridMap.ofs_mem_image_iff`).
* DG2. Let `Z` be a union of cubes of a grid of the side `(2h + 1)a₀`, centred at fine sites, so that its faces lie at
  half-integers. A point outside `Z` lies in the unit cell of a fine site outside `Z` (`not_mem_of_unit`), and the open
  unit cell of a site outside `Z` misses `Z` (`mem_of_interior`). Hence, for `D ≥ 1`, the distance of a cube of the
  grid from `Zᶜ` is at least `Da₀` iff the fine sites within `h + D` of its centre lie in `Z` (`le_setDist_iff`), and
  it exceeds `da₀` iff those within `h + d + 1` do (`lt_setDist_iff`).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField

/-! ### DG1 -/

/-! ### DG2 -/

section Gen

variable (S : SeqDom)

local notation "Torus" => Tor (ellT S.L S.mT)

variable {S}

variable {h hZ : ℕ} {C : Set (Tor (ellT S.L S.mT))}

/-- **A point within less than `a₀/2` of a fine site, lying in `Z`, has the site in `Z`.** -/
lemma mem_of_interior (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {y : Site (SequenceAverages.N0 S)} {p : Torus} (hp : ‖p - S.ef y‖ < SequenceAverages.a0 S / 2)
    (hpZ : p ∈ cubesOf S (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) :
    S.ef y ∈ cubesOf S (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  have ha := CoreLean.SequenceAverages.a0_pos S
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 hpZ
  refine Set.mem_iUnion₂.2 ⟨c, hc, mem_cell.2 ?_⟩
  have h1 := mem_cell.1 hpc
  have h2 : ‖S.ef y - c‖ < ((h : ℝ) + 1) * SequenceAverages.a0 S := by
    calc ‖S.ef y - c‖ = ‖-(p - S.ef y) + (p - c)‖ := by congr 1; abel
      _ ≤ ‖-(p - S.ef y)‖ + ‖p - c‖ := norm_add_le _ _
      _ < SequenceAverages.a0 S / 2 + (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) / 2 := by
          rw [norm_neg]; linarith
      _ = ((h : ℝ) + 1) * SequenceAverages.a0 S := by push_cast; ring
  rw [norm_ef_sub_lat (hC hc)] at h2 ⊢
  have h3 : (Blocks.dinf y (crd S 0 c) : ℝ) < (h : ℝ) + 1 := lt_of_mul_lt_mul_right h2 ha.le
  have h4 : Blocks.dinf y (crd S 0 c) < h + 1 := by exact_mod_cast h3
  have h5 : (Blocks.dinf y (crd S 0 c) : ℝ) ≤ h := by exact_mod_cast (by omega : Blocks.dinf y (crd S 0 c) ≤ h)
  have : (Blocks.dinf y (crd S 0 c) : ℝ) * SequenceAverages.a0 S ≤ (h : ℝ) * SequenceAverages.a0 S :=
    mul_le_mul_of_nonneg_right h5 ha.le
  push_cast
  nlinarith

/-- **The lower bound**: if the fine sites within `h + D` of the centre lie in `Z`, every point outside `Z` is at a
distance of at least `Da₀` from the cube. -/
lemma dist_ge_of_ball (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {c : Torus} (hc : c ∈ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) {D : ℕ}
    (hball : ∀ y, Blocks.dinf y (crd S 0 c) ≤ h + D →
      S.ef y ∈ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)
    {p : Torus} (hp : p ∉ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C) {z : Torus}
    (hz : z ∈ cell (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) c) :
    (D : ℝ) * SequenceAverages.a0 S ≤ dist p z := by
  have ha := CoreLean.SequenceAverages.a0_pos S
  obtain ⟨y, hy⟩ := exists_fine_near S p
  have hyZ : S.ef y ∉ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := fun h' =>
    hp (mem_of_unit hC h' hy)
  have hd : h + D + 1 ≤ Blocks.dinf y (crd S 0 c) := by
    by_contra hlt
    exact hyZ (hball y (by omega))
  have hd' : ((h : ℝ) + D + 1) * SequenceAverages.a0 S ≤ ‖S.ef y - c‖ := by
    rw [norm_ef_sub_lat hc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) ha.le
  have hz' := mem_cell.1 hz
  rw [dist_eq_norm]
  have htri : ‖S.ef y - c‖ ≤ ‖S.ef y - p‖ + ‖p - z‖ + ‖z - c‖ := by
    calc ‖S.ef y - c‖ = ‖(S.ef y - p) + (p - z) + (z - c)‖ := by congr 1; abel
      _ ≤ _ := norm_add₃_le
  have hyp : ‖S.ef y - p‖ ≤ SequenceAverages.a0 S / 2 := by rw [norm_sub_rev]; exact hy
  push_cast at hz'
  nlinarith

/-- **The upper bound**: a fine site outside `Z` within `h + 1 + e` of the centre, `e ≥ 0`, puts the cube within the
distance `ea₀` of `Zᶜ`. -/
lemma setDist_le_of_out (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {c : Torus} (hc : c ∈ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) {e : ℕ}
    {y : Site (SequenceAverages.N0 S)} (hy : S.ef y ∉ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)
    (hyd : Blocks.dinf y (crd S 0 c) ≤ h + 1 + e) :
    setDist (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)ᶜ
      (cell (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) c) ≤ (e : ℝ) * SequenceAverages.a0 S := by
  have ha := CoreLean.SequenceAverages.a0_pos S
  set a := SequenceAverages.a0 S with ha_def
  set s := ((2 * h + 1 : ℕ) : ℝ) * a with hs_def
  have hcd : dist (S.ef y) c = (Blocks.dinf y (crd S 0 c) : ℝ) * a := by
    rw [dist_eq_norm, norm_ef_sub_lat hc]
  by_cases hin : Blocks.dinf y (crd S 0 c) ≤ h
  · -- the site lies in the cube
    have hyc : S.ef y ∈ cell s c := by
      rw [mem_cell, ← dist_eq_norm, hcd, hs_def]
      have : (Blocks.dinf y (crd S 0 c) : ℝ) ≤ h := by exact_mod_cast hin
      push_cast; nlinarith
    calc _ ≤ dist (S.ef y) (S.ef y) := setDist_le hy hyc
      _ = 0 := dist_self _
      _ ≤ (e : ℝ) * a := by positivity
  · push Not at hin
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set ε' := min ε (a / 4) with hε'
    have hε'0 : 0 < ε' := lt_min hε (by linarith)
    have hε'a : ε' ≤ a / 4 := min_le_right _ _
    have hε'e : ε' ≤ ε := min_le_left _ _
    have hdin : ((h : ℝ) + 1) ≤ Blocks.dinf y (crd S 0 c) := by exact_mod_cast hin
    have hdle : (Blocks.dinf y (crd S 0 c) : ℝ) ≤ h + 1 + e := by exact_mod_cast hyd
    -- a point `p` in the open unit cell of `y`, near the cube
    obtain ⟨p, hp1, hp2⟩ := (exists_near_both_iff (a := a / 2 - ε')
      (b := (Blocks.dinf y (crd S 0 c) : ℝ) * a - a / 2 + ε') (by linarith) (by nlinarith) (S.ef y) c).2
      (by rw [hcd]; linarith)
    have hpZ : p ∉ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * a) C := fun h' => hy (mem_of_interior hC (by rw [← dist_eq_norm]; linarith) h')
    -- a point `z` of the cube near `p`
    obtain ⟨z, hz1, hz2⟩ := (exists_near_both_iff (a := s / 2)
      (b := (Blocks.dinf y (crd S 0 c) : ℝ) * a - a / 2 + ε' - s / 2) (by positivity)
      (by rw [hs_def]; push_cast; nlinarith) c p).2 (by rw [dist_comm]; linarith)
    have hzc : z ∈ cell s c := mem_cell.2 (by rw [← dist_eq_norm]; exact hz1)
    calc _ ≤ dist p z := setDist_le hpZ hzc
      _ ≤ (Blocks.dinf y (crd S 0 c) : ℝ) * a - a / 2 + ε' - s / 2 := by rw [dist_comm]; exact hz2
      _ ≤ (e : ℝ) * a + ε := by rw [hs_def]; push_cast; nlinarith

/-- **`Da₀ ≤ d(Zᶜ, cube)` iff the fine sites within `h + D` of the centre lie in `Z`**, `D ≥ 1`. -/
theorem le_setDist_iff (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {c : Torus} (hc : c ∈ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) {D : ℕ} (hD : 1 ≤ D) :
    ((cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)ᶜ.Nonempty →
      (D : ℝ) * SequenceAverages.a0 S ≤ setDist (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)ᶜ
        (cell (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) c)) ↔
      ∀ y, Blocks.dinf y (crd S 0 c) ≤ h + D →
        S.ef y ∈ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  have ha := CoreLean.SequenceAverages.a0_pos S
  constructor
  · intro hd y hy
    by_contra hyZ
    have h1 := setDist_le_of_out hC hc (e := D - 1) hyZ (by omega)
    have h2 := hd ⟨_, hyZ⟩
    have h3 : ((D - 1 : ℕ) : ℝ) < D := by
      have : D - 1 < D := by omega
      exact_mod_cast this
    nlinarith
  · intro hball hne
    obtain ⟨p₀, hp₀⟩ := hne
    refine le_csInf ⟨_, p₀, hp₀, c, mem_cell.2 (by simp; positivity), rfl⟩ ?_
    rintro _ ⟨p, hp, z, hz, rfl⟩
    exact dist_ge_of_ball hC hc hball hp hz

/-- **`da₀ < d(Zᶜ, cube)` iff the fine sites within `h + d + 1` of the centre lie in `Z`.** -/
theorem lt_setDist_iff (hC : C ⊆ Lat (ellT S.L S.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S))
    {c : Torus} (hc : c ∈ Lat (ellT S.L S.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S)) (d : ℕ) :
    ((cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)ᶜ.Nonempty →
      (d : ℝ) * SequenceAverages.a0 S < setDist (cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C)ᶜ
        (cell (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) c)) ↔
      ∀ y, Blocks.dinf y (crd S 0 c) ≤ h + (d + 1) →
        S.ef y ∈ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := by
  have ha := CoreLean.SequenceAverages.a0_pos S
  rw [← le_setDist_iff hC hc (D := d + 1) (by omega)]
  constructor
  · intro h' hne
    have := h' hne
    have e1 : ((d : ℝ)) * SequenceAverages.a0 S < ((d + 1 : ℕ) : ℝ) * SequenceAverages.a0 S := by
      push_cast; nlinarith
    -- the distance is a multiple of `a₀` above `da₀`: use the upper bound at a site outside
    by_contra hlt
    push Not at hlt
    have hball_fail : ¬ ∀ y, Blocks.dinf y (crd S 0 c) ≤ h + (d + 1) →
        S.ef y ∈ cubesOf S (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 S) C := fun hb =>
      (not_le.2 hlt) ((le_setDist_iff hC hc (D := d + 1) (by omega)).2 hb hne)
    push Not at hball_fail
    obtain ⟨y, hy, hyZ⟩ := hball_fail
    have h1 := setDist_le_of_out hC hc (e := d) hyZ (by omega)
    linarith
  · intro h' hne
    have := h' hne
    have e1 : ((d : ℝ)) * SequenceAverages.a0 S < ((d + 1 : ℕ) : ℝ) * SequenceAverages.a0 S := by
      push_cast; nlinarith
    linarith

end Gen

end GridMaps
end CoreLean
