module

public import CoreLean.WilsonLoop.Core.CoverGridBox
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood

/-!
# A cube of an index of a sequence of domains around a given cube

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:box-gauge`: a cube `□` of side
at most `104 M a_n`, with its neighbourhood in `Ω_n`, lies in a cube `□̂` of a grid of an index
`j ≥ n` whose neighbourhood lies in `Ω_{j-1} ∖ Ω_{j+1}`, as `thm:minimiser`(iii), (iv) ask.  The
Core takes `j` as the index of a layer which meets `□`, or the next one, in four cases.  Here `j` is
the largest index with `j = n` or `Ω_j` within the distance `ρ_j` of `□`, where `ρ_j` bounds the
distance from `□` of the neighbourhood of `□̂`; this needs no cases for `□̂`.  Upstream has the
arithmetic of the four cases of the Core in `CoreLean.BoxGaugeArith`, which is not used here.

## Main statements

* `DomainSeq.exists_index_siteNbhd`: the index `j` of a set of sites.
* `CoverGridBox.exists_cube_of_corner`: the cube `□̂` of a grid around a cube of the covering space.
* `Scales.exists_mem_siteNbhd_of_mem_coverBox`: the points of the real box of a grid box are in the
  cells of the sites near the box.

## References

* Core, `lem:box-gauge` and its proof, `thm:minimiser`(iii), (iv), `eq:minimiser-cube`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

open WilsonLoop

/-- **The cube of a grid around a cube of the covering space** (Core, the proof of `lem:box-gauge`:
"let `□̂` be a smallest cube which is a union of cubes of `π^{M₁}_j`, contains `□`, and has a side
of at least …").  For an odd cell width `w` and `m ≥ 2` the cube of side `q > 0` with the least
corner `c` lies in a cube of at least `m` cells on a side, whose side is at most `q + 2w` or `m w`,
and the points of the grid cube with the margin `μ` are within `m w + μ` of the given cube. -/
theorem RetainedGauge.CoverGridBox.exists_cube_of_corner {w : ℕ} (hw : Odd w) (c : Fin 4 → ℤ)
    {q m : ℕ} (hq : 0 < q) (hm : 2 ≤ m) :
    ∃ B : RetainedGauge.CoverGridBox, (∀ i, B.cells i = B.cells 0) ∧ m ≤ B.cells 0 ∧
      B.cells 0 * w ≤ max (q + 2 * w) (m * w) ∧
      (∀ z : Fin 4 → ℤ, (∀ i, c i ≤ z i ∧ z i < c i + q) → z ∈ B.fineSites w 0) ∧
      ∀ margin : ℕ, ∀ y ∈ B.fineSites w margin,
        ∃ z : Fin 4 → ℤ, (∀ i, c i ≤ z i ∧ z i < c i + q) ∧
          ∀ i, |y i - z i| ≤ (m * w + margin : ℕ) := by
  obtain ⟨h, rfl⟩ := hw
  set w := 2 * h + 1 with hw
  have hw0 : 0 < w := by omega
  have hh : w / 2 = h := by omega
  -- the number of cells
  set l := max m (q / w + 2) with hl
  have hlq : l * w ≤ max (q + 2 * w) (m * w) := by
    rcases max_cases m (q / w + 2) with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> rw [hl, h₁]
    · exact le_max_right _ _
    · refine le_max_of_le_left ?_
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self q w) _
  have hql : q + w ≤ l * w := by
    have h₁ : q < (q / w + 1) * w := by
      have := Nat.lt_div_mul_add (a := q) hw0
      rwa [add_mul, one_mul]
    have h₂ : (q / w + 2) * w ≤ l * w := Nat.mul_le_mul_right _ (le_max_right _ _)
    nlinarith
  -- the cell of the corner
  let f : Fin 4 → ℤ := fun i ↦ (c i + h) / w
  have hf i : (w : ℤ) * f i ≤ c i + h ∧ c i + h < w * f i + w := by
    have hwz : (0 : ℤ) < w := by exact_mod_cast hw0
    have h₁ := Int.mul_ediv_add_emod (c i + h) w
    have h₂ := Int.emod_nonneg (c i + h) hwz.ne'
    have h₃ := Int.emod_lt_of_pos (c i + h) hwz
    constructor <;> simp only [f] <;> linarith
  have hlz : (q : ℤ) + w ≤ l * w := by exact_mod_cast hql
  have hwz : (w : ℤ) = 2 * h + 1 := by exact_mod_cast hw
  refine ⟨⟨f, fun _ ↦ l, fun _ ↦ by omega⟩, fun _ ↦ rfl, le_max_left _ _, hlq, fun z hz i ↦ ?_,
    fun margin y hy ↦ ⟨fun i ↦ max (c i) (min (y i) (c i + q - 1)), fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := hf i
    obtain ⟨h₃, h₄⟩ := hz i
    have e : (w : ℤ) * (f i + l - 1) = w * f i + l * w - w := by ring
    dsimp only
    rw [hh, e]
    push_cast
    constructor <;> linarith
  · have : (0 : ℤ) < q := by exact_mod_cast hq
    dsimp only
    omega
  · obtain ⟨h₁, h₂⟩ := hf i
    obtain ⟨h₃, h₄⟩ := hy i
    have e : (w : ℤ) * (f i + l - 1) = w * f i + l * w - w := by ring
    dsimp only at h₃ h₄
    rw [hh] at h₃ h₄
    rw [e] at h₄
    have hlz' : (l : ℤ) * w ≤ max (q + 2 * w) (m * w) := by exact_mod_cast hlq
    have hmz : (2 : ℤ) * w ≤ m * w := by exact_mod_cast Nat.mul_le_mul_right w hm
    have hqz : (0 : ℤ) < q := by exact_mod_cast hq
    push_cast
    rw [abs_le]
    omega

namespace WilsonLoop

open Lattices RetainedGauge RetainedVariational Blocks LatticePaths

/-- **The points of the real box of a grid box** with the margin `μ` lie in the cells of the fine
sites of the box with this margin; if these project into the set `T`, a point of the closed union of
the cells of a set `X` is within the distance `1` of `T` from a site of `X`. -/
theorem Scales.exists_mem_siteNbhd_of_mem_coverBox (S : Scales) {B : CoverGridBox}
    {w margin : ℕ} (hw : Odd w) {T X : Finset (Site S.size)}
    (hT : ∀ y ∈ B.fineSites w margin, ofs 0 y ∈ T) {z : Fin 4 → ℝ}
    (hz : z ∈ minimalOrbitCoverBox (eta S.L S.k) B w margin)
    (hX : (fun μ ↦ (z μ : AddCircle (ellT S.L S.mT))) ∈ S.toTorus X) :
    ∃ x ∈ X, x ∈ siteNbhd T 1 := by
  obtain ⟨y, hy, hzy⟩ := B.exists_mem_fineSites_abs_sub_le (eta_pos S.L_pos) hw hz
  obtain ⟨y', hy', hzy'⟩ := Scales.mem_toTorus.1
    (S.coe_mem_toTorus_of_abs_sub_le (mem_singleton_self (ofs 0 y)) hzy)
  obtain ⟨x, hx, hzx⟩ := Scales.mem_toTorus.1 hX
  rw [mem_singleton.1 hy'] at hzy'
  refine ⟨x, hx, mem_siteNbhd.2 ⟨_, hT y hy, ?_⟩⟩
  refine Scales.dinf_le_of_dist_le hzy' ?_
  rw [Δ, mem_cell, sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul, ← dist_eq_norm,
    dist_comm] at hzx
  have := eta_pos (L := S.L) (k := S.k) S.L_pos
  rw [Nat.cast_one, one_mul]
  linarith

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **The index of a cube in a sequence of domains** (Core, the proof of `lem:box-gauge`, the choice
of `j'`).  Let `Λ` be a set of sites of diameter at most `104 M L^n`, with its `M L^n`-neighbourhood
in `Ω_n`, for a sequence with the separation `27 M ≤ R L^e`, and let `r L ≤ M`, `5 ≤ L`.  Then there
is an index `n ≤ j ≤ k` such that the `r L^j`-neighbourhood of `Λ` lies in `Ω_{j-1}` and does not
meet `Ω_{j+1}`; and it lies in the `M L^n`-neighbourhood of `Λ` or in `Ω₁`. -/
theorem DomainSeq.exists_index_siteNbhd (D : DomainSeq S e he R) (hL : 5 ≤ S.L) {n M r : ℕ}
    (hn : n ≤ S.k) (hR : 27 * M ≤ R * S.L ^ e) (hr : r * S.L ≤ M) {Λ : Finset (Site S.size)}
    (hΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, dinf x y ≤ 104 * (M * S.L ^ n))
    (hΛn : siteNbhd Λ (M * S.L ^ n) ⊆ D.Ω n) :
    ∃ j, n ≤ j ∧ j ≤ S.k ∧ siteNbhd Λ (r * S.L ^ j) ⊆ D.Ω (j - 1) ∧
      Disjoint (siteNbhd Λ (r * S.L ^ j)) (D.Ω (j + 1)) ∧
      siteNbhd Λ (r * S.L ^ j) ⊆ siteNbhd Λ (M * S.L ^ n) ∪ D.Ω 1 := by
  classical
  have hrM : r ≤ M := (Nat.le_mul_of_pos_right r S.L_pos).trans hr
  -- `ρ_{j+1} ≤ M L^j`
  have hstep : ∀ j, r * S.L ^ (j + 1) ≤ M * S.L ^ j := fun j ↦ by
    rw [pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul_right _ hr
  let p : ℕ → Prop := fun j ↦ j = n ∨ (n < j ∧ (siteNbhd Λ (r * S.L ^ j) ∩ D.Ω j).Nonempty)
  set j := Nat.findGreatest p S.k with hj
  have hpj : p j := Nat.findGreatest_spec hn (Or.inl rfl)
  have hnj : n ≤ j := Nat.le_findGreatest hn (Or.inl rfl)
  have hjk : j ≤ S.k := Nat.findGreatest_le _
  have hdisj : Disjoint (siteNbhd Λ (r * S.L ^ j)) (D.Ω (j + 1)) := by
    rcases hjk.eq_or_lt with h | h
    · rw [D.Ω_eq_empty _ (by omega)]
      exact disjoint_empty_right _
    · have hnp := Nat.findGreatest_is_greatest (P := p) (Nat.lt_succ_self j) h
      refine (disjoint_iff_inter_eq_empty.2 ?_).mono_left (siteNbhd_mono subset_rfl
        (Nat.mul_le_mul_left r (Nat.pow_le_pow_right S.L_pos (Nat.le_succ j))))
      by_contra hne
      exact hnp (Or.inr ⟨by omega, nonempty_iff_ne_empty.2 hne⟩)
  clear_value j
  suffices H : siteNbhd Λ (r * S.L ^ j) ⊆ D.Ω (j - 1) ∧
      (siteNbhd Λ (r * S.L ^ j) ⊆ siteNbhd Λ (M * S.L ^ n) ∨ n + 2 ≤ j) from
    ⟨j, hnj, hjk, H.1, hdisj, H.2.elim (·.trans subset_union_left) fun h ↦
      (H.1.trans (D.Ω_anti (by omega))).trans subset_union_right⟩
  rcases (by omega : j = n ∨ j = n + 1 ∨ n + 2 ≤ j) with h | h | h
  · have h₁ := siteNbhd_mono (subset_refl Λ) (Nat.mul_le_mul_right (S.L ^ n) hrM)
    rw [h]
    exact ⟨h₁.trans (hΛn.trans (D.Ω_anti (Nat.sub_le _ _))), Or.inl h₁⟩
  · have h₁ := siteNbhd_mono (subset_refl Λ) (hstep n)
    rw [h, Nat.add_sub_cancel]
    exact ⟨h₁.trans hΛn, Or.inl h₁⟩
  · refine ⟨fun x hx ↦ ?_, Or.inr h⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = n + i + 2 := ⟨j - n - 2, by omega⟩
    obtain ⟨z, hz⟩ := (hpj.resolve_left (by omega)).2
    obtain ⟨hz, hzj⟩ := mem_inter.1 hz
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    obtain ⟨y', hy', hzy⟩ := mem_siteNbhd.1 hz
    by_contra hxj
    have hsep := D.sep (n + i + 1) (by omega) (by omega) x (mem_compl.2 hxj) z hzj
    have h₁ := dinf_triangle x y z
    have h₂ := dinf_triangle y y' z
    rw [dinf_comm y' z] at h₂
    have h₃ := hΛ y hy y' hy'
    have h₄ : r * S.L ^ (n + i + 2) ≤ M * S.L ^ (n + i + 1) := hstep _
    have h₅ : 104 * (M * S.L ^ n) ≤ 25 * (M * S.L ^ (n + i + 1)) := by
      have : 5 * S.L ^ n ≤ S.L ^ (n + i + 1) := by
        rw [show n + i + 1 = (n + i) + 1 by ring, pow_succ']
        exact Nat.mul_le_mul hL (Nat.pow_le_pow_right S.L_pos (Nat.le_add_right _ _))
      nlinarith [Nat.mul_le_mul_left M this]
    have h₆ : 27 * (M * S.L ^ (n + i + 1)) ≤ R * S.L ^ e * S.L ^ (n + i + 1) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hR
    omega

end WilsonLoop

end CoreLean
