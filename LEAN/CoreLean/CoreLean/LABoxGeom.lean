module

public import CoreLean.BGA7
public import CoreLean.LACubeSplit
public import CoreLean.ParamLocR

@[expose] public section

/-! # The box of a term: a union of cubes, at a distance from the term

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "the box `Z_τ` is a union of
cubes of `π_{λ−1}` in `□^{∼4}` with `j ≤ λ − 1 ≤ l − 1` and `X_τ ⊂ Z_τ^{∼−1}`".

`Z^{(l)}_X` (`Zl`) is the union of the cubes of `π_{l−1}` (side `s = Ma_{l−1}`) about the lattice points `c` within
`s` of a lattice point `c'` whose open cube meets `X` (`Zl_isCubeUnion`). For a domain `X ∈ 𝐃_j`, `j ≤ l − 1`, every point
of the torus within `s/2` of a point `z` of `X` lies in `Z^{(l)}_X` (`Zl_far`): `z` lies in a cube of `π_j` of `X` whose
centre `c_j ∈ X` is strictly inside a cube of `π_{l−1}` about `c'` (`not_mem_boundary`, `L` odd), a point `w` within
`s/2` of `z` lies in a cube about some `c`, and `‖c − c'‖ < 2s` forces `‖c − c'‖ ≤ s` for points of the lattice
(`lat_norm_le_of_lt`). Hence `dist(X, Z^c) ≥ s/2`.
* `lat_norm_le_of_lt`, `Zl_isCubeUnion`, `Zl_far`, `Zl_far_pt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

/-- **A point of the lattice of spacing `a` of norm less than `2a` has norm at most `a`.** -/
theorem lat_norm_le_of_lt {p a : ℝ} {M : ℕ} (ha : 0 < a) (hM : 0 < M) (hp : p = M * a) {t : Tor p}
    (ht : t ∈ Lat p a) (h2 : ‖t‖ < 2 * a) : ‖t‖ ≤ a := by
  refine (pi_norm_le_iff_of_nonneg ha.le).2 fun ν => ?_
  obtain ⟨r, hr⟩ := ht ν
  obtain ⟨s, -, hsn, -⟩ := latC_norm ha hM hp r
  have hν : ‖t ν‖ ≤ ‖t‖ := norm_le_pi_norm t ν
  rw [hr, hsn] at hν ⊢
  have h1 : |(s : ℝ)| < 2 := by
    by_contra hc
    push Not at hc
    nlinarith
  have h2' : |s| ≤ 1 := by
    have : ((|s| : ℤ) : ℝ) < 2 := by push_cast; exact h1
    have : |s| < 2 := by exact_mod_cast this
    omega
  have h3 : |(s : ℝ)| ≤ 1 := by
    have : ((|s| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h2'
    push_cast at this; exact this
  nlinarith

variable (S : SeqDom)

/-- `stepSide` is the side `gridSide` of the grid `π_l`. -/
lemma stepSide_eq_gridSide (l : ℕ) : stepSide S l = gridSide S (S.L ^ S.mM) l := by
  unfold stepSide gridSide
  push_cast
  rfl

/-- **`Z^{(l)}_X` is a union of cubes of `π_{l−1}`.** -/
theorem Zl_isCubeUnion (l : ℕ) (X : Set (Tor (ellT S.L S.mT))) :
    IsCubeUnion S (gridSide S (S.L ^ S.mM) (l - 1)) (Zl S l X) := by
  refine ⟨{c | c ∈ Lat (ellT S.L S.mT) (stepSide S (l - 1)) ∧
      ∃ c' ∈ Lat (ellT S.L S.mT) (stepSide S (l - 1)), ‖c - c'‖ ≤ stepSide S (l - 1) ∧
        ∃ x ∈ X, ‖x - c'‖ < stepSide S (l - 1) / 2}, fun c hc => ?_, ?_⟩
  · rw [← stepSide_eq_gridSide]; exact hc.1
  · ext y
    simp only [Zl, cubesOf, Set.mem_setOf_eq, Set.mem_iUnion, ← stepSide_eq_gridSide]
    constructor
    · rintro ⟨c, hc, hyc, c', hc', hcc', x, hx, hxc'⟩
      exact ⟨c, ⟨hc, c', hc', hcc', x, hx, hxc'⟩, mem_cell.2 hyc⟩
    · rintro ⟨c, ⟨hc, c', hc', hcc', x, hx, hxc'⟩, hyc⟩
      exact ⟨c, hc, mem_cell.1 hyc, c', hc', hcc', x, hx, hxc'⟩

/-- **The points within `s/2` of a domain `X ∈ 𝐃_j` lie in `Z^{(l)}_X`**, `j ≤ l − 1 ≤ k`, `s = Ma_{l−1}`. -/
theorem Zl_far {j l : ℕ} (hjl : j ≤ l - 1) (hlk : l - 1 ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    (hX : IsLocDomain S j X) {z : Tor (ellT S.L S.mT)} (hz : z ∈ X) {w : Tor (ellT S.L S.mT)}
    (hw : dist z w < stepSide S (l - 1) / 2) : w ∈ Zl S l X := by
  have hs := stepSide_pos S (l - 1)
  have hsj := stepSide_pos S j
  -- the periods
  have hmk : S.mM + (l - 1) ≤ S.mT + S.k := by have := S.mM_le; omega
  have hmkj : S.mM + j ≤ S.mT + S.k := by have := S.mM_le; omega
  have hp := ellT_eq_gridSide S (m := S.mM) (j := l - 1) hmk
  have hpj := ellT_eq_gridSide S (m := S.mM) (j := j) hmkj
  rw [← stepSide_eq_gridSide] at hp hpj
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + (l - 1))) := by have := S.Lpos; positivity
  have hMj : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + j)) := by have := S.Lpos; positivity
  -- `s = L^{l−1−j}s_j`
  have hss : stepSide S (l - 1) = ((S.L ^ (l - 1 - j) : ℕ) : ℝ) * stepSide S j := by
    have := stepSide_add (S := S) j (l - 1 - j)
    rw [show j + (l - 1 - j) = l - 1 by omega] at this
    rw [this]; push_cast; ring
  have hodd : Odd (S.L ^ (l - 1 - j)) := S.L_odd.pow
  -- the cube of `π_j` of `X` containing `z`
  obtain ⟨C, hC, hXC, -⟩ := hX
  rw [← stepSide_eq_gridSide] at hC hXC
  rw [hXC] at hz
  simp only [cubesOf, Set.mem_iUnion] at hz
  obtain ⟨cj, hcj, hzcj⟩ := hz
  have hcjX : cj ∈ X := by
    rw [hXC]
    simp only [cubesOf, Set.mem_iUnion]
    exact ⟨cj, hcj, mem_cell.2 (by rw [sub_self, norm_zero]; positivity)⟩
  -- the cube of `π_{l−1}` strictly containing `c_j`
  obtain ⟨c', hc', hcjc'⟩ := cells_cover hs cj
  have hne := not_mem_boundary hsj hMj hpj hodd hss (hC hcj) hc'
  have hlt : ‖cj - c'‖ < stepSide S (l - 1) / 2 := lt_of_le_of_ne (mem_cell.1 hcjc') hne
  -- the cube of `π_{l−1}` containing `w`
  obtain ⟨c, hc, hwc⟩ := cells_cover hs w
  refine ⟨c, hc, mem_cell.1 hwc, c', hc', ?_, cj, hcjX, hlt⟩
  -- `‖c − c'‖ < 2s`, hence `≤ s`
  have h1 : ‖w - c‖ ≤ stepSide S (l - 1) / 2 := mem_cell.1 hwc
  have h2 : ‖z - cj‖ ≤ stepSide S j / 2 := mem_cell.1 hzcj
  have h3 : ‖w - z‖ < stepSide S (l - 1) / 2 := by rw [← dist_eq_norm, dist_comm]; exact hw
  have hsjs : stepSide S j ≤ stepSide S (l - 1) := by
    rw [hss]
    have : (1 : ℝ) ≤ ((S.L ^ (l - 1 - j) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    nlinarith
  have e : c - c' = -(w - c) + (w - z) + (z - cj) + (cj - c') := by abel
  have hlt2 : ‖c - c'‖ < 2 * stepSide S (l - 1) := by
    rw [e]
    have t := norm_add_le (-(w - c) + (w - z) + (z - cj)) (cj - c')
    have t2 := norm_add_le (-(w - c) + (w - z)) (z - cj)
    have t3 := norm_add_le (-(w - c)) (w - z)
    rw [norm_neg] at t3
    linarith
  exact lat_norm_le_of_lt hs hM hp (lat_sub hc hc') hlt2

/-- **A point version of `Zl_far`**: if `x₀ ∈ X` is a point of a lattice of spacing `a'` with `Ma_{l−1} = qa'`, `q` odd
(so that it lies strictly inside a cube of `π_{l−1}`), then every point within `s/2` of a point `p` with
`dist(p, x₀) ≤ r ≤ s/2` lies in `Z^{(l)}_X`, `s = Ma_{l−1}`. -/
theorem Zl_far_pt {l : ℕ} (hlk : l - 1 ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} {x₀ : Tor (ellT S.L S.mT)}
    (hx₀ : x₀ ∈ X) {a' : ℝ} {M' q : ℕ} (ha' : 0 < a') (hM' : 0 < M') (hp' : ellT S.L S.mT = M' * a')
    (hq : Odd q) (hsq : stepSide S (l - 1) = q * a') (hx₀lat : x₀ ∈ Lat (ellT S.L S.mT) a')
    {p w : Tor (ellT S.L S.mT)} {r : ℝ} (hpx : dist p x₀ ≤ r) (hr : r ≤ stepSide S (l - 1) / 2)
    (hpw : dist p w < stepSide S (l - 1) / 2) : w ∈ Zl S l X := by
  have hs := stepSide_pos S (l - 1)
  have hmk : S.mM + (l - 1) ≤ S.mT + S.k := by have := S.mM_le; omega
  have hp := ellT_eq_gridSide S (m := S.mM) (j := l - 1) hmk
  rw [← stepSide_eq_gridSide] at hp
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + (l - 1))) := by have := S.Lpos; positivity
  -- the cube of `π_{l−1}` strictly containing `x₀`
  obtain ⟨c', hc', hxc'⟩ := cells_cover hs x₀
  have hne := not_mem_boundary ha' hM' hp' hq hsq hx₀lat hc'
  have hlt : ‖x₀ - c'‖ < stepSide S (l - 1) / 2 := lt_of_le_of_ne (mem_cell.1 hxc') hne
  obtain ⟨c, hc, hwc⟩ := cells_cover hs w
  refine ⟨c, hc, mem_cell.1 hwc, c', hc', ?_, x₀, hx₀, hlt⟩
  have h1 : ‖w - c‖ ≤ stepSide S (l - 1) / 2 := mem_cell.1 hwc
  have h2 : ‖p - x₀‖ ≤ r := by rw [← dist_eq_norm]; exact hpx
  have h3 : ‖w - p‖ < stepSide S (l - 1) / 2 := by rw [← dist_eq_norm, dist_comm]; exact hpw
  have e : c - c' = -(w - c) + (w - p) + (p - x₀) + (x₀ - c') := by abel
  have hlt2 : ‖c - c'‖ < 2 * stepSide S (l - 1) := by
    rw [e]
    have t := norm_add_le (-(w - c) + (w - p) + (p - x₀)) (x₀ - c')
    have t2 := norm_add_le (-(w - c) + (w - p)) (p - x₀)
    have t3 := norm_add_le (-(w - c)) (w - p)
    rw [norm_neg] at t3
    linarith
  exact lat_norm_le_of_lt hs hM hp (lat_sub hc hc') hlt2

end RetainedSmallField
end CoreLean
