/-
The local sequence of a cube of the walks (BALABAN_CORE.tex, `def:walk-cubes`(ii)): for a cube `□` of the scale `j`
with the centre `c` and `X = □̃^r`, the domains `Ω_n(X)` are the cells of the grid of the side `M'a_n` in the balls
of the radii `ρ_j = (5 + r)Ma_j` (`□̃^{r+4}`, intersected with `Ω_j`), `ρ₁ = (4 + r)Ma_j` (`□̃^{r+3}`, intersected
with `Ω_{j+1}`), and `ρ_n = ρ_j + 2R₀M₀(a_n + … + a_{j-1})` for `n < j` (`eq:local-sequence`); with `R₀M₀ = L^e`,
`M' = L^{m'}`, `m' + 1 ≤ e`, `e + 1 ≤ m_M`, this is a sequence of domains with the block size `M'` and the separation
`R₀M₀/M'` (`cubeSpec`, via `LocalSpec.toSeqDom`).

* `cubeSpec`.
-/
module

public import CoreLean.LocalSeq
public import CoreLean.WalkBridge

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices

variable (S : SeqDom)

/-- The side `Ma_n` of the grid of the given sequence. -/
def sM (n : ℕ) : ℝ := ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n

/-- **The specification of the local sequence of `X = □̃^r`**, `□` of the scale `j` with the centre `c`. -/
def cubeSpec (e m' r : ℕ) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (j : ℕ) (hj : j ≤ S.k)
    (c : Tor (ellT S.L S.mT)) : LocalSpec S where
  j := j
  hj := hj
  c := c
  ρ n := (5 + r : ℝ) * sM S j + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico n j, sp S.L S.k i
  ρ1 := (4 + r : ℝ) * sM S j
  m' := m'
  hm' := by have := S.mM_le; omega
  R' := S.L ^ (e - m')
  hR' := Nat.one_le_pow _ _ S.Lpos
  hρ n hn := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hn]
    have hsp := sp_pos (k := S.k) S.Lpos n
    have hL2 : (2 : ℝ) ≤ S.L := by have := S.three_le_L; exact_mod_cast (by omega : 2 ≤ S.L)
    have he : ((S.L ^ (e - m') + 2 : ℕ) : ℝ) * ((S.L ^ m' : ℕ) : ℝ) ≤ 2 * ((S.L ^ e : ℕ) : ℝ) := by
      have h1 : S.L ^ (e - m') * S.L ^ m' = S.L ^ e := by rw [← pow_add]; congr 1; omega
      have h2 : 2 * S.L ^ m' ≤ S.L ^ e := by
        calc 2 * S.L ^ m' ≤ S.L * S.L ^ m' := Nat.mul_le_mul_right _ (by have := S.three_le_L; omega)
          _ = S.L ^ (m' + 1) := by ring
          _ ≤ S.L ^ e := Nat.pow_le_pow_right S.Lpos hme
      have : (S.L ^ (e - m') + 2) * S.L ^ m' ≤ 2 * S.L ^ e := by nlinarith
      exact_mod_cast this
    nlinarith
  hρ1 := by
    have hsp := sp_pos (k := S.k) S.Lpos j
    have he : ((S.L ^ (e - m') + 2 : ℕ) : ℝ) * ((S.L ^ m' : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      have h1 : S.L ^ (e - m') * S.L ^ m' = S.L ^ e := by rw [← pow_add]; congr 1; omega
      have h2 : 2 * S.L ^ m' ≤ S.L ^ e := by
        calc 2 * S.L ^ m' ≤ S.L * S.L ^ m' := Nat.mul_le_mul_right _ (by have := S.three_le_L; omega)
          _ = S.L ^ (m' + 1) := by ring
          _ ≤ S.L ^ e := Nat.pow_le_pow_right S.Lpos hme
      have h3 : 2 * S.L ^ e ≤ S.L ^ S.mM := by
        calc 2 * S.L ^ e ≤ S.L * S.L ^ e := Nat.mul_le_mul_right _ (by have := S.three_le_L; omega)
          _ = S.L ^ (e + 1) := by ring
          _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos heM
      have : (S.L ^ (e - m') + 2) * S.L ^ m' ≤ S.L ^ S.mM := by nlinarith
      exact_mod_cast this
    simp only [sM, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    have := mul_le_mul_of_nonneg_right he hsp.le
    nlinarith
  hRj := by
    have h1 : S.L ^ (e - m') * S.L ^ m' = S.L ^ e := by rw [← pow_add]; congr 1; omega
    have h2 : 2 * S.L ^ m' ≤ S.L ^ e := by
      calc 2 * S.L ^ m' ≤ S.L * S.L ^ m' := Nat.mul_le_mul_right _ (by have := S.three_le_L; omega)
        _ = S.L ^ (m' + 1) := by ring
        _ ≤ S.L ^ e := Nat.pow_le_pow_right S.Lpos hme
    have h3 : 2 * S.L ^ e ≤ S.L ^ S.mM := by
      calc 2 * S.L ^ e ≤ S.L * S.L ^ e := Nat.mul_le_mul_right _ (by have := S.three_le_L; omega)
        _ = S.L ^ (e + 1) := by ring
        _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos heM
    have hR := S.one_le_R
    have e1 : (S.L ^ (e - m') + 2) * S.L ^ m' = S.L ^ e + 2 * S.L ^ m' := by rw [add_mul, h1]
    have e2 : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ hR
    have : (S.L ^ (e - m') + 2) * S.L ^ m' ≤ S.R * S.L ^ S.mM := by rw [e1]; omega
    exact_mod_cast this

/-! ### The sites of `T^{(0)}` and the cells of the grids -/

/-- A point `c ∈ Lat(ℓ, s)` of a grid of the side `s = L^m a_n` is a point of `Lat(ℓ, a₀)` with the coordinates
`r_ν L^{m+n}`. -/
lemma latC_sp {m n : ℕ} {t : AddCircle (ellT S.L S.mT)}
    (ht : t ∈ LatC (ellT S.L S.mT) (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n)) :
    ∃ r : ℤ, t = (((r * (S.L : ℤ) ^ (m + n) : ℤ) : ℝ) * eta S.L S.k : ℝ) := by
  obtain ⟨r, rfl⟩ := ht
  refine ⟨r, ?_⟩
  congr 1
  simp only [sp, pow_add]
  push_cast
  ring

/-- The norm of a difference of points of `Lat(ℓ, a₀)` is an integer multiple of `a₀`. -/
lemma norm_int_eta (u : ℤ) : ∃ q : ℤ, ‖((((u : ℝ) * eta S.L S.k : ℝ)) : AddCircle (ellT S.L S.mT))‖ =
    |(q : ℝ)| * eta S.L S.k := by
  obtain ⟨q, -, hq, -⟩ := latC_norm (p := ellT S.L S.mT) (eta_pos S.Lpos) (M := SequenceAverages.N0 S)
    (Nat.pos_of_ne_zero (NeZero.ne _)) (ellT_eq_N S.Lpos (SequenceAverages.N0_eq S)) u
  exact ⟨q, hq⟩

/-- **No site of `T^{(0)}` lies on the boundary of a cell** of the side `L^m a_n` (an odd multiple of `a₀`). -/
lemma fine_ne_half {m n : ℕ} (y : Site (SequenceAverages.N0 S)) {g : Tor (ellT S.L S.mT)}
    (hg : g ∈ Lat (ellT S.L S.mT) (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n)) (ν : Fin 4) :
    ‖S.ef y ν - g ν‖ ≠ ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n / 2 := by
  obtain ⟨r, hr⟩ := latC_sp S (hg ν)
  have hx : S.ef y ν = (((((y ν).val : ℤ) : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) := by
    rw [Int.cast_natCast]; rfl
  rw [hx, hr, ← AddCircle.coe_sub, ← sub_mul, ← Int.cast_sub]
  obtain ⟨q, hq⟩ := norm_int_eta S ((((y ν).val : ℤ)) - r * (S.L : ℤ) ^ (m + n))
  rw [hq]
  intro h
  have he := eta_pos (k := S.k) S.Lpos
  have h2 : 2 * |(q : ℝ)| = ((S.L ^ (m + n) : ℕ) : ℝ) := by
    have : ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n = ((S.L ^ (m + n) : ℕ) : ℝ) * eta S.L S.k := by
      simp only [sp, pow_add]; push_cast; ring
    rw [this] at h
    field_simp at h
    linarith
  have h3 : 2 * |q| = ((S.L ^ (m + n) : ℕ) : ℤ) := by exact_mod_cast h2
  have hodd : Odd (S.L ^ (m + n)) := S.L_odd.pow
  obtain ⟨t, ht⟩ := hodd
  omega

/-- A site of `T^{(0)}` in a cell lies strictly inside it, coordinate by coordinate. -/
lemma fine_lt_half {m n : ℕ} (y : Site (SequenceAverages.N0 S)) {g : Tor (ellT S.L S.mT)}
    (hg : g ∈ Lat (ellT S.L S.mT) (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n))
    (hy : S.ef y ∈ cell (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) g) (ν : Fin 4) :
    ‖S.ef y ν - g ν‖ < ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n / 2 := by
  have h1 : ‖S.ef y ν - g ν‖ ≤ ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n / 2 :=
    (norm_le_pi_norm (S.ef y - g) ν).trans (mem_cell.1 hy)
  exact lt_of_le_of_ne h1 (fine_ne_half S y hg ν)

/-- The norm of a difference of points of the grid of the side `s = L^m a_n` is an integer multiple of `s`. -/
lemma norm_grid_diff {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) (u : ℤ) :
    ∃ q : ℤ, ‖((((u : ℝ) * (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) : ℝ)) : AddCircle (ellT S.L S.mT))‖ =
      |(q : ℝ)| * (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) := by
  have hs : 0 < ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n := by
    have := sp_pos (k := S.k) S.Lpos n
    have : (0 : ℝ) < ((S.L ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
    positivity
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - m - n) := by have := pow_pos S.Lpos (S.mT + S.k - m - n); omega
  have hp : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - m - n) : ℕ) : ℝ) * (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) := by
    have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
    have hpow : (S.L : ℝ) ^ S.mT * (S.L : ℝ) ^ S.k =
        (S.L : ℝ) ^ (S.mT + S.k - m - n) * (S.L : ℝ) ^ m * (S.L : ℝ) ^ n := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    simp only [ellT, sp, eta]
    push_cast
    field_simp
    linear_combination hpow
  obtain ⟨q, -, hq, -⟩ := latC_norm (p := ellT S.L S.mT) hs hM hp u
  exact ⟨q, hq⟩

/-- **The cell of a site of `T^{(0)}` in a finer grid lies in its cell of a coarser grid** whose side is an odd
multiple `L^d` of the finer side. -/
lemma own_cell_subset {m d n : ℕ} (hmn : m + d + n ≤ S.mT + S.k) (y : Site (SequenceAverages.N0 S))
    {G : Tor (ellT S.L S.mT)} (hG : G ∈ Lat (ellT S.L S.mT) (((S.L ^ (m + d) : ℕ) : ℝ) * sp S.L S.k n))
    (hyG : S.ef y ∈ cell (((S.L ^ (m + d) : ℕ) : ℝ) * sp S.L S.k n) G)
    {g : Tor (ellT S.L S.mT)} (hg : g ∈ Lat (ellT S.L S.mT) (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n))
    (hyg : S.ef y ∈ cell (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) g) :
    cell (((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n) g ⊆ cell (((S.L ^ (m + d) : ℕ) : ℝ) * sp S.L S.k n) G := by
  set s : ℝ := ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n with hsd
  have hs : 0 < s := by
    have := sp_pos (k := S.k) S.Lpos n
    have : (0 : ℝ) < ((S.L ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
    positivity
  have hcoarse : ((S.L ^ (m + d) : ℕ) : ℝ) * sp S.L S.k n = ((S.L ^ d : ℕ) : ℝ) * s := by
    rw [hsd]; push_cast; rw [pow_add]; ring
  have hLd : (1 : ℝ) ≤ ((S.L ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
  -- the centres differ by at most `(L^d - 1)s/2` in each coordinate
  have hcen : ∀ ν, ‖g ν - G ν‖ ≤ (((S.L ^ d : ℕ) : ℝ) - 1) * s / 2 := by
    intro ν
    obtain ⟨r1, hr1⟩ := hg ν
    obtain ⟨r2, hr2⟩ := hG ν
    have hdiff : g ν - G ν = (((((r1 - r2 * (S.L ^ d : ℕ) : ℤ)) : ℝ) * s : ℝ) : AddCircle (ellT S.L S.mT)) := by
      rw [hr1, hr2, hcoarse, ← AddCircle.coe_sub]
      congr 1
      push_cast; ring
    obtain ⟨q, hq⟩ := norm_grid_diff S (m := m) (n := n) (by omega) (r1 - r2 * (S.L ^ d : ℕ))
    have h1 := fine_lt_half S (m := m) (n := n) y hg hyg ν
    have h2 := fine_lt_half S (m := m + d) (n := n) y hG hyG ν
    rw [hcoarse] at h2
    have htri : ‖g ν - G ν‖ ≤ ‖S.ef y ν - g ν‖ + ‖S.ef y ν - G ν‖ := by
      calc ‖g ν - G ν‖ = ‖(S.ef y ν - G ν) - (S.ef y ν - g ν)‖ := by congr 1; abel
        _ ≤ ‖S.ef y ν - G ν‖ + ‖S.ef y ν - g ν‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    rw [hdiff, hq] at htri
    rw [hdiff, hq]
    have hlt : |(q : ℝ)| * s < (1 + ((S.L ^ d : ℕ) : ℝ)) * s / 2 := by nlinarith
    have hq2 : 2 * |q| < 1 + ((S.L ^ d : ℕ) : ℤ) := by
      have : 2 * |(q : ℝ)| < 1 + ((S.L ^ d : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
    have hodd : Odd (S.L ^ d) := S.L_odd.pow
    obtain ⟨t, ht⟩ := hodd
    have hq3 : 2 * |q| ≤ ((S.L ^ d : ℕ) : ℤ) - 1 := by
      have h' : ((S.L ^ d : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by rw [ht]; push_cast; ring
      rw [h'] at hq2 ⊢
      generalize |q| = a at hq2 ⊢
      omega
    have hq4 : 2 * |(q : ℝ)| ≤ ((S.L ^ d : ℕ) : ℝ) - 1 := by exact_mod_cast hq3
    nlinarith
  intro z hz
  rw [mem_cell] at hz ⊢
  rw [hcoarse]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
  have hzν : ‖z ν - g ν‖ ≤ s / 2 := (norm_le_pi_norm (z - g) ν).trans hz
  calc ‖(z - G) ν‖ = ‖(z ν - g ν) + (g ν - G ν)‖ := by simp
    _ ≤ ‖z ν - g ν‖ + ‖g ν - G ν‖ := norm_add_le _ _
    _ ≤ s / 2 + (((S.L ^ d : ℕ) : ℝ) - 1) * s / 2 := add_le_add hzν (hcen ν)
    _ = ((S.L ^ d : ℕ) : ℝ) * s / 2 := by ring

/-! ### The layers near a cube, and the agreement of the local sequence with the given one -/

/-- **A cube of the walks** of the scale `j` with the centre `c` (`def:walk-cubes`(i)): one of its cells of the grid
`π_j` lies in `Ω_j` and is not contained in `Ω_{j+1}`. -/
structure IsWalkCube (j : ℕ) (c : Tor (ellT S.L S.mT)) : Prop where
  hj : j ≤ S.k
  cellb : ∃ G ∈ Lat (ellT S.L S.mT) (sM S j), cell (sM S j) G ⊆ Metric.closedBall c (sM S j) ∧
    cell (sM S j) G ⊆ S.Ω j ∧ ¬ cell (sM S j) G ⊆ S.Ω (j + 1)

variable {S}

lemma sM_pos (n : ℕ) : 0 < sM S n := by
  have := sp_pos (k := S.k) S.Lpos n
  have : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
  unfold sM; positivity

lemma sM_succ (n : ℕ) : sM S (n + 1) = S.L * sM S n := by
  simp only [sM, sp, pow_succ]; ring

/-- **The layers near a cube**, first half: the points within `10Ma_j` of the centre lie in `Ω_{j-1}`. -/
lemma near_mem_prev (hRL : 12 * S.L ≤ S.R) {j : ℕ} {c : Tor (ellT S.L S.mT)} (hW : IsWalkCube S j c) (hj1 : 1 ≤ j)
    {y : Tor (ellT S.L S.mT)} (hy : dist y c ≤ 10 * sM S j) : y ∈ S.Ω (j - 1) := by
  by_contra hyn
  obtain ⟨G, -, hGc, hGΩ, -⟩ := hW.cellb
  rcases Nat.eq_zero_or_pos (j - 1) with h0 | h0
  · rw [h0, S.Ω_zero] at hyn; exact hyn trivial
  have hGG : G ∈ cell (sM S j) G := mem_cell.2 (by rw [sub_self, norm_zero]; exact (div_pos (sM_pos j) two_pos).le)
  have hGj : G ∈ S.Ω (j - 1 + 1) := by rw [Nat.sub_add_cancel hj1]; exact hGΩ hGG
  have hs := S.sep (j - 1) h0 (by have := hW.hj; omega) ⟨y, hyn⟩ ⟨G, hGj⟩
  have hd := setDist_le (A := (S.Ω (j - 1))ᶜ) (B := S.Ω (j - 1 + 1)) hyn hGj
  have hdG : dist G c ≤ sM S j := Metric.mem_closedBall.1 (hGc hGG)
  have hyG : dist y G ≤ 11 * sM S j := by
    calc dist y G ≤ dist y c + dist G c := dist_triangle_right _ _ _
      _ ≤ 11 * sM S j := by linarith
  have hsc : sM S j = S.L * sM S (j - 1) := by
    conv_lhs => rw [show j = j - 1 + 1 by omega]
    exact sM_succ (j - 1)
  have hR : (12 * S.L : ℝ) ≤ S.R := by exact_mod_cast hRL
  have hpos := sM_pos (S := S) (j - 1)
  have e : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) = S.R * sM S (j - 1) := by
    simp only [sM]; push_cast; ring
  rw [e] at hs
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  nlinarith

/-- **The layers near a cube**, second half: the points within `10Ma_j` of the centre lie outside `Ω_{j+2}`. -/
lemma near_not_mem_succ2 (hRL : 12 * S.L ≤ S.R) {j : ℕ} {c : Tor (ellT S.L S.mT)} (hW : IsWalkCube S j c)
    {y : Tor (ellT S.L S.mT)} (hy : dist y c ≤ 10 * sM S j) : y ∉ S.Ω (j + 2) := by
  intro hy2
  obtain ⟨G, -, hGc, -, hGn⟩ := hW.cellb
  obtain ⟨z, hzG, hzn⟩ := not_subset.1 hGn
  rcases Nat.lt_or_ge (j + 1) S.k with hk | hk
  · have hs := S.sep (j + 1) (by omega) hk ⟨z, hzn⟩ ⟨y, hy2⟩
    have hd := setDist_le (A := (S.Ω (j + 1))ᶜ) (B := S.Ω (j + 1 + 1)) hzn hy2
    have hzc : dist z c ≤ sM S j := Metric.mem_closedBall.1 (hGc hzG)
    have hzy : dist z y ≤ 11 * sM S j := by
      calc dist z y ≤ dist z c + dist y c := dist_triangle_right _ _ _
        _ ≤ 11 * sM S j := by linarith
    have hR : (12 * S.L : ℝ) ≤ S.R := by exact_mod_cast hRL
    have hpos := sM_pos (S := S) j
    have e : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j + 1) = S.R * (S.L * sM S j) := by
      rw [← sM_succ]; simp only [sM]; push_cast; ring
    rw [e] at hs
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h12 : 12 * S.L * (S.L * sM S j) ≤ (S.R : ℝ) * (S.L * sM S j) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    have hLL : sM S j ≤ S.L * (S.L * sM S j) := by
      have h1 : sM S j ≤ S.L * sM S j := le_mul_of_one_le_left hpos.le hL
      have h2 : S.L * sM S j ≤ S.L * (S.L * sM S j) := le_mul_of_one_le_left (by positivity) hL
      linarith
    linarith
  · rw [S.Ω_top (j + 2) (by omega)] at hy2; exact hy2

/-- **The agreement**: at the sites of `□̃^{r+2}` the local sequence of `□̃^r` has the domains of the given one. -/
theorem agree (hRL : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hr : r ≤ 4)
    {j : ℕ} {c : Tor (ellT S.L S.mT)} (hW : IsWalkCube S j c) (x : Site (SequenceAverages.N0 S))
    (hx : dist (S.ef x) c ≤ (3 + r) * sM S j) (n : ℕ) :
    S.ef x ∈ (cubeSpec S e m' r hme heM j hW.hj c).Ωl n ↔ S.ef x ∈ S.Ω n := by
  set D := cubeSpec S e m' r hme heM j hW.hj c
  have hpos := sM_pos (S := S) j
  have hrr : (r : ℝ) ≤ 4 := by exact_mod_cast hr
  have hx10 : dist (S.ef x) c ≤ 10 * sM S j := by nlinarith
  have hmM : m' ≤ S.mM := by omega
  -- the sides of the local grids near the scale `j`
  have hsl_le : ∀ i, i ≤ j + 1 → D.sl i ≤ sM S j := by
    intro i hi
    show ((S.L ^ m' : ℕ) : ℝ) * sp S.L S.k i ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j
    have h1 : S.L ^ m' * S.L ^ i ≤ S.L ^ S.mM * S.L ^ j := by
      rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right S.Lpos (by omega)
    have h2 : ((S.L ^ m' : ℕ) : ℝ) * (S.L : ℝ) ^ i ≤ ((S.L ^ S.mM : ℕ) : ℝ) * (S.L : ℝ) ^ j := by exact_mod_cast h1
    have he := eta_pos (k := S.k) S.Lpos
    simp only [sp]
    nlinarith
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [D, LocalSpec.Ωl, S.Ω_zero]
  rw [D.Ωl_of_ne (by omega)]
  rcases lt_trichotomy n j with h | h | h
  · -- `1 ≤ n < j`: both contain the site
    have hρ : D.ρ n = (5 + r : ℝ) * sM S j + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico n j, sp S.L S.k i := rfl
    have hsum : 0 ≤ ∑ i ∈ Finset.Ico n j, sp S.L S.k i := Finset.sum_nonneg fun i _ => (sp_pos S.Lpos i).le
    have hLe : (0 : ℝ) ≤ ((S.L ^ e : ℕ) : ℝ) := by positivity
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · exact S.Ω_anti (show n ≤ j - 1 by omega) (near_mem_prev hRL hW (by omega) hx10)
    · refine mem_cellUnion (D.sl_pos n) fun y hy => ?_
      rw [D.tgt_lt h, Metric.mem_closedBall, hρ]
      have hyx : dist y (S.ef x) ≤ D.sl n := Metric.mem_closedBall.1 hy
      have := hsl_le n (by omega)
      calc dist y c ≤ dist y (S.ef x) + dist (S.ef x) c := dist_triangle _ _ _
        _ ≤ _ := by nlinarith
  · -- `n = j`
    subst h
    have eT : D.tgt n = Metric.closedBall D.c (D.ρ n) ∩ S.Ω n := D.tgt_eq
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have := cellUnion_subset _ _ hm
      rw [eT] at this
      exact this.2
    · obtain ⟨C, hC, hΩ⟩ := S.cubes n (by omega) hW.hj
      rw [hΩ] at hm
      obtain ⟨G, hGC, hxG⟩ := mem_iUnion₂.1 hm
      obtain ⟨g, hg, hxg⟩ := cells_cover (D.sl_pos n) (S.ef x)
      have hsub := own_cell_subset S (m := m') (d := S.mM - m') (n := n)
        (by have := S.mM_le; have := hW.hj; omega) x
        (by rw [show m' + (S.mM - m') = S.mM by omega]; exact hC hGC)
        (by rw [show m' + (S.mM - m') = S.mM by omega]; exact hxG) hg hxg
      rw [show m' + (S.mM - m') = S.mM by omega] at hsub
      refine mem_iUnion₂.2 ⟨g, ⟨hg, fun z hz => ?_⟩, hxg⟩
      rw [eT]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall]
        have hzx : dist z (S.ef x) ≤ D.sl n := by
          rw [dist_eq_norm]
          have h1 := mem_cell.1 hz
          have h2 := mem_cell.1 hxg
          calc ‖z - S.ef x‖ = ‖(z - g) - (S.ef x - g)‖ := by congr 1; abel
            _ ≤ ‖z - g‖ + ‖S.ef x - g‖ := norm_sub_le _ _
            _ ≤ D.sl n := by unfold LocalSpec.sl at h1 h2 ⊢; linarith
        have := hsl_le n (by omega)
        show dist z c ≤ (5 + r : ℝ) * sM S n + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico n n, sp S.L S.k i
        simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
        calc dist z c ≤ dist z (S.ef x) + dist (S.ef x) c := dist_triangle _ _ _
          _ ≤ _ := by nlinarith
      · rw [hΩ]
        exact mem_iUnion₂.2 ⟨G, hGC, hsub hz⟩
  · rcases lt_trichotomy n (j + 1) with h1 | h1 | h1
    · omega
    · -- `n = j + 1`
      subst h1
      have eT : D.tgt (j + 1) = Metric.closedBall D.c D.ρ1 ∩ S.Ω (j + 1) := D.tgt_succ
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · have := cellUnion_subset _ _ hm
        rw [eT] at this
        exact this.2
      · rcases Nat.lt_or_ge (j + 1) (S.k + 1) with hk | hk
        · obtain ⟨C, hC, hΩ⟩ := S.cubes (j + 1) (by omega) (by omega)
          rw [hΩ] at hm
          obtain ⟨G, hGC, hxG⟩ := mem_iUnion₂.1 hm
          obtain ⟨g, hg, hxg⟩ := cells_cover (D.sl_pos (j + 1)) (S.ef x)
          have hsub := own_cell_subset S (m := m') (d := S.mM - m') (n := j + 1)
            (by have := S.mM_le; omega) x
            (by rw [show m' + (S.mM - m') = S.mM by omega]; exact hC hGC)
            (by rw [show m' + (S.mM - m') = S.mM by omega]; exact hxG) hg hxg
          rw [show m' + (S.mM - m') = S.mM by omega] at hsub
          refine mem_iUnion₂.2 ⟨g, ⟨hg, fun z hz => ?_⟩, hxg⟩
          rw [eT]
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall]
            have hzx : dist z (S.ef x) ≤ D.sl (j + 1) := by
              rw [dist_eq_norm]
              have h1 := mem_cell.1 hz
              have h2 := mem_cell.1 hxg
              calc ‖z - S.ef x‖ = ‖(z - g) - (S.ef x - g)‖ := by congr 1; abel
                _ ≤ ‖z - g‖ + ‖S.ef x - g‖ := norm_sub_le _ _
                _ ≤ D.sl (j + 1) := by unfold LocalSpec.sl at h1 h2 ⊢; linarith
            have := hsl_le (j + 1) le_rfl
            show dist z c ≤ (4 + r : ℝ) * sM S j
            calc dist z c ≤ dist z (S.ef x) + dist (S.ef x) c := dist_triangle _ _ _
              _ ≤ _ := by nlinarith
          · rw [hΩ]
            exact mem_iUnion₂.2 ⟨G, hGC, hsub hz⟩
        · rw [S.Ω_top (j + 1) (by omega)] at hm; exact hm.elim
    · -- `n ≥ j + 2`: both are empty at the site
      have hemp : D.tgt n = ∅ := D.tgt_gt h1
      rw [hemp]
      refine ⟨fun hm => (cellUnion_subset _ _ hm).elim, fun hm => ?_⟩
      exact absurd (S.Ω_anti (show j + 2 ≤ n by omega) hm) (near_not_mem_succ2 hRL hW hx10)

end WalkLocal
end CoreLean

end
