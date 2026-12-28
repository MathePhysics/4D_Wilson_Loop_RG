module

public import CoreLean.WalkCubeSeq
public import CoreLean.GridMaps
public import CoreLean.WalkDirichletRemainder
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # Cells in balls, and the local sequences of the cubes under grid maps

A cell `cell s g = {z | ‖z - g‖ ≤ s/2}` of the torus lies in the closed ball of the radius `ρ` around `c` iff
`‖g_μ - c_μ‖ + s/2 ≤ ρ` for every `μ`, when `ρ + s/2` is at most half the period (`cell_subset_ball_iff`): the
point of the cell farthest from `c` in the coordinate `μ` is `g + (±s/2)e_μ`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices

/-- A real representative of a point of the circle with the norm of the point. -/
lemma exists_rep_norm {p : ℝ} (a : AddCircle p) : ∃ w : ℝ, (w : AddCircle p) = a ∧ ‖a‖ = |w| := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  refine ⟨x - round (p⁻¹ * x) * p, ?_, ?_⟩
  · rw [AddCircle.coe_sub]
    have : (((round (p⁻¹ * x) : ℤ) : ℝ) * p : AddCircle p) = 0 := coe_int_mul_period _
    rw [this, sub_zero]
  · exact AddCircle.norm_eq p (x := x)

/-- The point `w ± s` beyond `w` has the norm `|w| + s` when this is at most half the period. -/
lemma norm_coe_add_sign {p : ℝ} (hp : 0 < p) {w s : ℝ} (hs : 0 ≤ s) (h : |w| + s ≤ p / 2) :
    ‖(((w + if 0 ≤ w then s else -s) : ℝ) : AddCircle p)‖ = |w| + s := by
  have habs : |w + (if 0 ≤ w then s else -s)| = |w| + s := by
    split_ifs with hw
    · rw [abs_of_nonneg hw, abs_of_nonneg (by linarith)]
    · rw [not_le] at hw
      rw [abs_of_neg hw, abs_of_neg (by linarith)]
      ring
  rw [(AddCircle.norm_coe_eq_abs_iff p hp.ne').2 (by rw [habs, abs_of_pos hp]; exact h), habs]

/-- **A cell lies in a closed ball** iff every coordinate of its centre is within `ρ - s/2` of that of the ball's,
for `ρ + s/2` at most half the period. -/
theorem cell_subset_ball_iff {p : ℝ} (hp : 0 < p) {s ρ : ℝ} (hs : 0 ≤ s) {g c : Tor p} (hρ : ρ + s / 2 ≤ p / 2) :
    cell s g ⊆ Metric.closedBall c ρ ↔ ∀ μ, ‖g μ - c μ‖ + s / 2 ≤ ρ := by
  constructor
  · intro h μ
    -- the centre lies in the ball
    have hg : ‖g μ - c μ‖ ≤ ρ := by
      have := h (mem_cell.2 (by rw [sub_self, norm_zero]; positivity))
      rw [Metric.mem_closedBall, dist_eq_norm] at this
      exact (norm_le_pi_norm (g - c) μ).trans this
    obtain ⟨w, hw, hwn⟩ := exists_rep_norm (g μ - c μ)
    -- the point of the cell beyond the centre in the coordinate `μ`
    set z : Tor p := Function.update g μ (g μ + (((if 0 ≤ w then s / 2 else -(s / 2)) : ℝ) : AddCircle p)) with hz
    have hzc : z ∈ cell s g := by
      rw [mem_cell]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
      by_cases hν : ν = μ
      · subst hν
        simp only [hz, Pi.sub_apply, Function.update_self, add_sub_cancel_left]
        refine (norm_coe_le _).trans ?_
        split_ifs <;> simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ s / 2)]
      · simp [hz, Function.update_of_ne hν]
        positivity
    have hzb := h hzc
    rw [Metric.mem_closedBall, dist_eq_norm] at hzb
    have hzμ := (norm_le_pi_norm (z - c) μ).trans hzb
    have e : (z - c) μ = (((w + if 0 ≤ w then s / 2 else -(s / 2)) : ℝ) : AddCircle p) := by
      simp only [hz, Pi.sub_apply, Function.update_self]
      rw [AddCircle.coe_add, hw]
      abel
    rw [e, norm_coe_add_sign hp (by positivity) (by rw [← hwn]; linarith)] at hzμ
    rw [hwn]
    exact hzμ
  · intro h z hz
    rw [mem_cell] at hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by linarith [h 0, norm_nonneg (g 0 - c 0)])).2 fun μ => ?_
    have h1 : ‖z μ - g μ‖ ≤ s / 2 := (norm_le_pi_norm (z - g) μ).trans hz
    calc ‖(z - c) μ‖ = ‖(z μ - g μ) + (g μ - c μ)‖ := by rw [Pi.sub_apply]; abel_nf
      _ ≤ ‖z μ - g μ‖ + ‖g μ - c μ‖ := norm_add_le _ _
      _ ≤ ρ := by linarith [h μ]

section Fine

open WalkLocal

variable (T : SeqDom) (m n : ℕ)

/-- The index of the cell of a fine site in the grid of the side `L^m a_n` (in the unit `L^{m+n}a₀`). -/
def rq (x : Site (SequenceAverages.N0 T)) (μ : Fin 4) : ℕ :=
  ((x μ).val + Blocks.half T.L (m + n)) / T.L ^ (m + n)

/-- The offset of a fine site from the centre of its cell, in the unit `a₀`. -/
def rres (x : Site (SequenceAverages.N0 T)) (μ : Fin 4) : ℤ :=
  ((((x μ).val + Blocks.half T.L (m + n)) % T.L ^ (m + n) : ℕ) : ℤ) - Blocks.half T.L (m + n)

/-- **The centre of the cell of a fine site** in the grid of the side `L^m a_n`. -/
def gpt (x : Site (SequenceAverages.N0 T)) : Tor (ellT T.L T.mT) := fun μ =>
  ((((rq T m n x μ : ℤ) : ℝ) * (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n) : ℝ) : AddCircle (ellT T.L T.mT))

variable {T m n}

lemma side_eq : ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n = ((T.L ^ (m + n) : ℕ) : ℝ) * eta T.L T.k := by
  simp only [sp, pow_add]; push_cast; ring

lemma val_eq_rq (x : Site (SequenceAverages.N0 T)) (μ : Fin 4) :
    ((x μ).val : ℤ) = (rq T m n x μ : ℤ) * ((T.L ^ (m + n) : ℕ) : ℤ) + rres T m n x μ := by
  have h := Nat.div_add_mod ((x μ).val + Blocks.half T.L (m + n)) (T.L ^ (m + n))
  have h' := congrArg (fun t : ℕ => (t : ℤ)) h
  simp only [rq, rres]
  push_cast at h' ⊢
  linarith

lemma abs_rres_le (x : Site (SequenceAverages.N0 T)) (μ : Fin 4) :
    |rres T m n x μ| ≤ Blocks.half T.L (m + n) := by
  have hh : 2 * Blocks.half T.L (m + n) + 1 = T.L ^ (m + n) := Blocks.two_half_add_one T.L_odd _
  have hlt := Nat.mod_lt ((x μ).val + Blocks.half T.L (m + n)) (show 0 < T.L ^ (m + n) by omega)
  simp only [rres]
  generalize ((x μ).val + Blocks.half T.L (m + n)) % T.L ^ (m + n) = r at hlt ⊢
  rw [abs_le]
  constructor <;> omega

lemma gpt_mem_lat (x : Site (SequenceAverages.N0 T)) :
    gpt T m n x ∈ Lat (ellT T.L T.mT) (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n) := fun ν => ⟨rq T m n x ν, rfl⟩

lemma ef_apply (x : Site (SequenceAverages.N0 T)) (μ : Fin 4) :
    T.ef x μ = (((((x μ).val : ℤ) : ℝ) * eta T.L T.k : ℝ) : AddCircle (ellT T.L T.mT)) := by
  rw [Int.cast_natCast]; rfl

lemma ef_sub_gpt (x : Site (SequenceAverages.N0 T)) (μ : Fin 4) :
    T.ef x μ - gpt T m n x μ = ((((rres T m n x μ : ℤ) : ℝ) * eta T.L T.k : ℝ) : AddCircle (ellT T.L T.mT)) := by
  rw [ef_apply, gpt, ← AddCircle.coe_sub, side_eq]
  congr 1
  have := val_eq_rq (m := m) (n := n) x μ
  have h : (((x μ).val : ℤ) : ℝ) = ((rq T m n x μ : ℤ) : ℝ) * (((T.L ^ (m + n) : ℕ) : ℤ) : ℝ) +
      ((rres T m n x μ : ℤ) : ℝ) := by exact_mod_cast this
  rw [h]
  push_cast
  ring

lemma mem_cell_gpt (x : Site (SequenceAverages.N0 T)) :
    T.ef x ∈ cell (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n) (gpt T m n x) := by
  have he := eta_pos (k := T.k) T.Lpos
  have hh : 2 * Blocks.half T.L (m + n) + 1 = T.L ^ (m + n) := Blocks.two_half_add_one T.L_odd _
  rw [mem_cell]
  refine (pi_norm_le_iff_of_nonneg (by rw [side_eq]; positivity)).2 fun μ => ?_
  rw [Pi.sub_apply, ef_sub_gpt, side_eq]
  refine (norm_coe_le _).trans ?_
  rw [abs_mul, abs_of_pos he]
  have h1 : |((rres T m n x μ : ℤ) : ℝ)| ≤ (Blocks.half T.L (m + n) : ℝ) := by exact_mod_cast abs_rres_le x μ
  have h2 : 2 * (Blocks.half T.L (m + n) : ℝ) + 1 = ((T.L ^ (m + n) : ℕ) : ℝ) := by exact_mod_cast hh
  rw [← h2]
  nlinarith

/-- **A fine site lies in a single cell** of the grid of the side `L^m a_n`, `m + n ≤ m_T + k`. -/
lemma eq_gpt (hmn : m + n ≤ T.mT + T.k) (x : Site (SequenceAverages.N0 T)) {g : Tor (ellT T.L T.mT)}
    (hg : g ∈ Lat (ellT T.L T.mT) (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n))
    (hx : T.ef x ∈ cell (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n) g) : g = gpt T m n x := by
  funext ν
  have h1 := fine_lt_half T x hg hx ν
  have h2 := fine_lt_half T x (gpt_mem_lat (m := m) (n := n) x) (mem_cell_gpt x) ν
  obtain ⟨r, hr⟩ := hg ν
  have hd : gpt T m n x ν - g ν =
      (((((rq T m n x ν : ℤ) - r : ℤ) : ℝ) * (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n) : ℝ) : AddCircle _) := by
    rw [hr, gpt, ← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  obtain ⟨q, hq⟩ := norm_grid_diff T hmn ((rq T m n x ν : ℤ) - r)
  have hlt : ‖gpt T m n x ν - g ν‖ < ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n := by
    calc ‖gpt T m n x ν - g ν‖ = ‖(T.ef x ν - g ν) - (T.ef x ν - gpt T m n x ν)‖ := by abel_nf
      _ ≤ ‖T.ef x ν - g ν‖ + ‖T.ef x ν - gpt T m n x ν‖ := norm_sub_le _ _
      _ < _ := by linarith
  have hs : 0 < ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n := by
    rw [side_eq]
    have := eta_pos (k := T.k) T.Lpos
    have : (0 : ℝ) < ((T.L ^ (m + n) : ℕ) : ℝ) := by exact_mod_cast pow_pos T.Lpos _
    positivity
  rw [hd, hq] at hlt
  have hq0 : |(q : ℝ)| < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have : q = 0 := by
    have : |q| < 1 := by exact_mod_cast hq0
    rw [abs_lt] at this
    omega
  rw [this] at hq
  have h0 : ‖gpt T m n x ν - g ν‖ = 0 := by rw [hd, hq]; simp
  exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm

/-- **The cell union of a set, at a fine site**: the site lies in it iff its own cell lies in the set. -/
theorem mem_cellUnion_iff (hmn : m + n ≤ T.mT + T.k) (x : Site (SequenceAverages.N0 T))
    (A : Set (Tor (ellT T.L T.mT))) :
    T.ef x ∈ cellUnion (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n) A ↔
      cell (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n) (gpt T m n x) ⊆ A := by
  constructor
  · intro h
    obtain ⟨g, ⟨hg, hgA⟩, hxg⟩ := Set.mem_iUnion₂.1 h
    rwa [← eq_gpt hmn x hg hxg]
  · intro h
    exact Set.mem_iUnion₂.2 ⟨gpt T m n x, ⟨gpt_mem_lat x, h⟩, mem_cell_gpt x⟩

/-- `x - c` on the circle for a fine site and a centre `(c_I + ½)a₀`: `(d - ½)a₀`, `d = vma(x - c_I)`. -/
lemma ef_sub_half (x : Site (SequenceAverages.N0 T)) (cI : Fin 4 → ℤ) (μ : Fin 4) :
    T.ef x μ - (((((cI μ : ℝ) + 1 / 2) * eta T.L T.k : ℝ)) : AddCircle (ellT T.L T.mT)) =
      (((((x μ - (cI μ : ZMod (SequenceAverages.N0 T))).valMinAbs : ℤ) : ℝ) - 1 / 2) * eta T.L T.k : ℝ) := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (x μ - (cI μ : ZMod (SequenceAverages.N0 T))).valMinAbs := ⟨_, rfl⟩
  rw [← hd]
  have hN := ellT_eq_N (k := T.k) (m := T.mT) T.Lpos (SequenceAverages.N0_eq T)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ((x μ).val : ℤ) - cI μ = d + k * SequenceAverages.N0 T := by
    have h1 : ((((x μ).val : ℤ) - cI μ : ℤ) : ZMod (SequenceAverages.N0 T)) =
        ((d : ℤ) : ZMod (SequenceAverages.N0 T)) := by
      rw [hd, ZMod.coe_valMinAbs]; push_cast; rw [ZMod.natCast_zmod_val]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    exact ⟨-k, by linarith⟩
  rw [ef_apply, ← AddCircle.coe_sub]
  have e : (((x μ).val : ℤ) : ℝ) * eta T.L T.k - ((cI μ : ℝ) + 1 / 2) * eta T.L T.k =
      ((d : ℝ) - 1 / 2) * eta T.L T.k + (k : ℝ) * ellT T.L T.mT := by
    have hk' : (((x μ).val : ℤ) : ℝ) - cI μ = d + k * SequenceAverages.N0 T := by exact_mod_cast hk
    rw [hN]; linear_combination eta T.L T.k * hk'
  rw [e, AddCircle.coe_add, coe_int_mul_period, add_zero]

/-- **The centre of the cell of a fine site, from a centre `(c_I + ½)a₀`**: `(d - r - ½)a₀` with `d = vma(x - c_I)` and
the offset `r` of the site in its cell. -/
lemma gpt_sub_half (x : Site (SequenceAverages.N0 T)) (cI : Fin 4 → ℤ) (μ : Fin 4) :
    gpt T m n x μ - (((((cI μ : ℝ) + 1 / 2) * eta T.L T.k : ℝ)) : AddCircle (ellT T.L T.mT)) =
      (((((((x μ - (cI μ : ZMod (SequenceAverages.N0 T))).valMinAbs - rres T m n x μ : ℤ) : ℝ) - 1 / 2) *
        eta T.L T.k : ℝ)) : AddCircle (ellT T.L T.mT)) := by
  have h1 := ef_sub_half x cI μ
  have h2 := ef_sub_gpt (m := m) (n := n) x μ
  have e : gpt T m n x μ - (((((cI μ : ℝ) + 1 / 2) * eta T.L T.k : ℝ)) : AddCircle (ellT T.L T.mT)) =
      (T.ef x μ - (((((cI μ : ℝ) + 1 / 2) * eta T.L T.k : ℝ)) : AddCircle (ellT T.L T.mT))) -
        (T.ef x μ - gpt T m n x μ) := by abel
  rw [e, h1, h2, ← AddCircle.coe_sub]
  congr 1
  push_cast
  ring

/-- **A fine site in the cell union of a ball around a centre `(c_I + ½)a₀`** (`ρ + s/2 ≤ ℓ/2`): iff
`|d_μ - r_μ - ½|a₀ + s/2 ≤ ρ` for every `μ`, `d = vma(x - c_I)`, `r` the offset in the cell, when
`|d_μ - r_μ - ½|a₀ ≤ ℓ/2`. -/
theorem mem_cellUnion_ball_iff (hmn : m + n ≤ T.mT + T.k) (x : Site (SequenceAverages.N0 T)) (cI : Fin 4 → ℤ)
    {c : Tor (ellT T.L T.mT)} (hc : ∀ μ, c μ = (((((cI μ : ℝ) + 1 / 2) * eta T.L T.k : ℝ)) : AddCircle _))
    {ρ : ℝ} (hρ : ρ + ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n / 2 ≤ ellT T.L T.mT / 2)
    (hsm : ∀ μ, |(((x μ - (cI μ : ZMod (SequenceAverages.N0 T))).valMinAbs - rres T m n x μ : ℤ) : ℝ) - 1 / 2| *
      eta T.L T.k ≤ ellT T.L T.mT / 2) :
    T.ef x ∈ cellUnion (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n) (Metric.closedBall c ρ) ↔
      ∀ μ, |(((x μ - (cI μ : ZMod (SequenceAverages.N0 T))).valMinAbs - rres T m n x μ : ℤ) : ℝ) - 1 / 2| *
        eta T.L T.k + ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n / 2 ≤ ρ := by
  have hℓ : 0 < ellT T.L T.mT := by
    unfold ellT; have : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
    positivity
  have he := eta_pos (k := T.k) T.Lpos
  have hs : 0 ≤ ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k n := by
    rw [side_eq]; positivity
  rw [mem_cellUnion_iff hmn, cell_subset_ball_iff hℓ hs hρ]
  refine forall_congr' fun μ => ?_
  rw [hc μ, gpt_sub_half, (AddCircle.norm_coe_eq_abs_iff _ hℓ.ne').2 (by
    rw [abs_mul, abs_of_pos he, abs_of_pos hℓ]; exact hsm μ), abs_mul, abs_of_pos he]

/-- **The fine cell of a site lies in a domain of the sequence iff the site does**: the domain `Ω_i`, `1 ≤ i ≤ k`, is a
union of cells of the side `Ma_i`, which contain the cells of the finer side `L^m a_i`, `m ≤ m_M`, of their sites. -/
lemma cell_gpt_subset_Ω_iff {i : ℕ} (hmM : m ≤ T.mM) (hi1 : 1 ≤ i) (hik : i ≤ T.k) (x : Site (SequenceAverages.N0 T)) :
    cell (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k i) (gpt T m i x) ⊆ T.Ω i ↔ T.ef x ∈ T.Ω i := by
  constructor
  · intro h
    exact h (mem_cell_gpt x)
  · intro hx
    obtain ⟨C, hC, hΩ⟩ := T.cubes i hi1 hik
    rw [hΩ] at hx ⊢
    obtain ⟨G, hG, hxG⟩ := Set.mem_iUnion₂.1 hx
    have hmd : m + (T.mM - m) = T.mM := by omega
    have hGl : G ∈ Lat (ellT T.L T.mT) (((T.L ^ (m + (T.mM - m)) : ℕ) : ℝ) * sp T.L T.k i) := by
      rw [hmd]; exact hC hG
    have hxG' : T.ef x ∈ cell (((T.L ^ (m + (T.mM - m)) : ℕ) : ℝ) * sp T.L T.k i) G := by rw [hmd]; exact hxG
    have hsub := own_cell_subset T (m := m) (d := T.mM - m) (n := i) (by have := T.mM_le; omega) x hGl hxG'
      (gpt_mem_lat x) (mem_cell_gpt x)
    rw [hmd] at hsub
    exact hsub.trans (Set.subset_biUnion_of_mem hG)

/-- **A fine site in the cell union of a ball intersected with a domain** iff it lies in the cell union of the ball and
in the domain. -/
theorem mem_cellUnion_inter_iff {i : ℕ} (hmM : m ≤ T.mM) (hi1 : 1 ≤ i) (hik : i ≤ T.k)
    (x : Site (SequenceAverages.N0 T)) (B : Set (Tor (ellT T.L T.mT))) :
    T.ef x ∈ cellUnion (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k i) (B ∩ T.Ω i) ↔
      T.ef x ∈ cellUnion (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k i) B ∧ T.ef x ∈ T.Ω i := by
  have hmn : m + i ≤ T.mT + T.k := by have := T.mM_le; omega
  rw [mem_cellUnion_iff hmn, mem_cellUnion_iff hmn, Set.subset_inter_iff, cell_gpt_subset_Ω_iff hmM hi1 hik]

end Fine

section LocalSeq

open WalkLocal

variable {T : SeqDom}

/-- The radius of the ball of the index `i` of the local sequence of a cube: `ρ_i` for `i ≤ j`, `ρ₁` for `i = j + 1`. -/
def rhoI (D : LocalSpec T) (i : ℕ) : ℝ := if i ≤ D.j then D.ρ i else D.ρ1

/-- **The domains of a local sequence at a fine site**: for `i ≠ 0`, the site lies in `Ω_i(X)` iff `i ≤ j + 1`, its
cell of the side `M'a_i` lies in the ball of the radius `rhoI i`, and the site lies in `Ω_i` if `i ≥ j`. -/
theorem mem_Ωl_iff (D : LocalSpec T) (hjk : D.j + 1 ≤ T.k) (hmM : D.m' ≤ T.mM) (x : Site (SequenceAverages.N0 T))
    (cI : Fin 4 → ℤ) (hc : ∀ μ, D.c μ = (((((cI μ : ℝ) + 1 / 2) * eta T.L T.k : ℝ)) : AddCircle _)) {i : ℕ}
    (hi0 : i ≠ 0) (hρ : i ≤ D.j + 1 → rhoI D i + ((T.L ^ D.m' : ℕ) : ℝ) * sp T.L T.k i / 2 ≤ ellT T.L T.mT / 2)
    (hsm : i ≤ D.j + 1 → ∀ μ, |(((x μ - (cI μ : ZMod (SequenceAverages.N0 T))).valMinAbs - rres T D.m' i x μ : ℤ) :
      ℝ) - 1 / 2| * eta T.L T.k ≤ ellT T.L T.mT / 2) :
    T.ef x ∈ D.Ωl i ↔ i ≤ D.j + 1 ∧
      (∀ μ, |(((x μ - (cI μ : ZMod (SequenceAverages.N0 T))).valMinAbs - rres T D.m' i x μ : ℤ) : ℝ) - 1 / 2| *
        eta T.L T.k + ((T.L ^ D.m' : ℕ) : ℝ) * sp T.L T.k i / 2 ≤ rhoI D i) ∧ (D.j ≤ i → T.ef x ∈ T.Ω i) := by
  rw [D.Ωl_of_ne hi0]
  change T.ef x ∈ cellUnion (((T.L ^ D.m' : ℕ) : ℝ) * sp T.L T.k i) (D.tgt i) ↔ _
  rcases lt_trichotomy i D.j with h | h | h
  · -- the balls of the indices below `j`
    have hmn : D.m' + i ≤ T.mT + T.k := by have := T.mM_le; omega
    have hr : rhoI D i = D.ρ i := by simp [rhoI, h.le]
    rw [D.tgt_lt h, mem_cellUnion_ball_iff hmn x cI hc (by rw [← hr]; exact hρ (by omega))
      (hsm (by omega)), hr]
    constructor
    · intro h'; exact ⟨by omega, h', fun h'' => absurd h'' (by omega)⟩
    · intro h'; exact h'.2.1
  · subst h
    have hmn : D.m' + D.j ≤ T.mT + T.k := by have := T.mM_le; omega
    have hr : rhoI D D.j = D.ρ D.j := by simp [rhoI]
    rw [D.tgt_eq, mem_cellUnion_inter_iff hmM (by omega) (by omega),
      mem_cellUnion_ball_iff hmn x cI hc (by rw [← hr]; exact hρ (by omega)) (hsm (by omega)), hr]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, fun _ => h2⟩
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2 le_rfl⟩
  · rcases Nat.lt_or_ge (D.j + 1) i with h' | h'
    · rw [D.tgt_gt h']
      constructor
      · intro hx
        have := cellUnion_subset _ _ hx
        exact absurd this (Set.notMem_empty _)
      · rintro ⟨h1, -⟩; omega
    · have hi : i = D.j + 1 := by omega
      subst hi
      have hmn : D.m' + (D.j + 1) ≤ T.mT + T.k := by have := T.mM_le; omega
      have hr : rhoI D (D.j + 1) = D.ρ1 := by simp [rhoI]
      rw [D.tgt_succ, mem_cellUnion_inter_iff hmM (by omega) hjk,
        mem_cellUnion_ball_iff hmn x cI hc (by rw [← hr]; exact hρ le_rfl) (hsm le_rfl), hr]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨le_rfl, h1, fun _ => h2⟩
      · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2 (by omega)⟩

/-- **A grid map carries the offsets of the sites in their cells** of the side `L^m a_i`, `L^{m+i} ∣ Ma_{n+1}/a₀`. -/
lemma GridMap.rres_map {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X)
    (hL : T'.L = T.L) {m i : ℕ} {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hd1 : T.L ^ (m + i) ∣ T.L ^ (T.mM + n + 1)) (hd2 : T.L ^ (m + i) ∣ SequenceAverages.N0 T)
    (hd3 : T.L ^ (m + i) ∣ SequenceAverages.N0 T') (μ : Fin 4) :
    rres T' m i (τ.map x) (τ.σ μ) = rres T m i x μ := by
  have hm := τ.val_modEq hd1 hd2 hd3 hx μ
  have hm' : (τ.map x (τ.σ μ)).val % T.L ^ (m + i) = (x μ).val % T.L ^ (m + i) := by
    unfold Int.ModEq at hm
    exact_mod_cast hm
  unfold rres
  rw [hL, Nat.add_mod, hm', ← Nat.add_mod]

/-- **The domains of two local sequences with the same data correspond at matching sites**, the coordinates permuted by `σ`. -/
theorem mem_Ωl_map {T T' : SeqDom} (σ : Equiv.Perm (Fin 4)) (hk : T'.k = T.k) (hL : T'.L = T.L) (D : LocalSpec T) (D' : LocalSpec T')
    (hj : D'.j = D.j) (hm : D'.m' = D.m') (hrho : ∀ i, rhoI D' i = rhoI D i) (hjk : D.j + 1 ≤ T.k)
    (hmM : D.m' ≤ T.mM) (hmM' : D'.m' ≤ T'.mM) (x : Site (SequenceAverages.N0 T))
    (x' : Site (SequenceAverages.N0 T')) (cI cI' : Fin 4 → ℤ)
    (hc : ∀ μ, D.c μ = (((((cI μ : ℝ) + 1 / 2) * eta T.L T.k : ℝ)) : AddCircle _))
    (hc' : ∀ μ, D'.c μ = (((((cI' μ : ℝ) + 1 / 2) * eta T'.L T'.k : ℝ)) : AddCircle _))
    (hd : ∀ μ, (x' (σ μ) - (cI' (σ μ) : ZMod (SequenceAverages.N0 T'))).valMinAbs =
      (x μ - (cI μ : ZMod (SequenceAverages.N0 T))).valMinAbs)
    (hres : ∀ i, i ≤ D.j + 1 → ∀ μ, rres T' D'.m' i x' (σ μ) = rres T D.m' i x μ)
    (hΩ : ∀ i, D.j ≤ i → i ≤ D.j + 1 → (T'.ef x' ∈ T'.Ω i ↔ T.ef x ∈ T.Ω i))
    (hρ : ∀ i, i ≤ D.j + 1 → rhoI D i + ((T.L ^ D.m' : ℕ) : ℝ) * sp T.L T.k i / 2 ≤ ellT T.L T.mT / 2)
    (hρ' : ∀ i, i ≤ D.j + 1 → rhoI D i + ((T.L ^ D.m' : ℕ) : ℝ) * sp T.L T.k i / 2 ≤ ellT T'.L T'.mT / 2)
    (hsm : ∀ i, i ≤ D.j + 1 → ∀ μ, |(((x μ - (cI μ : ZMod (SequenceAverages.N0 T))).valMinAbs -
      rres T D.m' i x μ : ℤ) : ℝ) - 1 / 2| * eta T.L T.k ≤ ellT T.L T.mT / 2)
    (hsm' : ∀ i, i ≤ D.j + 1 → ∀ μ, |(((x μ - (cI μ : ZMod (SequenceAverages.N0 T))).valMinAbs -
      rres T D.m' i x μ : ℤ) : ℝ) - 1 / 2| * eta T.L T.k ≤ ellT T'.L T'.mT / 2) (i : ℕ) :
    T'.ef x' ∈ D'.Ωl i ↔ T.ef x ∈ D.Ωl i := by
  by_cases hi0 : i = 0
  · subst hi0; simp [LocalSpec.Ωl]
  have he : eta T'.L T'.k = eta T.L T.k := by rw [hL, hk]
  have hs : ∀ i, ((T'.L ^ D'.m' : ℕ) : ℝ) * sp T'.L T'.k i = ((T.L ^ D.m' : ℕ) : ℝ) * sp T.L T.k i := fun i => by
    rw [hL, hk, hm]
  have hjk' : D'.j + 1 ≤ T'.k := by omega
  rw [mem_Ωl_iff D' hjk' hmM' x' cI' hc' hi0 (fun hi => by rw [hrho, hs]; exact hρ' i (by omega))
      (fun hi => σ.forall_congr_right.1 fun μ => by rw [hd, he, hres i (by omega)]; exact hsm' i (by omega) μ),
    mem_Ωl_iff D hjk hmM x cI hc hi0 (fun hi => hρ i hi) (fun hi μ => hsm i hi μ)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, fun μ => ?_, fun hji => ?_⟩
    · have := h2 (σ μ)
      rwa [hd, hres i (by omega), he, hs, hrho] at this
    · exact (hΩ i hji (by omega)).1 (h3 (by omega))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, σ.forall_congr_right.1 fun μ => ?_, fun hji => ?_⟩
    · rw [hd, hres i (by omega), he, hs, hrho]
      exact h2 μ
    · exact (hΩ i (by omega) (by omega)).2 (h3 (by omega))

/-- **Matching domains have matching scales.** -/
theorem sc_eq_of_Ωl_iff {T T' : SeqDom} (hk : T'.k = T.k) (D : LocalSpec T) (D' : LocalSpec T')
    (x : Site (SequenceAverages.N0 T)) (x' : Site (SequenceAverages.N0 T'))
    (h : ∀ i, T'.ef x' ∈ D'.Ωl i ↔ T.ef x ∈ D.Ωl i) :
    (D'.toSeqDom).toDomSeq.sc x' = (D.toSeqDom).toDomSeq.sc x := by
  unfold Blocks.DomSeq.sc
  have e : (fun i => x' ∈ (D'.toSeqDom).toDomSeq.Ω i) = (fun i => x ∈ (D.toSeqDom).toDomSeq.Ω i) :=
    funext fun i => propext (h i)
  have ek : (D'.toSeqDom).toDomSeq.k = (D.toSeqDom).toDomSeq.k := hk
  rw [ek]
  congr 1

end LocalSeq

end GridMaps
end CoreLean
