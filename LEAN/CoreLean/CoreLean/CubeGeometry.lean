module

public import CoreLean.RetainedPairGeometry

@[expose] public section

/-! # The cubes `□^{∼k}` of a cube of the step

`def:step-cubes`, `def:cube-gauge`: the cube of the step `□` of side `2s` about a corner `y` of the grid of side `s`,
and `□^{∼k}`, the cube of side `2(k + 1)s` about `y`. First the normal form of the half-lattice points of a circle of
length `p = Ms`: a point `t` with `t + s/2` on the lattice is `(m + ½)s` with `‖t‖ = |m + ½|s` (`halfLat_norm`).
* `halfLat_norm`, `cells_touch_iff`, `IsCornerC`, `latC_sub_corner`, `half_odd_le`,
  `cell_sub_corner_iff`, `corner_add_latC`, `coord_cover`, `coord_inward`,
  `tilde_cell`, `tildeIter_cell`. -/

open Set CoreLean.Lattices

noncomputable section

namespace CoreLean
namespace CubeGeometry

variable {p : ℝ}

/-- **The normal form of a half-lattice point**: if `t + s/2 = rs`, then `t = (m + ½)s` with `‖t‖ = |m + ½|s`. -/
theorem halfLat_norm {s : ℝ} {M : ℕ} (hs : 0 < s) (hp : p = M * s) (r : ℤ) :
    ∃ m : ℤ, ((((r : ℝ) - 1 / 2) * s : ℝ) : AddCircle p) = ((((m : ℝ) + 1 / 2) * s : ℝ) : AddCircle p) ∧
      ‖((((r : ℝ) - 1 / 2) * s : ℝ) : AddCircle p)‖ = |(m : ℝ) + 1 / 2| * s := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = round (p⁻¹ * (((r : ℝ) - 1 / 2) * s)) := ⟨_, rfl⟩
  have e : ((r : ℝ) - 1 / 2) * s - q * p = (((r - 1 - q * M : ℤ) : ℝ) + 1 / 2) * s := by
    rw [hp]; push_cast; ring
  refine ⟨r - 1 - q * M, ?_, ?_⟩
  · rw [← e, AddCircle.coe_sub]
    have : (((q : ℝ) * p : ℝ) : AddCircle p) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨q, by rw [zsmul_eq_mul]⟩
    rw [this, sub_zero]
  · rw [AddCircle.norm_eq p, ← hq, e, abs_mul, abs_of_pos hs]

/-- **Two cells of side `s` touch iff their centres are at a distance of at most `s`.** -/
theorem cells_touch_iff [Fact (0 < p)] {s : ℝ} {c c' : Tor p} :
    (cell s c ∩ cell s c').Nonempty ↔ ‖c' - c‖ ≤ s := by
  constructor
  · rintro ⟨z, hz, hz'⟩
    rw [mem_cell] at hz hz'
    calc ‖c' - c‖ = ‖(z - c) - (z - c')‖ := by congr 1; abel
      _ ≤ ‖z - c‖ + ‖z - c'‖ := norm_sub_le _ _
      _ ≤ s / 2 + s / 2 := add_le_add hz hz'
      _ = s := by ring
  · intro h
    have hv : ∀ ν, ∃ v : ℝ, (c' - c) ν = (v : AddCircle p) ∧ |v| ≤ s := fun ν => by
      obtain ⟨v, hv, hva⟩ := exists_rep ((c' - c) ν)
      exact ⟨v, hv, hva ▸ (coord_le (c' - c) ν).trans h⟩
    choose v hv hvs using hv
    have hs : 0 ≤ s := (norm_nonneg _).trans h
    refine ⟨c + fun ν => ((v ν / 2 : ℝ) : AddCircle p), ?_, ?_⟩
    · rw [mem_cell, add_sub_cancel_left]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (norm_coe_le _).trans ?_
      rw [abs_div, abs_two]; linarith only [hvs ν]
    · rw [mem_cell]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
      have e : (c + fun ν => ((v ν / 2 : ℝ) : AddCircle p)) ν - c' ν = ((-(v ν / 2) : ℝ) : AddCircle p) := by
        have h1 : c' ν = c ν + (v ν : AddCircle p) := by rw [← hv ν]; simp
        simp only [Pi.add_apply, h1]
        rw [show (((-(v ν / 2) : ℝ)) : AddCircle p) = ((v ν / 2 : ℝ) : AddCircle p) - ((v ν : ℝ) : AddCircle p) by
          rw [← AddCircle.coe_sub]; congr 1; ring]
        abel
      rw [show ((c + fun ν => ((v ν / 2 : ℝ) : AddCircle p)) - c') ν =
        (c + fun ν => ((v ν / 2 : ℝ) : AddCircle p)) ν - c' ν from rfl, e]
      refine (norm_coe_le _).trans ?_
      rw [abs_neg, abs_div, abs_two]; linarith only [hvs ν]

/-- `y₀` is a corner of the grid of side `s`: `y₀ + s/2` lies on the lattice. -/
def IsCornerC (p s : ℝ) (y₀ : AddCircle p) : Prop := y₀ + ((s / 2 : ℝ) : AddCircle p) ∈ LatC p s

/-- **A lattice point seen from a corner**: `c − y₀ = (m + ½)s` with `‖c − y₀‖ = |m + ½|s`. -/
theorem latC_sub_corner {s : ℝ} {M : ℕ} (hs : 0 < s) (hp : p = M * s) {c y₀ : AddCircle p}
    (hc : c ∈ LatC p s) (hy : IsCornerC p s y₀) :
    ∃ m : ℤ, c - y₀ = ((((m : ℝ) + 1 / 2) * s : ℝ) : AddCircle p) ∧ ‖c - y₀‖ = |(m : ℝ) + 1 / 2| * s := by
  obtain ⟨r₁, rfl⟩ := hc
  obtain ⟨r₀, hr₀⟩ := hy
  have e : ((((r₁ : ℝ) * s : ℝ)) : AddCircle p) - y₀ = (((((r₁ - r₀ + 1 : ℤ) : ℝ) - 1 / 2) * s : ℝ) : AddCircle p) := by
    have hy₀ : y₀ = ((((r₀ : ℝ) * s - s / 2 : ℝ)) : AddCircle p) := by
      rw [AddCircle.coe_sub, ← hr₀]; abel
    rw [hy₀, ← AddCircle.coe_sub]; congr 1; push_cast; ring
  obtain ⟨m, hm, hn⟩ := halfLat_norm hs hp (r₁ - r₀ + 1)
  exact ⟨m, e.trans hm, by rw [e, hn]⟩

/-- **For an even number of cells, a half-lattice point is at most `p/2 − s/2` from `0`**. -/
theorem half_odd_le {s : ℝ} {M : ℕ} (hs : 0 < s) (hp : p = M * s) (hM : Even M) (m : ℤ)
    (h : |(m : ℝ) + 1 / 2| * s ≤ p / 2) : |(m : ℝ) + 1 / 2| * s ≤ p / 2 - s / 2 := by
  obtain ⟨K, hK⟩ := hM
  have hK' : (M : ℝ) = 2 * K := by rw [hK]; push_cast; ring
  rw [hp, hK'] at h ⊢
  have h1 : |(m : ℝ) + 1 / 2| ≤ K := by nlinarith only [h, hs]
  have h2 : |2 * m + 1| ≤ 2 * (K : ℤ) := by
    have : |(2 * (m : ℝ) + 1)| ≤ 2 * K := by
      rw [show (2 * (m : ℝ) + 1) = 2 * ((m : ℝ) + 1 / 2) by ring, abs_mul, abs_two]; linarith only [h1]
    exact_mod_cast this
  have h3 : |2 * m + 1| ≤ 2 * (K : ℤ) - 1 := by
    rcases abs_cases (2 * m + 1) with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] at h2 ⊢ <;> omega
  have h4 : |(m : ℝ) + 1 / 2| ≤ K - 1 / 2 := by
    have : (|2 * m + 1| : ℝ) ≤ 2 * K - 1 := by exact_mod_cast h3
    rw [show (2 * (m : ℝ) + 1) = 2 * ((m : ℝ) + 1 / 2) by ring] at this
    rw [abs_mul, abs_two] at this
    linarith only [this]
  nlinarith only [h4, hs]

/-- **A cell of the grid lies in a cell about a corner iff its centre is `s/2` inside**: for a lattice point `c` and a
corner `y`, `cell s c ⊆ cell 2ρ y ↔ ‖c − y‖ + s/2 ≤ ρ`, when the number of cells is even. -/
theorem cell_sub_corner_iff [Fact (0 < p)] {s ρ : ℝ} {M : ℕ} (hs : 0 < s) (hp : p = M * s) (hM : Even M)
    {y c : Tor p} (hy : ∀ ν, IsCornerC p s (y ν)) (hc : c ∈ Lat p s) :
    cell s c ⊆ cell (2 * ρ) y ↔ ‖c - y‖ + s / 2 ≤ ρ := by
  have hp0 : 0 < p := Fact.out
  constructor
  · intro hsub
    -- the normal forms of the coordinates of `c − y`
    have hm : ∀ ν, ∃ m : ℤ, (c - y) ν = ((((m : ℝ) + 1 / 2) * s : ℝ) : AddCircle p) ∧
        ‖(c - y) ν‖ = |(m : ℝ) + 1 / 2| * s := fun ν => latC_sub_corner hs hp (hc ν) (hy ν)
    choose m hmv hmn using hm
    have hhalf : ∀ ν, |(m ν : ℝ) + 1 / 2| * s ≤ p / 2 - s / 2 := fun ν => by
      refine half_odd_le hs hp hM (m ν) ?_
      rw [← hmn ν]
      have := AddCircle.norm_le_half_period p (x := (c - y) ν) hp0.ne'
      rwa [abs_of_pos hp0] at this
    -- the farthest corner of the cell of `c`
    let σ : Fin 4 → ℝ := fun ν => if 0 ≤ (m ν : ℝ) + 1 / 2 then 1 else -1
    have hσ : ∀ ν, |σ ν| = 1 := fun ν => by simp only [σ]; split_ifs <;> simp
    have hσm : ∀ ν, |((m ν : ℝ) + 1 / 2) * s + σ ν * (s / 2)| = |(m ν : ℝ) + 1 / 2| * s + s / 2 := fun ν => by
      simp only [σ]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg h]
      · push Not at h
        rw [abs_of_neg h, abs_of_neg (by nlinarith only [h, hs])]
        ring
    have hz : (c + fun ν => ((σ ν * (s / 2) : ℝ) : AddCircle p)) ∈ cell s c := by
      rw [mem_cell, add_sub_cancel_left]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (norm_coe_le _).trans ?_
      rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
    have hzy := mem_cell.1 (hsub hz)
    have key : ∀ ν, ‖(c - y) ν‖ ≤ ρ - s / 2 := fun ν => by
      have e : ((c + fun ν => ((σ ν * (s / 2) : ℝ) : AddCircle p)) - y) ν =
          ((((m ν : ℝ) + 1 / 2) * s + σ ν * (s / 2) : ℝ) : AddCircle p) := by
        rw [AddCircle.coe_add, ← hmv ν]
        simp only [Pi.add_apply, Pi.sub_apply]
        abel
      have hnorm : ‖((c + fun ν => ((σ ν * (s / 2) : ℝ) : AddCircle p)) - y) ν‖ =
          |(m ν : ℝ) + 1 / 2| * s + s / 2 := by
        rw [e, (AddCircle.norm_coe_eq_abs_iff p hp0.ne').2, hσm]
        rw [hσm, abs_of_pos hp0]; linarith only [hhalf ν]
      have h1 := (norm_le_pi_norm _ ν).trans hzy
      rw [hnorm] at h1
      rw [hmn ν]
      linarith only [h1]
    have h0 : 0 ≤ ρ - s / 2 := (norm_nonneg _).trans (key 0)
    have := (pi_norm_le_iff_of_nonneg h0).2 key
    linarith only [this]
  · intro h z hz
    rw [mem_cell] at hz ⊢
    calc ‖z - y‖ = ‖(z - c) + (c - y)‖ := by congr 1; abel
      _ ≤ ‖z - c‖ + ‖c - y‖ := norm_add_le _ _
      _ ≤ s / 2 + (ρ - s / 2) := add_le_add hz (by linarith only [h])
      _ = 2 * ρ / 2 := by ring

/-- The points `y₀ + (m + ½)s` are lattice points. -/
theorem corner_add_latC {s : ℝ} {y₀ : AddCircle p} (hy : IsCornerC p s y₀) (m : ℤ) :
    y₀ + ((((m : ℝ) + 1 / 2) * s : ℝ) : AddCircle p) ∈ LatC p s := by
  obtain ⟨r₀, hr₀⟩ := hy
  refine ⟨r₀ + m, ?_⟩
  have e : y₀ + ((((m : ℝ) + 1 / 2) * s : ℝ) : AddCircle p) =
      (y₀ + ((s / 2 : ℝ) : AddCircle p)) + (((m : ℝ) * s : ℝ) : AddCircle p) := by
    rw [add_assoc, ← AddCircle.coe_add]; congr 2; ring
  rw [e, hr₀, ← AddCircle.coe_add]; congr 1; push_cast; ring

/-- **The cover, one coordinate**: a point within `(R + 1)s` of a corner is within `s/2` of a lattice point which is
within `(R + ½)s` of the corner. -/
theorem coord_cover {s : ℝ} (hs : 0 < s) {y₀ : AddCircle p} (hy : IsCornerC p s y₀) (R : ℕ) {t : AddCircle p}
    (ht : ‖t - y₀‖ ≤ (R + 1) * s) :
    ∃ c ∈ LatC p s, ‖t - c‖ ≤ s / 2 ∧ ‖c - y₀‖ ≤ (R + 1 / 2) * s := by
  obtain ⟨w, hw, hwn⟩ := exists_rep (t - y₀)
  rw [← hwn] at ht
  obtain ⟨hw1, hw2⟩ := abs_le.1 ht
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = min ⌊w / s⌋ R := ⟨_, rfl⟩
  have hfl := Int.floor_le (w / s)
  have hfl' := Int.lt_floor_add_one (w / s)
  have hws1 : -((R : ℝ) + 1) ≤ w / s := by rw [le_div_iff₀ hs]; linarith only [hw1]
  have hws2 : w / s ≤ (R : ℝ) + 1 := by rw [div_le_iff₀ hs]; linarith only [hw2]
  have hm1 : (m : ℝ) ≤ R := by rw [hm]; exact_mod_cast min_le_right _ _
  have hm2 : -((R : ℝ) + 1) ≤ m := by
    rw [hm]
    rcases min_choice ⌊w / s⌋ (R : ℤ) with h | h <;> rw [h]
    · have : -((R : ℤ) + 1) < ⌊w / s⌋ + 1 := by
        have : (-((R : ℝ) + 1) : ℝ) < (⌊w / s⌋ : ℝ) + 1 := by linarith only [hws1, hfl']
        exact_mod_cast this
      have : -((R : ℤ) + 1) ≤ ⌊w / s⌋ := by omega
      exact_mod_cast this
    · push_cast; linarith
  have hclose : |w - ((m : ℝ) + 1 / 2) * s| ≤ s / 2 := by
    rcases min_choice ⌊w / s⌋ (R : ℤ) with h | h
    · rw [hm, h]
      have e : w - ((⌊w / s⌋ : ℝ) + 1 / 2) * s = (w / s - ⌊w / s⌋ - 1 / 2) * s := by field_simp; ring
      rw [e, abs_mul, abs_of_pos hs]
      have : |w / s - ⌊w / s⌋ - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [hfl], by linarith only [hfl']⟩
      nlinarith only [this, hs]
    · have hRm : (R : ℤ) ≤ ⌊w / s⌋ := by rw [← h]; exact min_le_left _ _
      have hRm' : (R : ℝ) ≤ w / s := le_trans (by exact_mod_cast hRm) hfl
      rw [hm, h]
      have hR1 : (R : ℝ) * s ≤ w := by rwa [le_div_iff₀ hs] at hRm'
      push_cast
      rw [abs_le]; constructor <;> nlinarith only [hR1, hw2, hs]
  refine ⟨y₀ + ((((m : ℝ) + 1 / 2) * s : ℝ) : AddCircle p), corner_add_latC hy m, ?_, ?_⟩
  · have e : t - (y₀ + ((((m : ℝ) + 1 / 2) * s : ℝ) : AddCircle p)) = ((w - ((m : ℝ) + 1 / 2) * s : ℝ) :
        AddCircle p) := by
      rw [AddCircle.coe_sub, ← hw]; abel
    rw [e]; exact (norm_coe_le _).trans hclose
  · rw [add_sub_cancel_left]
    refine (norm_coe_le _).trans ?_
    rw [abs_mul, abs_of_pos hs]
    have : |(m : ℝ) + 1 / 2| ≤ R + 1 / 2 := abs_le.2 ⟨by linarith only [hm2], by linarith only [hm1]⟩
    nlinarith only [this, hs]

/-- **One step inwards, one coordinate**: a lattice point within `(R + ½)s` of a corner has a lattice neighbour within
`s` which is within `(R − ½)s` of the corner, for `R ≥ 1`. -/
theorem coord_inward {s : ℝ} {M : ℕ} (hs : 0 < s) (hp : p = M * s) {y₀ c' : AddCircle p} (hy : IsCornerC p s y₀)
    (hc' : c' ∈ LatC p s) {R : ℕ} (hR : 1 ≤ R) (h : ‖c' - y₀‖ ≤ (R + 1 / 2) * s) :
    ∃ c ∈ LatC p s, ‖c - y₀‖ ≤ (R - 1 / 2) * s ∧ ‖c' - c‖ ≤ s := by
  obtain ⟨m', hm'v, hm'n⟩ := latC_sub_corner hs hp hc' hy
  rw [hm'n] at h
  have hb : |(m' : ℝ) + 1 / 2| ≤ R + 1 / 2 := le_of_mul_le_mul_right h hs
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hb1' : -((R : ℤ) + 1) ≤ m' := by
    have : (-((R : ℝ) + 1) : ℝ) ≤ m' := by linarith only [hb1]
    exact_mod_cast this
  have hb2' : m' ≤ R := by
    have : (m' : ℝ) ≤ R := by linarith only [hb2]
    exact_mod_cast this
  obtain ⟨m, hm1, hm2, hmm⟩ : ∃ m : ℤ, -(R : ℤ) ≤ m ∧ m ≤ (R : ℤ) - 1 ∧ |m' - m| ≤ 1 := by
    by_cases h1 : m' = R
    · exact ⟨R - 1, by omega, le_rfl, by rw [h1]; norm_num⟩
    · by_cases h2 : m' = -((R : ℤ) + 1)
      · exact ⟨-(R : ℤ), le_rfl, by omega, by rw [h2]; norm_num⟩
      · exact ⟨m', by omega, by omega, by simp⟩
  refine ⟨y₀ + ((((m : ℝ) + 1 / 2) * s : ℝ) : AddCircle p), corner_add_latC hy m, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    refine (norm_coe_le _).trans ?_
    rw [abs_mul, abs_of_pos hs]
    have hm1' : (-(R : ℝ)) ≤ m := by exact_mod_cast hm1
    have hm2' : (m : ℝ) ≤ R - 1 := by exact_mod_cast hm2
    have : |(m : ℝ) + 1 / 2| ≤ R - 1 / 2 := abs_le.2 ⟨by linarith only [hm1'], by linarith only [hm2']⟩
    nlinarith only [this, hs]
  · have e : c' - (y₀ + ((((m : ℝ) + 1 / 2) * s : ℝ) : AddCircle p)) = ((((m' - m : ℤ) : ℝ) * s : ℝ) :
        AddCircle p) := by
      have : c' = y₀ + ((((m' : ℝ) + 1 / 2) * s : ℝ) : AddCircle p) := by rw [← hm'v]; abel
      rw [this, add_sub_add_left_eq_sub, ← AddCircle.coe_sub]; congr 1; push_cast; ring
    rw [e]
    refine (norm_coe_le _).trans ?_
    rw [abs_mul, abs_of_pos hs]
    have : |((m' - m : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hmm
    nlinarith only [this, hs]

open RetainedSmallField in
/-- **`(cell of half-side Rs about a corner)^∼ = cell of half-side (R + 1)s`**, for `R ≥ 1`. -/
theorem tilde_cell (S : SeqDom) {s : ℝ} {M : ℕ} (hs : 0 < s) (hp : ellT S.L S.mT = M * s) (hM : Even M)
    {y : Tor (ellT S.L S.mT)} (hy : ∀ ν, IsCornerC (ellT S.L S.mT) s (y ν)) {R : ℕ} (hR : 1 ≤ R) :
    tilde S s (cell (2 * (R * s)) y) = cell (2 * ((R + 1) * s)) y := by
  ext z
  constructor
  · rintro (hz | hz)
    · rw [mem_cell] at hz ⊢
      have : (R : ℝ) * s ≤ (R + 1) * s := by nlinarith only [hs]
      linarith only [hz, this]
    · obtain ⟨c', ⟨-, c, hcG, hT⟩, hzc'⟩ := mem_iUnion₂.1 hz
      have h1 := (cell_sub_corner_iff hs hp hM hy hcG.1).1 hcG.2
      have h2 := cells_touch_iff.1 hT
      have h3 := mem_cell.1 hzc'
      rw [mem_cell]
      calc ‖z - y‖ = ‖(z - c') + (c' - c) + (c - y)‖ := by congr 1; abel
        _ ≤ ‖z - c'‖ + ‖c' - c‖ + ‖c - y‖ := norm_add₃_le
        _ ≤ 2 * ((R + 1) * s) / 2 := by linarith only [h1, h2, h3]
  · intro hz
    rw [mem_cell] at hz
    have hzc : ∀ ν, ‖z ν - y ν‖ ≤ (R + 1) * s := fun ν => (coord_le (z - y) ν).trans (by linarith only [hz])
    have hcov := fun ν => coord_cover hs (hy ν) R (hzc ν)
    choose c' hc'L hzc' hc'y using hcov
    have hin := fun ν => coord_inward hs hp (hy ν) (hc'L ν) hR (hc'y ν)
    choose c hcL hcy hc'c using hin
    have hs2 : 0 ≤ s / 2 := by positivity
    right
    refine mem_iUnion₂.2 ⟨c', ⟨hc'L, c, ⟨hcL, ?_⟩, ?_⟩, ?_⟩
    · refine (cell_sub_corner_iff hs hp hM hy hcL).2 ?_
      have h0 : 0 ≤ ((R : ℝ) - 1 / 2) * s := by
        have : (1 : ℝ) ≤ R := by exact_mod_cast hR
        nlinarith only [this, hs]
      have : ‖c - y‖ ≤ ((R : ℝ) - 1 / 2) * s := (pi_norm_le_iff_of_nonneg h0).2 fun ν => hcy ν
      linarith only [this]
    · exact cells_touch_iff.2 ((pi_norm_le_iff_of_nonneg hs.le).2 fun ν => hc'c ν)
    · exact mem_cell.2 ((pi_norm_le_iff_of_nonneg hs2).2 fun ν => hzc' ν)

open RetainedSmallField in
/-- **`□^{∼k}`**: `tildeIter k` of the cell of half-side `Rs` about a corner is the cell of half-side `(R + k)s`. -/
theorem tildeIter_cell (S : SeqDom) {s : ℝ} {M : ℕ} (hs : 0 < s) (hp : ellT S.L S.mT = M * s) (hM : Even M)
    {y : Tor (ellT S.L S.mT)} (hy : ∀ ν, IsCornerC (ellT S.L S.mT) s (y ν)) {R : ℕ} (hR : 1 ≤ R) (k : ℕ) :
    tildeIter S s k (cell (2 * (R * s)) y) = cell (2 * (((R + k : ℕ) : ℝ) * s)) y := by
  induction k with
  | zero => simp [tildeIter]
  | succ k ih =>
    rw [tildeIter, Function.iterate_succ_apply', ← tildeIter, ih,
      tilde_cell S hs hp hM hy (by omega : 1 ≤ R + k)]
    push_cast; ring_nf

end CubeGeometry
end CoreLean

end
