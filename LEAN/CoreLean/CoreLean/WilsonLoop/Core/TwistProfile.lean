module

public import CoreLean.Lattice
public import CoreLean.BlockLattice

@[expose] public section

/-!
# The cut-off of the interpolation of a twist

The function `χ_y` in the proof of `lem:twist-interpolation` (Core, `BALABAN_CORE.tex`), a product over the coordinates of a profile of
`(x_μ - y_μ)/R`. The profile here is `H(t) = (1 - t²)₊²`; its differences are bounded by the identity `a₊² - b₊² = (a₊ - b₊)(a₊ + b₊)` and
by the expansion `0 ≤ φ(b) - φ(a) - 2a₊(b - a) ≤ (b - a)²` of `φ(a) = a₊²`, without derivatives.

## Main results

* `profH_diff`, `profH_second`, `profH_near`: `|H(t + ε) - H(t)| ≤ (13/5)ε`, `|H(t + 2ε) - 2H(t + ε) + H(t)| ≤ 9ε²`, and
  `H(t) ≤ (2kε)²` for `|t| ≥ 1 - kε`, for `0 ≤ ε ≤ 3/10`.
* `cutZ`: the function `χ`; `cutZ_diff`, `cutZ_second`, `cutZ_near`: the same bounds for the differences in the directions of the torus.
-/

open Set

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The profile -/

/-- `H(t) = (1 - t²)₊²`. -/
def profH (t : ℝ) : ℝ := max (1 - t ^ 2) 0 ^ 2

theorem profH_nonneg (t : ℝ) : 0 ≤ profH t := sq_nonneg _

theorem profH_le_one (t : ℝ) : profH t ≤ 1 :=
  pow_le_one₀ (le_max_right _ _) (max_le (by linarith only [sq_nonneg t]) (by norm_num))

theorem profH_zero : profH 0 = 1 := by simp [profH]

theorem profH_eq_zero {t : ℝ} (h : 1 ≤ |t|) : profH t = 0 := by
  have h1 : 1 ≤ t ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h
  rw [profH, max_eq_right (by linarith only [h1]), zero_pow two_ne_zero]

theorem profH_neg (t : ℝ) : profH (-t) = profH t := by simp [profH]

/-- `(1 - t²)₊|t| ≤ 1/2`. -/
lemma max_mul_abs_le (t : ℝ) : max (1 - t ^ 2) 0 * |t| ≤ 1 / 2 := by
  rcases le_total (1 - t ^ 2) 0 with h | h
  · rw [max_eq_right h, zero_mul]; norm_num
  · rw [max_eq_left h]
    have h1 : |t| ≤ (1 + t ^ 2) / 2 := by
      have := sq_nonneg (|t| - 1)
      rw [← sq_abs t]; linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 h
    have h3 := sq_nonneg (t ^ 2)
    linarith only [h2, h3]

/-- **The first difference** of the profile. -/
theorem profH_diff {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 3 / 10) (t : ℝ) : |profH (t + ε) - profH t| ≤ 13 / 5 * ε := by
  set a := max (1 - (t + ε) ^ 2) 0 with ha
  set b := max (1 - t ^ 2) 0 with hb
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  have ha1 : a ≤ 1 := max_le (by linarith only [sq_nonneg (t + ε)]) (by norm_num)
  have hb1 : b ≤ 1 := max_le (by linarith only [sq_nonneg t]) (by norm_num)
  have e : profH (t + ε) - profH t = (a - b) * (a + b) := by rw [profH, profH]; ring
  have h2 : |a - b| ≤ ε * (|t + ε| + |t|) := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - (t + ε) ^ 2 - (1 - t ^ 2) = -(ε * ((t + ε) + t)) by ring, abs_neg, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) h0
  have h3 : |t| ≤ |t + ε| + ε := by
    have := abs_sub_abs_le_abs_sub t (t + ε)
    rw [show t - (t + ε) = -ε by ring, abs_neg, abs_of_nonneg h0] at this
    linarith only [this]
  have h4 : |t + ε| ≤ |t| + ε := (abs_add_le _ _).trans (by rw [abs_of_nonneg h0])
  have h5 := max_mul_abs_le (t + ε)
  have h6 := max_mul_abs_le t
  rw [← ha] at h5
  rw [← hb] at h6
  have h7 : (|t + ε| + |t|) * (a + b) ≤ 13 / 5 := by
    have k1 := mul_le_mul_of_nonneg_left h3 ha0
    have k2 := mul_le_mul_of_nonneg_left h4 hb0
    have k3 := mul_le_mul ha1 h1 h0 zero_le_one
    have k4 := mul_le_mul hb1 h1 h0 zero_le_one
    linarith only [h5, h6, k1, k2, k3, k4]
  rw [e, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
  have h8 := mul_le_mul_of_nonneg_right h2 (add_nonneg ha0 hb0)
  have h9 := mul_le_mul_of_nonneg_left h7 h0
  linarith only [h8, h9]

/-- **The expansion of `φ(a) = a₊²`**: `0 ≤ φ(b) - φ(a) - 2a₊(b - a) ≤ (b - a)²`. -/
lemma sq_max_expand (a b : ℝ) : 0 ≤ max b 0 ^ 2 - max a 0 ^ 2 - 2 * max a 0 * (b - a) ∧
    max b 0 ^ 2 - max a 0 ^ 2 - 2 * max a 0 * (b - a) ≤ (b - a) ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    exact ⟨by linarith only [], by linarith only [sq_nonneg (b - a)]⟩
  · rw [max_eq_right ha, max_eq_left hb]
    have h1 := mul_nonneg hb (neg_nonneg.2 ha)
    exact ⟨by linarith only [sq_nonneg b], by linarith only [h1, sq_nonneg a]⟩
  · rw [max_eq_left ha, max_eq_right hb]
    have h1 := mul_nonneg ha (neg_nonneg.2 hb)
    exact ⟨by linarith only [h1, sq_nonneg a], by linarith only [sq_nonneg b]⟩
  · rw [max_eq_left ha, max_eq_left hb]
    exact ⟨by linarith only [sq_nonneg (b - a)], by linarith only []⟩

/-- **The profile near the end of its support**: `H(t) ≤ (2δ)²` for `|t| ≥ 1 - δ`. -/
theorem profH_near {δ t : ℝ} (h0 : 0 ≤ δ) (h : 1 - δ ≤ |t|) : profH t ≤ (2 * δ) ^ 2 := by
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by linarith only [h0])) 2
  rcases le_total 1 |t| with h1 | h1
  · have h2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h1
    linarith only [h2, h0]
  · have h2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)
    have h3 := sq_abs t
    have h4 : 1 - |t| ^ 2 ≤ 2 * (1 - |t|) := by linarith only [h2]
    linarith only [h3, h4, h]

/-- **The second difference** of the profile. -/
theorem profH_second {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 3 / 10) (s : ℝ) :
    |profH (s + ε) - 2 * profH s + profH (s - ε)| ≤ 9 * ε ^ 2 := by
  have hε : ε ^ 2 ≤ 9 / 100 := (pow_le_pow_left₀ h0 h1 2).trans (by norm_num)
  rcases le_total |s| 1 with hs | hs
  · obtain ⟨a1, a2⟩ := sq_max_expand (1 - s ^ 2) (1 - (s + ε) ^ 2)
    obtain ⟨b1, b2⟩ := sq_max_expand (1 - s ^ 2) (1 - (s - ε) ^ 2)
    have hw0 : 0 ≤ max (1 - s ^ 2) 0 := le_max_right _ _
    have hw1 : max (1 - s ^ 2) 0 ≤ 1 := max_le (by linarith only [sq_nonneg s]) (by norm_num)
    have k1 := mul_le_mul_of_nonneg_right hw1 (sq_nonneg ε)
    have k2 := mul_nonneg hw0 (sq_nonneg ε)
    have k3 : s ^ 2 * ε ^ 2 ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hs) (sq_nonneg ε)
    have k4 := mul_le_mul_of_nonneg_right hε (sq_nonneg ε)
    have e : profH (s + ε) - 2 * profH s + profH (s - ε) =
        (max (1 - (s + ε) ^ 2) 0 ^ 2 - max (1 - s ^ 2) 0 ^ 2 - 2 * max (1 - s ^ 2) 0 * (1 - (s + ε) ^ 2 - (1 - s ^ 2))) +
        (max (1 - (s - ε) ^ 2) 0 ^ 2 - max (1 - s ^ 2) 0 ^ 2 - 2 * max (1 - s ^ 2) 0 * (1 - (s - ε) ^ 2 - (1 - s ^ 2))) -
        4 * (max (1 - s ^ 2) 0 * ε ^ 2) := by simp only [profH]; ring
    rw [e, abs_le]
    constructor
    · linarith only [a1, b1, k1, sq_nonneg ε]
    · linarith only [a2, b2, k2, k3, k4, sq_nonneg ε]
  · have hz := profH_eq_zero hs
    have hn : ∀ {t : ℝ}, 1 - ε ≤ |t| → profH t ≤ 4 * ε ^ 2 := fun h => (profH_near h0 h).trans_eq (by ring)
    have k1 := hn (t := s + ε) (by
      have := abs_sub_abs_le_abs_sub s (s + ε)
      rw [show s - (s + ε) = -ε by ring, abs_neg, abs_of_nonneg h0] at this; linarith only [this, hs])
    have k2 := hn (t := s - ε) (by
      have := abs_sub_abs_le_abs_sub s (s - ε)
      rw [show s - (s - ε) = ε by ring, abs_of_nonneg h0] at this; linarith only [this, hs])
    rw [hz, mul_zero, sub_zero, abs_of_nonneg (add_nonneg (profH_nonneg _) (profH_nonneg _))]
    linarith only [k1, k2, sq_nonneg ε]

/-! ### The profile on the coordinates of a torus -/

section Torus

variable {n : ℕ} [NeZero n] {R : ℝ}

/-- The profile of a coordinate difference, in the unit `R`. -/
def cut1 (R : ℝ) (z : ZMod n) : ℝ := profH (z.valMinAbs / R)

theorem cut1_nonneg (z : ZMod n) : 0 ≤ cut1 R z := profH_nonneg _

theorem cut1_le_one (z : ZMod n) : cut1 R z ≤ 1 := profH_le_one _

/-- **A translate of the argument**: the coordinates wrap around only where the profile vanishes. -/
theorem cut1_add (hR : 0 < R) (hn : 2 * (R + 3) ≤ n) (z : ZMod n) {k : ℤ} (hk : |k| ≤ 2) :
    cut1 R (z + (k : ZMod n)) = profH (((z.valMinAbs + k : ℤ) : ℝ) / R) := by
  have hk' := abs_le.1 hk
  set c := z.valMinAbs with hc
  have hcast : z + (k : ZMod n) = ((c + k : ℤ) : ZMod n) := by rw [Int.cast_add, hc, ZMod.coe_valMinAbs]
  by_cases h : -(n : ℤ) < 2 * (c + k) ∧ 2 * (c + k) ≤ n
  · rw [cut1, hcast, Blocks.valMinAbs_intCast h.1 h.2]
  · -- both arguments are outside the support
    have hbig : ∀ {w : ℤ}, (n : ℤ) ≤ 2 * |w| + 4 → profH ((w : ℝ) / R) = 0 := fun {w} hw => profH_eq_zero (by
      rw [abs_div, abs_of_pos hR, le_div_iff₀ hR, one_mul]
      have : (n : ℝ) ≤ 2 * |(w : ℝ)| + 4 := by exact_mod_cast hw
      linarith only [this, hn])
    have hc2 := ZMod.valMinAbs_mem_Ioc z
    have h1 : (n : ℤ) ≤ 2 * |c + k| := by
      rcases le_total 0 (c + k) with h2 | h2
      · rw [abs_of_nonneg h2]; omega
      · rw [abs_of_nonpos h2]; omega
    rw [hbig (by linarith only [h1])]
    -- the representative of `z + k`
    have hw2 := ZMod.valMinAbs_mem_Ioc (z + (k : ZMod n))
    set w := (z + (k : ZMod n)).valMinAbs with hw
    have h3 : ((w : ℤ) : ZMod n) = ((c + k : ℤ) : ZMod n) := by rw [hw, ZMod.coe_valMinAbs, hcast]
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3
    refine hbig ?_
    have hn6 : (6 : ℤ) ≤ n := by
      have : (6 : ℝ) ≤ n := by linarith only [hn, hR]
      exact_mod_cast this
    have hn0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hcu : 2 * c ≤ n ∧ -(n : ℤ) < 2 * c := ⟨by have := hc2.2; omega, by have := hc2.1; omega⟩
    have hwu : 2 * w ≤ n ∧ -(n : ℤ) < 2 * w := ⟨by have := hw2.2; omega, by have := hw2.1; omega⟩
    have ht0 : t ≠ 0 := fun h0 => h (by rw [h0, mul_zero] at ht; omega)
    rcases lt_or_gt_of_ne ht0 with h0 | h0
    · have h4 : (n : ℤ) * t ≤ -n := by have := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hn0.le; linarith only [this]
      have : 0 ≤ w := by omega
      rw [abs_of_nonneg this]; omega
    · have h4 : (n : ℤ) ≤ n * t := by have := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) hn0.le; linarith only [this]
      have : w ≤ 0 := by omega
      rw [abs_of_nonpos this]; omega

/-! ### The product -/

/-- **The cut-off `χ`** of the point `0`: the product of the profiles of the coordinates. -/
def cutZ (R : ℝ) (z : Site n) : ℝ := ∏ κ, cut1 R (z κ)

theorem cutZ_nonneg (z : Site n) : 0 ≤ cutZ R z := Finset.prod_nonneg fun _ _ => cut1_nonneg _

theorem cutZ_le_cut1 (z : Site n) (κ : Fin 4) : cutZ R z ≤ cut1 R (z κ) := by
  rw [cutZ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ κ)]
  exact mul_le_of_le_one_right (cut1_nonneg _) (Finset.prod_le_one₀ (fun _ _ => cut1_nonneg _) fun _ _ => cut1_le_one _)

theorem cutZ_le_one (z : Site n) : cutZ R z ≤ 1 := (cutZ_le_cut1 z 0).trans (cut1_le_one _)

omit [NeZero n] in
theorem cutZ_zero : cutZ R (0 : Site n) = 1 :=
  Finset.prod_eq_one fun κ _ => by simp [cut1, profH_zero]

/-- The product without the factors of the directions `J`. -/
def cutRest (R : ℝ) (J : Finset (Fin 4)) (z : Site n) : ℝ := ∏ κ ∈ Jᶜ, cut1 R (z κ)

lemma cutRest_mem (J : Finset (Fin 4)) (z : Site n) : 0 ≤ cutRest R J z ∧ cutRest R J z ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => cut1_nonneg _, Finset.prod_le_one₀ (fun _ _ => cut1_nonneg _) fun _ _ => cut1_le_one _⟩

omit [NeZero n] in
lemma cutRest_add_unit {J : Finset (Fin 4)} {μ : Fin 4} (h : μ ∈ J) (z : Site n) : cutRest R J (z + unit n μ) = cutRest R J z := by
  refine Finset.prod_congr rfl fun κ hκ => ?_
  have hne : κ ≠ μ := fun e => Finset.mem_compl.1 hκ (e ▸ h)
  simp [unit, hne]

lemma cutZ_eq_one_dir (μ : Fin 4) (z : Site n) : cutZ R z = cut1 R (z μ) * cutRest R {μ} z := by
  rw [cutZ, ← Finset.prod_mul_prod_compl {μ}, Finset.prod_singleton]; rfl

lemma cutZ_eq_two_dir {μ ν : Fin 4} (h : μ ≠ ν) (z : Site n) : cutZ R z = cut1 R (z μ) * cut1 R (z ν) * cutRest R {μ, ν} z := by
  rw [cutZ, ← Finset.prod_mul_prod_compl {μ, ν}, Finset.prod_pair h]; rfl

variable (hR : 10 / 3 ≤ R) (hn : 2 * (R + 3) ≤ n)
include hR hn

lemma cut1_step (z : ZMod n) : cut1 R (z + 1) = profH (z.valMinAbs / R + 1 / R) ∧ cut1 R z = profH (z.valMinAbs / R) ∧
    cut1 R (z + 1 + 1) = profH (z.valMinAbs / R + 1 / R + 1 / R) := by
  have hR0 : 0 < R := by linarith only [hR]
  refine ⟨?_, rfl, ?_⟩
  · have := cut1_add hR0 hn z (k := 1) (by norm_num)
    rw [Int.cast_one] at this
    rw [this]; congr 1; push_cast; ring
  · have := cut1_add hR0 hn z (k := 2) (by norm_num)
    rw [show z + 1 + 1 = z + ((2 : ℤ) : ZMod n) by push_cast; ring, this]; congr 1; push_cast; ring

lemma eps_mem : 0 ≤ 1 / R ∧ 1 / R ≤ 3 / 10 := by
  have hR0 : 0 < R := by linarith only [hR]
  exact ⟨by positivity, by rw [div_le_iff₀ hR0]; linarith only [hR]⟩

lemma cut1_diff (z : ZMod n) : |cut1 R (z + 1) - cut1 R z| ≤ 13 / 5 * (1 / R) := by
  obtain ⟨h1, h2, -⟩ := cut1_step hR hn z
  rw [h1, h2]; exact profH_diff (eps_mem hR hn).1 (eps_mem hR hn).2 _

lemma cut1_second (z : ZMod n) : |cut1 R (z + 1 + 1) - 2 * cut1 R (z + 1) + cut1 R z| ≤ 9 * (1 / R) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := cut1_step hR hn z
  have := profH_second (eps_mem hR hn).1 (eps_mem hR hn).2 (z.valMinAbs / R + 1 / R)
  rwa [add_sub_cancel_right, ← h1, ← h2, ← h3] at this

/-- **The first differences of `χ`.** -/
theorem cutZ_diff (z : Site n) (μ : Fin 4) : |cutZ R (z + unit n μ) - cutZ R z| ≤ 13 / 5 * (1 / R) := by
  have e : (z + unit n μ) μ = z μ + 1 := by simp [unit]
  rw [cutZ_eq_one_dir μ, cutZ_eq_one_dir μ z, cutRest_add_unit (Finset.mem_singleton_self μ), e, ← sub_mul, abs_mul,
    abs_of_nonneg (cutRest_mem _ z).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cutRest_mem _ z).2).trans (cut1_diff hR hn _)

/-- **The second differences of `χ`.** -/
theorem cutZ_second (z : Site n) (μ ν : Fin 4) :
    |cutZ R (z + unit n μ + unit n ν) - cutZ R (z + unit n μ) - cutZ R (z + unit n ν) + cutZ R z| ≤ 9 * (1 / R) ^ 2 := by
  rcases eq_or_ne μ ν with rfl | hne
  · have e : (z + unit n μ) μ = z μ + 1 := by simp [unit]
    have e2 : (z + unit n μ + unit n μ) μ = z μ + 1 + 1 := by simp [unit]
    have hm := Finset.mem_singleton_self μ
    rw [cutZ_eq_one_dir μ, cutZ_eq_one_dir μ (z + unit n μ), cutZ_eq_one_dir μ z, cutRest_add_unit hm, cutRest_add_unit hm, e, e2]
    have h1 := cut1_second hR hn (z μ)
    have h2 := mul_le_of_le_one_right (abs_nonneg (cut1 R (z μ + 1 + 1) - 2 * cut1 R (z μ + 1) + cut1 R (z μ))) (cutRest_mem (R := R) {μ} z).2
    rw [← abs_of_nonneg (cutRest_mem (R := R) {μ} z).1, ← abs_mul] at h2
    refine (le_of_eq ?_).trans (h2.trans h1)
    congr 1; ring
  · have e1 : (z + unit n μ + unit n ν) μ = z μ + 1 := by simp [unit, hne]
    have e2 : (z + unit n μ + unit n ν) ν = z ν + 1 := by simp [unit, hne.symm]
    have e3 : (z + unit n μ) μ = z μ + 1 := by simp [unit]
    have e4 : (z + unit n μ) ν = z ν := by simp [unit, hne.symm]
    have e5 : (z + unit n ν) μ = z μ := by simp [unit, hne]
    have e6 : (z + unit n ν) ν = z ν + 1 := by simp [unit]
    have hm : μ ∈ ({μ, ν} : Finset (Fin 4)) := by simp
    have hm' : ν ∈ ({μ, ν} : Finset (Fin 4)) := by simp
    rw [cutZ_eq_two_dir hne, cutZ_eq_two_dir hne (z + unit n μ), cutZ_eq_two_dir hne (z + unit n ν), cutZ_eq_two_dir hne z,
      cutRest_add_unit hm', cutRest_add_unit hm, cutRest_add_unit hm', e1, e2, e3, e4, e5, e6]
    have h1 := cut1_diff hR hn (z μ)
    have h2 := cut1_diff hR hn (z ν)
    have h0 := (eps_mem hR hn).1
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h3
    have h4 := mul_le_of_le_one_right (abs_nonneg ((cut1 R (z μ + 1) - cut1 R (z μ)) * (cut1 R (z ν + 1) - cut1 R (z ν))))
      (cutRest_mem (R := R) {μ, ν} z).2
    rw [← abs_of_nonneg (cutRest_mem (R := R) {μ, ν} z).1, ← abs_mul] at h4
    have e7 : cut1 R (z μ + 1) * cut1 R (z ν + 1) * cutRest R {μ, ν} z - cut1 R (z μ + 1) * cut1 R (z ν) * cutRest R {μ, ν} z -
        cut1 R (z μ) * cut1 R (z ν + 1) * cutRest R {μ, ν} z + cut1 R (z μ) * cut1 R (z ν) * cutRest R {μ, ν} z =
        (cut1 R (z μ + 1) - cut1 R (z μ)) * (cut1 R (z ν + 1) - cut1 R (z ν)) * cutRest R {μ, ν} z := by ring
    rw [e7]
    refine h4.trans (h3.trans ?_)
    linarith only [sq_nonneg (1 / R)]

/-- **`χ` near a site outside its support**: `χ(z) ≤ (2kR⁻¹)²` if a coordinate of `z` differs by at most `k ≤ 2` from one of a modulus of
more than `R`. -/
theorem cutZ_near {z z₀ : Site n} {κ : Fin 4} (h0 : R < |((z₀ κ).valMinAbs : ℝ)|) {k : ℤ} (hk : |k| ≤ 2)
    (hz : z κ = z₀ κ + (k : ZMod n)) : cutZ R z ≤ (2 * (|(k : ℝ)| * (1 / R))) ^ 2 := by
  have hR0 : 0 < R := by linarith only [hR]
  refine (cutZ_le_cut1 z κ).trans ?_
  rw [hz, cut1_add hR0 hn _ hk]
  refine profH_near (by positivity) ?_
  rw [abs_div, abs_of_pos hR0, le_div_iff₀ hR0]
  have h1 := abs_sub_abs_le_abs_sub ((z₀ κ).valMinAbs : ℝ) (((z₀ κ).valMinAbs : ℝ) + k)
  rw [sub_add_cancel_left, abs_neg] at h1
  have e : (1 - |(k : ℝ)| * (1 / R)) * R = R - |(k : ℝ)| := by field_simp
  rw [e]; push_cast
  linarith only [h0, h1]

end Torus

end CoreLean.WilsonLoop

end
