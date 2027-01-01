module

public import CoreLean.WilsonLoop.Core.HessianNearOne
public import CoreLean.WilsonLoop.Core.TranslatedTransports
public import CoreLean.WilsonLoop.Core.TwoRunAverages

/-!
# Translated rows of the straight average and its forward differences

At the identity, the linear part of one averaging step reads a fixed probability
distribution of translates of the centre of a block. The same holds for each directional
difference, so the weights can be used at both points of a Hölder quotient.

## Main statements

* `MultiscaleAverages.exists_Qstep_one_rows` and
  `MultiscaleAverages.exists_Qstep_one_differences` give rows at a general level,
  simultaneously for all matrix sizes.
* `WilsonLoop.exists_firstQ_one_rows` and `WilsonLoop.exists_firstQ_one_differences`
  give the two formulas on the lattices of runs B and A.

## Implementation notes

The straight lines give `L⁵` samples with shifts of size at most `3h`, where `L = 2h + 1`.
Moving the coarse site by one step translates every line by `L` fine steps. Telescoping
along those steps gives `L⁶` samples with shifts of size at most `5h`. We count the
multiplicity of every shift, including when the two directions coincide.

## References

* Supplement, `lem:two-lattice-current` (ii) and (iii), `lem:curl-average`,
  `lem:difference-trivial-base`.
* Core, `eq:forward-difference`.
-/

public section

open Finset

namespace CoreLean

variable {N n h m k j : ℕ}

/-- A sum of forward differences with trivial transports telescopes along a straight
segment (Core `eq:forward-difference`, Supplement `lem:two-lattice-current`). -/
theorem sum_range_Dfw_one (a : ℂ) (κ : Fin 4) (f : Form0 N n) (x : Site n) (r : ℕ) :
    ∑ s ∈ range r, Dfw a 1 κ f (x + s • unit n κ) =
      a⁻¹ • (f (x + r • unit n κ) - f x) := by
  simp only [Dfw_one, ← smul_sum]
  congr 1
  simpa only [succ_nsmul, ← add_assoc, zero_smul, add_zero] using
    sum_range_sub (fun s ↦ f (x + s • unit n κ)) r

namespace MultiscaleAverages

open BlockPaths Blocks LatticePaths

/-- Push a uniform mean of bounded shifts forward to a probability row on the torus
(Supplement `lem:two-lattice-current` (ii)). Each shift receives the size of its
fibre divided by the sample size. The weights work for every real module. -/
theorem exists_shift_weights {ι : Type*} [NeZero n] {s : Finset ι} (hs : s.Nonempty)
    (v : ι → Site n) {r : ℕ} (hv : ∀ i ∈ s, dinf (v i) 0 ≤ r) :
    ∃ w : Site n → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
      (∀ z, w z ≠ 0 → dinf z 0 ≤ r) ∧
      ∀ {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : Site n → E),
        ∑ z, w z • f z = (s.card : ℝ)⁻¹ • ∑ i ∈ s, f (v i) := by
  refine ⟨fun z ↦ (s.card : ℝ)⁻¹ * (#{i ∈ s | v i = z} : ℝ), fun _ ↦ by positivity,
    ?_, ?_, ?_⟩
  · have hc := card_eq_sum_card_fiberwise (s := s) (f := v) (t := univ)
      (fun _ _ ↦ mem_univ _)
    rw [← mul_sum, ← Nat.cast_sum, ← hc, inv_mul_cancel₀]
    exact Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  · intro z hz
    have hne : #{i ∈ s | v i = z} ≠ 0 :=
      Nat.cast_ne_zero.mp (right_ne_zero_of_mul hz)
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨his, rfl⟩ := mem_filter.mp hi
    exact hv i his
  · intro E _ _ f
    simp only [mul_smul, Nat.cast_smul_eq_nsmul, ← smul_sum, ← sum_const, sum_fiberwise']

local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "L" => (2 * h + 1 : ℕ)
local notation "Samples" => (SProd.sprod (univ : Finset (Pts h)) (range L))

/-- Shift from the block centre to a bond of a straight line in the proof of
Supplement `lem:two-lattice-current`. -/
private def lineShift (n : ℕ) (ν : Fin 4) (p : Pts h × ℕ) : Site n :=
  ofs 0 (offP h p.1) + p.2 • unit n ν

/-- Adding a segment to a shift costs at most its length in fine units
(Supplement `lem:two-lattice-current` (ii)). -/
private theorem dinf_shift_le [NeZero n] (x : Site n) (κ : Fin 4) (t : ℕ) :
    dinf (x + t • unit n κ) 0 ≤ t + dinf x 0 :=
  (dinf_triangle _ x _).trans
    (Nat.add_le_add_right (dinf_add_nsmul_dvec_le x κ true t) _)

/-- A block offset costs at most `h`, and a point along the line at most another `2h`
(Supplement `lem:two-lattice-current` (iii), Step 3). -/
private theorem dinf_lineShift_le (n : ℕ) [NeZero n] (ν : Fin 4) (p : Pts h × ℕ)
    (hp : p ∈ Samples) : dinf (lineShift n ν p) 0 ≤ 3 * h := by
  have hx : dinf (ofs (0 : Site n) (offP h p.1)) 0 ≤ h := by
    refine dinf_le_iff.mpr fun i ↦ ?_
    simp only [ofs, Pi.add_apply, Pi.zero_apply, zero_add, sub_zero]
    refine (cd_intCast_le _).trans ?_
    have := offP_inM h p.1 i
    omega
  have ht := mem_range.mp (mem_product.mp hp).2
  exact (dinf_shift_le _ _ _).trans (by omega)

/-- The straight mean written with shifts independent of the coarse site
(Supplement `lem:two-lattice-current` (ii)). -/
private theorem Qstep_one_apply_shift (A : Form1 N Fine) (ν : Fin 4) (y : Site Coarse) :
    Qstep h m k j 1 A ν y = (#Samples : ℝ)⁻¹ •
      ∑ p ∈ Samples, A ν (up h m k j y + lineShift Fine ν p) := by
  have hc : #Samples = L ^ 5 := by
    rw [card_product, card_univ, BlockPaths.card_pts, card_range, ← pow_succ]
  rw [Qstep_one_apply_sum, hc, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [lineShift, ofs, zero_add, add_assoc]

/-- The mean of the directional differences over the straight lines and the extra
segment in direction `κ` (Supplement `lem:two-lattice-current` (ii)). -/
private theorem Dfw_one_Qstep_one_sum (hj : j < k) (a : ℂ) (A : Form1 N Fine)
    (κ ν : Fin 4) (y : Site Coarse) :
    Dfw ((L : ℂ) * a) 1 κ (Qstep h m k j 1 A ν) y =
      ((Samples ×ˢ range L).card : ℝ)⁻¹ • ∑ q ∈ Samples ×ˢ range L,
        Dfw a 1 κ (A ν) (up h m k j y + (lineShift Fine ν q.1 + q.2 • unit Fine κ)) := by
  have hu : up h m k j (y + unit Coarse κ) = up h m k j y + L • unit Fine κ :=
    up_plus hj ⟨y, κ, true⟩
  -- The two coarse evaluations use exactly the same shifts.
  rw [Dfw_one, Qstep_one_apply_shift, Qstep_one_apply_shift, hu, ← smul_sub,
    ← sum_sub_distrib]
  -- The extra factor in the cardinality accounts for the coarse spacing.
  rw [card_product Samples, card_range, Nat.cast_mul, mul_inv, mul_inv,
    mul_smul, mul_smul, sum_product Samples (range L)]
  simp only [← add_assoc, sum_range_Dfw_one, ← smul_sum]
  rw [smul_comm (a⁻¹), smul_comm ((L : ℂ)⁻¹), ← Complex.coe_smul ((L : ℝ)⁻¹),
    Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [add_right_comm (up h m k j y) (L • unit Fine κ)]

/-- Integer offset of a fine forward difference in the straight mean of Supplement
`lem:two-lattice-current` (ii). The line runs in direction `ν`, the difference in direction `κ`. -/
@[expose] def gradOffset (ν κ : Fin 4) (s : Pts h × ℕ × ℕ) : Fin 4 → ℤ :=
  offP h s.1 + Pi.single ν (s.2.1 : ℤ) + Pi.single κ (s.2.2 : ℤ)

/-- The block point and the two line indices of Supplement `lem:two-lattice-current` (ii),
retaining multiplicities even when the directions agree. -/
@[expose] def gradSamples (h : ℕ) : Finset (Pts h × ℕ × ℕ) :=
  (univ : Finset (Pts h)) ×ˢ (range (2 * h + 1) ×ˢ range (2 * h + 1))

/-- The `L⁶` samples of the gradient mean in Supplement `lem:regular-averages` (ii). -/
@[simp] theorem card_gradSamples (h : ℕ) : #(gradSamples h) = (2 * h + 1) ^ 6 := by
  rw [gradSamples, card_product, card_univ, BlockPaths.card_pts, card_product, card_range,
    ← mul_assoc, ← pow_succ, ← pow_succ]

/-- The fine shifts in the gradient of the trivial average, before reducing modulo the torus
(Supplement `lem:two-lattice-current` (ii)). -/
theorem Dfw_Qstep_one_eq_sum_gradOffset (hj : j < k) (a : ℂ) (A : Form1 N Fine)
    (κ ν : Fin 4) (y : Site Coarse) :
    Dfw ((L : ℂ) * a) 1 κ (Qstep h m k j 1 A ν) y =
      (#(gradSamples h) : ℂ)⁻¹ • ∑ s ∈ gradSamples h,
        Dfw a 1 κ (A ν) (ofs (up h m k j y) (gradOffset ν κ s)) := by
  rw [Dfw_one_Qstep_one_sum hj, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [gradSamples, card_product, mul_assoc, sum_product, gradOffset, RegularAverages.ofs_sq]
  simp only [lineShift, ofs, zero_add, add_assoc]

variable (h m k j)

/-- One straight averaging step at the identity is a probability mean of translates by
at most `3h` fine units (Supplement `lem:two-lattice-current` (ii) and (iii)). -/
theorem exists_Qstep_one_rows (ν : Fin 4) :
    ∃ w : Site Fine → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      (∀ v, w v ≠ 0 → dinf v 0 ≤ 3 * h) ∧
      ∀ (N : ℕ) (A : Form1 N Fine) (y : Site Coarse),
        Qstep h m k j 1 A ν y = ∑ v, w v • A ν (up h m k j y + v) := by
  obtain ⟨w, hw, hsum, hr, hmean⟩ := exists_shift_weights
    (univ_nonempty.product nonempty_range_add_one) (lineShift Fine ν) (dinf_lineShift_le Fine ν)
  refine ⟨w, hw, hsum, hr, fun N A y ↦ ?_⟩
  rw [Qstep_one_apply_shift]
  exact (hmean fun v ↦ A ν (up h m k j y + v)).symm

/-- Each coarse forward difference is a probability mean of fine forward differences
at translates by at most `5h` fine units (Supplement `lem:two-lattice-current` (ii) and
(iii)). The weights are independent of the spacing, including at zero. -/
theorem exists_Qstep_one_differences (hj : j < k) (κ ν : Fin 4) :
    ∃ w : Site Fine → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      (∀ v, w v ≠ 0 → dinf v 0 ≤ 5 * h) ∧
      ∀ (N : ℕ) (a : ℂ) (A : Form1 N Fine) (y : Site Coarse),
        Dfw ((L : ℂ) * a) 1 κ (Qstep h m k j 1 A ν) y =
          ∑ v, w v • Dfw a 1 κ (A ν) (up h m k j y + v) := by
  let v (q : (Pts h × ℕ) × ℕ) := lineShift Fine ν q.1 + q.2 • unit Fine κ
  have hv (q) (hq : q ∈ Samples ×ˢ range L) : dinf (v q) 0 ≤ 5 * h := by
    have hp := dinf_lineShift_le Fine ν q.1 (mem_product.mp hq).1
    have hs := mem_range.mp (mem_product.mp hq).2
    exact (dinf_shift_le _ _ _).trans (by omega)
  obtain ⟨w, hw, hsum, hr, hmean⟩ := exists_shift_weights
    ((univ_nonempty.product nonempty_range_add_one).product nonempty_range_add_one) v hv
  refine ⟨w, hw, hsum, hr, fun N a A y ↦ ?_⟩
  rw [Dfw_one_Qstep_one_sum hj]
  exact (hmean fun z ↦ Dfw a 1 κ (A ν) (up h m k j y + z)).symm

end MultiscaleAverages

namespace WilsonLoop

open Blocks MultiscaleAverages

local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "L" => (2 * h + 1 : ℕ)

/-- The first straight average from run B to run A uses one row of translates
for every coarse site (Supplement `lem:two-lattice-current` (ii) and (iii)). -/
theorem exists_firstQ_one_rows (ν : Fin 4) :
    ∃ w : Site Fine → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      (∀ v, w v ≠ 0 → dinf v 0 ≤ 3 * h) ∧
      ∀ (A : Form1 N Fine) (y : Site Coarse),
        firstQ 1 A ν (y.cast (nn_succ_succ h m k 0)) =
          ∑ v, w v • A ν (up h m (k + 1) 0 y + v) := by
  obtain ⟨w, hw, hsum, hr, hQ⟩ := exists_Qstep_one_rows h m (k + 1) 0 ν
  refine ⟨w, hw, hsum, hr, fun A y ↦ ?_⟩
  rw [firstQ_apply, Form1.castₗ_apply, Form1.cast_apply_cast, hQ]

/-- The first difference from run B to run A uses one row for all spacings, forms
and coarse sites (Supplement `lem:two-lattice-current` (ii) and (iii)). -/
theorem exists_firstQ_one_differences (κ ν : Fin 4) :
    ∃ w : Site Fine → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      (∀ v, w v ≠ 0 → dinf v 0 ≤ 5 * h) ∧
      ∀ (a : ℂ) (A : Form1 N Fine) (y : Site Coarse),
        Dfw ((L : ℂ) * a) 1 κ (firstQ 1 A ν) (y.cast (nn_succ_succ h m k 0)) =
          ∑ v, w v • Dfw a 1 κ (A ν) (up h m (k + 1) 0 y + v) := by
  obtain ⟨w, hw, hsum, hr, hQ⟩ :=
    exists_Qstep_one_differences h m (k + 1) 0 (Nat.succ_pos k) κ ν
  refine ⟨w, hw, hsum, hr, fun a A y ↦ ?_⟩
  rw [← hQ, Dfw_one, ← Site.cast_add_unit, firstQ_apply, Form1.castₗ_apply,
    Form1.cast_apply_cast, Form1.cast_apply_cast, Dfw_one]

end WilsonLoop

end CoreLean
