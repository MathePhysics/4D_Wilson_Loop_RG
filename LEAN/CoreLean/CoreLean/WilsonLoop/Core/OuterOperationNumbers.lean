module

public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance
public import CoreLean.WilsonLoop.Core.SmallSystems
public import CoreLean.WilsonLoop.Core.StepRadiiOf

/-!
# Decay between the layers of an operation

Core, `lem:move-sources`(i), `eq:layer-factor-plus` and `eq:excess-hypothesis`.
The rate here includes the factor of one half in the weighted suprema.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]

/-- One factor of four per intervening layer pays for doubling the
radius and doubling the layer weight. The first step can be adjacent
and costs the factor four in front (`lem:move-sources`(i)). -/
theorem DomainSeq.outerLayerDecay (D : DomainSeq S e he R) {δ : ℝ}
    (hδ : 0 ≤ δ) (hrate : Real.log 4 ≤ δ * (R * (S.L : ℝ) ^ e))
    {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (hmono : Monotone r) (hgr : RadiusGrowth r)
    {n : ℕ} (x y : Site S.size) (hy : D.toDomSeq.sc y ≤ n)
    {d : ℝ} (hd : D.siteDist x y ≤ d) :
    let i := D.toDomSeq.sc x
    let j := D.toDomSeq.sc y
    Real.exp (-δ * d) * (2⁻¹ ^ (n - j) * r j) ≤ 4 * (2⁻¹ ^ (n - i) * r i) := by
  intro i j
  have hd₀ : 0 ≤ d := (D.siteDist_nonneg x y).trans hd
  have hw : Real.exp (-δ * d) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ) hd₀)
  rcases le_or_gt j i with hji | hij
  · have hv : (2⁻¹ : ℝ) ^ (n - j) ≤ 2⁻¹ ^ (n - i) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left hji n)
    have hj : 0 ≤ r j := hr j
    have hi : 0 ≤ r i := hr i
    exact (mul_le_of_le_one_left (by positivity) hw).trans
      ((mul_le_mul hv (hmono hji) hj (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hsep : 0 < (R : ℝ) * (S.L : ℝ) ^ e :=
    DomainSeq.sep_pos (S := S) (R := R) (e := e)
  have hd' : ((j - i : ℕ) : ℝ) ≤ 1 + d / (R * (S.L : ℝ) ^ e) := by
    rw [Nat.cast_sub hij.le]
    refine (le_abs_self _).trans ?_
    rw [abs_sub_comm]
    exact (D.abs_sc_sub_sc_le x y).trans
      (add_le_add_right (div_le_div_of_nonneg_right hd hsep.le) 1)
  have hlog : Real.log 4 * (d / (R * (S.L : ℝ) ^ e)) ≤ δ * d := by
    rw [mul_div_assoc', div_le_iff₀ hsep]
    exact (mul_le_mul_of_nonneg_right hrate hd₀).trans_eq (by ring)
  have he' : Real.exp (-δ * d) * (4 : ℝ) ^ (j - i) ≤ 4 := by
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    calc
      _ = Real.exp (-δ * d + ((j - i : ℕ) : ℝ) * Real.log 4) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      _ ≤ Real.exp (Real.log 4) := Real.exp_le_exp.2 (by
        linarith only [mul_le_mul_of_nonneg_left hd' h4.le, hlog])
      _ = 4 := Real.exp_log (by norm_num)
  have hj : j ≤ n := hy
  have hi : 0 ≤ r i := hr i
  have hr' : r j ≤ 2 ^ (j - i) * r i :=
    (hgr i j hij).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (by norm_num)) hi)
  have hw' : (2⁻¹ : ℝ) ^ (n - j) = 2 ^ (j - i) * 2⁻¹ ^ (n - i) := by
    rw [show n - i = j - i + (n - j) by omega, pow_add, ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
  calc
    _ ≤ Real.exp (-δ * d) * (2⁻¹ ^ (n - j) * (2 ^ (j - i) * r i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr' (by positivity))
        (Real.exp_nonneg _)
    _ = Real.exp (-δ * d) * 4 ^ (j - i) * (2⁻¹ ^ (n - i) * r i) := by
      rw [hw', show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he' (by positivity)

/-- For the actual radii the same estimate holds at all orders and
all rates satisfying the block size condition. The threshold on the
coupling does not depend on the order (`lem:factor-field`(i)). -/
theorem forSmall_outerLayerDecay (T : ThresholdData) (hq : 0 ≤ T.q₀)
    {f : ℝ} (hf : 0 < f) :
    ForSmall T fun a C ↦ ∀ {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
      (D : DomainSeq C.toScales e he R) {δ : ℝ}, 0 ≤ δ →
      Real.log 4 ≤ δ * (R * (C.L : ℝ) ^ e) →
      ∀ {n : ℕ}, n ≤ C.k → ∀ x y, D.toDomSeq.sc x ≤ n → D.toDomSeq.sc y ≤ n →
      ∀ d, D.siteDist x y ≤ d →
      let i := D.toDomSeq.sc x
      let j := D.toDomSeq.sc y
      Real.exp (-δ * d) * (2⁻¹ ^ (n - j) * (a.α₀ j / f)) ≤
        4 * (2⁻¹ ^ (n - i) * (a.α₀ i / f)) := by
  refine ⟨min (1 / 2) (Real.exp (-T.q₀)), lt_min (by norm_num) (Real.exp_pos _),
    (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro γ hγ hγ' a C ha e R he _ D δ hδ hrate n hn x y hx hy d hd
  let T' := { T with γ := γ, γ_pos := hγ }
  let r := fun i ↦ a.α₀ (min i C.k) / f
  have hγ₁ : T'.γ < 1 := (hγ'.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hγq : T'.γ ≤ Real.exp (-T.q₀) := hγ'.trans (min_le_right _ _)
  have hgr : (∀ i, 0 ≤ r i) ∧ RadiusGrowth r :=
    ha.radiusGrowth (D := T') (c := T.Cα₀) (q := T.q₀) (f := f) (α := a.α₀)
      hγ₁ T.Cα₀_pos.le hq hf ha.α₀_eq
  have hm : Monotone r := by
    intro i j hij
    unfold r
    rw [ha.α₀_eq _ (min_le_right i C.k), ha.α₀_eq _ (min_le_right j C.k)]
    exact div_le_div_of_nonneg_right (ha.radius_mono (D := T') (c := T.Cα₀)
      (q := T.q₀) (i := min i C.k) (g := min j C.k) hγ₁ T.Cα₀_pos.le hq hγq
      (min_le_min_right C.k hij) (min_le_right j C.k)) hf.le
  simpa only [r, min_eq_left (hx.trans hn), min_eq_left (hy.trans hn)] using
    D.outerLayerDecay (δ := δ) (r := r) (n := n) (d := d) hδ hrate hgr.1 hm hgr.2 x y hy hd

end CoreLean.WilsonLoop

end
