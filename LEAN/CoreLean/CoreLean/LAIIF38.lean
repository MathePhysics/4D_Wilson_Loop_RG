module

public import CoreLean.LASpaceLayer
public import CoreLean.LAConsts
public import CoreLean.LAIIFC1

@[expose] public section

/-! # The neighbourhood `O` of the comparison at the transported critical data

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), item (c) of (ii-f): the comparison of the potentials at the
transported critical data (`VpairQ_grid_crit3R`) holds on a neighbourhood `O` of `0` of the functions `B` at which the
rows of the lifts are small (`rowsBounds_gridR`). The set of the `B` with `(1 + 2L_r³C_𝔟)‖gB‖ ⩽ a₇` and
`e^{112κ}F_𝔟(‖gB‖) ⩽ c₁₂` is such a neighbourhood (`rowSmall_nhds`): both sides are continuous in `B` and vanish at `0`
(`F_𝔟(0) = 0`), where the bounds `a₇ > 0`, `c₁₂ > 0` are strict. The smallness passes to every smaller norm, as both
sides are increasing in it (`rowSmall_mono`, `rowF_mono`).

The constants of the comparison are the chosen witnesses of existence statements; at variables equal to some of them,
the remaining part of the statement holds with the remaining witnesses existential (`LAc.choose2_1'`, `LAc.choose3'`,
`LAc.choose5_3'`); the witnesses of a 3-fold statement are named by `LAc.ch3_1`, `LAc.ch3_2`, `LAc.ch3_3`.
* `rowSmall_nhds`, `rowSmall_mono`, `LAc.ch3_1`, `LAc.ch3_2`, `LAc.ch3_3`, `LAc.choose2_1'`, `LAc.choose3'`,
  `LAc.choose5_3'`, `LAc.four_le_two_mul_pow`, `LAc.natAbs_le_two_mul`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N] {GG : GaugeGroup N}

omit [NeZero N] in
/-- **The forms with small rows form a neighbourhood of `0`** (see the module documentation). -/
theorem rowSmall_nhds (hG : GG.LieInput) {n : ℕ} [NeZero n] (h : ℕ) {rM Cb a c κ g : ℝ} (ha : 0 < a) (hc : 0 < c) :
    {B : Form1 N n | (1 + 2 * Lr h ^ 3 * Cb) * ‖(g : ℂ) • B‖ ≤ a ∧
      Real.exp (112 * κ) * rowF hG h rM Cb ‖(g : ℂ) • B‖ ≤ c} ∈ 𝓝 (0 : Form1 N n) := by
  have h1 : Continuous fun B : Form1 N n => (1 + 2 * Lr h ^ 3 * Cb) * ‖(g : ℂ) • B‖ := by fun_prop
  have h2 : Continuous fun B : Form1 N n => Real.exp (112 * κ) * rowF hG h rM Cb ‖(g : ℂ) • B‖ := by
    unfold rowF; fun_prop
  have hO := (isOpen_lt h1 (continuous_const (y := a))).inter (isOpen_lt h2 (continuous_const (y := c)))
  refine Filter.mem_of_superset (hO.mem_nhds ?_) fun B hB => ⟨hB.1.le, hB.2.le⟩
  -- at `B = 0` both sides vanish
  have e0 : rowF hG h rM Cb 0 = 0 := by unfold rowF; simp
  refine ⟨?_, ?_⟩
  · change (1 + 2 * Lr h ^ 3 * Cb) * ‖(g : ℂ) • (0 : Form1 N n)‖ < a
    rw [smul_zero, norm_zero, mul_zero]
    exact ha
  · change Real.exp (112 * κ) * rowF hG h rM Cb ‖(g : ℂ) • (0 : Form1 N n)‖ < c
    rw [smul_zero, norm_zero, e0, mul_zero]
    exact hc

/-- **The smallness of the rows passes to smaller norms** (see the module documentation). -/
theorem rowSmall_mono (hG : GG.LieInput) (h : ℕ) {rM Cb a c κ x y : ℝ} (hrM : 0 < rM) (hCb : 0 ≤ Cb) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hs : (1 + 2 * Lr h ^ 3 * Cb) * y ≤ a ∧ Real.exp (112 * κ) * rowF hG h rM Cb y ≤ c) :
    (1 + 2 * Lr h ^ 3 * Cb) * x ≤ a ∧ Real.exp (112 * κ) * rowF hG h rM Cb x ≤ c := by
  have hK0 : 0 ≤ 1 + 2 * Lr h ^ 3 * Cb := add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two
    (pow_nonneg (Lr_pos h).le 3)) hCb)
  exact ⟨(mul_le_mul_of_nonneg_left hxy hK0).trans hs.1,
    (mul_le_mul_of_nonneg_left (rowF_mono hG h hrM hCb hx hxy) (Real.exp_pos _).le).trans hs.2⟩

end WalkFamilies

namespace RetainedUnit
namespace LAc

/-- **The first chosen witness of a 2-fold existence statement, at a variable equal to it.** -/
theorem choose2_1' {P : ℝ → ℝ → Prop} (h : ∃ a b, P a b) {a : ℝ} (ha : a = ch2_1 h) : ∃ b, P a b := by
  subst ha
  exact Classical.choose_spec h

/-- The first chosen witness of a 3-fold existence statement. -/
def ch3_1 {P : ℝ → ℝ → ℝ → Prop} (h : ∃ a b c, P a b c) : ℝ := Classical.choose h

/-- The second chosen witness of a 3-fold existence statement. -/
def ch3_2 {P : ℝ → ℝ → ℝ → Prop} (h : ∃ a b c, P a b c) : ℝ := Classical.choose (Classical.choose_spec h)

/-- The third chosen witness of a 3-fold existence statement. -/
def ch3_3 {P : ℝ → ℝ → ℝ → Prop} (h : ∃ a b c, P a b c) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec h))

/-- **The chosen witnesses of a 3-fold existence statement, at variables equal to them.** -/
theorem choose3' {P : ℝ → ℝ → ℝ → Prop} (h : ∃ a b c, P a b c) {a b c : ℝ} (ha : a = ch3_1 h)
    (hb : b = ch3_2 h) (hc : c = ch3_3 h) : P a b c := by
  subst ha hb hc
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))

/-- **The first three chosen witnesses of a 5-fold existence statement, at variables equal to them.** -/
theorem choose5_3' {P : ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e, P a b c d e) {a b c : ℝ}
    (ha : a = h.choose) (hb : b = h.choose_spec.choose) (hc : c = h.choose_spec.choose_spec.choose) :
    ∃ d e, P a b c d e := by
  subst ha hb hc
  exact h.choose_spec.choose_spec.choose_spec

/-- **`4 ≤ 2L^m` for `L ≥ 15` and `m ≥ 1`**, in `ℤ`. -/
theorem four_le_two_mul_pow {L m : ℕ} (hL : 15 ≤ L) (hm : 1 ≤ m) : (4 : ℤ) ≤ 2 * ((L ^ m : ℕ) : ℤ) := by
  have h1 : L ≤ L ^ m := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hm) L
  have h2 : (L : ℤ) ≤ ((L ^ m : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 : (15 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
  linarith only [h2, h3]

/-- **`|z| ≤ 4` and `L ≥ 15` give `|z| ≤ 2L`**, for the natural absolute value. -/
theorem natAbs_le_two_mul {z : ℤ} {L : ℕ} (hz : |z| ≤ 4) (hL : 15 ≤ L) : z.natAbs ≤ 2 * L := by
  have := abs_le.1 hz
  omega

end LAc
end RetainedUnit
end CoreLean
