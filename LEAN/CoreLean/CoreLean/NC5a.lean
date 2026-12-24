module

public import CoreLean.NC4e
public import CoreLean.HessianExpansion

@[expose] public section

/-! # `lem:near-cancellation`, Step 5 (part 1): the moments of `K` over the bonds of `Q`

Proof of `lem:near-cancellation`, Step 5: "The moments of `K` vanish, so that the first inner sum is minus the sum
over the other `n ∈ ℤ⁴`, which have `|n|₁ ≥ 3R − 1`; hence it is at most `C(C_Φ/r)²Φ⁰e^{−δR}`, and the second is at
most `Cϑ(C_Φ/r)²Φ⁰`."

With `‖K(z)‖ ≤ Ae^{−δ|z|₁}` and `Σ_z z^αK(z) = 0` for `|α| < 4`, a finite set `S` outside of which `|n|₁ ≥ R'`
has `‖Σ_{n∈S} n^αK(n)‖ ≤ A·m_δ(α)·e^{−δR'/2}`, `m_δ(α) = Σ_z |z^α|e^{−δ|z|₁/2}` (`moment_tail`); a function `e`
with `‖e(n)‖ ≤ ϑAe^{−δ|n|₁}` has `‖Σ_{n∈S} n^αe(n)‖ ≤ ϑA·m_δ(α)` (`eps_moment`). For `x ∈ Q₂` the `n` with
`⟨x + n, x + n + e_ν⟩` a bond of `Q` lie in the box `[−⌈5R⌉, ⌈5R⌉]⁴` (`mem_box`), and the other `n` have
`|n|₁ ≥ 3R − 1 ≥ 2R` (`not_bond_far`, `R ≥ 1`).
* `momC`, `momC_nonneg`, `moment_tail`, `eps_moment`, `norm_ntr_mul_op`, `box`, `mem_box`, `not_bond_far`. -/

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `m_δ(α) = Σ_z |z^α|e^{−δ|z|₁/2}`. -/
def momC (δ : ℝ) (α : Fin 4 → ℕ) : ℝ := ∑' z : Z4, |mono α z| * Real.exp (-(δ / 2) * n1 z)

lemma momC_nonneg (δ : ℝ) (α : Fin 4 → ℕ) : 0 ≤ momC δ α := tsum_nonneg fun _ => by positivity

/-- **The tail of the moments.** -/
theorem moment_tail {δ A R' : ℝ} (hδ : 0 < δ) {K : Z4 → ℂ} (hK : ∀ z, ‖K z‖ ≤ A * Real.exp (-δ * n1 z))
    (hm : VanMom K 4) {α : Fin 4 → ℕ} (hα : ∑ i, α i < 4) (S : Finset Z4) (hS : ∀ n ∉ S, R' ≤ n1 n) :
    ‖∑ n ∈ S, mono α n • K n‖ ≤ A * momC δ α * Real.exp (-(δ / 2) * R') := by
  classical
  have hA : 0 ≤ A := Decay.nonneg (f := K) (δ := δ) hK
  have hs : Summable (fun z => mono α z • K z) := summable_mom (C := A) hK hδ α
  have h0 : ∑' z, mono α z • K z = 0 := hm α hα
  have hfin : Summable (fun z => if z ∈ S then mono α z • K z else 0) :=
    summable_of_ne_finset_zero (s := S) fun z hz => ite_eq_right hz
  have hind : ∑' z, (if z ∈ S then mono α z • K z else 0) = ∑ n ∈ S, mono α n • K n := by
    rw [tsum_eq_sum (s := S) fun z hz => ite_eq_right hz]
    exact Finset.sum_congr rfl fun z hz => ite_eq_left hz
  have hrest : Summable (fun z => if z ∈ S then 0 else mono α z • K z) := by
    refine (hs.sub hfin).congr fun z => ?_
    split_ifs <;> simp
  have hsplit : ∑' z, mono α z • K z =
      ∑ n ∈ S, mono α n • K n + ∑' z, (if z ∈ S then 0 else mono α z • K z) := by
    rw [← hind, ← hfin.tsum_add hrest]
    refine tsum_congr fun z => ?_
    split_ifs <;> simp
  have hneg : ∑ n ∈ S, mono α n • K n = -∑' z, (if z ∈ S then 0 else mono α z • K z) := by
    rw [h0] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit.symm
  rw [hneg, norm_neg]
  have hg : HasSum (fun z => A * Real.exp (-(δ / 2) * R') * (|mono α z| * Real.exp (-(δ / 2) * n1 z)))
      (A * Real.exp (-(δ / 2) * R') * momC δ α) :=
    ((summable_mono_exp α (half_pos hδ)).hasSum).mul_left _
  refine (tsum_of_norm_bounded hg fun z => ?_).trans_eq (by ring)
  split_ifs with hz
  · rw [norm_zero]; positivity
  · rw [norm_smul, Real.norm_eq_abs]
    have he : Real.exp (-δ * n1 z) ≤ Real.exp (-(δ / 2) * R') * Real.exp (-(δ / 2) * n1 z) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (hS z hz) (half_pos hδ).le
      linarith only [this]
    calc |mono α z| * ‖K z‖ ≤ |mono α z| * (A * Real.exp (-δ * n1 z)) :=
          mul_le_mul_of_nonneg_left (hK z) (abs_nonneg _)
      _ ≤ |mono α z| * (A * (Real.exp (-(δ / 2) * R') * Real.exp (-(δ / 2) * n1 z))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hA) (abs_nonneg _)
      _ = A * Real.exp (-(δ / 2) * R') * (|mono α z| * Real.exp (-(δ / 2) * n1 z)) := by ring

/-- **The moments of the errors.** -/
theorem eps_moment {δ A ϑ : ℝ} (hδ : 0 < δ) (hϑA : 0 ≤ ϑ * A) (S : Finset Z4) {e : Z4 → ℂ}
    (he : ∀ n ∈ S, ‖e n‖ ≤ ϑ * A * Real.exp (-δ * n1 n)) (α : Fin 4 → ℕ) :
    ‖∑ n ∈ S, mono α n • e n‖ ≤ ϑ * A * momC δ α := by
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ n ∈ S, ‖mono α n • e n‖ ≤ ϑ * A * (|mono α n| * Real.exp (-(δ / 2) * n1 n)) := fun n hn => by
    rw [norm_smul, Real.norm_eq_abs]
    have hx : Real.exp (-δ * n1 n) ≤ Real.exp (-(δ / 2) * n1 n) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_nonneg (half_pos hδ).le (n1_nonneg n)
      linarith only [this]
    calc |mono α n| * ‖e n‖ ≤ |mono α n| * (ϑ * A * Real.exp (-δ * n1 n)) :=
          mul_le_mul_of_nonneg_left (he n hn) (abs_nonneg _)
      _ ≤ |mono α n| * (ϑ * A * Real.exp (-(δ / 2) * n1 n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hϑA) (abs_nonneg _)
      _ = ϑ * A * (|mono α n| * Real.exp (-(δ / 2) * n1 n)) := by ring
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((summable_mono_exp α (half_pos hδ)).sum_le_tsum S fun _ _ => by positivity) hϑA

/-- `|tr(XY)| ≤ ‖X‖‖Y‖` for the normalised trace and the operator norm. -/
lemma norm_ntr_mul_op (X Y : Mat) : ‖ntr (X * Y)‖ ≤ ‖X‖ * ‖Y‖ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [ntr, CharP.cast_eq_zero, inv_zero, zero_mul, norm_zero]
    positivity
  · have : NeZero N := ⟨hN.ne'⟩
    exact (norm_ntr_le_opNorm _).trans (norm_mul_le _ _)

/-- The box `[−⌈5R⌉, ⌈5R⌉]⁴`. -/
def box (R : ℝ) : Finset Z4 := Fintype.piFinset fun _ => Finset.Icc (-⌈5 * R⌉) ⌈5 * R⌉

variable {q : P} {R : ℝ}

/-- **The bonds of `Q` seen from `x ∈ Q₂` lie in the box.** -/
theorem mem_box {x n : Z4} {ν : Fin 4} (hx : lpt x ∈ cube q R) (hn : InCube q (4 * R) (x + n, ν)) : n ∈ box R := by
  have h : ∀ k, |(n k : ℝ)| ≤ 5 * R := fun k => by
    have h1 := hx k
    have h2 := hn.1 k
    simp only [lpt_apply, Pi.add_apply, Int.cast_add] at h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1, h2]
  rw [box, Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  have hk := abs_le.mp ((h k).trans (Int.le_ceil (5 * R)))
  constructor
  · exact_mod_cast hk.1
  · exact_mod_cast hk.2

/-- **The other `n` are far**: `|n|₁ ≥ 2R` if `⟨x + n, x + n + e_ν⟩` is not a bond of `Q`. -/
theorem not_bond_far (hR : 1 ≤ R) {x n : Z4} {ν : Fin 4} (hx : lpt x ∈ cube q R)
    (hn : ¬ InCube q (4 * R) (x + n, ν)) : 2 * R ≤ n1 n := by
  have key : ∀ w : Z4, (∀ i, |(w i : ℝ)| ≤ 1) → lpt (x + n + w) ∉ cube q (4 * R) → 2 * R ≤ n1 n := by
    intro w hw h
    simp only [cube, Set.mem_ofPred_eq, not_forall, not_le] at h
    obtain ⟨i, hi⟩ := h
    have h1 := hx i
    have h2 := hw i
    simp only [lpt_apply, Pi.add_apply, Int.cast_add] at h1 hi
    have hni : |(n i : ℝ)| ≤ n1 n :=
      Finset.single_le_sum (f := fun j => |(n j : ℝ)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rw [abs_le] at h1 h2
    rcases lt_abs.mp hi with hi | hi
    · have : 2 * R ≤ (n i : ℝ) := by linarith only [hi, h1, h2, hR]
      exact this.trans ((le_abs_self _).trans hni)
    · have : 2 * R ≤ -(n i : ℝ) := by linarith only [hi, h1, h2, hR]
      exact this.trans ((neg_le_abs _).trans hni)
  have hev : ∀ i, |((ev ν) i : ℝ)| ≤ 1 := fun i => by
    rw [ev_apply]; split_ifs <;> simp
  by_cases h1 : lpt (x + n) ∈ cube q (4 * R)
  · exact key (ev ν) hev fun h2 => hn ⟨h1, h2⟩
  · exact key 0 (fun i => by simp) (by rwa [add_zero])

end RetainedNear
end CoreLean

end
