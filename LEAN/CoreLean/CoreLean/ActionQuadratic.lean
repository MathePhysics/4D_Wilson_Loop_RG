module

public import CoreLean.ActionPhi
public import CoreLean.RetainedUnitCurrent

@[expose] public section

/-! # Quadratic forms along curves

The two quadratic forms of the proof of `lem:action-coefficient`(i), `⟨∂X, ∂X⟩` (`curvEnergy`) and
`Π^a(B, B)` (`actForm` on the diagonal), are homogeneous of degree two and satisfy
`|Q(u) - Q(v)| ⩽ M|u - v|(|u| + |v|)` (`curvEnergy_smul`, `curvEnergy_sub_le`, `actForm_smul`, `actForm_sub_le`).
For such a form and a curve `y(t) = tw + o(t)`, `Q(y(t)) = t²Q(w) + o(t²)` (`quad_along`).
* `quad_along`, `D1_oneC`, `norm_D1_oneC_le`, `curvEnergy_smul`, `curvEnergy_sub_le`, `actForm_smul`,
  `actForm_sub_le`. -/

open Set Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **A quadratic form along a curve `y(t) = tw + o(t)`.** -/
theorem quad_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Qf : E → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hQs : ∀ (c : ℂ) (u : E), Qf (c • u) = c ^ 2 * Qf u)
    (hQd : ∀ u v : E, ‖Qf u - Qf v‖ ≤ M * ‖u - v‖ * (‖u‖ + ‖v‖))
    {y : ℝ → E} {w : E} (hy : (fun t => y t - (t : ℂ) • w) =o[𝓝 0] (fun t => t)) :
    (fun t : ℝ => Qf (y t) - (t : ℂ) ^ 2 * Qf w) =o[𝓝 0] (fun t => t ^ 2) := by
  refine IsLittleO.of_bound fun ε hε => ?_
  have hK : 0 < M * (1 + 2 * ‖w‖) + 1 := by positivity
  have h1 := hy.def (lt_min one_pos (div_pos hε hK))
  filter_upwards [h1] with t ht
  rw [Real.norm_eq_abs] at ht
  rw [← hQs, Real.norm_eq_abs, abs_pow, sq_abs]
  have htw : ‖(t : ℂ) • w‖ = |t| * ‖w‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hr1 : ‖y t - (t : ℂ) • w‖ ≤ |t| := ht.trans (mul_le_of_le_one_left (abs_nonneg t) (min_le_left _ _))
  have hr2 : ‖y t - (t : ℂ) • w‖ ≤ ε / (M * (1 + 2 * ‖w‖) + 1) * |t| :=
    ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg t))
  have hy' : ‖y t‖ ≤ |t| + |t| * ‖w‖ := by
    calc ‖y t‖ = ‖(y t - (t : ℂ) • w) + (t : ℂ) • w‖ := by rw [sub_add_cancel]
      _ ≤ ‖y t - (t : ℂ) • w‖ + ‖(t : ℂ) • w‖ := norm_add_le _ _
      _ ≤ |t| + |t| * ‖w‖ := by rw [htw]; linarith only [hr1]
  have hsum : ‖y t‖ + ‖(t : ℂ) • w‖ ≤ |t| * (1 + 2 * ‖w‖) := by
    rw [htw]; linarith only [hy']
  calc ‖Qf (y t) - Qf ((t : ℂ) • w)‖ ≤ M * ‖y t - (t : ℂ) • w‖ * (‖y t‖ + ‖(t : ℂ) • w‖) := hQd _ _
    _ ≤ M * (ε / (M * (1 + 2 * ‖w‖) + 1) * |t|) * (|t| * (1 + 2 * ‖w‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr2 hM) hsum (by positivity) (by positivity)
    _ = ε * t ^ 2 * (M * (1 + 2 * ‖w‖) / (M * (1 + 2 * ‖w‖) + 1)) := by
        rw [← sq_abs t]; field_simp
    _ ≤ ε * t ^ 2 := by
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [div_le_one hK]; linarith only

section Curv

variable {n : ℕ} [NeZero n] (a : ℂ)

omit [NeZero N] [NeZero n] in
lemma D1_oneC (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a oneC A μ ν x = a⁻¹ • (A ν (x + unit n μ) - A ν x) - a⁻¹ • (A μ (x + unit n ν) - A μ x) := by
  simp [D1, Dfw, oneC, Ad]

omit [NeZero N] in
lemma norm_D1_oneC_le (ha : a ≠ 0) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    ‖D1 a oneC A μ ν x‖ ≤ 4 * ‖A‖ / ‖a‖ := by
  have hcomp : ∀ μ x, ‖A μ x‖ ≤ ‖A‖ := fun μ x => (norm_le_pi_norm (A μ) x).trans (norm_le_pi_norm A μ)
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hf : ∀ (κ l : Fin 4) (y : Site n), ‖a⁻¹ • (A l (y + unit n κ) - A l y)‖ ≤ 2 * ‖A‖ / ‖a‖ := fun κ l y => by
    have h2 : ‖A l (y + unit n κ) - A l y‖ ≤ 2 * ‖A‖ :=
      (norm_sub_le _ _).trans (by linarith [hcomp l (y + unit n κ), hcomp l y])
    rw [norm_smul, norm_inv, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h2 ha0.le
  rw [D1_oneC]
  calc _ ≤ ‖a⁻¹ • (A ν (x + unit n μ) - A ν x)‖ + ‖a⁻¹ • (A μ (x + unit n ν) - A μ x)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖A‖ / ‖a‖ + 2 * ‖A‖ / ‖a‖ := add_le_add (hf _ _ _) (hf _ _ _)
    _ = 4 * ‖A‖ / ‖a‖ := by ring

omit [NeZero N] [NeZero n] in
lemma D1_oneC_smul (c : ℂ) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a oneC (c • A) μ ν x = c • D1 a oneC A μ ν x := by
  simp only [D1_oneC, Pi.smul_apply, ← smul_sub, smul_comm a⁻¹ c]

omit [NeZero N] [NeZero n] in
lemma D1_oneC_sub (A A' : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a oneC (A - A') μ ν x = D1 a oneC A μ ν x - D1 a oneC A' μ ν x := by
  simp only [D1_oneC, Pi.sub_apply, ← smul_sub]
  congr 1
  abel

omit [NeZero N] in
/-- `⟨∂(cX), ∂(cX)⟩ = c²⟨∂X, ∂X⟩`. -/
lemma curvEnergy_smul (c : ℂ) (A : Form1 N n) : curvEnergy a (c • A) = c ^ 2 * curvEnergy a A := by
  unfold curvEnergy
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · rw [D1_oneC_smul, smul_pow, ntr, ntr, Matrix.trace_smul, smul_eq_mul]
    ring
  · rw [mul_zero]

/-- **`|⟨∂u, ∂u⟩ - ⟨∂v, ∂v⟩| ⩽ M|u - v|(|u| + |v|)`.** -/
lemma curvEnergy_sub_le (ha : a ≠ 0) (u v : Form1 N n) :
    ‖curvEnergy a u - curvEnergy a v‖ ≤
      (Fintype.card (Site n) * 16 : ℝ) * (16 * ‖a‖ ^ 2) * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hterm : ∀ μ ν x, ‖a ^ 4 * ntr (D1 a oneC u μ ν x ^ 2) - a ^ 4 * ntr (D1 a oneC v μ ν x ^ 2)‖ ≤
      16 * ‖a‖ ^ 2 * ‖u - v‖ * (‖u‖ + ‖v‖) := fun μ ν x => by
    have e : a ^ 4 * ntr (D1 a oneC u μ ν x ^ 2) - a ^ 4 * ntr (D1 a oneC v μ ν x ^ 2) =
        a ^ 4 * (ntr (D1 a oneC (u - v) μ ν x * D1 a oneC u μ ν x) +
          ntr (D1 a oneC v μ ν x * D1 a oneC (u - v) μ ν x)) := by
      have h3 : (D1 a oneC u μ ν x - D1 a oneC v μ ν x) * D1 a oneC u μ ν x +
          D1 a oneC v μ ν x * (D1 a oneC u μ ν x - D1 a oneC v μ ν x) =
          D1 a oneC u μ ν x ^ 2 - D1 a oneC v μ ν x ^ 2 := by noncomm_ring
      rw [D1_oneC_sub, ← ntr_add', h3, ← ntrL_apply, ← ntrL_apply, ← ntrL_apply, map_sub, mul_sub]
    rw [e, norm_mul, norm_pow]
    have hd := norm_D1_oneC_le a ha (u - v) μ ν x
    have hu := norm_D1_oneC_le a ha u μ ν x
    have hv := norm_D1_oneC_le a ha v μ ν x
    have h1 : ‖ntr (D1 a oneC (u - v) μ ν x * D1 a oneC u μ ν x) + ntr (D1 a oneC v μ ν x * D1 a oneC (u - v) μ ν x)‖ ≤
        4 * ‖u - v‖ / ‖a‖ * (4 * ‖u‖ / ‖a‖ + 4 * ‖v‖ / ‖a‖) := by
      refine (norm_add_le _ _).trans ?_
      have k1 := (RetainedUnit.norm_ntr_le_mul _ _).trans
        (mul_le_mul hd hu (norm_nonneg _) (by positivity))
      have k2 := (RetainedUnit.norm_ntr_le_mul _ _).trans
        (mul_le_mul hv hd (norm_nonneg _) (by positivity))
      calc _ ≤ 4 * ‖u - v‖ / ‖a‖ * (4 * ‖u‖ / ‖a‖) + 4 * ‖v‖ / ‖a‖ * (4 * ‖u - v‖ / ‖a‖) := add_le_add k1 k2
        _ = _ := by ring
    calc ‖a‖ ^ 4 * ‖_‖ ≤ ‖a‖ ^ 4 * (4 * ‖u - v‖ / ‖a‖ * (4 * ‖u‖ / ‖a‖ + 4 * ‖v‖ / ‖a‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 * ‖a‖ ^ 2 * ‖u - v‖ * (‖u‖ + ‖v‖) := by field_simp; ring
  unfold curvEnergy
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ x : Site n, ‖∑ μ : Fin 4, ∑ ν : Fin 4,
        ((if μ < ν then a ^ 4 * ntr (D1 a oneC u μ ν x ^ 2) else 0) -
          (if μ < ν then a ^ 4 * ntr (D1 a oneC v μ ν x ^ 2) else 0))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        simp only [← Finset.sum_sub_distrib]
    _ ≤ ∑ _x : Site n, ∑ _μ : Fin 4, ∑ _ν : Fin 4, 16 * ‖a‖ ^ 2 * ‖u - v‖ * (‖u‖ + ‖v‖) := by
        refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => ?_))
        split_ifs
        · exact hterm μ ν x
        · rw [sub_zero, norm_zero]; positivity
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end Curv

section Form

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

lemma vec2_smul {E : Type*} [AddCommMonoid E] [Module ℂ E] (c : ℂ) (u : E) :
    (![c • u, c • u] : Fin 2 → E) = fun i => c • (![u, u] : Fin 2 → E) i := by
  funext i; fin_cases i <;> rfl

lemma norm_vec2 {E : Type*} [SeminormedAddCommGroup E] (u : E) : ‖(![u, u] : Fin 2 → E)‖ = ‖u‖ := by
  have e : (![u, u] : Fin 2 → E) = fun _ => u := by funext i; fin_cases i <;> rfl
  rw [e, pi_norm_const]

/-- `Π^a(cB, cB) = c²Π^a(B, B)`. -/
lemma actForm_smul (c : ZoneChart S Q univ j hj) (z : ℂ) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    actForm S Q hj c (z • B) (z • B) = z ^ 2 * actForm S Q hj c B B := by
  unfold actForm
  rw [vec2_smul, ContinuousMultilinearMap.map_smul_univ, Fin.prod_univ_two, smul_eq_mul, sq]

/-- **`|Π^a(u, u) - Π^a(v, v)| ⩽ M|u - v|(|u| + |v|)`.** -/
lemma actForm_sub_le (c : ZoneChart S Q univ j hj) (u v : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    ‖actForm S Q hj c u u - actForm S Q hj c v v‖ ≤
      2 * ‖iteratedFDeriv ℂ 2 (actPhi S Q hj c) 0‖ * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  unfold actForm
  have h := (iteratedFDeriv ℂ 2 (actPhi S Q hj c) 0).norm_image_sub_le ![u, u] ![v, v]
  have hd : (![u, u] : Fin 2 → _) - ![v, v] = ![u - v, u - v] := by funext i; fin_cases i <;> rfl
  rw [hd, norm_vec2, norm_vec2, norm_vec2, Fintype.card_fin] at h
  refine h.trans ?_
  have hmax : max ‖u‖ ‖v‖ ≤ ‖u‖ + ‖v‖ := max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  calc ‖iteratedFDeriv ℂ 2 (actPhi S Q hj c) 0‖ * 2 * max ‖u‖ ‖v‖ * ‖u - v‖ ≤
      ‖iteratedFDeriv ℂ 2 (actPhi S Q hj c) 0‖ * 2 * (‖u‖ + ‖v‖) * ‖u - v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by positivity)) (norm_nonneg _)
    _ = _ := by ring

end Form

end RetainedSmallField
end CoreLean

end
