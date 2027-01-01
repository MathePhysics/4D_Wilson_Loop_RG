module

public import CoreLean.WilsonLoop.Core.TwoRunWalkProducts
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Preimage

/-!
# Neumann series and outer multipliers for two runs

## Main statements

* `HasFibreMajorant.sigma_mul_index` absorbs the number of positions of a defect into (W3).
* `hasSum_neumann_defect` inserts the defect at each position. `norm_neumann_defect_le`
  sums the bounds and `norm_parametrix_defect_le` includes the prefactor.
* `sum_norm_kernel_commutator_le` and `norm_kernel_commutator_le` bound the contribution
  of an outer multiplier to the product telescope.

## Implementation notes

The fibre estimate uses the walk numbers at each order, independently of the operator norm
estimates. In the latter, the two runs can act on different spaces. In a kernel row the input
sites and the output site lie in a common pseudometric space.

## References

Supplement `def:two-run-families`, `lem:two-run-calculus`(i),(ii), `prop:two-run-families`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Finset ContinuousLinearMap
open scoped NNReal

/-- In Supplement `lem:two-run-calculus`(ii) and `prop:two-run-families`, a product of
`m` factors contributes `m` defects. With the geometric gain at each order the numbers
`m b'` on the disjoint union satisfy (W3) with twice the constant. -/
theorem HasFibreMajorant.sigma_mul_index {κ : Type*} {T : ℕ → Type*} {key : ∀ m, T m → κ}
    {b : ∀ m, T m → ℝ} {B : ℝ} (hb : ∀ m, HasFibreMajorant (key m) (b m) (B * 2⁻¹ ^ m)) :
    HasFibreMajorant (fun t : Σ m, T m ↦ key t.1 t.2) (fun t ↦ t.1 * b t.1 t.2) (2 * B) := by
  have hB : 0 ≤ B := by simpa using (hb 0).bound_nonneg
  refine ⟨fun t ↦ mul_nonneg (Nat.cast_nonneg _) ((hb t.1).nonneg t.2),
    by positivity, fun k s hs ↦ ?_⟩
  have hsum : HasSum (fun m : ℕ ↦ m * (2 : ℝ)⁻¹ ^ m) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(2 : ℝ)⁻¹‖ < 1) using 1
    norm_num
  rw [← s.sigma_image_fst_preimage_mk, sum_sigma]
  refine le_trans (sum_le_sum fun m _ ↦ ?_)
    (sum_le_hasSum _ (fun i _ ↦ by positivity) (hsum.mul_right B))
  dsimp only
  rw [← mul_sum, mul_assoc, mul_comm _ B]
  exact mul_le_mul_of_nonneg_left ((hb m).sum_le k _ fun t ht ↦
    hs ⟨m, t⟩ (mem_preimage.mp ht)) (Nat.cast_nonneg _)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Neumann

variable {EA EB : Type*} [NormedAddCommGroup EA] [NormedSpace 𝕜 EA]
    [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    {A : EA →L[𝕜] EA} {B : EB →L[𝕜] EB} (P : EB →L[𝕜] EA) {q : ℝ}

/-- The telescope of Supplement `lem:two-run-calculus`(i) for a power of the gluing error.
The factors on the left of the defect act in run A and those on the right in run B. -/
theorem comp_pow_sub_pow_comp (A : EA →L[𝕜] EA) (B : EB →L[𝕜] EB) (m : ℕ) :
    P.comp (B ^ m) - (A ^ m).comp P =
      ∑ i ∈ range m, (A ^ i).comp ((P.comp B - A.comp P).comp (B ^ (m - 1 - i))) := by
  let F (i : ℕ) := (A ^ i).comp (P.comp (B ^ (m - i)))
  calc
    _ = F 0 - F m := by
      simp only [F, pow_zero, Nat.sub_zero, Nat.sub_self]
      rfl
    _ = ∑ i ∈ range m, (F i - F (i + 1)) := (sum_range_sub' F m).symm
    _ = _ := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      unfold F
      rw [show m - i = m - 1 - i + 1 by omega, show m - (i + 1) = m - 1 - i by omega,
        pow_succ' B, pow_succ A, sub_comp, comp_sub]
      rfl

/-- The power bound used in Supplement `lem:two-run-calculus`(ii), including the identity
on a trivial space. -/
private theorem norm_pow_le_of_opNorm_le (hA : ‖A‖ ≤ q) (m : ℕ) :
    ‖A ^ m‖ ≤ q ^ m := by
  rcases m with _ | m
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact (norm_pow_le' A m.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)

variable [CompleteSpace EA] [CompleteSpace EB]

/-- Supplement `lem:two-run-calculus`(ii). The constant terms cancel, leaving the defects
of the products of length `m + 1`, in order of increasing length. -/
theorem hasSum_neumann_defect (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) :
    HasSum (fun m : ℕ ↦ ∑ i ∈ range (m + 1),
      (A ^ i).comp ((P.comp B - A.comp P).comp (B ^ (m - i))))
      (P.comp (∑' m : ℕ, B ^ m) - (∑' m : ℕ, A ^ m).comp P) := by
  have h : HasSum (fun m : ℕ ↦ P.comp (B ^ m) - (A ^ m).comp P)
      (P.comp (∑' m : ℕ, B ^ m) - (∑' m : ℕ, A ^ m).comp P) :=
    ((compL 𝕜 EB EB EA P).hasSum (summable_geometric_of_norm_lt_one hB).hasSum).sub
      (((compL 𝕜 EB EA EA).flip P).hasSum (summable_geometric_of_norm_lt_one hA).hasSum)
  have htail := (hasSum_nat_add_iff' 1).mpr h
  rw [sum_range_one, comp_pow_sub_pow_comp P A B 0, sum_range_zero, sub_zero] at htail
  exact htail.congr_fun fun m ↦ (comp_pow_sub_pow_comp P A B (m + 1)).symm

/-- Operator norm version of Supplement `lem:two-run-calculus`(ii). The sum over defect
positions costs the square of the geometric sum. -/
theorem norm_neumann_defect_le (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q) (hq : q < 1) :
    ‖P.comp (∑' m : ℕ, B ^ m) - (∑' m : ℕ, A ^ m).comp P‖ ≤
      ‖P.comp B - A.comp P‖ / (1 - q) ^ 2 := by
  have hq₀ := (norm_nonneg A).trans hA
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq₀]
  let D := P.comp B - A.comp P
  have hsum : HasSum (fun m : ℕ ↦ (m + 1 : ℝ) * q ^ m * ‖D‖) (‖D‖ / (1 - q) ^ 2) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, one_mul] using
      (hasSum_choose_mul_geometric_of_norm_lt_one 1 hq').mul_right ‖D‖
  refine (hasSum_neumann_defect P (hA.trans_lt hq) (hB.trans_lt hq)).norm_le_of_bounded
    hsum fun m ↦ ?_
  have hcount : (m + 1 : ℝ) * q ^ m * ‖D‖ = ∑ _i ∈ range (m + 1), q ^ m * ‖D‖ := by
    rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, mul_assoc]
  rw [hcount]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  calc
    _ ≤ ‖A ^ i‖ * (‖D‖ * ‖B ^ (m - i)‖) :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ q ^ i * (‖D‖ * q ^ (m - i)) := by
      gcongr
      · exact norm_pow_le_of_opNorm_le hA _
      · exact norm_pow_le_of_opNorm_le hB _
    _ = _ := by
      have him : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [mul_comm ‖D‖, ← mul_assoc, ← pow_add, Nat.add_sub_of_le him]

/-- Supplement `lem:two-run-calculus`(ii) for the parametrix times the Neumann series.
Compare the parametrices `U`, `V` by `P` on their sources and `Q` on their outputs. -/
theorem norm_parametrix_defect_le {FA FB : Type*} [NormedAddCommGroup FA] [NormedSpace 𝕜 FA]
    [NormedAddCommGroup FB] [NormedSpace 𝕜 FB] (Q : FB →L[𝕜] FA)
    (U : EA →L[𝕜] FA) (V : EB →L[𝕜] FB) (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q) (hq : q < 1) :
    ‖Q.comp (V.comp (∑' m : ℕ, B ^ m)) - (U.comp (∑' m : ℕ, A ^ m)).comp P‖ ≤
      ‖Q.comp V - U.comp P‖ / (1 - q) + ‖U‖ * (‖P.comp B - A.comp P‖ / (1 - q) ^ 2) := by
  have hsum : ‖∑' m : ℕ, B ^ m‖ ≤ (1 - q)⁻¹ :=
    tsum_of_norm_bounded (hasSum_geometric_of_lt_one ((norm_nonneg B).trans hB) hq)
      (norm_pow_le_of_opNorm_le hB)
  rw [comp_sub_comp_eq_add Q P P, div_eq_mul_inv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
  · exact (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_neumann_defect_le P hA hB hq) (norm_nonneg _))

end Neumann

section Multipliers

variable {X ι E F : Type*} [PseudoMetricSpace X] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {x : X} {y : ι → X} {k : ι → E →L[𝕜] F} {χ : X → 𝕜} {L : ℝ≥0} {r C : ℝ}

/-- Absolute row sum of the commutator in Supplement `lem:two-run-calculus`(i).
The row at `x` reads inputs at `y i` within range `r`. Take `r = 3 a₀` for the transpose
lift and `L = (M_w a_j)⁻¹` for either outer multiplier. -/
theorem sum_norm_kernel_commutator_le (hχ : LipschitzWith L χ) (hr : 0 ≤ r)
    (hk : ∀ i, r < dist x (y i) → k i = 0) (hC : ∑ i, ‖k i‖ ≤ C) :
    ∑ i, ‖(χ (y i) - χ x) • k i‖ ≤ C * L * r := by
  rw [mul_assoc, mul_comm C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hC (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rcases le_or_gt (dist x (y i)) r with hi | hi
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← dist_eq_norm, dist_comm]
    exact (hχ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hi L.coe_nonneg)
  · simp [hk i hi]

/-- The outer multiplier contribution in Supplement `lem:two-run-calculus`(i) applied
to a source `f`, with its supremum norm over the input sites. -/
theorem norm_kernel_commutator_le (hχ : LipschitzWith L χ) (hr : 0 ≤ r)
    (hk : ∀ i, r < dist x (y i) → k i = 0) (hC : ∑ i, ‖k i‖ ≤ C) (f : ι → E) :
    ‖(∑ i, k i (χ (y i) • f i)) - χ x • ∑ i, k i (f i)‖ ≤ C * L * r * ‖f‖ := by
  have h := sum_norm_kernel_commutator_le hχ hr hk hC
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg f))
  rw [smul_sum, ← sum_sub_distrib, sum_mul]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  rw [map_smul, ← sub_smul]
  exact (le_opNorm ((χ (y i) - χ x) • k i) (f i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm f i) (norm_nonneg _))

end Multipliers

end CoreLean.WilsonLoop
