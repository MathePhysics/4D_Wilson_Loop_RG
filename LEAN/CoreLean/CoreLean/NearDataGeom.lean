module

public import CoreLean.CubeLayer
public import CoreLean.NearGeom

@[expose] public section

/-! # `lem:near-data-differences`: the points of the straight paths lie in `□^{∼4}`

Proof of `lem:near-data-differences`: the bounds `eq:near-field` of `𝐀` hold on the bonds of `□₀` and those of
`eq:cube-gauge` of `𝔥` on `□^{∼4}`; the straight paths from the bonds `𝖡_c` to their translates by `e, e'` (of length at
most `2a_j`), the plaquettes along them and the boxes of the pairs `(x, x + e)` must lie there.

* `pairBox_dist`: a point of the box of a pair `(x, x')` with offsets in `{0, 1, 2}⁴` is within `a₀(d_∞(x, x') + 2)`
  of `x`; `squareOffsets_bound`: the offsets of a square are in `{0, 1, 2}⁴`;
* `dist_ef_add_nsmul`, `d1_add_nsmul_unit_le`, `dinf_add_nsmul_unit_le`: a straight path of `m` steps has the length
  `ma₀` and its ends the distances `|·|₁, d_∞ ⩽ m`;
* `near_ball_cube4`: if the point `p` is within `Ma_n − r` of a point of `□^{∼3}`, the ball of the radius `r` about `p`
  lies in `□^{∼4}` (`mem_tilde_of_near`), hence in `□₀` (`cube4_deep`).
* `pairBox_dist`, `squareOffsets_bound`, `dist_ef_add_nsmul`, `d1_add_nsmul_unit_le`, `dinf_add_nsmul_unit_le`,
  `near_ball_cube4`, `cube4_sub_cube0`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- **The box of a pair lies in the ball of the radius `a₀(d_∞(x, x') + 2)` about `x`** (offsets in `{0, 1, 2}⁴`). -/
theorem pairBox_dist (S : SeqDom) {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (hO01 : ∀ o ∈ O, ∀ ν, 0 ≤ o ν ∧ o ν ≤ 2)
    (x x' : Site (SequenceAverages.N0 S)) :
    ∀ z ∈ pairBox S O hO x x', dist (S.ef x) z ≤ a0 S * ((Blocks.dinf x x' : ℝ) + 2) := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := hz
  have ha := a0_pos S
  have hinf : ∀ ν, 0 ≤ O.inf' hO (fun o => o ν) := fun ν => Finset.le_inf' hO _ fun o ho => (hO01 o ho ν).1
  have hsup : ∀ ν, O.sup' hO (fun o => o ν) ≤ 2 := fun ν => Finset.sup'_le hO _ fun o ho => (hO01 o ho ν).2
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
  -- `|d_ν| ⩽ d_∞(x, x')`
  have hd : |((x' ν - x ν).valMinAbs : ℝ)| ≤ Blocks.dinf x x' := by
    have h1 : ((x' ν - x ν).valMinAbs).natAbs = ((x ν - x' ν).valMinAbs).natAbs := by
      rw [show x ν - x' ν = -(x' ν - x ν) by ring]
      exact (ZMod.natAbs_valMinAbs_neg _).symm
    have h2 := Blocks.cd_le_dinf x x' ν
    unfold Blocks.cd at h2
    rw [← h1] at h2
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast h2
  obtain ⟨hlo, hhi⟩ := ht ν
  have hlo' : a0 S * (((x ν).val : ℝ) - Blocks.dinf x x') ≤ t ν := by
    refine le_trans ?_ hlo
    apply mul_le_mul_of_nonneg_left _ ha.le
    have : ((min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) : ℤ) : ℝ) ≥ -(Blocks.dinf x x' : ℝ) := by
      push_cast
      have := hinf ν
      have hm : (min 0 ((x' ν - x ν).valMinAbs : ℝ)) ≥ -|((x' ν - x ν).valMinAbs : ℝ)| :=
        le_min (neg_nonpos.2 (abs_nonneg _)) (neg_abs_le _)
      have : (0 : ℝ) ≤ (O.inf' hO (fun o => o ν) : ℤ) := by exact_mod_cast this
      linarith only [hm, hd, this]
    linarith only [this]
  have hhi' : t ν ≤ a0 S * (((x ν).val : ℝ) + Blocks.dinf x x' + 2) := by
    refine hhi.trans ?_
    apply mul_le_mul_of_nonneg_left _ ha.le
    have : ((max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν) : ℤ) : ℝ) ≤ (Blocks.dinf x x' : ℝ) + 2 := by
      push_cast
      have := hsup ν
      have hm : (max 0 ((x' ν - x ν).valMinAbs : ℝ)) ≤ |((x' ν - x ν).valMinAbs : ℝ)| :=
        max_le (abs_nonneg _) (le_abs_self _)
      have : ((O.sup' hO (fun o => o ν) : ℤ) : ℝ) ≤ 2 := by exact_mod_cast this
      linarith only [hm, hd, this]
    linarith only [this]
  have e : (S.ef x - fun ν => ((t ν : ℝ) : AddCircle (ellT S.L S.mT))) ν =
      ((((x ν).val : ℝ) * eta S.L S.k - t ν : ℝ) : AddCircle (ellT S.L S.mT)) := by
    show ((((x ν).val : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) - ((t ν : ℝ) : AddCircle _) = _
    rw [← AddCircle.coe_sub]
  rw [e]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [Real.norm_eq_abs, abs_le]
  have ha0 : a0 S = eta S.L S.k := rfl
  rw [← ha0]
  constructor <;> nlinarith only [hlo', hhi', ha]

omit [NeZero N] in
/-- `□^{∼4} ⊂ □₀`. -/
theorem cube4_sub_cube0 (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    cube4 S n k ⊆ cube0 S n k := fun x hx => by
  by_contra h
  have := cube4_deep S hn k hx h
  rw [dist_self] at this
  exact absurd this (not_lt.2 (stepSide_pos S n).le)

omit [NeZero N] in
/-- **A ball about a point near `□^{∼3}` lies in `□^{∼4}`.** -/
theorem near_ball_cube4 (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    {p z : Tor (ellT S.L S.mT)} (hz : z ∈ cube3 S n k) {r : ℝ} (hd : dist p z + r < gridSide S (S.L ^ S.mM) n) :
    ∀ w, dist w p ≤ r → w ∈ cube4 S n k := fun w hw => by
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hpE := WalkFamilies.ellT_eq_grid S (by omega : n ≤ S.k)
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have h2 : dist w z < gridSide S (S.L ^ S.mM) n :=
    lt_of_le_of_lt (dist_triangle w p z) (by linarith only [hw, hd])
  have h3 := mem_tilde_of_near S hs hM0 hpE (cube3_isCubeUnion S n k) hz h2
  have e4 : cube4 S n k = tilde S (gridSide S (S.L ^ S.mM) n) (cube3 S n k) :=
    Function.iterate_succ_apply' _ _ _
  rw [e4]
  exact h3

omit [NeZero N] in
theorem squareOffsets_bound (μ ν : Fin 4) : ∀ o ∈ squareOffsets μ ν, ∀ σ, 0 ≤ o σ ∧ o σ ≤ 2 := by
  intro o ho σ
  simp only [squareOffsets, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · simp
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> norm_num

omit [NeZero N] in
/-- A straight path of `i` steps has the length at most `ia₀`. -/
theorem dist_ef_add_nsmul (S : SeqDom) (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    ∀ i : ℕ, dist (S.ef (x + i • unit _ μ)) (S.ef x) ≤ i * a0 S
  | 0 => by simp
  | i + 1 => by
    have h1 := WalkFamilies.dist_ef_add_unit (S := S) (x + i • unit _ μ) μ
    have h2 := dist_ef_add_nsmul S x μ i
    have e : x + (i + 1) • unit _ μ = x + i • unit _ μ + unit _ μ := by rw [add_smul, one_smul, add_assoc]
    rw [e]
    push_cast
    linarith only [dist_triangle (S.ef (x + i • unit _ μ + unit _ μ)) (S.ef (x + i • unit _ μ)) (S.ef x), h1, h2]

omit [NeZero N] in
theorem cd_nsmul_unit_le {M : ℕ} [NeZero M] (m : ℕ) (μ ν : Fin 4) :
    Blocks.cd (-(m • unit M μ) ν) ≤ m := by
  unfold Blocks.cd
  rw [ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natAbs_eq_min]
  refine (min_le_left _ _).trans ?_
  by_cases h : ν = μ
  · subst h
    simp only [Pi.smul_apply, unit, Pi.single_eq_same, nsmul_eq_mul, mul_one]
    rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  · simp [Pi.smul_apply, unit, Pi.single_eq_of_ne h]

omit [NeZero N] in
theorem dinf_add_nsmul_unit_le {M : ℕ} [NeZero M] (y : Site M) (m : ℕ) (μ : Fin 4) :
    Blocks.dinf y (y + m • unit M μ) ≤ m := by
  unfold Blocks.dinf
  refine Finset.sup_le fun ν _ => ?_
  rw [Pi.add_apply, sub_add_cancel_left]
  exact cd_nsmul_unit_le m μ ν

omit [NeZero N] in
theorem d1_add_nsmul_unit_le {M : ℕ} [NeZero M] (y : Site M) (m : ℕ) (μ : Fin 4) :
    Blocks.d1 y (y + m • unit M μ) ≤ m := by
  unfold Blocks.d1
  simp only [Pi.add_apply, sub_add_cancel_left]
  rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [unit, Pi.single_eq_of_ne hν, Blocks.cd])
    (fun h => absurd (Finset.mem_univ μ) h)]
  exact cd_nsmul_unit_le m μ μ

end RetainedSmallField
end CoreLean

end
