module

public import CoreLean.CubeField4
public import CoreLean.ScalePartitionIV
public import CoreLean.NearGraph

@[expose] public section

/-! # `lem:cube-field`: the outer cutoff `ζ̃_□`

BALABAN_CORE.tex (`959793639893`), `lem:cube-field`: "`ζ̃_□(x) ≔ Π_μζ₀(max{0, |x_μ − y_{□,μ}|/(Ma_n) − 4})`
(`eq:outer-cutoff`)", and its proof, "The two functions": "the function `s ↦ ζ₀(max{0, |s| − 4})` being smooth because
`ζ₀ = 1` near `0`".

On the line, `ζ₀(max{0, |u| − 4}) = Σ_{|m| ⩽ 4}ζ₀(u − m)` (`zeta0_window`), by `Σ_mζ₀(· − m) = 1`, the support of
`ζ₀`, and its evenness (`zeta0_neg`, from `σ(−t) = 1 − σ(t)`). On the circle of the length `qs`, `q ⩾ 12`, the factor
`ζ₀(max{0, |rep(t − c_k)|/s − 4})` is therefore the sum of the factors `ψ_j` of the nine cubes `j = k + m`, `|m| ⩽ 4`
(`window_circle`), and `ζ̃_□` (`outerZeta`) is the function `F_w` of `FwP` with the weight of the `9⁴` neighbouring cubes
(`outerZeta_eq`). Smoothness is replaced by this representation, which gives the difference bounds of `F_w`.
* `smoothTransition_one_sub`, `stepSigma_neg`, `zeta0_neg`, `zeta0_window`, `nbIdx`, `window_circle`, `outerZeta`,
  `outerZeta_eq`. -/

open Set
open scoped BigOperators

noncomputable section

namespace CoreLean
namespace StepCubes

theorem smoothTransition_one_sub (x : ℝ) : Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h1 := Real.smoothTransition.pos_denom x
  unfold Real.smoothTransition
  rw [sub_sub_cancel]
  have h2 : expNegInvGlue (1 - x) + expNegInvGlue x ≠ 0 := by rw [add_comm]; exact h1.ne'
  field_simp
  ring

theorem stepSigma_neg (t : ℝ) : stepSigma (-t) = 1 - stepSigma t := by
  unfold stepSigma
  rw [← smoothTransition_one_sub]
  congr 1; ring

/-- **`ζ₀` is even.** -/
theorem zeta0_neg (s : ℝ) : zeta0 (-s) = zeta0 s := by
  unfold zeta0
  have e1 : -s + 1 / 2 = -(s - 1 / 2) := by ring
  have e2 : -s - 1 / 2 = -(s + 1 / 2) := by ring
  rw [e1, e2, stepSigma_neg, stepSigma_neg]
  ring

/-- **`ζ₀(max{0, |u| − 4}) = Σ_{|m| ⩽ 4}ζ₀(u − m)`.** -/
theorem zeta0_window (u : ℝ) : ∑ m ∈ Finset.Icc (-4 : ℤ) 4, zeta0 (u - m) = zeta0 (max 0 (|u| - 4)) := by
  by_cases ha : |u| ≤ 4 + 1 / 3
  · have hR : zeta0 (max 0 (|u| - 4)) = 1 := by
      refine zeta0_eq_one ?_
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (by linarith only [ha])
    rw [hR]
    have hs := zeta0_hasSum u
    have hf : HasSum (fun m : ℤ => zeta0 (u - m)) (∑ m ∈ Finset.Icc (-4 : ℤ) 4, zeta0 (u - m)) := by
      refine hasSum_sum_of_ne_finset_zero fun m hm => zeta0_eq_zero ?_
      rw [Finset.mem_Icc, not_and_or] at hm
      have h5 : (5 : ℝ) ≤ |(m : ℝ)| := by
        rcases hm with hm | hm
        · push Not at hm
          have : m ≤ -5 := by omega
          have : (m : ℝ) ≤ -5 := by exact_mod_cast this
          rw [abs_of_neg (by linarith)]; linarith
        · push Not at hm
          have : 5 ≤ m := by omega
          have : (5 : ℝ) ≤ m := by exact_mod_cast this
          rw [abs_of_pos (by linarith)]; linarith
      have := abs_sub_abs_le_abs_sub (m : ℝ) u
      rw [abs_sub_comm] at this
      linarith only [this, h5, ha]
    exact hf.unique hs
  · push Not at ha
    rcases le_or_gt 0 u with hu | hu
    · -- `u > 4 + 1/3`: only `m = 4`
      rw [abs_of_nonneg hu] at ha ⊢
      rw [max_eq_right (by linarith only [ha])]
      rw [Finset.sum_eq_single (4 : ℤ)]
      · push_cast; rfl
      · intro m hm hm4
        rw [Finset.mem_Icc] at hm
        have : m ≤ 3 := by omega
        have : (m : ℝ) ≤ 3 := by exact_mod_cast this
        refine zeta0_eq_zero ?_
        rw [abs_of_pos (by linarith)]; linarith
      · intro h; exact absurd (Finset.mem_Icc.2 ⟨by norm_num, le_rfl⟩) h
    · -- `u < −(4 + 1/3)`: only `m = −4`
      rw [abs_of_neg hu] at ha ⊢
      rw [max_eq_right (by linarith only [ha])]
      rw [Finset.sum_eq_single (-4 : ℤ)]
      · have e : -u - 4 = -(u - ((-4 : ℤ) : ℝ)) := by push_cast; ring
        rw [e, zeta0_neg]
      · intro m hm hm4
        rw [Finset.mem_Icc] at hm
        have : -3 ≤ m := by omega
        have : (-3 : ℝ) ≤ m := by exact_mod_cast this
        refine zeta0_eq_zero ?_
        rw [abs_of_neg (by linarith)]; linarith
      · intro h; exact absurd (Finset.mem_Icc.2 ⟨le_rfl, by norm_num⟩) h

/-- The cube `k + m` of the circle of `q` cubes. -/
def nbIdx (q : ℕ) (hq : 0 < q) (k : Fin q) (m : ℤ) : Fin q :=
  ⟨(((k : ℕ) : ℤ) + m) % q |>.toNat, by
    have h1 := Int.emod_nonneg (((k : ℕ) : ℤ) + m) (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (((k : ℕ) : ℤ) + m) (by exact_mod_cast hq : (0 : ℤ) < q)
    omega⟩

theorem nbIdx_val (q : ℕ) (hq : 0 < q) (k : Fin q) (m : ℤ) :
    (((nbIdx q hq k m : ℕ)) : ℤ) = ((k : ℕ) : ℤ) + m - q * ((((k : ℕ) : ℤ) + m) / q) := by
  have h1 := Int.emod_nonneg (((k : ℕ) : ℤ) + m) (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
  simp only [nbIdx]
  rw [Int.toNat_of_nonneg h1, Int.emod_def]

theorem nbIdx_injOn (q : ℕ) (hq : 9 ≤ q) (k : Fin q) :
    Set.InjOn (nbIdx q (by omega) k) (Finset.Icc (-4 : ℤ) 4 : Set ℤ) := fun m hm m' hm' h => by
  have e := congrArg (fun j : Fin q => ((j : ℕ) : ℤ)) h
  simp only [nbIdx_val] at e
  have hd : (q : ℤ) ∣ m - m' := ⟨(((k : ℕ) : ℤ) + m) / q - (((k : ℕ) : ℤ) + m') / q, by linarith only [e]⟩
  rw [Finset.coe_Icc, Set.mem_Icc] at hm hm'
  have hlt : |m - m'| < q := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd hlt
  omega

variable {q : ℕ} {s : ℝ}

/-- **The window on the circle**: for `q ⩾ 12`, `Σ_{|m| ⩽ 4}ψ_{k+m}(t) = ζ₀(max{0, |rep(t − c_k)|/s − 4})`. -/
theorem window_circle (hq : 12 ≤ q) (hs : 0 < s) [Fact (0 < (q : ℝ) * s)] (t : AddCircle ((q : ℝ) * s))
    (k : Fin q) :
    ∑ m ∈ Finset.Icc (-4 : ℤ) 4, psiF ((q : ℝ) * s) s (nbIdx q (by omega) k m) t =
      zeta0 (max 0 (|rep ((q : ℝ) * s) (t - ((s * (((k : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)))| / s - 4)) := by
  set r := rep ((q : ℝ) * s) (t - ((s * (((k : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s))) with hr
  set u := r / s with hu
  have hrs : r = s * u := by rw [hu]; field_simp
  have hqr : (12 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨r1, r2⟩ := rep_mem ((q : ℝ) * s) (t - ((s * (((k : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)))
  rw [← hr] at r1 r2
  have hu1 : -(q / 2 : ℝ) ≤ u := by rw [hu, le_div_iff₀ hs]; linarith only [r1]
  have hu2 : u < q / 2 := by rw [hu, div_lt_iff₀ hs]; linarith only [r2]
  have habs : |r| / s = |u| := by rw [hu, abs_div, abs_of_pos hs]
  rw [habs, ← zeta0_window u]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have hm1 : (-4 : ℝ) ≤ m := by exact_mod_cast hm.1
  have hm2 : (m : ℝ) ≤ 4 := by exact_mod_cast hm.2
  -- `t − c_{k+m} = (t − c_k) − ms`
  have hc : t - ((s * ((((nbIdx q (by omega) k m : Fin q) : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)) =
      ((s * (u - m) : ℝ) : AddCircle ((q : ℝ) * s)) := by
    have hj : ((((nbIdx q (by omega) k m : Fin q) : ℕ) : ℝ)) =
        ((k : ℕ) : ℝ) + m - q * (((((k : ℕ) : ℤ) + m) / q : ℤ) : ℝ) := by
      have := nbIdx_val q (by omega) k m
      have := congrArg (fun z : ℤ => (z : ℝ)) this
      push_cast at this
      exact this
    rw [hj]
    have e1 : s * (((k : ℕ) : ℝ) + m - q * (((((k : ℕ) : ℤ) + m) / q : ℤ) : ℝ) + 1 / 2) =
        s * (((k : ℕ) : ℝ) + 1 / 2) + s * m - (((((k : ℕ) : ℤ) + m) / q : ℤ) : ℝ) * ((q : ℝ) * s) := by ring
    rw [e1, AddCircle.coe_sub, AddCircle.coe_add]
    have hper : ((((((((k : ℕ) : ℤ) + m) / q : ℤ) : ℝ) * ((q : ℝ) * s) : ℝ)) : AddCircle ((q : ℝ) * s)) = 0 := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
    rw [hper, sub_zero]
    have ht : t - ((s * (((k : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)) = ((r : ℝ) : AddCircle ((q : ℝ) * s)) := by
      rw [hr, coe_rep]
    have e2 : t - (((s * (((k : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s)) + ((s * m : ℝ) : AddCircle ((q : ℝ) * s))) =
        (t - ((s * (((k : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle ((q : ℝ) * s))) - ((s * m : ℝ) : AddCircle ((q : ℝ) * s)) := by abel
    rw [e2, ht, ← AddCircle.coe_sub, hrs]
    congr 1; ring
  unfold psiF
  rw [hc]
  by_cases hA : -(((q : ℝ) * s) / 2) ≤ s * (u - m) ∧ s * (u - m) < ((q : ℝ) * s) / 2
  · rw [CoreLean.RetainedSmallField.rep_eq_self hA.1 hA.2]
    congr 1; field_simp
  · rcases not_and_or.1 hA with hB | hB
    · push Not at hB
      have e : ((s * (u - m) : ℝ) : AddCircle ((q : ℝ) * s)) = ((s * (u - m) + ((q : ℝ) * s) : ℝ) : AddCircle ((q : ℝ) * s)) :=
        (AddCircle.coe_add_period ((q : ℝ) * s) (s * (u - m))).symm
      have hB' : u - m < -(q / 2) := by
        by_contra hc'; push Not at hc'
        have := mul_le_mul_of_nonneg_left hc' hs.le
        linarith only [this, hB]
      have hlow : -((q : ℝ) / 2) - 4 ≤ u - m := by linarith only [hu1, hm2]
      have k1 := mul_le_mul_of_nonneg_left hlow hs.le
      have k2 := mul_le_mul_of_nonneg_left hqr hs.le
      rw [e, CoreLean.RetainedSmallField.rep_eq_self (by nlinarith only [k1, k2, hs]) (by linarith only [hB])]
      rw [zeta0_eq_zero, zeta0_eq_zero]
      · rw [abs_of_neg (by linarith only [hB', hqr])]; linarith only [hB', hqr]
      · have e3 : (s * (u - m) + ((q : ℝ) * s)) / s = u - m + q := by field_simp
        rw [e3, abs_of_pos (by linarith only [hu1, hm2, hqr])]
        linarith only [hu1, hm2, hqr]
    · push Not at hB
      have e : ((s * (u - m) : ℝ) : AddCircle ((q : ℝ) * s)) = ((s * (u - m) - ((q : ℝ) * s) : ℝ) : AddCircle ((q : ℝ) * s)) := by
        rw [← AddCircle.coe_add_period ((q : ℝ) * s) (s * (u - m) - (q : ℝ) * s), sub_add_cancel]
      have hB' : q / 2 ≤ u - m := by
        by_contra hc'; push Not at hc'
        have := mul_lt_mul_of_pos_left hc' hs
        linarith only [this, hB]
      have hup : u - m < (q : ℝ) / 2 + 4 := by linarith only [hu2, hm1]
      have k1 := mul_lt_mul_of_pos_left hup hs
      have k2 := mul_le_mul_of_nonneg_left hqr hs.le
      rw [e, CoreLean.RetainedSmallField.rep_eq_self (by linarith only [hB]) (by nlinarith only [k1, k2, hs])]
      rw [zeta0_eq_zero, zeta0_eq_zero]
      · rw [abs_of_pos (by linarith only [hB', hqr])]; linarith only [hB', hqr]
      · have e3 : (s * (u - m) - ((q : ℝ) * s)) / s = u - m - q := by field_simp
        rw [e3, abs_of_neg (by linarith only [hu2, hm1, hqr])]
        linarith only [hu2, hm1, hqr]

/-- `window_circle` on a circle of the length `p = qs`. -/
theorem window_circle' {p : ℝ} [Fact (0 < p)] (hq : 12 ≤ q) (hs : 0 < s) (hp : p = q * s) (t : AddCircle p)
    (k : Fin q) :
    ∑ m ∈ Finset.Icc (-4 : ℤ) 4, psiF p s (nbIdx q (by omega) k m) t =
      zeta0 (max 0 (|rep p (t - ((s * (((k : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle p))| / s - 4)) := by
  subst hp
  exact window_circle hq hs t k

end StepCubes

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes

variable (S : SeqDom)

/-- **`ζ̃_□`** (`eq:outer-cutoff`): `Π_μζ₀(max{0, |x_μ − y_{□,μ}|/(Ma_n) − 4})`, the coordinate differences on the
circle. -/
def outerZeta (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (x : Site (SequenceAverages.N0 S)) : ℝ :=
  ∏ ν, zeta0 (max 0 (|rep (ellT S.L S.mT) (S.ef x ν -
    ((stepSide S n * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)))| / stepSide S n - 4))

/-- The weight of the `9⁴` cubes `k + m`, `|m|_∞ ⩽ 4`. -/
def nbWeight (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (k' : Fin 4 → Fin (stepQ S n)) : ℝ :=
  ∏ ν, if k' ν ∈ (Finset.Icc (-4 : ℤ) 4).image (nbIdx (stepQ S n) (by have := two_le_stepQ S n; omega) (k ν))
    then 1 else 0

/-- **`ζ̃_□` is `F_w` for the weight of the `9⁴` neighbouring cubes**, for `q ⩾ 12`. -/
theorem outerZeta_eq {n : ℕ} (hn : n ≤ S.k) (hq : 12 ≤ stepQ S n) (k : Fin 4 → Fin (stepQ S n))
    (x : Site (SequenceAverages.N0 S)) :
    outerZeta S n k x = FwP (ellT S.L S.mT) (stepSide S n) (nbWeight S n k) (S.ef x) := by
  classical
  have hp := ellT_eq_stepQ S hn
  have hs := stepSide_pos S n
  unfold FwP nbWeight outerZeta
  have e1 : ∀ k' : Fin 4 → Fin (stepQ S n),
      (∏ ν, if k' ν ∈ (Finset.Icc (-4 : ℤ) 4).image (nbIdx (stepQ S n) (by have := two_le_stepQ S n; omega) (k ν))
        then (1 : ℝ) else 0) * ∏ ν, psiF (ellT S.L S.mT) (stepSide S n) (k' ν) (S.ef x ν) =
      ∏ ν, ((if k' ν ∈ (Finset.Icc (-4 : ℤ) 4).image (nbIdx (stepQ S n) (by have := two_le_stepQ S n; omega) (k ν))
        then (1 : ℝ) else 0) * psiF (ellT S.L S.mT) (stepSide S n) (k' ν) (S.ef x ν)) := fun k' =>
    (Finset.prod_mul_distrib).symm
  rw [Finset.sum_congr rfl fun k' _ => e1 k']
  rw [← Fintype.prod_sum (fun ν (j : Fin (stepQ S n)) =>
    (if j ∈ (Finset.Icc (-4 : ℤ) 4).image (nbIdx (stepQ S n) (by have := two_le_stepQ S n; omega) (k ν))
      then (1 : ℝ) else 0) * psiF (ellT S.L S.mT) (stepSide S n) j (S.ef x ν))]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [← window_circle' hq hs hp (S.ef x ν) (k ν)]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_image (nbIdx_injOn (stepQ S n) (by omega) (k ν))]

end RetainedSmallField
end CoreLean

end
