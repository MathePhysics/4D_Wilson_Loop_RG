module

public import CoreLean.ActionQuadratic
public import CoreLean.NearActionAnalytic
public import CoreLean.WilsonLoop.Core.CellEnergyForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorTwoOfIsBigO

/-!
# The action on an affine field in a cell

Supplement `lem:cell-identity`(ii). The single plaquette expansion of Core
`eq:hessian-form` and translation of the weights of `eq:base-point-partition`
give the diagonal formula. Polarisation gives the mixed complex Hessian.
-/

@[expose] public section

open Finset Filter Asymptotics
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks RelativeAverage

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A single hat has the mass of a cube (Core `eq:base-point-partition`). -/
theorem CubeGrid.sum_hat_sites {c : CubeGrid n} (hc : 2 ≤ c.num) (z : c.Idx) :
    ∑ x, c.hat z x = (c.side : ℝ) ^ 4 := by
  have eq (y : c.Idx) : ∑ x, c.hat y x = ∑ x, c.hat z x := by
    apply Fintype.sum_equiv (Equiv.addRight (c.centre z - c.centre y))
    intro x
    simp [hat, Pi.add_apply, Pi.sub_apply, add_sub_right_comm]
  have h : ∑ y, ∑ x, c.hat y x = ∑ _ : Site n, (1 : ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_hat hc x
  simp only [eq, sum_const, card_univ, nsmul_eq_mul, mul_one, Idx, Site,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] at h
  apply mul_left_cancel₀ (show (c.num : ℝ) ^ 4 ≠ 0 by positivity)
  rw [h, ← mul_pow, ← Nat.cast_mul, mul_comm c.num, c.side_mul_num]

variable [NeZero N]

/-- At the identity only the squared curl survives in Core `eq:hessian-form`. -/
theorem iteratedDeriv_two_actionTerm_one {a : ℂ} (ha : a ≠ 0) (A : Form1 N n)
    (μ ν : Fin 4) (x : Site n) :
    iteratedDeriv 2 (fun s : ℝ ↦ actionTerm (expMul a ((s : ℂ) • A) 1) μ ν x) 0 =
      a ^ 4 * ntr (D1 a 1 A μ ν x ^ 2) := by
  let f : Form1 N n → ℂ := fun B ↦ actionTerm (expMul a B oneC) μ ν x
  let q : ℂ → ℂ := fun s ↦ s ^ 2 / 2 * (a ^ 4 * ntr (D1 a oneC A μ ν x ^ 2))
  let ι := (LinearMap.toSpanSingleton ℂ _ A).restrictScalars ℝ
  have hf : AnalyticAt ℂ f 0 := analyticAt_actionTerm_expMul a oneC 0 μ ν x
  have hq (t : ℝ) (s : ℂ) : q (t • s) = t ^ 2 • q s := by
    simp only [q, Complex.real_smul, Complex.ofReal_pow]
    ring
  have h : (fun s ↦ f (ι s) - q s) =O[𝓝 0] fun s ↦ ‖s‖ ^ 3 := by
    obtain ⟨K, hK⟩ := actionTerm_expansion a ha A oneC μ ν x
    refine isBigO_iff.mpr ⟨K, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs
    have hH : hessTerm a A oneC μ ν x = 0 := by
      rw [hessTerm, plaq_oneC, reW_one, imW_one, sub_self]
      simp [ntr]
    simpa [actionTerm_oneC, plaq_oneC, imW_one, hH, ntr, f, ι, q] using
      hK s (mem_ball_zero_iff.mp hs).le
  have ht := hf.contDiffAt.taylor_two_eq_of_isBigO ι hq h
  have hp := ht 1
  have hm := ht (-1)
  have hz := ht 0
  simp only [ι, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply,
    q, one_smul, map_neg, _root_.neg_apply, map_zero,
    Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat] at hp hm hz
  refine (iteratedDeriv_two_line hf A).2.trans ?_
  rw [iteratedFDeriv_two_apply]
  change fderiv ℂ (fderiv ℂ f) 0 A A = a ^ 4 * ntr (D1 a oneC A μ ν x ^ 2)
  linear_combination hp + hm - 2 * hz

private theorem iteratedDeriv_two_weightedAction_one {a : ℂ} (ha : a ≠ 0)
    (w : Site n → ℝ) (A : Form1 N n) :
    iteratedDeriv 2 (fun s : ℝ ↦ weightedAction w (expMul a ((s : ℂ) • A) 1)) 0 =
      ∑ x, ∑ μ, ∑ ν, if μ < ν then
        (w x : ℂ) * (a ^ 4 * ntr (D1 a 1 A μ ν x ^ 2)) else 0 := by
  have ht (x : Site n) (μ ν : Fin 4) : ContDiffAt ℝ 2 (fun s : ℝ ↦
      if μ < ν then (w x : ℂ) * actionTerm (expMul a ((s : ℂ) • A) 1) μ ν x else 0) 0 := by
    split_ifs
    · exact contDiffAt_const.mul
        (iteratedDeriv_two_line (analyticAt_actionTerm_expMul a 1 0 μ ν x) A).1
    · exact contDiffAt_const
  have hν x μ := iteratedDeriv_two_sum univ fun ν _ ↦ ht x μ ν
  have hμ x := iteratedDeriv_two_sum univ fun μ _ ↦ (hν x μ).1
  refine (iteratedDeriv_two_sum univ fun x _ ↦ (hμ x).1).2.trans ?_
  refine sum_congr rfl fun x _ ↦ (hμ x).2.trans ?_
  refine sum_congr rfl fun μ _ ↦ (hν x μ).2.trans ?_
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_actionTerm_one ha]
  · simp

variable {π c : CubeGrid n}

/-- Supplement `lem:cell-identity`(ii), on the diagonal. Each positive plaquette
contributes with coefficient one for the normalised trace of Core `eq:action`. -/
theorem sum_iteratedDeriv_weightedAction_constCurvatureForm
    (hπ : c.side ≤ π.side) (b : π.Idx) (a : ℝ) (ha : 0 < a) (x₀ : Site n)
    (hx₀ : x₀ ∈ π.sites b) (h32 : 32 * π.side ≤ n)
    (F : Fin 4 → Fin 4 → Mat) (hF : ∀ κ ν, F ν κ = -F κ ν) :
    ∑ z ∈ c.pointsIn (π.sites b), iteratedDeriv 2 (fun s : ℝ ↦
        weightedAction (c.hat z) (expMul (a : ℂ) ((s : ℂ) • constCurvatureForm a x₀ F) 1)) 0 =
      (((c.pointsIn (π.sites b)).card * c.side ^ 4 : ℕ) : ℂ) * (a : ℂ) ^ 4 *
        ∑ κ : Fin 4, ∑ ν : Fin 4, if κ < ν then ntr (F κ ν * F κ ν) else 0 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc : 2 ≤ c.num := by
    have h := c.side_mul_num
    have hp := c.side_pos
    by_contra! h'
    have := Nat.mul_le_mul_left c.side (show c.num ≤ 1 by omega)
    omega
  let L := constCurvatureForm a x₀ F
  have hcurl (z : c.Idx) (hz : z ∈ c.pointsIn (π.sites b)) (x : Site n)
      (hx : c.hat z x ≠ 0) (μ ν : Fin 4) : D1 (a : ℂ) 1 L μ ν x = F μ ν := by
    have h₁ := CubeGrid.dinf_lt_of_hat_ne_zero hx
    have h₂ := CubeGrid.dinf_le_side_sub_one_of_mem_sites (CubeGrid.mem_pointsIn.mp hz) hx₀
    have h₃ := dinf_triangle x (c.centre z) x₀
    have h : dinf x x₀ ≤ 2 * π.side := by omega
    have hr : 2 * (2 * π.side + 1) < n := by omega
    refine (D1_oneC _ _ _ _ _).trans ?_
    unfold L
    rw [constCurvatureForm_step h hr, constCurvatureForm_step h hr, hF μ ν,
      inv_smul_smul₀ ha', inv_smul_smul₀ ha', smul_neg, sub_neg_eq_add,
      ← add_smul]
    norm_num
  rw [Nat.cast_mul, mul_assoc, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun z hz ↦ ?_
  have hm : ∑ x, (c.hat z x : ℂ) = ((c.side ^ 4 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_sum, CubeGrid.sum_hat_sites hc]
    push_cast
    rfl
  rw [iteratedDeriv_two_weightedAction_one ha', ← hm, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [mul_sum]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  by_cases hx : c.hat z x = 0
  · simp [hx]
  · unfold L at hcurl
    simp only [hcurl z hz x hx, sq, mul_ite, mul_zero]

omit [NeZero N] in
/-- The action with a site weight is analytic in the field at the trivial configuration
(Supplement `lem:cell-identity`, the form `H^a_z`). -/
theorem analyticAt_weightedAction_expMul_one (w : Site n → ℝ) (a : ℂ) :
    AnalyticAt ℂ (fun A : Form1 N n ↦ weightedAction w (expMul a A 1)) 0 := by
  refine Finset.analyticAt_fun_sum _ fun x _ ↦ Finset.analyticAt_fun_sum _ fun μ _ ↦
    Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_
  split_ifs
  · exact analyticAt_const.mul (analyticAt_actionTerm_expMul _ _ _ _ _ _)
  · exact analyticAt_const

/-- Supplement `lem:cell-identity`(ii). The Hessian of the weighted action at the
trivial field, summed over the base points in a cell, on two affine directions. -/
theorem sum_hessian_weightedAction_constCurvatureForm
    (hπ : c.side ≤ π.side) (b : π.Idx) (a : ℝ) (ha : 0 < a) (x₀ : Site n)
    (hx₀ : x₀ ∈ π.sites b) (h32 : 32 * π.side ≤ n)
    (F F' : Fin 4 → Fin 4 → Mat) (hF : ∀ κ ν, F ν κ = -F κ ν)
    (hF' : ∀ κ ν, F' ν κ = -F' κ ν) :
    ∑ z ∈ c.pointsIn (π.sites b), fderiv ℂ (fderiv ℂ (fun A : Form1 N n ↦
        weightedAction (c.hat z) (expMul (a : ℂ) A 1))) 0
          (constCurvatureForm a x₀ F) (constCurvatureForm a x₀ F') =
      (((c.pointsIn (π.sites b)).card * c.side ^ 4 : ℕ) : ℂ) * (a : ℂ) ^ 4 *
        ∑ κ : Fin 4, ∑ ν : Fin 4, if κ < ν then ntr (F κ ν * F' κ ν) else 0 := by
  let L := constCurvatureForm a x₀ (N := N)
  let w (z : c.Idx) (A : Form1 N n) := weightedAction (c.hat z) (expMul (a : ℂ) A 1)
  let H (z : c.Idx) := fderiv ℂ (fderiv ℂ (w z)) 0
  have hw (z) : AnalyticAt ℂ (w z) 0 := analyticAt_weightedAction_expMul_one _ _
  let B (K K' : Fin 4 → Fin 4 → Mat) :=
    ∑ z ∈ c.pointsIn (π.sites b), H z (L K) (L K')
  let T (K K' : Fin 4 → Fin 4 → Mat) :=
    ∑ κ : Fin 4, ∑ ν : Fin 4, if κ < ν then ntr (K κ ν * K' κ ν) else 0
  let m := (((c.pointsIn (π.sites b)).card * c.side ^ 4 : ℕ) : ℂ) * (a : ℂ) ^ 4
  have hd (K) (hK : ∀ κ ν, K ν κ = -K κ ν) : B K K = m * T K K := by
    refine Eq.trans ?_ (sum_iteratedDeriv_weightedAction_constCurvatureForm
      hπ b a ha x₀ hx₀ h32 K hK)
    exact sum_congr rfl fun z _ ↦
      ((iteratedDeriv_two_line (hw z) (L K)).2.trans (iteratedFDeriv_two_apply ..)).symm
  have hB : B (F + F') (F + F') = B F F + (B F F' + B F F') + B F' F' := by
    unfold B
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    have hs : H z (L F') (L F) = H z (L F) (L F') :=
      ((hw z).contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) _ _
    simp only [map_add, _root_.add_apply, hs]
    ring
  have hT : T (F + F') (F + F') = T F F + (T F F' + T F F') + T F' F' := by
    unfold T
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · simp only [Pi.add_apply, add_mul, mul_add, ntr_add', ntr_mul_comm (F' μ ν) (F μ ν)]
      ring
    · simp
  have he := hd (F + F') (fun κ ν ↦ by simp only [Pi.add_apply, hF κ ν, hF' κ ν, neg_add])
  rw [hB, hT, hd F hF, hd F' hF'] at he
  change B F F' = m * T F F'
  linear_combination he / 2

end CoreLean.WilsonLoop
