module

public import CoreLean.CurrentRemainder
public import CoreLean.HolomorphicEstimates
public import CoreLean.RetainedPairGeometry
public import CoreLean.SS6c
public import CoreLean.UnitFormInverse
public import CoreLean.VW4e2

/-!
# The current under a constant change of the field

`lem:constant-shift` (Core, `BALABAN_CORE.tex`): the difference of the currents of `e^{ia₀(𝐁 + c)}` and `e^{ia₀𝐁}`, for a
form `c` which is constant in each direction, is at most `K_J|c|(‖∇𝐁‖ + (‖𝐁‖ + |c|)²)`.

* `plaqFun`: the function `Π(z) = π Im(e^{iX₁}e^{iX₂}e^{-iX₃}e^{-iX₄})` of a plaquette, `curv_expMul_one`.
* `norm_plaqFun_second_diff_le`, `norm_plaqFun_sub_le`: `eq:plaquette-function`.
* `norm_current_shift_le`: `eq:constant-shift`.
-/

@[expose] public section

open Set Metric NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CoreLean.WalkFamilies RetainedSmallField RelativeAverage RegularAverages LatticePaths SequenceAverages
  SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The function of a plaquette -/

/-- The product `e^{iX₁}e^{iX₂}e^{-iX₃}e^{-iX₄}`. -/
def plaqProd (z : Fin 4 → Mat) : Mat :=
  exp (Complex.I • z 0) * exp (Complex.I • z 1) * exp (-(Complex.I • z 2)) * exp (-(Complex.I • z 3))

/-- The inverse of the product. -/
def plaqProdInv (z : Fin 4 → Mat) : Mat :=
  exp (Complex.I • z 3) * exp (Complex.I • z 2) * exp (-(Complex.I • z 1)) * exp (-(Complex.I • z 0))

/-- **The function of a plaquette**, `Π(z) = π Im(e^{iX₁}e^{iX₂}e^{-iX₃}e^{-iX₄})`. -/
def plaqFun (hG : G.LieInput) (z : Fin 4 → Mat) : Mat :=
  piProj hG ((1 / (2 * Complex.I) : ℂ) • (plaqProd z - plaqProdInv z))

/-- The linear part of the function of a plaquette. -/
def plaqLin (z : Fin 4 → Mat) : Mat := z 0 + z 1 - z 2 - z 3

lemma norm_half_I : ‖(1 / (2 * Complex.I) : ℂ)‖ = 1 / 2 := by simp

/-- `‖πX‖ ≤ 3√N ‖X‖`. -/
lemma norm_piProj_le_sqrt (hG : G.LieInput) (X : Mat) : ‖piProj hG X‖ ≤ 3 * Real.sqrt N * ‖X‖ := by
  have h1 : (1 : ℝ) ≤ Real.sqrt N :=
    Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  exact (norm_piProj_le hG X).trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) (norm_nonneg X))

omit [NeZero N] in
lemma norm_exp_four_le {x : Fin 4 → Mat} {δ : ℝ} (hx : ∀ i, ‖x i‖ ≤ δ) (hδ : δ ≤ 1 / 32) :
    ‖exp (x 0) * exp (x 1) * exp (x 2) * exp (x 3)‖ ≤ 2 := by
  have h0 : 0 ≤ δ := (norm_nonneg _).trans (hx 0)
  have h1 : ∀ i, ‖exp (x i)‖ ≤ Real.exp δ := fun i =>
    (norm_exp_le' (x i)).trans (Real.exp_le_exp.2 (hx i))
  have he : 0 ≤ Real.exp δ := (Real.exp_pos δ).le
  have h2 : Real.exp δ * Real.exp δ * Real.exp δ * Real.exp δ ≤ 2 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have h3 : Real.exp (δ + δ + δ + δ) ≤ Real.exp (1 / 8) := Real.exp_le_exp.2 (by linarith only [hδ])
    have h4 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
    refine h3.trans (h4.trans (by norm_num))
  refine le_trans ?_ h2
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul (h1 0) (h1 1) (norm_nonneg _) he)) (h1 2) (norm_nonneg _) (mul_nonneg he he)))
      (h1 3) (norm_nonneg _) (mul_nonneg (mul_nonneg he he) he))

/-- The function of a plaquette is bounded by `6√N` for `‖z‖ ≤ 2^{-5}`. -/
theorem norm_plaqFun_le (hG : G.LieInput) {z : Fin 4 → Mat} (hz : ‖z‖ ≤ 1 / 32) : ‖plaqFun hG z‖ ≤ 6 * Real.sqrt N := by
  have hzi : ∀ i, ‖Complex.I • z i‖ ≤ 1 / 32 := fun i => by
    rw [CoreLean.norm_I_smul]; exact (norm_le_pi_norm z i).trans hz
  have hzn : ∀ i, ‖-(Complex.I • z i)‖ ≤ 1 / 32 := fun i => by rw [norm_neg]; exact hzi i
  have h1 : ‖plaqProd z‖ ≤ 2 := norm_exp_four_le
    (x := ![Complex.I • z 0, Complex.I • z 1, -(Complex.I • z 2), -(Complex.I • z 3)])
    (by intro i; fin_cases i <;> [exact hzi 0; exact hzi 1; exact hzn 2; exact hzn 3]) le_rfl
  have h2 : ‖plaqProdInv z‖ ≤ 2 := norm_exp_four_le
    (x := ![Complex.I • z 3, Complex.I • z 2, -(Complex.I • z 1), -(Complex.I • z 0)])
    (by intro i; fin_cases i <;> [exact hzi 3; exact hzi 2; exact hzn 1; exact hzn 0]) le_rfl
  have hs := Real.sqrt_nonneg (N : ℝ)
  calc ‖plaqFun hG z‖ ≤ 3 * Real.sqrt N * ‖(1 / (2 * Complex.I) : ℂ) • (plaqProd z - plaqProdInv z)‖ :=
        norm_piProj_le_sqrt hG _
    _ ≤ 3 * Real.sqrt N * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [norm_smul, norm_half_I]
        have := norm_sub_le (plaqProd z) (plaqProdInv z)
        linarith only [this, h1, h2]
    _ = 6 * Real.sqrt N := by ring

/-- The function of a plaquette is entire. -/
theorem differentiable_plaqFun (hG : G.LieInput) : Differentiable ℂ (plaqFun hG) := fun z => by
  have he : ∀ {f : (Fin 4 → Mat) → Mat}, Differentiable ℂ f → Differentiable ℂ fun z => exp (f z) := fun hf z =>
    (exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z (hf z)
  have hc : ∀ i, Differentiable ℂ fun z : Fin 4 → Mat => Complex.I • z i := fun i =>
    (differentiable_apply i).const_smul Complex.I
  have h1 : Differentiable ℂ (plaqProd : (Fin 4 → Mat) → Mat) :=
    (((he (hc 0)).mul (he (hc 1))).mul (he (hc 2).neg)).mul (he (hc 3).neg)
  have h2 : Differentiable ℂ (plaqProdInv : (Fin 4 → Mat) → Mat) :=
    (((he (hc 3)).mul (he (hc 2))).mul (he (hc 1).neg)).mul (he (hc 0).neg)
  have h3 : Differentiable ℂ fun z : Fin 4 → Mat => (1 / (2 * Complex.I) : ℂ) • (plaqProd z - plaqProdInv z) := fun z =>
    ((h1 z).fun_sub (h2 z)).fun_const_smul _
  exact (piProj_analyticAt hG _).differentiableAt.comp z (h3 z)

/-- **The second differences of the function of a plaquette**, `eq:plaquette-function`. -/
theorem norm_plaqFun_second_diff_le (hG : G.LieInput) {z u w : Fin 4 → Mat} (hz : ‖z‖ ≤ 1 / 128) (hu : ‖u‖ < 1 / 128)
    (hw : ‖w‖ < 1 / 128) :
    ‖plaqFun hG (z + u + w) - plaqFun hG (z + u) - plaqFun hG (z + w) + plaqFun hG z‖ ≤
      3 * 2 ^ 17 * Real.sqrt N * ‖u‖ * ‖w‖ := by
  have hd := differentiable_plaqFun hG
  obtain ⟨h1, -, -⟩ := holomorphic_estimates (X := Fin 4 → Mat) (Y := Fin 4 → Mat) (Z := Mat)
    (f := fun p => plaqFun hG (z + p.1 + p.2) - plaqFun hG (z + p.1) - plaqFun hG (z + p.2) + plaqFun hG z)
    (r₁ := 1 / 128) (r₂ := 1 / 128) (M := 24 * Real.sqrt N) (by norm_num) (by norm_num)
    (Differentiable.differentiableOn (((hd.comp ((differentiable_const z).add differentiable_fst |>.add
      differentiable_snd)).sub (hd.comp ((differentiable_const z).add differentiable_fst))).sub
        (hd.comp ((differentiable_const z).add differentiable_snd)) |>.add (differentiable_const _)))
    (fun x hx y hy => by
      have hx' := (mem_ball_zero_iff.1 hx).le
      have hy' := (mem_ball_zero_iff.1 hy).le
      have b1 : ‖plaqFun hG (z + x + y)‖ ≤ 6 * Real.sqrt N := norm_plaqFun_le hG
        ((norm_add₃_le).trans (by linarith only [hz, hx', hy']))
      have b2 : ‖plaqFun hG (z + x)‖ ≤ 6 * Real.sqrt N := norm_plaqFun_le hG
        ((norm_add_le _ _).trans (by linarith only [hz, hx']))
      have b3 : ‖plaqFun hG (z + y)‖ ≤ 6 * Real.sqrt N := norm_plaqFun_le hG
        ((norm_add_le _ _).trans (by linarith only [hz, hy']))
      have b4 : ‖plaqFun hG z‖ ≤ 6 * Real.sqrt N := norm_plaqFun_le hG (hz.trans (by norm_num))
      refine (norm_add_le _ _).trans ?_
      have c1 := norm_sub_le (plaqFun hG (z + x + y) - plaqFun hG (z + x)) (plaqFun hG (z + y))
      have c2 := norm_sub_le (plaqFun hG (z + x + y)) (plaqFun hG (z + x))
      linarith only [b1, b2, b3, b4, c1, c2])
  refine (h1 (fun x => ?_) (fun y => ?_) u (mem_ball_zero_iff.2 hu) w (mem_ball_zero_iff.2 hw)).trans_eq (by ring)
  · simp only [add_zero]; abel
  · simp only [add_zero]; abel

/-- The product of four exponentials to the first order. -/
lemma norm_four_exp_sub_le {x : Fin 4 → Mat} {δ : ℝ} (hx : ∀ i, ‖x i‖ ≤ δ) (hδ : δ ≤ 1 / 32) :
    ‖exp (x 0) * exp (x 1) * exp (x 2) * exp (x 3) - 1 - (x 0 + x 1 + x 2 + x 3)‖ ≤ 32 * δ ^ 2 := by
  have h0 : 0 ≤ δ := (norm_nonneg _).trans (hx 0)
  have h1 : ∀ i, ‖exp (x i) - 1‖ ≤ 2 * δ := fun i =>
    (norm_exp_sub_one_le_two ((hx i).trans (hδ.trans (by norm_num)))).trans (by linarith only [hx i])
  have h2 : ∀ i, ‖exp (x i) - 1 - x i‖ ≤ δ ^ 2 := fun i =>
    (norm_exp_sub_one_sub_le (x i) ((hx i).trans (hδ.trans (by norm_num)))).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)
  set E : Fin 4 → Mat := fun i => exp (x i) - 1 with hE
  have e : exp (x 0) * exp (x 1) * exp (x 2) * exp (x 3) - 1 - (x 0 + x 1 + x 2 + x 3) =
      (E 0 - x 0) + (E 1 - x 1) + (E 2 - x 2) + (E 3 - x 3) + E 0 * E 1 + (E 0 + E 1 + E 0 * E 1) * E 2 +
        (E 0 + E 1 + E 0 * E 1 + E 2 + (E 0 + E 1 + E 0 * E 1) * E 2) * E 3 := by
    have he : ∀ i, exp (x i) = 1 + E i := fun i => (add_sub_cancel _ _).symm
    rw [he 0, he 1, he 2, he 3]; noncomm_ring
  have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
  have p01 : ‖E 0 * E 1‖ ≤ 4 * δ ^ 2 := (norm_mul_le _ _).trans
    ((mul_le_mul (h1 0) (h1 1) (norm_nonneg _) (by linarith only [h0])).trans_eq (by ring))
  have hq : 4 * δ ^ 2 ≤ δ / 8 := by
    have := mul_le_mul_of_nonneg_left hδ h0
    linarith only [this, sq δ]
  have s2 : ‖E 0 + E 1 + E 0 * E 1‖ ≤ 4 * δ + δ / 4 := (norm_add₃_le).trans (by linarith only [h1 0, h1 1, p01, hq, h0])
  have p2 : ‖(E 0 + E 1 + E 0 * E 1) * E 2‖ ≤ 8 * δ ^ 2 + δ ^ 2 / 2 := (norm_mul_le _ _).trans
    ((mul_le_mul s2 (h1 2) (norm_nonneg _) (by linarith only [h0])).trans_eq (by ring))
  have s3 : ‖E 0 + E 1 + E 0 * E 1 + E 2 + (E 0 + E 1 + E 0 * E 1) * E 2‖ ≤ 6 * δ + 3 * δ / 4 :=
    (norm_add₃_le).trans (by linarith only [s2, h1 2, p2, hq, h0])
  have p3 : ‖(E 0 + E 1 + E 0 * E 1 + E 2 + (E 0 + E 1 + E 0 * E 1) * E 2) * E 3‖ ≤ 13 * δ ^ 2 + δ ^ 2 / 2 := (norm_mul_le _ _).trans
    ((mul_le_mul s3 (h1 3) (norm_nonneg _) (by linarith only [h0])).trans_eq (by ring))
  rw [e]
  have t1 := norm_add_le ((E 0 - x 0) + (E 1 - x 1) + (E 2 - x 2) + (E 3 - x 3) + E 0 * E 1 +
    (E 0 + E 1 + E 0 * E 1) * E 2) ((E 0 + E 1 + E 0 * E 1 + E 2 + (E 0 + E 1 + E 0 * E 1) * E 2) * E 3)
  have t2 := norm_add_le ((E 0 - x 0) + (E 1 - x 1) + (E 2 - x 2) + (E 3 - x 3) + E 0 * E 1)
    ((E 0 + E 1 + E 0 * E 1) * E 2)
  have t3 := norm_add_le ((E 0 - x 0) + (E 1 - x 1) + (E 2 - x 2) + (E 3 - x 3)) (E 0 * E 1)
  have t4 := norm_add_le ((E 0 - x 0) + (E 1 - x 1) + (E 2 - x 2)) (E 3 - x 3)
  have t5 := norm_add₃_le (a := E 0 - x 0) (b := E 1 - x 1) (c := E 2 - x 2)
  have k0 : ‖E 0 - x 0‖ ≤ δ ^ 2 := h2 0
  have k1 : ‖E 1 - x 1‖ ≤ δ ^ 2 := h2 1
  have k2 : ‖E 2 - x 2‖ ≤ δ ^ 2 := h2 2
  have k3 : ‖E 3 - x 3‖ ≤ δ ^ 2 := h2 3
  linarith only [t1, t2, t3, t4, t5, p01, p2, p3, k0, k1, k2, k3, hδ2]

/-- **The function of a plaquette to the first order.** -/
theorem norm_plaqFun_sub_le (hG : G.LieInput) {z : Fin 4 → Mat} (hz : ‖z‖ ≤ 1 / 32) :
    ‖plaqFun hG z - piProj hG (plaqLin z)‖ ≤ 96 * Real.sqrt N * ‖z‖ ^ 2 := by
  have hzi : ∀ i, ‖Complex.I • z i‖ ≤ ‖z‖ := fun i => by rw [CoreLean.norm_I_smul]; exact norm_le_pi_norm z i
  have hzn : ∀ i, ‖-(Complex.I • z i)‖ ≤ ‖z‖ := fun i => by rw [norm_neg]; exact hzi i
  have h1 : ‖plaqProd z - 1 - (Complex.I • z 0 + Complex.I • z 1 + -(Complex.I • z 2) + -(Complex.I • z 3))‖ ≤
      32 * ‖z‖ ^ 2 := norm_four_exp_sub_le
    (x := ![Complex.I • z 0, Complex.I • z 1, -(Complex.I • z 2), -(Complex.I • z 3)])
    (by intro i; fin_cases i <;> [exact hzi 0; exact hzi 1; exact hzn 2; exact hzn 3]) hz
  have h2 : ‖plaqProdInv z - 1 - (Complex.I • z 3 + Complex.I • z 2 + -(Complex.I • z 1) + -(Complex.I • z 0))‖ ≤
      32 * ‖z‖ ^ 2 := norm_four_exp_sub_le
    (x := ![Complex.I • z 3, Complex.I • z 2, -(Complex.I • z 1), -(Complex.I • z 0)])
    (by intro i; fin_cases i <;> [exact hzi 3; exact hzi 2; exact hzn 1; exact hzn 0]) hz
  have e : plaqFun hG z - piProj hG (plaqLin z) = piProj hG ((1 / (2 * Complex.I) : ℂ) •
      ((plaqProd z - 1 - (Complex.I • z 0 + Complex.I • z 1 + -(Complex.I • z 2) + -(Complex.I • z 3))) -
        (plaqProdInv z - 1 - (Complex.I • z 3 + Complex.I • z 2 + -(Complex.I • z 1) + -(Complex.I • z 0))))) := by
    rw [plaqFun, ← proj_sub' hG]
    congr 1
    have hI : (1 / (2 * Complex.I) : ℂ) * (2 * Complex.I) = 1 := by field_simp
    have e2 : plaqLin z = (1 / (2 * Complex.I) : ℂ) • ((2 * Complex.I) • plaqLin z) := by rw [smul_smul, hI, one_smul]
    rw [e2, ← smul_sub]
    congr 1
    rw [plaqLin]
    module
  rw [e]
  refine (norm_piProj_le_sqrt hG _).trans ?_
  rw [norm_smul, norm_half_I]
  have h3 := (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hs := Real.sqrt_nonneg (N : ℝ)
  calc _ ≤ 3 * Real.sqrt N * (1 / 2 * (32 * ‖z‖ ^ 2 + 32 * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)
    _ = 96 * Real.sqrt N * ‖z‖ ^ 2 := by ring

lemma plaqFun_zero (hG : G.LieInput) : plaqFun hG 0 = 0 := by
  have h := norm_plaqFun_sub_le hG (z := 0) (by rw [norm_zero]; norm_num)
  have h2 : plaqLin (0 : Fin 4 → Mat) = 0 := by simp [plaqLin]
  rw [h2, piProj_zero, sub_zero, norm_zero] at h
  exact norm_le_zero_iff.1 (h.trans_eq (by ring))

/-- **The first line of `eq:plaquette-function`** at an increment `w` without a linear part. -/
theorem norm_plaqFun_add_sub_le (hG : G.LieInput) {z w : Fin 4 → Mat} (hz : ‖z‖ < 1 / 128) (hw : ‖w‖ < 1 / 128)
    (hw0 : plaqLin w = 0) :
    ‖plaqFun hG (z + w) - plaqFun hG z‖ ≤ 3 * 2 ^ 17 * Real.sqrt N * ‖w‖ * (‖z‖ + ‖w‖) := by
  have h1 := norm_plaqFun_second_diff_le hG (z := 0) (u := z) (w := w) (by rw [norm_zero]; norm_num) hz hw
  have h2 := norm_plaqFun_sub_le hG (z := w) (hw.le.trans (by norm_num))
  rw [zero_add, zero_add, plaqFun_zero, add_zero] at h1
  rw [hw0, piProj_zero, sub_zero] at h2
  have e : plaqFun hG (z + w) - plaqFun hG z =
      (plaqFun hG (z + w) - plaqFun hG z - plaqFun hG w) + plaqFun hG w := by abel
  rw [e]
  have hs := Real.sqrt_nonneg (N : ℝ)
  have h3 : 0 ≤ Real.sqrt N * ‖w‖ ^ 2 := by positivity
  refine ((norm_add_le _ _).trans (add_le_add h1 h2)).trans ?_
  have e2 : 3 * 2 ^ 17 * Real.sqrt N * ‖w‖ * (‖z‖ + ‖w‖) =
      3 * 2 ^ 17 * Real.sqrt N * ‖z‖ * ‖w‖ + 3 * 2 ^ 17 * (Real.sqrt N * ‖w‖ ^ 2) := by ring
  rw [e2]
  linarith only [h3]

/-! ### The curvature and the current of `e^{ia𝐁}` -/

section Current

variable {n : ℕ} [NeZero n] {a : ℝ}

/-- The four values of `a𝐁` on the plaquette `p_{νμ}(y)`. -/
def plaqArg (a : ℝ) (B : Form1 N n) (ν μ : Fin 4) (y : Site n) : Fin 4 → Mat :=
  ![(a : ℂ) • B ν y, (a : ℂ) • B μ (y + unit n ν), (a : ℂ) • B ν (y + unit n μ), (a : ℂ) • B μ y]

omit [NeZero N] in
lemma expMul_one_apply (B : Form1 N n) (μ : Fin 4) (x : Site n) :
    expMul (a : ℂ) B 1 μ x = expU (Complex.I • ((a : ℂ) • B μ x)) := by
  show expU ((Complex.I * (a : ℂ)) • B μ x) * 1 = _
  rw [mul_one, mul_smul]

/-- **The curvature of `e^{ia𝐁}`** is `a^{-2}` times the function of the plaquette. -/
theorem curv_expMul_one (hG : G.LieInput) (B : Form1 N n) (ν μ : Fin 4) (y : Site n) :
    curv (a : ℂ) hG (expMul (a : ℂ) B 1) ν μ y = ((a : ℂ) ^ 2)⁻¹ • plaqFun hG (plaqArg a B ν μ y) := by
  rw [curv, plaqFun, imW, plaq_eq, expMul_one_apply, expMul_one_apply, expMul_one_apply, expMul_one_apply]
  simp only [_root_.mul_inv_rev, inv_inv, neg_neg, expU_inv, Units.val_mul, expU_val, plaqProd, plaqProdInv, plaqArg,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_assoc]

/-- The increment of the four values for a form `c` constant in each direction. -/
def shiftArg (a : ℝ) (c : Fin 4 → Mat) (ν μ : Fin 4) : Fin 4 → Mat :=
  ![(a : ℂ) • c ν, (a : ℂ) • c μ, (a : ℂ) • c ν, (a : ℂ) • c μ]

omit [NeZero N] [NeZero n] in
lemma plaqArg_shift (B : Form1 N n) (c : Fin 4 → Mat) (ν μ : Fin 4) (y : Site n) :
    plaqArg a (fun μ x => B μ x + c μ) ν μ y = plaqArg a B ν μ y + shiftArg a c ν μ := by
  funext i; fin_cases i <;> exact smul_add _ _ _

omit [NeZero N] in
lemma plaqLin_shiftArg (c : Fin 4 → Mat) (ν μ : Fin 4) : plaqLin (shiftArg a c ν μ) = 0 := by
  show (a : ℂ) • c ν + (a : ℂ) • c μ - (a : ℂ) • c ν - (a : ℂ) • c μ = 0
  abel

omit [NeZero N] in
lemma norm_four_le {x : Fin 4 → Mat} {δ : ℝ} (h0 : ‖x 0‖ ≤ δ) (h1 : ‖x 1‖ ≤ δ) (h2 : ‖x 2‖ ≤ δ) (h3 : ‖x 3‖ ≤ δ) :
    ‖x‖ ≤ δ :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h0)).2 fun i => by
    fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

omit [NeZero N] in
lemma norm_real_smul (ha : 0 ≤ a) (X : Mat) : ‖(a : ℂ) • X‖ = a * ‖X‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]

/-- **`lem:constant-shift`**: `𝐁` is bounded by `b` on the bonds of `W` and its first differences by `g` on the
plaquettes of `W`, `c` is constant in each direction and bounded by `c₀`; at every interior bond of `W` the currents of
`e^{ia(𝐁 + c)}` and `e^{ia𝐁}` differ by at most `K_J c₀(g + (b + c₀)²)`, `K_J = 2^{26}√N`. -/
theorem norm_current_shift_le (hG : G.LieInput) (ha : 0 < a) {W : Set (Site n)} {B : Form1 N n} {c : Fin 4 → Mat}
    {b c₀ g : ℝ} (hb : ∀ μ, ∀ x ∈ bondsOf W μ, ‖B μ x‖ ≤ b)
    (hg : ∀ μ ν x, PlaqIn W μ ν x → ‖B ν (x + unit n μ) - B ν x‖ ≤ a * g) (hc : ∀ μ, ‖c μ‖ ≤ c₀)
    (hab : a * b ≤ 1 / 512) (hac : a * c₀ ≤ 1 / 512) {μ : Fin 4} {x : Site n}
    (hx : ∀ ν, ν ≠ μ → PlaqIn W μ ν x ∧ PlaqIn W μ ν (x - unit n ν)) :
    ‖current (a : ℂ) hG (expMul (a : ℂ) (fun μ x => B μ x + c μ) 1) μ x -
        current (a : ℂ) hG (expMul (a : ℂ) B 1) μ x‖ ≤
      2 ^ 26 * Real.sqrt N * c₀ * (g + (b + c₀) ^ 2) := by
  have hc0 : 0 ≤ c₀ := (norm_nonneg _).trans (hc 0)
  have hs1 : (1 : ℝ) ≤ Real.sqrt N :=
    Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hac' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set K : ℝ := 3 * 2 ^ 17 * Real.sqrt N with hK
  have hK0 : 0 ≤ K := by positivity
  set U := expMul (a : ℂ) B 1 with hU
  set U' := expMul (a : ℂ) (fun μ x => B μ x + c μ) 1 with hU'
  -- one direction `ν`
  have key : ∀ ν, ν ≠ μ → ‖Dbw (a : ℂ) U' ν (curv (a : ℂ) hG U' ν μ) x - Dbw (a : ℂ) U ν (curv (a : ℂ) hG U ν μ) x‖ ≤
      c₀ * ((K + 48 * Real.sqrt N) * g + (8 * K + 768 * Real.sqrt N) * (b + c₀) ^ 2) := fun ν hν => by
    obtain ⟨⟨p1, p2, p3, p4⟩, ⟨q1, q2, q3, q4⟩⟩ := hx ν hν
    have e1 : x - unit n ν + unit n ν = x := sub_add_cancel _ _
    have e2 : x - unit n ν + unit n μ + unit n ν = x + unit n μ := by abel
    have e3 : x + unit n ν + unit n μ = x + unit n μ + unit n ν := by abel
    have e4 : x - unit n ν + unit n ν + unit n μ = x + unit n μ := by abel
    rw [e1] at q3
    rw [e2] at q4
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb μ x ⟨p1, p2⟩)
    have hg0 : 0 ≤ g := by
      have := (norm_nonneg _).trans (hg μ ν x ⟨p1, p2, p3, p4⟩)
      exact nonneg_of_mul_nonneg_right this ha
    set z := plaqArg a B ν μ x with hz
    set z' := plaqArg a B ν μ (x - unit n ν) with hz'
    set w := shiftArg a c ν μ with hw
    have hsm : ∀ {X : Mat} {r : ℝ}, ‖X‖ ≤ r → ‖(a : ℂ) • X‖ ≤ a * r := fun h => by
      rw [norm_real_smul ha.le]; exact mul_le_mul_of_nonneg_left h ha.le
    have nz : ‖z‖ ≤ a * b := norm_four_le (hsm (hb ν x ⟨p1, p3⟩)) (hsm (hb μ _ ⟨p3, by rw [e3]; exact p4⟩))
      (hsm (hb ν _ ⟨p2, p4⟩)) (hsm (hb μ x ⟨p1, p2⟩))
    have nz' : ‖z'‖ ≤ a * b := norm_four_le (hsm (hb ν _ ⟨q1, by rw [e1]; exact q3⟩))
      (hsm (hb μ _ ⟨by rw [e1]; exact q3, by rw [e4]; exact q4⟩)) (hsm (hb ν _ ⟨q2, by rw [e2]; exact q4⟩))
      (hsm (hb μ _ ⟨q1, q2⟩))
    have nw : ‖w‖ ≤ a * c₀ := norm_four_le (hsm (hc ν)) (hsm (hc μ)) (hsm (hc ν)) (hsm (hc μ))
    -- the difference of the two points
    have hsub : ∀ {X Y : Mat} {r : ℝ}, ‖X - Y‖ ≤ r → ‖(a : ℂ) • X - (a : ℂ) • Y‖ ≤ a * r := fun h => by
      rw [← smul_sub]; exact hsm h
    have g1 : ‖B ν x - B ν (x - unit n ν)‖ ≤ a * g := by
      have := hg ν ν (x - unit n ν) ⟨q1, by rw [e1]; exact q3, by rw [e1]; exact q3, by rw [e1]; exact p3⟩
      rwa [e1] at this
    have g2 : ‖B μ (x + unit n ν) - B μ (x - unit n ν + unit n ν)‖ ≤ a * g := by
      rw [e1]; exact hg ν μ x ⟨p1, p3, p2, by rw [e3]; exact p4⟩
    have g3 : ‖B ν (x + unit n μ) - B ν (x - unit n ν + unit n μ)‖ ≤ a * g := by
      have := hg ν ν (x - unit n ν + unit n μ) ⟨q2, by rw [e2]; exact q4, by rw [e2]; exact q4, by rw [e2]; exact p4⟩
      rwa [e2] at this
    have g4 : ‖B μ x - B μ (x - unit n ν)‖ ≤ a * g := by
      have := hg ν μ (x - unit n ν) ⟨q1, by rw [e1]; exact q3, q2, by rw [e4]; exact q4⟩
      rwa [e1] at this
    have nu : ‖z - z'‖ ≤ a * (a * g) := norm_four_le (hsub g1) (hsub g2) (hsub g3) (hsub g4)
    have nu' : ‖z - z'‖ < 1 / 128 := ((norm_sub_le _ _).trans (add_le_add nz nz')).trans_lt (by linarith only [hab])
    have nzl : ‖z‖ < 1 / 128 := nz.trans_lt (by linarith only [hab])
    have nzl' : ‖z'‖ < 1 / 128 := nz'.trans_lt (by linarith only [hab])
    have nwl : ‖w‖ < 1 / 128 := nw.trans_lt (by linarith only [hac])
    -- the four curvatures
    have c1 : curv (a : ℂ) hG U ν μ x = ((a : ℂ) ^ 2)⁻¹ • plaqFun hG z := curv_expMul_one hG B ν μ x
    have c2 : curv (a : ℂ) hG U ν μ (x - unit n ν) = ((a : ℂ) ^ 2)⁻¹ • plaqFun hG z' := curv_expMul_one hG B ν μ _
    have c3 : curv (a : ℂ) hG U' ν μ x = ((a : ℂ) ^ 2)⁻¹ • plaqFun hG (z + w) := by
      rw [hU', curv_expMul_one, plaqArg_shift]
    have c4 : curv (a : ℂ) hG U' ν μ (x - unit n ν) = ((a : ℂ) ^ 2)⁻¹ • plaqFun hG (z' + w) := by
      rw [hU', curv_expMul_one, plaqArg_shift]
    set F := curv (a : ℂ) hG U ν μ (x - unit n ν) with hF
    set F₀ := curv (a : ℂ) hG U ν μ x with hF₀
    set F' := curv (a : ℂ) hG U' ν μ (x - unit n ν) with hF'
    set F₀' := curv (a : ℂ) hG U' ν μ x with hF₀'
    have ha2 : ∀ X : Mat, ‖((a : ℂ) ^ 2)⁻¹ • X‖ = ‖X‖ / a ^ 2 := fun X => by
      rw [norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le, inv_mul_eq_div]
    have a2 : 0 < a ^ 2 := by positivity
    have d1 : ‖F' - F‖ ≤ K * c₀ * (b + c₀) := by
      rw [c4, c2, ← smul_sub, ha2, div_le_iff₀ a2]
      refine (norm_plaqFun_add_sub_le hG nzl' nwl (plaqLin_shiftArg c ν μ)).trans ?_
      have h1 := mul_le_mul_of_nonneg_left nw hK0
      have h2 : ‖z'‖ + ‖w‖ ≤ a * b + a * c₀ := add_le_add nz' nw
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
    have d2 : ‖(F₀' - F₀) - (F' - F)‖ ≤ K * a * c₀ * g := by
      rw [c4, c2, c3, c1, ← smul_sub, ← smul_sub, ← smul_sub, ha2, div_le_iff₀ a2]
      have h1 := norm_plaqFun_second_diff_le hG (z := z') (u := z - z') (w := w) nzl'.le nu' nwl
      have h2 : z' + (z - z') = z := add_sub_cancel _ _
      rw [h2] at h1
      have h3 : plaqFun hG (z + w) - plaqFun hG z - (plaqFun hG (z' + w) - plaqFun hG z') =
          plaqFun hG (z + w) - plaqFun hG z - plaqFun hG (z' + w) + plaqFun hG z' := by abel
      rw [h3]
      refine h1.trans ?_
      have h4 := mul_le_mul_of_nonneg_left nu hK0
      exact (mul_le_mul h4 nw (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have d3 : ‖F‖ ≤ 6 * Real.sqrt N * g + 96 * Real.sqrt N * b ^ 2 := by
      rw [c2, ha2, div_le_iff₀ a2]
      have h1 := norm_plaqFun_sub_le hG (z := z') (nzl'.le.trans (by norm_num))
      have h2 : ‖plaqLin z'‖ ≤ 2 * (a * (a * g)) := by
        have h5 : ‖B μ x - B μ (x - unit n ν)‖ ≤ a * g := g4
        have h6 : ‖B ν (x - unit n ν + unit n μ) - B ν (x - unit n ν)‖ ≤ a * g :=
          hg μ ν (x - unit n ν) ⟨q1, q2, by rw [e1]; exact q3, by rw [e2]; exact q4⟩
        have e5 : plaqLin z' = ((a : ℂ) • B μ x - (a : ℂ) • B μ (x - unit n ν)) -
            ((a : ℂ) • B ν (x - unit n ν + unit n μ) - (a : ℂ) • B ν (x - unit n ν)) := by
          show (a : ℂ) • B ν (x - unit n ν) + (a : ℂ) • B μ (x - unit n ν + unit n ν) -
            (a : ℂ) • B ν (x - unit n ν + unit n μ) - (a : ℂ) • B μ (x - unit n ν) = _
          rw [e1]; abel
        rw [e5]
        exact ((norm_sub_le _ _).trans (add_le_add (hsub h5) (hsub h6))).trans_eq (by ring)
      have h3 := norm_piProj_le_sqrt hG (plaqLin z')
      have h4 : ‖plaqFun hG z'‖ ≤ ‖plaqFun hG z' - piProj hG (plaqLin z')‖ + ‖piProj hG (plaqLin z')‖ := by
        have := norm_add_le (plaqFun hG z' - piProj hG (plaqLin z')) (piProj hG (plaqLin z'))
        rwa [sub_add_cancel] at this
      have h7 : 96 * Real.sqrt N * ‖z'‖ ^ 2 ≤ 96 * Real.sqrt N * (a * b) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nz' 2) (by positivity)
      have h8 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * Real.sqrt N by positivity)
      calc _ ≤ 96 * Real.sqrt N * (a * b) ^ 2 + 3 * Real.sqrt N * (2 * (a * (a * g))) :=
            h4.trans (add_le_add (h1.trans h7) (h3.trans h8))
        _ = _ := by ring
    -- the transports
    set X := -((a : ℂ) • B ν (x - unit n ν)) with hX
    set X' := -((a : ℂ) • (B ν (x - unit n ν) + c ν)) with hX'
    have hbν : ‖B ν (x - unit n ν)‖ ≤ b := hb ν _ ⟨q1, by rw [e1]; exact q3⟩
    have nX : ‖X‖ ≤ a * b := by rw [hX, norm_neg]; exact hsm hbν
    have nX' : ‖X'‖ ≤ a * (b + c₀) := by
      rw [hX', norm_neg]; exact hsm ((norm_add_le _ _).trans (add_le_add hbν (hc ν)))
    have nXX : ‖X' - X‖ ≤ a * c₀ := by
      have : X' - X = -((a : ℂ) • c ν) := by rw [hX, hX', smul_add]; abel
      rw [this, norm_neg]; exact hsm (hc ν)
    have v1 : U.val ⟨x, ν, false⟩ = expU (Complex.I • X) := by
      show (U ν (x - unit n ν))⁻¹ = _
      rw [hU, expMul_one_apply, expU_inv, hX, smul_neg]
    have v2 : U'.val ⟨x, ν, false⟩ = expU (Complex.I • X') := by
      show (U' ν (x - unit n ν))⁻¹ = _
      rw [hU', expMul_one_apply, expU_inv, hX', smul_neg]
    have sX : ‖X‖ ≤ 1 / 32 := nX.trans (hab.trans (by norm_num))
    have sX' : ‖X'‖ ≤ 1 / 32 := nX'.trans (by rw [mul_add]; linarith only [hab, hac])
    have a1 := norm_Ad_exp_sub_le sX' (F' - F)
    have a3 := norm_Ad_exp_sub_Ad_exp_le sX sX' F
    have e6 : Dbw (a : ℂ) U' ν (curv (a : ℂ) hG U' ν μ) x - Dbw (a : ℂ) U ν (curv (a : ℂ) hG U ν μ) x =
        (a : ℂ)⁻¹ • ((Ad (expU (Complex.I • X')) (F' - F) - (F' - F)) - ((F₀' - F₀) - (F' - F)) +
          (Ad (expU (Complex.I • X')) F - Ad (expU (Complex.I • X)) F)) := by
      show (a : ℂ)⁻¹ • (Ad (U'.val ⟨x, ν, false⟩) F' - F₀') - (a : ℂ)⁻¹ • (Ad (U.val ⟨x, ν, false⟩) F - F₀) = _
      rw [v1, v2, ← smul_sub, Ad_sub]
      congr 1
      abel
    rw [e6, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha]
    have t1 : 6 * ‖X'‖ * ‖F' - F‖ ≤ 6 * (a * (b + c₀)) * (K * c₀ * (b + c₀)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left nX' (by norm_num)) d1 (norm_nonneg _) (by positivity)
    have t2 : 8 * ‖X' - X‖ * ‖F‖ ≤ 8 * (a * c₀) * (6 * Real.sqrt N * g + 96 * Real.sqrt N * b ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left nXX (by norm_num)) d3 (norm_nonneg _) (by positivity)
    have t3 : 8 * (a * c₀) * (96 * Real.sqrt N * b ^ 2) ≤ 8 * (a * c₀) * (96 * Real.sqrt N * (b + c₀) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hb0 (le_add_of_nonneg_right hc0) 2) (by positivity)) (by positivity)
    have t4 : 0 ≤ a * c₀ * K * (b + c₀) ^ 2 := by positivity
    have n1 := norm_add_le ((Ad (expU (Complex.I • X')) (F' - F) - (F' - F)) - ((F₀' - F₀) - (F' - F)))
      (Ad (expU (Complex.I • X')) F - Ad (expU (Complex.I • X)) F)
    have n2 := norm_sub_le (Ad (expU (Complex.I • X')) (F' - F) - (F' - F)) ((F₀' - F₀) - (F' - F))
    calc _ ≤ 6 * (a * (b + c₀)) * (K * c₀ * (b + c₀)) + K * a * c₀ * g +
          (8 * (a * c₀) * (6 * Real.sqrt N * g) + 8 * (a * c₀) * (96 * Real.sqrt N * (b + c₀) ^ 2)) := by
          rw [mul_add (8 * (a * c₀))] at t2
          linarith only [n1, n2, a1, a3, t1, t2, t3, d2]
      _ ≤ _ := by
          have : a * (c₀ * ((K + 48 * Real.sqrt N) * g + (8 * K + 768 * Real.sqrt N) * (b + c₀) ^ 2)) =
            6 * (a * (b + c₀)) * (K * c₀ * (b + c₀)) + K * a * c₀ * g +
              (8 * (a * c₀) * (6 * Real.sqrt N * g) + 8 * (a * c₀) * (96 * Real.sqrt N * (b + c₀) ^ 2)) +
                2 * (a * c₀ * K * (b + c₀) ^ 2) := by ring
          rw [this]; linarith only [t4]
  -- the sum over the three directions
  obtain ⟨ν₀, hν₀⟩ : ∃ ν : Fin 4, ν ≠ μ := exists_ne μ
  have hg0 : 0 ≤ g := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hg μ ν₀ x (hx ν₀ hν₀).1)) ha
  set T := c₀ * ((K + 48 * Real.sqrt N) * g + (8 * K + 768 * Real.sqrt N) * (b + c₀) ^ 2) with hT
  have hT0 : 0 ≤ T := by positivity
  have e7 : current (a : ℂ) hG U' μ x - current (a : ℂ) hG U μ x = ∑ ν, if ν ≠ μ then
      Dbw (a : ℂ) U' ν (curv (a : ℂ) hG U' ν μ) x - Dbw (a : ℂ) U ν (curv (a : ℂ) hG U ν μ) x else 0 := by
    simp only [current, Ds2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · rfl
    · exact sub_zero _
  rw [e7]
  have h9 : ∀ ν ∈ (Finset.univ : Finset (Fin 4)), ‖(if ν ≠ μ then
      Dbw (a : ℂ) U' ν (curv (a : ℂ) hG U' ν μ) x - Dbw (a : ℂ) U ν (curv (a : ℂ) hG U ν μ) x else 0)‖ ≤ T :=
    fun ν _ => by
      split_ifs with h
      · exact key ν h
      · rw [norm_zero]; exact hT0
  refine (norm_sum_le_of_le _ h9).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have u1 : 0 ≤ Real.sqrt N * c₀ * g := by positivity
  have u2 : 0 ≤ Real.sqrt N * c₀ * (b + c₀) ^ 2 := by positivity
  have e8 : ((4 : ℕ) : ℝ) * T = (4 * (3 * 2 ^ 17 + 48)) * (Real.sqrt N * c₀ * g) +
      (4 * (8 * (3 * 2 ^ 17) + 768)) * (Real.sqrt N * c₀ * (b + c₀) ^ 2) := by
    rw [hT, hK]; push_cast; ring
  rw [e8]
  have e9 : 2 ^ 26 * Real.sqrt N * c₀ * (g + (b + c₀) ^ 2) = 2 ^ 26 * (Real.sqrt N * c₀ * g) +
      2 ^ 26 * (Real.sqrt N * c₀ * (b + c₀) ^ 2) := by ring
  rw [e9]
  linarith only [u1, u2]

end Current

end CoreLean.WilsonLoop

end
