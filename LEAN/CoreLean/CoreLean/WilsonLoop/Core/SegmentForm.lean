module

public import CoreLean.WilsonLoop.Core.CurrentTwoForms
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryComplexified

/-!
# The linear continuation of a form from a complex pair to real pairs

Core, `def:evaluation-pairs`(ii), `prop:chain-membership`(iii): a pair of a chain is joined to real pairs by a holomorphic family.  The last move of a chain is known at the pair only, by a form `H` with values in `𝔤^c`.  With the hermitian adjoint `H^*`, the form
`H_z = ½(1 - iz)H + ½(1 + iz)H^*` is `H` at `z = i`, has values in `𝔤` at real `z`, and is a convex combination of `H` and `H^*` on the segment from `-i` to `i`.  The operators of a gauge field `U` commute with the adjoint, so that `N_U(H_z)` and `‖D^*_U D_U H_z‖` are at most those of `H` on the
segment.  By the expansion of the current, the current of `e^{ia₀H_z}W'` against that of `W'` is therefore bounded by that of `e^{ia₀H}W` against that of `W`, for moves `W`, `W'` of `U`.

## Main statements

* `segmentForm`, `segmentForm_I`, `segmentForm_mem_lie`, `unitNorm_segmentForm_le`.
* `pow_mul_norm_Ds2_D1_expMul_sub_le`: the operator `D^*D` at a move of a gauge field.
* `pow_mul_norm_current_segmentForm_sub_le`.

## References

* Core `def:evaluation-pairs`, `prop:chain-membership`, `eq:current-expansion`, `prop:chain-excess`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Transports LatticePaths LatticeKappa SmallFieldDecay

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-! ### The adjoint and the segment -/

/-- The hermitian adjoint of a `1`-form, value by value. -/
def adjointForm {n : ℕ} (H : Form1 N n) : Form1 N n := fun μ x ↦ (H μ x).conjTranspose

/-- **The linear continuation** `H_z = ½(1 - iz)H + ½(1 + iz)H^*` (Core, `def:evaluation-pairs`(ii)). -/
def segmentForm {n : ℕ} (H : Form1 N n) (z : ℂ) : Form1 N n := ((1 - Complex.I * z) / 2) • H + ((1 + Complex.I * z) / 2) • adjointForm H

theorem segmentForm_I {n : ℕ} (H : Form1 N n) : segmentForm H Complex.I = H := by
  have h₁ : (1 - Complex.I * Complex.I) / 2 = 1 := by rw [Complex.I_mul_I]; norm_num
  have h₂ : (1 + Complex.I * Complex.I) / 2 = 0 := by rw [Complex.I_mul_I]; norm_num
  rw [segmentForm, h₁, h₂, one_smul, zero_smul, add_zero]

/-- On the segment from `-i` to `i` the continuation is a convex combination. -/
theorem segmentForm_mul_I {n : ℕ} (H : Form1 N n) (y : ℝ) : segmentForm H (y * Complex.I) = (((1 + y) / 2 : ℝ) : ℂ) • H + (((1 - y) / 2 : ℝ) : ℂ) • adjointForm H := by
  have h : Complex.I * (y * Complex.I) = -(y : ℂ) := by rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]
  rw [segmentForm, h]
  push_cast
  congr 2 <;> ring

theorem segmentForm_mem_lieC (hG : G.LieInput) {n : ℕ} {H : Form1 N n} {μ : Fin 4} {x : Site n} (h : H μ x ∈ G.lieC) (z : ℂ) : segmentForm H z μ x ∈ G.lieC :=
  (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ h) ((G.lieCSubmodule hG).smul_mem _ (GaugeGroup.conjTranspose_mem_lieC h))

/-- At real `z` the continuation has values in `𝔤`. -/
theorem segmentForm_mem_lie (hG : G.LieInput) {n : ℕ} {H : Form1 N n} {μ : Fin 4} {x : Site n} (h : H μ x ∈ G.lieC) (r : ℝ) : segmentForm H r μ x ∈ G.lie := by
  refine GaugeGroup.mem_lie_of_mem_lieC_of_conjTranspose_eq (segmentForm_mem_lieC hG h r) ?_
  have h₁ : star ((1 - Complex.I * r) / 2) = (1 + Complex.I * r) / 2 := by simp [Complex.conj_ofReal]
  have h₂ : star ((1 + Complex.I * r) / 2) = (1 - Complex.I * r) / 2 := by simp [Complex.conj_ofReal, sub_eq_add_neg]
  change (((1 - Complex.I * r) / 2) • H μ x + ((1 + Complex.I * r) / 2) • (H μ x).conjTranspose).conjTranspose = ((1 - Complex.I * r) / 2) • H μ x + ((1 + Complex.I * r) / 2) • (H μ x).conjTranspose
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, h₁, h₂, add_comm]

/-- The continuation is holomorphic, value by value. -/
theorem analyticAt_segmentForm {n : ℕ} (H : Form1 N n) (μ : Fin 4) (x : Site n) (z : ℂ) : AnalyticAt ℂ (fun z ↦ segmentForm H z μ x) z := by
  change AnalyticAt ℂ (fun z ↦ ((1 - Complex.I * z) / 2) • H μ x + ((1 + Complex.I * z) / 2) • (H μ x).conjTranspose) z
  have h : AnalyticAt ℂ (fun z ↦ Complex.I * z) z := analyticAt_const.mul analyticAt_id
  exact (((analyticAt_const.sub h).div_const).smul analyticAt_const).add (((analyticAt_const.add h).div_const).smul analyticAt_const)

variable [NeZero N] {U : Config N S.size} {H A A' : Form1 N S.size} {a τ κ : ℝ} {x : Site S.size} {μ ν : Fin 4}

omit [NeZero N] in
/-- The covariant differences at a gauge field commute with the adjoint. -/
theorem Dfw_conjTranspose (hU : IsGField G U) (ν : Fin 4) (l : Form0 N S.size) (x : Site S.size) :
    Dfw (S.spacing 0 : ℂ) U ν (fun y ↦ (l y).conjTranspose) x = (Dfw (S.spacing 0 : ℂ) U ν l x).conjTranspose := by
  rw [Dfw, Dfw, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Ad_conjTranspose (G.unitary _ (hU ν x)), star_inv₀, Complex.star_def, Complex.conj_ofReal]

omit [NeZero N] in
theorem Dbw_conjTranspose (hU : IsGField G U) (ν : Fin 4) (l : Form0 N S.size) (x : Site S.size) :
    Dbw (S.spacing 0 : ℂ) U ν (fun y ↦ (l y).conjTranspose) x = (Dbw (S.spacing 0 : ℂ) U ν l x).conjTranspose := by
  have h : U.val ⟨x, ν, false⟩ ∈ G.carrier := G.carrier.inv_mem (hU ν (x - unit _ ν))
  rw [Dbw, Dbw, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Ad_conjTranspose (G.unitary _ h), star_inv₀, Complex.star_def, Complex.conj_ofReal]

omit [NeZero N] in
theorem unitNorm_adjointForm (hU : IsGField G U) : unitNorm U (adjointForm H) a x = unitNorm U H a x := by
  have h₁ : ‖fun μ ↦ adjointForm H μ x‖ = ‖fun μ ↦ H μ x‖ := Pi.norm_congr fun μ ↦ Matrix.l2_opNorm_conjTranspose (H μ x)
  have h₂ : ‖fun i ↦ gradU (S.spacing 0 : ℂ) U (adjointForm H) i x‖ = ‖fun i ↦ gradU (S.spacing 0 : ℂ) U H i x‖ := Pi.norm_congr fun i ↦ by
    change ‖Dfw _ U i.1 (fun y ↦ (H i.2 y).conjTranspose) x‖ = ‖Dfw _ U i.1 (H i.2) x‖
    rw [Dfw_conjTranspose hU, Matrix.l2_opNorm_conjTranspose]
  rw [unitNorm, unitNorm, h₁, h₂]

omit [NeZero N] in
/-- **The continuation is as small as the form** on the segment from `-i` to `i`. -/
theorem unitNorm_segmentForm_le (hU : IsGField G U) (ha : 0 ≤ a) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : unitNorm U (segmentForm H (y * Complex.I)) a x ≤ unitNorm U H a x := by
  have h₀ : unitNorm U (0 : Form1 N S.size) a x = 0 := unitNorm_zero
  have h₁ := unitNorm_add_smul_le (U := U) (c := 0) (x := x) ha H (((1 + y) / 2 : ℝ) : ℂ)
  have h₂ := unitNorm_add_smul_le (U := U) (c := (((1 + y) / 2 : ℝ) : ℂ) • H) (x := x) ha (adjointForm H) (((1 - y) / 2 : ℝ) : ℂ)
  rw [zero_add, h₀, zero_add, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hy.1])] at h₁
  rw [unitNorm_adjointForm hU, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hy.2])] at h₂
  rw [segmentForm_mul_I]
  linarith only [h₁, h₂]

omit [NeZero N] in
/-- The operator `D^*_U D_U` of a gauge field commutes with the adjoint. -/
theorem Ds2_D1_adjointForm (hU : IsGField G U) (μ : Fin 4) (x : Site S.size) :
    Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U (adjointForm H)) μ x = (Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U H) μ x).conjTranspose := by
  have h₁ (ν κ : Fin 4) : D1 (S.spacing 0 : ℂ) U (adjointForm H) ν κ = fun y ↦ (D1 (S.spacing 0 : ℂ) U H ν κ y).conjTranspose := funext fun y ↦ by
    rw [D1, D1, Matrix.conjTranspose_sub, ← Dfw_conjTranspose hU, ← Dfw_conjTranspose hU]
    rfl
  rw [Ds2, Ds2, Matrix.conjTranspose_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs with h
  · rw [h₁, Dbw_conjTranspose hU]
  · rw [Matrix.conjTranspose_zero]

omit [NeZero N] in
theorem norm_Ds2_D1_segmentForm_le (hU : IsGField G U) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site S.size) :
    ‖Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U (segmentForm H (y * Complex.I))) μ x‖ ≤ ‖Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U H) μ x‖ := by
  have h₁ (c d : ℂ) (H' : Form1 N S.size) : D1 (S.spacing 0 : ℂ) U (c • H + d • H') = c • D1 (S.spacing 0 : ℂ) U H + d • D1 (S.spacing 0 : ℂ) U H' := by
    funext ν κ y
    rw [D1_add, D1_smul, D1_smul]
    rfl
  have h₂ (c d : ℂ) (K K' : Form2 N S.size) : Ds2 (S.spacing 0 : ℂ) U (c • K + d • K') μ x = c • Ds2 (S.spacing 0 : ℂ) U K μ x + d • Ds2 (S.spacing 0 : ℂ) U K' μ x := by
    rw [Ds2_add, Ds2_smul, Ds2_smul]
    rfl
  rw [segmentForm_mul_I, h₁, h₂, Ds2_D1_adjointForm hU]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Matrix.l2_opNorm_conjTranspose, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hy.1]), Real.norm_of_nonneg (by linarith only [hy.2])]
  linarith only []

/-! ### The operator `D^*D` at a move of a gauge field -/

omit [NeZero N] in
/-- The difference of two adjoint actions `Ad_{e^{iX'}}Z' - Z'` and `Ad_{e^{iX}}Z - Z`. -/
private theorem norm_Ad_exp_sub_sub_le {X X' Z Z' : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 32) (hX' : ‖X'‖ ≤ 1 / 32) :
    ‖(Ad (expU (Complex.I • X')) Z' - Z') - (Ad (expU (Complex.I • X)) Z - Z)‖ ≤ 6 * ‖X'‖ * ‖Z' - Z‖ + 8 * ‖X' - X‖ * ‖Z‖ := by
  have e : (Ad (expU (Complex.I • X')) Z' - Z') - (Ad (expU (Complex.I • X)) Z - Z) = (Ad (expU (Complex.I • X')) (Z' - Z) - (Z' - Z)) + (Ad (expU (Complex.I • X')) Z - Ad (expU (Complex.I • X)) Z) := by
    rw [Ad_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_Ad_exp_sub_le hX' _) (norm_Ad_exp_sub_Ad_exp_le hX hX' _))

omit [NeZero N] in
/-- **The backward difference of the change of a covariant difference**, in a unit `a`: `a³‖D^*_{U,ν}(D_{e^{ia₀A}U,κ} - D_{U,κ})H_λ(x)‖ ≤ 34τk`, for `N(A; ·) ≤ τ ≤ 1/32` and `N(H; ·) ≤ k` at `x` and `x - e_ν`. -/
theorem pow_mul_norm_Dbw_Dfw_expMul_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a) {k : ℝ} (hτ : τ ≤ 1 / 32) (hA : ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U A a y ≤ τ)
    (hH : ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U H a y ≤ k) (p q : Fin 4) :
    a ^ 3 * ‖Dbw (S.spacing 0 : ℂ) U ν (fun y ↦ Dfw (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) p (H q) y - Dfw (S.spacing 0 : ℂ) U p (H q) y) x‖ ≤ 34 * τ * k := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hc : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
  have nsm (Z : Matrix (Fin N) (Fin N) ℂ) : ‖(S.spacing 0 : ℂ) • Z‖ = S.spacing 0 * ‖Z‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hx₀ : x ∈ ({x, x - unit _ ν} : Finset (Site S.size)) := mem_insert_self _ _
  have hy₀ : x - unit _ ν ∈ ({x, x - unit _ ν} : Finset (Site S.size)) := mem_insert_of_mem (mem_singleton_self _)
  have hτ₀ : 0 ≤ τ := (unitNorm_nonneg ha'.le).trans (hA x hx₀)
  have hk₀ : 0 ≤ k := (unitNorm_nonneg ha'.le).trans (hH x hx₀)
  -- the values and the first differences
  have val {c : Form1 N S.size} {m : ℝ} {y : Site S.size} (h : unitNorm U c a y ≤ m) (i : Fin 4) : ‖c i y‖ ≤ m / a := (le_div_iff₀' ha').2 ((mul_norm_le_unitNorm ha'.le i).trans h)
  have dif {c : Form1 N S.size} {m : ℝ} {y : Site S.size} (h : unitNorm U c a y ≤ m) (i j : Fin 4) : ‖Dfw (S.spacing 0 : ℂ) U i (c j) y‖ ≤ m / a ^ 2 :=
    (le_div_iff₀' (by positivity)).2 ((sq_mul_norm_gradU_le_unitNorm ha'.le (i, j)).trans h)
  -- the transported value of the form is its value and a difference
  obtain ⟨Q, hQ⟩ : ∃ Q : Site S.size → Matrix (Fin N) (Fin N) ℂ, ∀ y, Q y = Ad (U p y) (H q (y + unit _ p)) := ⟨_, fun _ ↦ rfl⟩
  have hQ' (y : Site S.size) : Q y = H q y + (S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) U p (H q) y := by rw [hQ, Dfw, smul_inv_smul₀ hc, add_sub_cancel]
  have hE (y : Site S.size) : Dfw (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) p (H q) y - Dfw (S.spacing 0 : ℂ) U p (H q) y =
      (S.spacing 0 : ℂ)⁻¹ • (Ad (expU (Complex.I • (S.spacing 0 : ℂ) • A p y)) (Q y) - Q y) := by
    rw [Dfw, Dfw, ← smul_sub, sub_sub_sub_cancel_right, expMul, Ad_mul, ← hQ, mul_smul]
  obtain ⟨w, hw⟩ : ∃ w, w = U.val ⟨x, ν, false⟩ := ⟨_, rfl⟩
  have hwG : w ∈ G.carrier := hw ▸ G.carrier.inv_mem (hU ν (x - unit _ ν))
  have hback (l : Form0 N S.size) : ‖Ad w (l (x - unit _ ν)) - l x‖ = S.spacing 0 * ‖Dfw (S.spacing 0 : ℂ) U ν l (x - unit _ ν)‖ := by
    have e₁ : (S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) U ν l (x - unit _ ν) = Ad w⁻¹ (l x) - l (x - unit _ ν) := by
      rw [Dfw, smul_inv_smul₀ hc, sub_add_cancel, hw]
      rfl
    rw [← nsm, e₁, ← CoreLean.SmallPlaquettes.norm_Ad_unitary G hwG (Ad w⁻¹ (l x) - l (x - unit _ ν)), Ad_sub, ← Ad_mul, mul_inv_cancel, Ad_one, norm_sub_rev]
  -- the two factors of the difference
  have hX : ‖(S.spacing 0 : ℂ) • A p x‖ ≤ 1 / 32 := by
    rw [nsm]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (((mul_norm_le_unitNorm ha'.le p).trans (hA x hx₀)).trans hτ)
  have hX' : ‖Ad w ((S.spacing 0 : ℂ) • A p (x - unit _ ν))‖ ≤ S.spacing 0 * (τ / a) := by
    rw [CoreLean.SmallPlaquettes.norm_Ad_unitary G hwG, nsm]
    exact mul_le_mul_of_nonneg_left (val (hA _ hy₀) p) h₀.le
  have hX'' : ‖Ad w ((S.spacing 0 : ℂ) • A p (x - unit _ ν))‖ ≤ 1 / 32 := by
    refine hX'.trans ((mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_)
    rwa [mul_div_cancel₀ _ ha'.ne']
  have hdX : ‖Ad w ((S.spacing 0 : ℂ) • A p (x - unit _ ν)) - (S.spacing 0 : ℂ) • A p x‖ ≤ S.spacing 0 * (S.spacing 0 * (τ / a ^ 2)) := by
    rw [Ad_smul, ← smul_sub, nsm, hback]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dif (hA _ hy₀) ν p) h₀.le) h₀.le
  have hq₁ : S.spacing 0 * (k / a ^ 2) ≤ k / a := by
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq ?_
    field_simp
  have hZ : ‖Q x‖ ≤ 2 * (k / a) := by
    rw [hQ']
    refine (norm_add_le _ _).trans ?_
    rw [nsm]
    linarith only [val (hH _ hx₀) q, mul_le_mul_of_nonneg_left (dif (hH _ hx₀) p q) h₀.le, hq₁]
  have hdZ : ‖Ad w (Q (x - unit _ ν)) - Q x‖ ≤ 3 * (S.spacing 0 * (k / a ^ 2)) := by
    have e₁ : Ad w (Q (x - unit _ ν)) - Q x = (Ad w (H q (x - unit _ ν)) - H q x) + (Ad w ((S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) U p (H q) (x - unit _ ν)) - (S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) U p (H q) x) := by
      rw [hQ', hQ', Ad_add]
      abel
    rw [e₁]
    refine (norm_add_le _ _).trans ((add_le_add_right (norm_sub_le _ _) _).trans ?_)
    rw [hback, CoreLean.SmallPlaquettes.norm_Ad_unitary G hwG, nsm, nsm]
    linarith only [mul_le_mul_of_nonneg_left (dif (hH _ hy₀) ν q) h₀.le, mul_le_mul_of_nonneg_left (dif (hH _ hy₀) p q) h₀.le, mul_le_mul_of_nonneg_left (dif (hH _ hx₀) p q) h₀.le]
  have e₂ : Dbw (S.spacing 0 : ℂ) U ν (fun y ↦ Dfw (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) p (H q) y - Dfw (S.spacing 0 : ℂ) U p (H q) y) x =
      (S.spacing 0 : ℂ)⁻¹ • (S.spacing 0 : ℂ)⁻¹ • ((Ad (expU (Complex.I • Ad w ((S.spacing 0 : ℂ) • A p (x - unit _ ν)))) (Ad w (Q (x - unit _ ν))) - Ad w (Q (x - unit _ ν))) -
        (Ad (expU (Complex.I • (S.spacing 0 : ℂ) • A p x)) (Q x) - Q x)) := by
    rw [Dbw, ← hw, hE, hE, Ad_smul, ← smul_sub, Ad_sub, ← Ad_smul w Complex.I, ← expU_conj, ← Ad_mul, ← Ad_mul, inv_mul_cancel_right]
  rw [e₂, norm_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have h₁ := (norm_Ad_exp_sub_sub_le (Z := Q x) (Z' := Ad w (Q (x - unit _ ν))) hX hX'').trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hX' (by norm_num)) hdZ (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hdX (by norm_num)) hZ (norm_nonneg _) (by positivity)))
  calc _ ≤ a ^ 3 * ((S.spacing 0)⁻¹ * ((S.spacing 0)⁻¹ * (6 * (S.spacing 0 * (τ / a)) * (3 * (S.spacing 0 * (k / a ^ 2))) + 8 * (S.spacing 0 * (S.spacing 0 * (τ / a ^ 2))) * (2 * (k / a))))) := by gcongr
    _ = 34 * τ * k := by
      field_simp
      ring

/-- **The operator `D^*D` at a move of a gauge field** (Core `eq:current-expansion`), in a unit `a`: `a³‖(D^*_W D_W - D^*_U D_U)H(x)‖ ≤ 276τk` for `W = e^{ia₀A}U`, `N(A; ·) ≤ τ ≤ 1/32` and `N(H; ·) ≤ k` at `x` and at the sites `x - e_ν`. -/
theorem pow_mul_norm_Ds2_D1_expMul_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a) {k : ℝ} (hτ : τ ≤ 1 / 32) (hA : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U A a y ≤ τ)
    (hH : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U H a y ≤ k) :
    a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) H) μ x - Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U H) μ x‖ ≤ 276 * τ * k := by
  have ha' := (S.spacing_pos 0).trans_le ha
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hτ₀ : 0 ≤ τ := (unitNorm_nonneg ha'.le).trans (hA ν₀ hν₀ x (mem_insert_self _ _))
  have hk₀ : 0 ≤ k := (unitNorm_nonneg ha'.le).trans (hH ν₀ hν₀ x (mem_insert_self _ _))
  have hy₀ (ν : Fin 4) : x - unit _ ν ∈ ({x, x - unit _ ν} : Finset (Site S.size)) := mem_insert_of_mem (mem_singleton_self _)
  -- the change of the divergence
  have h₁ := pow_mul_norm_Ds2_expMul_sub_le (A := A) (μ := μ) (x := x) hU ha (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) H) (k := 3 * k) hτ (fun ν hν ↦ (mul_norm_le_unitNorm ha'.le ν).trans (hA ν hν _ (hy₀ ν))) fun ν hν ↦
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦ D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) H i.1 i.2 (x - unit _ ν)) (ν, μ)) (sq_nonneg a)).trans
      (sq_mul_norm_D1_expMul_le hU ha ((hA ν hν _ (hy₀ ν)).trans hτ) (hH ν hν _ (hy₀ ν)))
  -- the change of the curl
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → Fin 4 → Form0 N S.size, ∀ p q y, E p q y = Dfw (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) p (H q) y - Dfw (S.spacing 0 : ℂ) U p (H q) y := ⟨_, fun _ _ _ ↦ rfl⟩
  have h₂ (ν : Fin 4) (hν : ν ≠ μ) : a ^ 3 * ‖Dbw (S.spacing 0 : ℂ) U ν (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) H ν μ) x - Dbw (S.spacing 0 : ℂ) U ν (D1 (S.spacing 0 : ℂ) U H ν μ) x‖ ≤ 68 * τ * k := by
    have e : Dbw (S.spacing 0 : ℂ) U ν (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) H ν μ) x - Dbw (S.spacing 0 : ℂ) U ν (D1 (S.spacing 0 : ℂ) U H ν μ) x = Dbw (S.spacing 0 : ℂ) U ν (E ν μ) x - Dbw (S.spacing 0 : ℂ) U ν (E μ ν) x := by
      simp only [Dbw, D1, hE, Ad_sub, ← smul_sub]
      congr 1
      abel
    have k₁ (p q : Fin 4) := pow_mul_norm_Dbw_Dfw_expMul_sub_le (ν := ν) (x := x) hU ha hτ (hA ν hν) (hH ν hν) p q
    simp only [← hE] at k₁
    rw [e]
    have k₂ := mul_le_mul_of_nonneg_left (norm_sub_le (Dbw (S.spacing 0 : ℂ) U ν (E ν μ) x) (Dbw (S.spacing 0 : ℂ) U ν (E μ ν) x)) (pow_pos ha' 3).le
    linarith only [k₁ ν μ, k₁ μ ν, k₂]
  have h₃ : a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) H) μ x - Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U H) μ x‖ ≤ 204 * τ * k := by
    rw [Ds2, Ds2, ← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_pos ha' 3).le).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (g := fun ν ↦ if ν ≠ μ then 68 * τ * k else 0) fun ν _ ↦ ?_).trans_eq ?_
    · split_ifs with h
      · exact h₂ ν h
      · rw [sub_zero, norm_zero, mul_zero]
    · rw [← sum_filter, sum_const, filter_ne', card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin]
      norm_num
      ring
  have h₄ := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (Ds2 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) H) μ x)
    (Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) H) μ x) (Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U H) μ x)) (pow_pos ha' 3).le
  linarith only [h₁, h₃, h₄]

/-! ### The currents along the segment -/

/-- The change of the current by a move `e^{ia₀c}` of `W = e^{ia₀A}U` is `D^*_U D_U c` up to `(2048 + 276)Nk`, in a unit `a` (Core `eq:current-expansion`). -/
private theorem pow_mul_norm_current_expMul_sub_Ds2_le (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (hU : IsGField G U) (ha : S.spacing 0 ≤ a) {W : Finset (Site S.size)} {c : Form1 N S.size} {t k : ℝ}
    (hAc : ∀ b ∈ bondsIn W, A b.1 b.2 ∈ G.lieC) (hcc : ∀ b ∈ bondsIn W, c b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn W)
    (hA : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U A a y ≤ τ)
    (hc : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U c a y ≤ k)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (htN : Real.sqrt N * t ≤ 1 / 512) (hτ : τ ≤ 1 / 512) (htτ : t + 10 * τ ≤ 1 / (48 * Real.sqrt N)) (hk : 2 * k ≤ 1 / (48 * Real.sqrt N)) :
    a ^ 3 * ‖(current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) c (expMul (S.spacing 0 : ℂ) A U)) μ x - current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) μ x) -
      Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U c) μ x‖ ≤ 2048 * N * k + 276 * τ * k := by
  have ha' := (S.spacing_pos 0).trans_le ha
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hk₀ : 0 ≤ k := (unitNorm_nonneg ha'.le).trans (hc ν₀ hν₀ x (mem_insert_self _ _))
  have h₁ := pow_mul_norm_currentRemainder_sub_le (c' := 0) (κ := k) hG hGc hU ha hAc hcc (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) hb hA hc (fun _ _ _ _ ↦ unitNorm_zero.trans_le hk₀)
    (fun ν hν y hy ↦ by rw [sub_zero]; exact hc ν hν y hy) hP htN hτ htτ hk
  have h₀ : currentRemainder (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) 0 μ x = 0 := by
    rw [currentRemainder_zero_right]
    rfl
  rw [h₀, sub_zero] at h₁
  have h₂ := pow_mul_norm_Ds2_D1_expMul_sub_le (H := c) hU ha (hτ.trans (by norm_num)) hA hc
  have e : (current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) c (expMul (S.spacing 0 : ℂ) A U)) μ x - current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) μ x) - Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U c) μ x =
      currentRemainder (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) c μ x +
        (Ds2 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c) μ x - Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U c) μ x) := by
    rw [current_expMul _ hG _ c]
    simp only [Pi.add_apply]
    abel
  rw [e]
  have h₃ := mul_le_mul_of_nonneg_left (norm_add_le (currentRemainder (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) c μ x)
    (Ds2 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) c) μ x - Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U c) μ x)) (pow_pos ha' 3).le
  linarith only [h₁, h₂, h₃]

/-- **The currents along the segment** (Core, `prop:chain-membership`(iii), `prop:chain-excess`): let `W = e^{ia₀A}U` and `W' = e^{ia₀A'}U` be two moves of a gauge field, and let `H` be a form with `N_U(H; ·) ≤ k` for which the current of `e^{ia₀H}W` differs from
that of `W` by at most `s` in the unit `a`.  Then the current of `e^{ia₀H_z}W'` differs from that of `W'` by at most `s + 4100Nk`, for `z` on the segment from `-i` to `i`. -/
theorem pow_mul_norm_current_segmentForm_sub_le (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (hU : IsGField G U) (ha : S.spacing 0 ≤ a) {W : Finset (Site S.size)} {t k s y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hAc : ∀ b ∈ bondsIn W, A b.1 b.2 ∈ G.lieC) (hAc' : ∀ b ∈ bondsIn W, A' b.1 b.2 ∈ G.lieC) (hHc : ∀ b ∈ bondsIn W, H b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn W)
    (hA : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U A a y ≤ τ)
    (hA' : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U A' a y ≤ τ)
    (hH : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U H a y ≤ k)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (htN : Real.sqrt N * t ≤ 1 / 512) (hτ : τ ≤ 1 / 512) (htτ : t + 10 * τ ≤ 1 / (48 * Real.sqrt N)) (hk : 2 * k ≤ 1 / (48 * Real.sqrt N))
    (hs' : a ^ 3 * ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) H (expMul (S.spacing 0 : ℂ) A U)) μ x - current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) μ x‖ ≤ s) :
    a ^ 3 * ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) (segmentForm H (y * Complex.I)) (expMul (S.spacing 0 : ℂ) A' U)) μ x - current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A' U) μ x‖ ≤
      s + 4100 * N * k := by
  have ha' := (S.spacing_pos 0).trans_le ha
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hk₀ : 0 ≤ k := (unitNorm_nonneg ha'.le).trans (hH ν₀ hν₀ x (mem_insert_self _ _))
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h₁ := pow_mul_norm_current_expMul_sub_Ds2_le hG hGc hU ha hAc hHc hb hA hH hP htN hτ htτ hk
  have h₂ := pow_mul_norm_current_expMul_sub_Ds2_le hG hGc hU ha hAc' (fun b hb ↦ segmentForm_mem_lieC hG (hHc b hb) (y * Complex.I)) hb hA'
    (fun ν hν z hz ↦ (unitNorm_segmentForm_le hU ha'.le hy).trans (hH ν hν z hz)) hP htN hτ htτ hk
  have h₃ := mul_le_mul_of_nonneg_left (norm_Ds2_D1_segmentForm_le (H := H) hU hy μ x) (pow_pos ha' 3).le
  have h₄ := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' (Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U H) μ x)
    (current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) H (expMul (S.spacing 0 : ℂ) A U)) μ x - current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) μ x)) (pow_pos ha' 3).le
  have h₅ := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' (current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) (segmentForm H (y * Complex.I)) (expMul (S.spacing 0 : ℂ) A' U)) μ x -
    current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A' U) μ x) (Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U (segmentForm H (y * Complex.I))) μ x)) (pow_pos ha' 3).le
  rw [norm_sub_rev (Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U H) μ x)] at h₄
  have h₆ : τ * k ≤ 1 / 512 * k := mul_le_mul_of_nonneg_right hτ hk₀
  have h₇ : k ≤ N * k := le_mul_of_one_le_left hk₀ hN
  linarith only [hs', h₁, h₂, h₃, h₄, h₅, h₆, h₇, hk₀]

end CoreLean.WilsonLoop
