module

public import CoreLean.WilsonLoop.Core.CellCancellationNear
public import CoreLean.WilsonLoop.Core.CellCancellationWeighted
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.AffineOneForm

/-!
# Taylor estimates for one near cell

## Main statement

* `CellHyp.norm_fderiv_cellGauge_le` estimates the derivative in the gauge at a vertex of
  the cell, uniformly in the field, the mesh and the decay rate.

## Implementation notes

`TaylorSize` records a quadratic growth bound on bonds and a uniform envelope for the
coefficients and exterior values. The weighted estimate charges a single error for every
nonempty choice of exterior arguments. Two exterior gradients can cost four powers of
`2 + M`, so the error retains one power beyond the common factor of degree nineteen.

In the Hessian both affine gradients are removed before the mixed terms are estimated.
This gains a power of the mesh in the variation slot.

## References

* Supplement, `lem:cell-cancellation`, `eq:cell-cancellation-weighted`,
  `eq:cell-cancellation-expansion`, `eq:cell-cancellation`.
-/

public section

open Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedNear

open VanishingMoments NearCancellationR

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}
  {Γ : NCGraph q R Ed} {M : ℕ} {h δ r CΦ Φ0 ϑ α α' β : ℝ} {k y : Z4}

/-- Interior coefficient and common envelope for one argument of
`eq:cell-cancellation-weighted`. -/
private structure TaylorSize (Γ : NCGraph q R Ed) (y : Z4) (X : V hG Ed) (a b : ℝ) : Prop where
  nonneg : 0 ≤ a
  le : a ≤ b
  bond (d : BondQ q R) : ‖X (Γ.bond d)‖ ≤ 2 ^ 42 * a * (1 + n1 (d.1.1 - y)) ^ 2
  other (c : Ed) : (∀ d, Γ.bond d ≠ c) → ‖X c‖ ≤ 2 ^ 42 * b

/-- A common bound for the six contributions to `eq:cell-cancellation-expansion`. -/
private def termBound (M : ℕ) (R h δ r CΦ Φ0 ϑ α α' β : ℝ) : ℝ :=
  16 * (2 ^ 42) ^ 4 * cellWeightedC δ * (1 + CΦ / r) ^ 4 * (2 + M) ^ 19 * Φ0 * α * α' *
    (ϑ * M ^ 2 * h ^ 2 + h ^ (4 + β) + (2 + M) * cellError δ R ϑ)

/-- Separate the all-interior product from the exterior terms of
`eq:cell-cancellation-weighted`. -/
private theorem sum_taylor_le {m : ℕ} (hm : m ≤ 4) {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    {u v ε : ℝ} (he : 0 ≤ ε) (hu : ∏ i, a i ≤ u) (hv : ∏ i, b i ≤ v) :
    ∑ s : Finset (Fin m), (if s.Nonempty then ε else 1) *
      ((∏ i ∈ s, (2 : ℝ) ^ 42 * b i) * ∏ i ∈ sᶜ, (2 : ℝ) ^ 42 * a i) ≤
        16 * (2 ^ 42) ^ 4 * (u + ε * v) := by
  have hb (i) := (ha i).trans (hab i)
  have hu₀ := (prod_nonneg fun i _ ↦ ha i).trans hu
  have hv₀ := (prod_nonneg fun i _ ↦ hb i).trans hv
  have prod (x : Fin m → ℝ) {w : ℝ} (hw : ∏ i, x i ≤ w) (hw₀ : 0 ≤ w) :
      ∏ i, (2 : ℝ) ^ 42 * x i ≤ (2 ^ 42) ^ 4 * w := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) hw₀)
  calc
    _ ≤ ∑ _ : Finset (Fin m), ((2 : ℝ) ^ 42) ^ 4 * (u + ε * v) := by
      refine sum_le_sum fun s _ ↦ ?_
      by_cases hs : s.Nonempty
      · rw [ite_eq_left hs, mul_add, mul_left_comm (((2 : ℝ) ^ 42) ^ 4) ε]
        refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ he)
        refine le_trans (mul_le_mul_of_nonneg_left
          (prod_le_prod₀ (fun i _ ↦ mul_nonneg (by positivity) (ha i))
            fun i _ ↦ mul_le_mul_of_nonneg_left (hab i) (by positivity))
          (prod_nonneg fun i _ ↦ mul_nonneg (by positivity) (hb i))) ?_
        rw [prod_mul_prod_compl]
        exact prod b hv hv₀
      · rw [not_nonempty_iff_eq_empty.mp hs]
        simp only [Finset.not_nonempty_empty, ite_false, compl_empty, prod_empty, one_mul, mul_add]
        exact (prod a hu hu₀).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc (16 : ℝ)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show (2 : ℕ) ^ m ≤ 2 ^ 4 from pow_le_pow_right₀ (by decide) hm)

variable [Fintype Ed] {ι : Type*} [Fintype ι] {cells : ι → Z4} {Xs : ι → Set P}
  {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ}
  (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx)
  (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β)
  (hk : IsNearCell q R M k) (hy : lpt y ∈ cell M k)

include H hn hk hy in
/-- The weighted estimate of `lem:cell-cancellation` with the two products collected. -/
private theorem norm_taylor_term_le {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 4)
    {Z : V hG Ed} (hz : ‖Z‖ ≤ r) {X : Fin m → V hG Ed} {a b : Fin m → ℝ}
    (hx : ∀ i, TaylorSize Γ y (X i) (a i) (b i))
    (ha : ∏ i, a i ≤ h ^ (4 + β) * α * α') (hb : ∏ i, b i ≤ (2 + M) ^ 4 * α * α') :
    ‖iteratedFDeriv ℂ m (cellSum cells Wf k) Z X‖ ≤ termBound M R h δ r CΦ Φ0 ϑ α α' β := by
  have hc := hn.CΦ_div_nonneg
  have hp := hn.Φ0_pos
  have ht := hn.ϑ_nonneg
  have hh := hn.h_pos
  have hα := hn.α_pos
  have hα' := hn.α'_pos
  have he := cellError_nonneg ht δ R
  have hw := cellWeightedC_nonneg δ
  have hM : 1 ≤ 2 + (M : ℝ) := by linarith [hn.M_pos]
  have hc' : (CΦ / r) ^ m ≤ (1 + CΦ / r) ^ 4 :=
    (pow_le_pow_left₀ hc (by linarith : CΦ / r ≤ 1 + CΦ / r) _).trans
      (pow_le_pow_right₀ (by linarith) hm')
  have hs := sum_taylor_le hm' (fun i ↦ (hx i).nonneg) (fun i ↦ (hx i).le) he ha hb
  have hd := H.norm_iteratedFDeriv_cellSum_le hn.δ_pos hn.δ_mul_le hn.four_mul_le
    hn.r_pos (by linarith [hn.one_le_CΦ]) hk hy hm hm' hz X
    (f := fun i ↦ 2 ^ 42 * a i) (f' := fun i ↦ 2 ^ 42 * b i) (p := fun _ ↦ 2)
    (fun i ↦ mul_nonneg (by positivity) (hx i).nonneg)
    (fun i ↦ mul_nonneg (by positivity) ((hx i).nonneg.trans (hx i).le))
    (fun _ ↦ by norm_num) (fun i ↦ (hx i).bond) (fun i ↦ (hx i).other)
  have hi : h ^ (4 + β) ≤ (2 + M) ^ 3 * (ϑ * M ^ 2 * h ^ 2 + h ^ (4 + β)) :=
    (le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM))
  refine hd.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  calc
    _ ≤ cellWeightedC δ * (1 + CΦ / r) ^ 4 * (2 + M) ^ 16 * Φ0 *
        (16 * (2 ^ 42) ^ 4 * ((2 + M) ^ 3 * (ϑ * M ^ 2 * h ^ 2 + h ^ (4 + β)) * α * α' +
          cellError δ R ϑ * ((2 + M) ^ 4 * α * α'))) := by gcongr
    _ = _ := by unfold termBound; ring

omit [Fintype Ed] in
/-- The exterior difference of the quadratic potential of `lem:cell-cancellation`
costs at most two powers of the cell size. -/
private theorem norm_cell_potential_le {a : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hR : 4 ≤ R) (hM : R * h = M) (hy' : lpt y ∈ cube q (2 * R))
    {g : Fin 4 → gc hG} {S : Fin 4 → Fin 4 → gc hG}
    (hg : ∀ ν, ‖g ν‖ ≤ 2 * h * a) (hS : ∀ i ν, ‖S i ν‖ ≤ 2 ^ 26 * h ^ 2 * a)
    (c : Ed) :
    ‖dl Γ (fun w ↦ AffineOneForm.potential g S fun i ↦ w i - y i) c‖ ≤
      2 ^ 40 * (M + (M : ℝ) ^ 2) * a := by
  have dist (w : P) (hw : w ∈ cube q (8 * R)) : ∑ i, |w i - (y i : ℝ)| ≤ 64 * R := by
    calc
      _ ≤ ∑ _ : Fin 4, 10 * R := by
        refine sum_le_sum fun i _ ↦ (abs_sub_le _ (q i) _).trans ?_
        rw [abs_sub_comm (q i)]
        exact (add_le_add (hw i) (hy' i)).trans (by linarith)
      _ ≤ _ := by simp; linarith
  refine (AffineOneForm.norm_potential_sub_le (by linarith : 1 ≤ 64 * R)
    (dist _ (Γ.inside c).2) (dist _ (Γ.inside c).1)
    (by positivity) (by positivity) hg hS).trans ?_
  rw [← hM]
  have hR₀ : 0 ≤ R := by linarith
  linarith only [show 0 ≤ R * h * a by positivity, show 0 ≤ R ^ 2 * h ^ 2 * a by positivity]

omit [Fintype Ed] in
/-- The error of interpolation, expressed as an edge function for
`lem:cell-cancellation`. -/
private theorem norm_sub_onBonds_eval {X : V hG Ed} {a : ℝ}
    {g : Fin 4 → gc hG} {S : Fin 4 → Fin 4 → gc hG}
    (hg : ∀ ν, (g ν : Matrix (Fin N) (Fin N) ℂ) = Bz Γ X y ν)
    (hS : ∀ i ν, (S i ν : Matrix (Fin N) (Fin N) ℂ) = Dk Γ X ν i y)
    (d : BondQ q R)
    (he : ‖Bz Γ X d.1.1 d.1.2 - Bz Γ X y d.1.2 - ellSum Γ X d.1.2 y (d.1.1 - y)‖ ≤ a) :
    ‖(X - onBonds Γ y (AffineOneForm.eval g S)) (Γ.bond d)‖ ≤ a := by
  rw [Pi.sub_apply, onBonds_bond, AffineOneForm.eval, ← sub_sub]
  rw [Bz_of_inCube Γ X (y := d.1.1) (μ := d.1.2) d.2] at he
  change ‖((X (Γ.bond d) - g d.1.2 - ∑ i, ((d.1.1 - y) i : ℝ) • S i d.1.2 : gc hG) :
    Matrix (Fin N) (Fin N) ℂ)‖ ≤ a
  simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower, hg, hS,
    ← Complex.coe_smul, Complex.ofReal_intCast]
  exact he

include hn in
/-- The affine cancellation of `lem:cell-cancellation` in one slot. The second
derivative sees just the antisymmetric part and the error, including the exterior
gradient. -/
private theorem split_cell_slot {W : V hG Ed → ℂ} (hi : IsGaugeInvariantAt Γ r W)
    (hy' : lpt y ∈ cube q (2 * R)) {X : V hG Ed} {a : ℝ} (ha : 0 < a)
    (hg : ∀ ν, ‖Bz Γ X y ν‖ ≤ 2 * h * a)
    (ho : ∀ c, (∀ d, Γ.bond d ≠ c) → ‖X c‖ ≤ 2 ^ 10 * M * a)
    (hx : ∀ n ν, InCube q (4 * R) (y + n, ν) →
      ‖Bz Γ X (y + n) ν - Bz Γ X y ν - ellSum Γ X ν y n‖ ≤
        2 ^ 24 * (1 + n1 n) ^ 2 * h ^ (2 + β) * a ∧
      ‖Bz Γ X (y + n) ν - Bz Γ X y ν‖ ≤ 2 ^ 24 * (1 + n1 n) ^ 2 * h ^ 2 * a) :
    ∃ (F : Fin 4 → Fin 4 → gc hG) (U : V hG Ed), (∀ i j, F j i = -F i j) ∧
      ‖F‖ ≤ 2 ^ 27 * h ^ 2 * a ∧
      TaylorSize Γ y (onBonds Γ y (AffineOneForm.linearOfCurvature F))
        (h ^ 2 * a) ((2 + M) ^ 2 * a) ∧
      TaylorSize Γ y U (h ^ (2 + β) * a) ((2 + M) ^ 2 * a) ∧
      ∀ Z, iteratedFDeriv ℂ 2 W 0 ![X, Z] =
        iteratedFDeriv ℂ 2 W 0 ![onBonds Γ y (AffineOneForm.linearOfCurvature F), Z] +
          iteratedFDeriv ℂ 2 W 0 ![U, Z] := by
  let g : Fin 4 → gc hG := fun ν ↦ ⟨Bz Γ X y ν, Bz_mem Γ X y ν⟩
  let S : Fin 4 → Fin 4 → gc hG := fun i ν ↦
    ⟨Dk Γ X ν i y, (gc hG).sub_mem (Bz_mem Γ X _ ν) (Bz_mem Γ X _ ν)⟩
  let F := fun i ν ↦ S i ν - S ν i
  let A := onBonds Γ y (AffineOneForm.eval g S)
  let D := outF Γ (dl Γ fun w ↦ AffineOneForm.potential g S fun i ↦ w i - y i)
  have hh := hn.h_pos
  have h₁ : h ≤ 1 := hn.h_le.trans (by norm_num)
  have hM : 1 ≤ 2 + (M : ℝ) := by linarith [hn.M_pos]
  have hS (i ν) : ‖S i ν‖ ≤ 2 ^ 26 * h ^ 2 * a := by
    have near := inCube_near (q := lpt y) (R := 1) (p := y) (p' := y + ev i)
      le_rfl (fun t ↦ by simp) (fun t ↦ by
        simp only [Pi.add_apply, Int.cast_add, add_sub_cancel_left, ev_apply]
        split <;> norm_num) ν
    have inc {w : P} (hw : w ∈ cube (lpt y) (4 * 1)) : w ∈ cube q (4 * R) :=
      fun t ↦ (abs_sub_le _ (lpt y t) _).trans
        ((add_le_add (hw t) (hy' t)).trans (by linarith [hn.four_le_R]))
    have e := (hx (ev i) ν ⟨inc near.1, inc near.2⟩).2
    rw [show n1 (ev i) = 1 by simp [n1, ev_apply, apply_ite abs]] at e
    exact e.trans_eq (by ring)
  have hF (i ν) : ‖F i ν‖ ≤ 2 ^ 27 * h ^ 2 * a :=
    (norm_sub_le _ _).trans ((add_le_add (hS i ν) (hS ν i)).trans_eq (by ring))
  have hb : 0 ≤ 2 ^ 27 * h ^ 2 * a := by positivity
  refine ⟨F, X - A - D, fun i j ↦ (neg_sub _ _).symm, ?_, ?_, ?_, ?_⟩
  · exact (pi_norm_le_iff_of_nonneg hb).2 fun i ↦ (pi_norm_le_iff_of_nonneg hb).2 (hF i)
  · refine ⟨by positivity, mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hh.le (h₁.trans hM) _) ha.le, ?_, ?_⟩
    · intro d
      rw [onBonds_bond]
      refine (AffineOneForm.norm_linearOfCurvature_le _ _
        (fun i ↦ hF i d.1.2)).trans ?_
      change 2⁻¹ * (n1 (d.1.1 - y) * _) ≤ _
      have ht := n1_nonneg (d.1.1 - y)
      linarith only [mul_nonneg ht hb, hb, mul_nonneg (sq_nonneg (n1 (d.1.1 - y))) hb]
    · intro c hc
      rw [onBonds_of_forall_ne Γ y _ hc, norm_zero]
      positivity
  · refine ⟨by positivity, mul_le_mul_of_nonneg_right
      ((Real.rpow_le_one hh.le h₁ (by linarith [hn.β_pos] : 0 ≤ 2 + β)).trans
        (one_le_pow₀ hM)) ha.le, ?_, ?_⟩
    · intro d
      have hz : y + (d.1.1 - y) = d.1.1 := by abel
      have e := (hx (d.1.1 - y) d.1.2 (by rw [hz]; exact d.2)).1
      rw [hz] at e
      rw [Pi.sub_apply, show D (Γ.bond d) = 0 from outF_bond _ _ _, sub_zero]
      refine (norm_sub_onBonds_eval (g := g) (S := S) (fun _ ↦ rfl)
        (fun _ _ ↦ rfl) d e).trans ?_
      linarith only [show 0 ≤ (1 + n1 (d.1.1 - y)) ^ 2 * h ^ (2 + β) * a by positivity]
    · intro c hc
      have hd := norm_cell_potential_le (Γ := Γ) ha.le hh.le hn.four_le_R hn.R_mul_h
        hy' (g := g) hg hS c
      dsimp only [A, D]
      rw [Pi.sub_apply, Pi.sub_apply, outF_of_forall_ne Γ _ hc,
        onBonds_of_forall_ne Γ y _ hc, sub_zero]
      refine (norm_sub_le _ _).trans ((add_le_add (ho c hc) hd).trans ?_)
      linarith only [ha, show 0 ≤ (M : ℝ) * a by positivity,
        show 0 ≤ (M : ℝ) ^ 2 * a by positivity]
  · intro Z
    have eq := hi.iteratedFDeriv_two_onBonds_eval y g S Z
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
      sub_apply, F, A, D] at eq ⊢
    rw [eq]
    abel

include H hn hk hy in
/-- Hypothesis (c′) of `lem:cell-cancellation` for the two antisymmetric parts. -/
private theorem norm_cell_curvature_le {F F' : Fin 4 → Fin 4 → gc hG}
    (hF : ∀ i j, F j i = -F i j) (hF' : ∀ i j, F' j i = -F' i j)
    (hf : ‖F‖ ≤ 2 ^ 27 * h ^ 2 * α') (hf' : ‖F'‖ ≤ 2 ^ 27 * h ^ 2 * α) :
    ‖iteratedFDeriv ℂ 2 (cellSum cells Wf k) 0
      ![onBonds Γ y (AffineOneForm.linearOfCurvature F),
        onBonds Γ y (AffineOneForm.linearOfCurvature F')]‖ ≤
      termBound M R h δ r CΦ Φ0 ϑ α α' β := by
  have hc := hn.CΦ_div_nonneg
  have hp := hn.Φ0_pos
  have ht := hn.ϑ_nonneg
  have hh := hn.h_pos
  have hα := hn.α_pos
  have hα' := hn.α'_pos
  have he := cellError_nonneg ht δ R
  have hw : 1 ≤ cellWeightedC δ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by norm_num))
      (one_le_pow₀ (le_max_right _ _))
  have hM : 1 ≤ (2 + (M : ℝ)) ^ 19 := one_le_pow₀ (by linarith [hn.M_pos])
  have hc' : (CΦ / r) ^ 2 ≤ (1 + CΦ / r) ^ 4 :=
    (pow_le_pow_left₀ hc (by linarith : CΦ / r ≤ 1 + CΦ / r) _).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hK : (2 : ℝ) ^ 54 ≤ 16 * (2 ^ 42) ^ 4 * cellWeightedC δ :=
    (by norm_num : (2 : ℝ) ^ 54 ≤ 16 * (2 ^ 42) ^ 4).trans
      (le_mul_of_one_le_right (by positivity) hw)
  refine (H.curvature k hk y hy F F' hF hF').trans ?_
  calc
    _ ≤ ϑ * (CΦ / r) ^ 2 * Φ0 * R ^ 2 *
        (2 ^ 27 * h ^ 2 * α') * (2 ^ 27 * h ^ 2 * α) := by gcongr
    _ = 2 ^ 54 * (CΦ / r) ^ 2 * 1 * Φ0 * α * α' * (ϑ * M ^ 2 * h ^ 2) := by
      rw [← hn.R_mul_h]
      ring
    _ ≤ _ := by
      unfold termBound
      gcongr
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

variable {B δB E : V hG Ed} (hd : CellData Γ h α α' β B δB)
  (hs : 2 ^ 12 * R * h * α ≤ r) (he : IsCellGaugeIncrement Γ B δB y E)

include H hn hk hy in
/-- The cubic and quartic terms of `eq:cell-cancellation-expansion`, with interior
powers five and seven respectively. -/
private theorem norm_cell_higher_le {A Z : V hG Ed} (hz : ‖Z‖ ≤ r)
    (hE : TaylorSize Γ y E (h * α') ((2 + M) * α'))
    (hA : TaylorSize Γ y A (h ^ 2 * α) ((2 + M) * α)) :
    ‖iteratedFDeriv ℂ 3 (cellSum cells Wf k) 0 ![E, A, A]‖ ≤
      termBound M R h δ r CΦ Φ0 ϑ α α' β ∧
    ‖iteratedFDeriv ℂ 4 (cellSum cells Wf k) Z ![E, A, A, A]‖ ≤
      termBound M R h δ r CΦ Φ0 ϑ α α' β := by
  have hh := hn.h_pos
  have hα := hn.α_pos
  have hα' := hn.α'_pos
  have h₁ : h ≤ 1 := hn.h_le.trans (by norm_num)
  have hM : 1 ≤ 2 + (M : ℝ) := by linarith [hn.M_pos]
  have hpow (n : ℕ) (hn' : 5 ≤ n) : h ^ n ≤ h ^ (4 + β) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh h₁
      (by linarith [hn.β_le, show (5 : ℝ) ≤ n by exact_mod_cast hn'])
  have hsmall (n : ℕ) (hn' : n ≠ 0) : α ^ n ≤ α :=
    pow_le_of_le_one hα.le hn.α_le hn'
  constructor
  · refine norm_taylor_term_le H hn hk hy (by norm_num) (by norm_num)
      (by rw [norm_zero]; exact hn.r_pos.le)
      (a := ![h * α', h ^ 2 * α, h ^ 2 * α])
      (b := ![(2 + M) * α', (2 + M) * α, (2 + M) * α]) ?_ ?_ ?_
    · intro i
      fin_cases i <;> first | exact hE | exact hA
    · rw [Fin.prod_univ_three]
      change h * α' * (h ^ 2 * α) * (h ^ 2 * α) ≤ _
      refine le_trans (le_of_eq (show _ = h ^ 5 * α ^ 2 * α' by ring)) ?_
      gcongr
      · exact hpow _ le_rfl
      · exact hsmall _ (by norm_num)
    · rw [Fin.prod_univ_three]
      change (2 + M) * α' * ((2 + M) * α) * ((2 + M) * α) ≤ _
      refine le_trans (le_of_eq (show _ = (2 + (M : ℝ)) ^ 3 * α ^ 2 * α' by ring)) ?_
      gcongr
      · norm_num
      · exact hsmall 2 (by norm_num)
  · refine norm_taylor_term_le H hn hk hy (by norm_num) (by norm_num) hz
      (a := ![h * α', h ^ 2 * α, h ^ 2 * α, h ^ 2 * α])
      (b := ![(2 + M) * α', (2 + M) * α, (2 + M) * α, (2 + M) * α]) ?_ ?_ ?_
    · intro i
      fin_cases i <;> first | exact hE | exact hA
    · rw [Fin.prod_univ_four]
      change h * α' * (h ^ 2 * α) * (h ^ 2 * α) * (h ^ 2 * α) ≤ _
      refine le_trans (le_of_eq (show _ = h ^ 7 * α ^ 3 * α' by ring)) ?_
      gcongr
      · exact hpow _ (by norm_num)
      · exact hsmall _ (by norm_num)
    · rw [Fin.prod_univ_four]
      change (2 + M) * α' * ((2 + M) * α) * ((2 + M) * α) * ((2 + M) * α) ≤ _
      refine le_trans (le_of_eq (show _ = (2 + (M : ℝ)) ^ 4 * α ^ 3 * α' by ring)) ?_
      gcongr
      exact hsmall _ (by norm_num)

include hn hd hs he in
/-- Sizes of the original Taylor arguments in `eq:cell-cancellation-expansion`. -/
private theorem taylorSize_cellGauge (hy' : lpt y ∈ cube q (2 * R))
    (ha : DataBounds Γ h (2 * α) β B) (hA : ‖cellGauge Γ B y B‖ ≤ 2 ^ 10 * M * α) :
    TaylorSize Γ y E (h * α') ((2 + M) * α') ∧
    TaylorSize Γ y (cellGauge Γ B y B) (h ^ 2 * α) ((2 + M) * α) := by
  have hh := hn.h_pos
  have hα := hn.α_pos
  have hα' := hn.α'_pos
  have h₁ : h ≤ 1 := hn.h_le.trans (by norm_num)
  have hM : 1 ≤ 2 + (M : ℝ) := by linarith [hn.M_pos]
  constructor
  · refine ⟨by positivity, mul_le_mul_of_nonneg_right (h₁.trans hM) hα'.le, ?_, ?_⟩
    · intro d
      refine ((norm_le_pi_norm E _).trans (he.norm_le hn hd hs hy')).trans ?_
      have ht := n1_nonneg (d.1.1 - y)
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by linarith : 1 ≤ 1 + n1 (d.1.1 - y))))
      linarith only [mul_pos hh hα']
    · intro c hc
      rw [he.eq_zero (hd.dataVariation.out c hc), norm_zero]
      positivity
  · refine ⟨by positivity, mul_le_mul_of_nonneg_right
      ((pow_le_one₀ hh.le h₁).trans hM) hα.le, ?_, ?_⟩
    · intro d
      have hz : y + (d.1.1 - y) = d.1.1 := by abel
      have e := (cellData_affine_add_remainder hn hd.data hs hy' ha
        (n := d.1.1 - y) (ν := d.1.2) (by rw [hz]; exact d.2)).2
      rw [hz, cellGauge_base_eq_zero hn hd hs hy', sub_zero,
        Bz_of_inCube Γ _ (y := d.1.1) (μ := d.1.2) d.2] at e
      refine e.trans ?_
      linarith only [show 0 ≤ (1 + n1 (d.1.1 - y)) ^ 2 * h ^ 2 * α by positivity]
    · intro c _
      refine ((norm_le_pi_norm _ c).trans hA).trans ?_
      linarith only [hα, show 0 ≤ (M : ℝ) * α by positivity]

include H hn hk hy hd hs he

/-- Quadratic term of `eq:cell-cancellation-expansion`. -/
private theorem norm_cell_quadratic_le (hy' : lpt y ∈ cube q (2 * R))
    (ha : DataBounds Γ h (2 * α) β B) (hA : ‖cellGauge Γ B y B‖ ≤ 2 ^ 10 * M * α)
    (hw : AnalyticOnNhd ℂ (cellSum cells Wf k) (ball 0 (2 * r))) :
    ‖iteratedFDeriv ℂ 2 (cellSum cells Wf k) 0 ![E, cellGauge Γ B y B]‖ ≤
      4 * termBound M R h δ r CΦ Φ0 ϑ α α' β := by
  have hi := H.isGaugeInvariantAt k
  have hh := hn.h_pos
  have hα := hn.α_pos
  have hα' := hn.α'_pos
  have h₁ : h ≤ 1 := hn.h_le.trans (by norm_num)
  have hE (ν) : ‖Bz Γ E y ν‖ ≤ 2 * h * α' := by
    by_cases hν : InCube q (4 * R) (y, ν)
    · rw [Bz_of_inCube Γ E hν]
      exact (norm_le_pi_norm E _).trans (he.norm_le hn hd hs hy')
    · rw [Bz_of_not Γ E hν, norm_zero]
      positivity
  have ho (c) (hc : ∀ d, Γ.bond d ≠ c) : ‖E c‖ ≤ 2 ^ 10 * M * α' := by
    rw [he.eq_zero (hd.dataVariation.out c hc), norm_zero]
    positivity
  obtain ⟨F, U, hF, hf, hL, hu, e⟩ := split_cell_slot hn hi hy' hα' hE ho
    (fun _ _ ↦ cellIncrement_affine_add_remainder hn hd hs hy' he.hasDerivAt)
  obtain ⟨F', U', hF', hf', hL', hu', e'⟩ := split_cell_slot hn hi hy' (X := cellGauge Γ B y B)
    hα (fun ν ↦ by rw [cellGauge_apply, cellGauge_base_eq_zero hn hd hs hy', norm_zero]; positivity)
    (fun c _ ↦ (norm_le_pi_norm _ c).trans hA)
    (fun _ _ ↦ cellData_affine_add_remainder hn hd.data hs hy' ha)
  let L := onBonds Γ y (AffineOneForm.linearOfCurvature F)
  let L' := onBonds Γ y (AffineOneForm.linearOfCurvature F')
  have sym (X Y : V hG Ed) :
      iteratedFDeriv ℂ 2 (cellSum cells Wf k) 0 ![X, Y] =
      iteratedFDeriv ℂ 2 (cellSum cells Wf k) 0 ![Y, X] := by
    have rot : ![X, Y] = ![Y, X] ∘ finRotate 2 := by funext i; fin_cases i <;> rfl
    rw [rot]
    exact iteratedFDeriv_perm isOpen_ball hw
      (mem_ball_self (mul_pos (by norm_num) hn.r_pos)) _ _
  have mixed {X Y : V hG Ed} {x z : ℝ}
      (hx : TaylorSize Γ y X (x * α') ((2 + M) ^ 2 * α'))
      (hz : TaylorSize Γ y Y (z * α) ((2 + M) ^ 2 * α))
      (hp : x * z ≤ h ^ (4 + β)) :
      ‖iteratedFDeriv ℂ 2 (cellSum cells Wf k) 0 ![X, Y]‖ ≤
        termBound M R h δ r CΦ Φ0 ϑ α α' β := by
    refine norm_taylor_term_le H hn hk hy (by norm_num) (by norm_num)
      (by rw [norm_zero]; exact hn.r_pos.le)
      (a := ![x * α', z * α]) (b := ![(2 + M) ^ 2 * α', (2 + M) ^ 2 * α]) ?_ ?_ ?_
    · intro i
      fin_cases i
      · exact hx
      · exact hz
    · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show x * α' * (z * α) = x * z * α * α' by ring]
      gcongr
    · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact le_of_eq (by ring)
  have hp : h ^ 2 * h ^ (2 + β) = h ^ (4 + β) := by
    rw [show (4 : ℝ) + β = 2 + (2 + β) by ring, Real.rpow_add hh 2 (2 + β), Real.rpow_two]
  have hβ : h ^ (2 + β) ≤ h ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hh h₁ (by linarith [hn.β_pos])
  have huv := mixed hu hu' ((mul_le_mul_of_nonneg_right hβ (by positivity)).trans_eq hp)
  have hlv := mixed hL hu' hp.le
  have hul := mixed hu hL' ((mul_comm _ _).trans hp).le
  have hll := norm_cell_curvature_le H hn hk hy hF hF' hf hf'
  rw [e, sym L, sym U, e', e', sym L' L, sym U' L, sym L' U, sym U' U]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hll hlv))
    ((norm_add_le _ _).trans (add_le_add hul huv))).trans_eq ?_)
  ring

/-- The derivative in the fixed gauge at a vertex of a near cell (Supplement
`lem:cell-cancellation`). The additional power of `2 + M` on the exterior error
allows for a gradient on each of two exterior edges. -/
theorem CellHyp.norm_fderiv_cellGauge_le :
    ‖fderiv ℂ (cellSum cells Wf k) (cellGauge Γ B y B) E‖ ≤
      6 * (16 * (2 ^ 42) ^ 4) * cellWeightedC δ * (1 + CΦ / r) ^ 4 *
        (2 + M) ^ 19 * Φ0 * α * α' *
        (ϑ * M ^ 2 * h ^ 2 + h ^ (4 + β) + (2 + M) * cellError δ R ϑ) := by
  have hy' : lpt y ∈ cube q (2 * R) := fun i ↦
    (hk.abs_sub_lt hy i).le.trans (by linarith [hn.four_mul_le, hn.M_pos])
  have hw : AnalyticOnNhd ℂ (cellSum cells Wf k) (ball 0 (2 * r)) :=
    Finset.analyticOnNhd_fun_sum _ fun X _ ↦ H.analyticOnNhd X
  have ha : DataBounds Γ h (2 * α) β B := by
    simpa using hd.dataBounds_add_smul (t := 0) (by simpa using hn.α_pos.le) hn.h_pos
  have hA := norm_gaugeMap_lamB_le hn hd.data hs hy'
  have hr : ‖cellGauge Γ B y B‖ ≤ r := hA.trans (by linarith [hn.r_pos])
  rw [mul_assoc ((2 : ℝ) ^ 10) R h, hn.R_mul_h] at hA
  obtain ⟨hE, hB⟩ := taylorSize_cellGauge hn hd hs he hy' ha hA
  have h₂ := norm_cell_quadratic_le H hn hk hy hd hs he hy' ha hA hw
  have h₃ := (norm_cell_higher_le H hn hk hy hr hE hB).1
  have h₄ := norm_fderiv_sub_taylor_three_le (H.isGaugeInvariantAt k).fderiv_zero hw
    hn.r_pos (E := E) hr (K := termBound M R h δ r CΦ Φ0 ϑ α α' β) (fun s hs' ↦ by
      refine (norm_cell_higher_le H hn hk hy ?_ hE hB).2
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs'.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs'.2).trans hr)
  have half (z : ℂ) : ‖z / 2‖ ≤ ‖z‖ := by
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_nonneg z]
  refine (norm_le_insert' _ _).trans ((add_le_add h₂ ((norm_le_insert' _ _).trans
    (add_le_add ((half _).trans h₃) h₄))).trans_eq ?_)
  unfold termBound
  ring

end CoreLean.RetainedNear

end
