module

public import CoreLean.RetainedBackgroundConstraint
public import CoreLean.CauchyBanach
public import CoreLean.SFVectorDecay

@[expose] public section

/-! Directional derivatives, physical support, and the weighted layer bound. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  SFBounds BlockFormDirichlet BlockFormDirichlet.LayerBump BlockPaths Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Mat)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))

private theorem background_constraint_derivative_row (V₀ : LBond S → Matˣ)
    (B ΔB : Rows) (c : LBond S) (hB : AnalyticAt ℂ (retainedBackgroundConstraint V₀) B) :
    (fderiv ℂ (fun D => (c.ac : ℂ) • retainedBackgroundConstraint V₀ D c) B) ΔB =
      (c.ac : ℂ) • (fderiv ℂ (retainedBackgroundConstraint V₀) B ΔB) c := by
  let F := retainedBackgroundConstraint V₀
  let eval : Rows →L[ℂ] Mat := (c.ac : ℂ) • ContinuousLinearMap.proj c
  have hF : HasFDerivAt F (fderiv ℂ F B) B := hB.differentiableAt.hasFDerivAt
  have h := eval.hasFDerivAt.comp B hF
  exact congrArg (fun ℓ : Rows →L[ℂ] Mat => ℓ ΔB) h.fderiv

/-- Cauchy's estimate on the principal-constraint ball, in the actual
layer unit used by the source-to-solution estimate. -/
theorem retained_background_constraint_derivative_bound (V₀ : LBond S → Matˣ)
    {r Ccf : ℝ} (hr : 0 < r) (hCcf : 0 ≤ Ccf) (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (B ΔB : Rows) (hB : ‖B‖ ≤ r / 2) (c : LBond S) :
    c.ac * ‖(fderiv ℂ (retainedBackgroundConstraint V₀) B ΔB) c‖ ≤ 2 * Ccf * ‖ΔB‖ := by
  let F (D : Rows) := (c.ac : ℂ) • retainedBackgroundConstraint V₀ D c
  have hD : DifferentiableOn ℂ F (ball 0 r) := by
    intro D hD
    have hDn : ‖D‖ < r := mem_ball_zero_iff.mp hD
    have ha := analyticAt_pi_iff.mp (hChart.2.1 D hDn.le).2.1 c
    exact (ha.fun_const_smul (c := (c.ac : ℂ))).differentiableAt.differentiableWithinAt
  have hNorm (D : Rows) (hD : D ∈ ball (0 : Rows) r) : ‖F D‖ ≤ Ccf * r := by
    have hDn : ‖D‖ < r := mem_ball_zero_iff.mp hD
    rw [show F D = (c.ac : ℂ) • retainedBackgroundConstraint V₀ D c from rfl,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le]
    exact ((hChart.2.1 D hDn.le).2.2 c).trans (mul_le_mul_of_nonneg_left hDn.le hCcf)
  have hOp : ‖fderiv ℂ F B‖ ≤ 2 * Ccf := by
    have h := CauchyBanach.norm_fderiv_le hr hD hNorm hB
    rw [show 2 * (Ccf * r) / r = 2 * Ccf by field_simp] at h
    exact h
  have h := ((fderiv ℂ F B).le_opNorm ΔB).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
  rw [show fderiv ℂ F B ΔB = (c.ac : ℂ) • (fderiv ℂ (retainedBackgroundConstraint V₀) B ΔB) c from
    background_constraint_derivative_row V₀ B ΔB c (hChart.2.1 B (hB.trans (half_le_self hr.le))).2.1,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le] at h
  exact h

/-- The derivative in a direction at a single bond vanishes wherever
the actual constraint reads none of that direction. -/
theorem retained_background_constraint_derivative_support (V₀ : LBond S → Matˣ)
    (B ΔB : Rows) (c c' : LBond S) (hB : AnalyticAt ℂ (retainedBackgroundConstraint V₀) B)
    (hΔB : ∀ b ≠ c', ΔB b = 0) (hNo : ¬ criticalRegularConstraintUses S c c') :
    (fderiv ℂ (retainedBackgroundConstraint V₀) B ΔB) c = 0 := by
  let F := retainedBackgroundConstraint V₀
  let eval : Rows →L[ℂ] Mat := ContinuousLinearMap.proj c
  have hF : HasFDerivAt F (fderiv ℂ F B) B := hB.differentiableAt.hasFDerivAt
  have hLine (z : ℂ) : F (B + z • ΔB) c = F B c := by
    apply retained_background_constraint_local
    intro b hb
    have hs : b ≠ c' := fun h => hNo (h ▸ hb)
    simp [Pi.add_apply, Pi.smul_apply, hΔB b hs]
  have hd : HasDerivAt (fun z : ℂ => B + z • ΔB) ΔB 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ΔB).const_add B
  have h := (eval.hasFDerivAt.comp B hF).comp_hasDerivAt_of_eq 0 hd
    (by simp : B = B + (0 : ℂ) • ΔB)
  have he : (fun z : ℂ => F (B + z • ΔB) c) = fun _ => F B c := funext hLine
  change HasDerivAt (fun z : ℂ => F (B + z • ΔB) c) (fderiv ℂ F B ΔB c) 0 at h
  rw [he] at h
  exact h.deriv.symm.trans (deriv_const _ _)

/-- A row used by the constraint starts within a uniform weighted
distance of the constrained bond's initial site. -/
theorem retained_background_constraint_read_distance (S : SeqDom)
    (hRM : 27 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (c b : LBond S) (hRead : criticalRegularConstraintUses S c b) :
    S.dF (initialFine S c) (initialFine S b) ≤ 24 * (S.L : ℝ) := by
  have hDist := (critical_regular_constraint_use_distance S c b hRead).1
  rcases hRead with rfl | ⟨n, hc, _, _, _, _, _⟩
  · rw [S.dF_self]
    positivity
  let j := c.scale
  let y := center S c
  let e := crd S 0 y
  have he : S.ef e = y := ef_crd0 S (T_zero_of_mem S (center_mem_lattice S c))
  have hInside : e ∈ S.toDomSeq.Ω j := S.mem_toDomSeq_Ω.mpr (he.symm ▸ center_mem_layer S c)
  have hNear0 : dist c.val.2.1 y ≤ sp S.L S.k j := by
    classical
    unfold y center
    split_ifs
    · rw [dist_self]
      exact (Lattices.sp_pos S.Lpos _).le
    · exact S.dist_bend _ _ _
  have hNear1 : dist b.val.2.1 y ≤ 3 * sp S.L S.k j := by
    exact (dist_triangle b.val.2.1 c.val.2.1 y).trans
      ((add_le_add hDist hNear0).trans_eq (by ring))
  have hFine (x : Site (SequenceAverages.N0 S)) (hx : dist (S.ef x) y ≤ 3 * sp S.L S.k j) :
      (Blocks.dinf x e : ℝ) ≤ 3 * (S.L : ℝ)^j := by
    rw [← he, dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)] at hx
    have ha : 0 < a0 S := a0_pos S
    apply le_of_mul_le_mul_right _ ha
    simpa only [sp, a0, mul_assoc] using hx
  have h0 : dist (S.ef (initialFine S c)) y ≤ 3 * sp S.L S.k j := by
    rw [ef_initialFine]
    exact hNear0.trans (le_mul_of_one_le_left (Lattices.sp_pos S.Lpos _).le (by norm_num))
  have h1 : dist (S.ef (initialFine S b)) y ≤ 3 * sp S.L S.k j := by
    rwa [ef_initialFine]
  exact (dF_near_le (S := S) (j := j) (by unfold j; omega) c.property.1 hInside
    (by norm_num : (0 : ℝ) ≤ 3) (hFine _ h0) (hFine _ h1)
    (by simpa only [Nat.cast_mul, Nat.cast_pow, show (9 : ℝ) * 3 = 27 by norm_num] using hRM)).trans_eq (by ring)

/-- The exponential weight centered at the actual starting point of
the differentiated layer bond. -/
def retainedBackgroundDerivativeWeight (δ : ℝ) (c : LBond S) (y : Bp S) : ℝ :=
  Real.exp (δ * S.dF y.val (initialFine S c))

theorem retained_background_derivative_weight (δ : ℝ) (hδ : 0 ≤ δ) (c : LBond S) :
    landauWeightOfRate δ (retainedBackgroundDerivativeWeight δ c) := by
  refine ⟨fun _ => Real.exp_pos _, fun y z => ?_⟩
  unfold retainedBackgroundDerivativeWeight dB
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (S.dF_triangle _ _ _) hδ

/-- The input to the weighted physical solution derivative, with
contributions only on the rows that read the varied bond. -/
theorem retained_background_weighted_constraint_derivative (V₀ : LBond S → Matˣ)
    {r Ccf δ : ℝ} (hr : 0 < r) (hCcf : 0 ≤ Ccf) (hδ : 0 ≤ δ)
    (hRM : 27 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf)
    (B ΔB : Rows) (hB : ‖B‖ ≤ r / 2) (c' : LBond S) (hΔB : ∀ b ≠ c', ΔB b = 0) :
    retainedLinearisingLayerNorm Ω (retainedBackgroundDerivativeWeight δ c')
      (fun c => (fderiv ℂ (retainedBackgroundConstraint V₀) B ΔB) c.val) ≤
      2 * Ccf * Real.exp (δ * (24 * (S.L : ℝ) + 2)) * ‖ΔB‖ := by
  have hAnal := (hChart.2.1 B (hB.trans (half_le_self hr.le))).2.1
  apply (retainedLinearisingLayerNorm_le Ω _ _ (by positivity)).2
  intro c
  let c₀ := c.val
  let J := fderiv ℂ (retainedBackgroundConstraint V₀) B ΔB
  let w := retainedBackgroundDerivativeWeight δ c'
  change retainedAverageLayerWeight S w (-1) c₀ * ‖J c₀‖ ≤ _
  by_cases hc : criticalRegularConstraintUses S c₀ c'
  · have hD := retained_background_constraint_read_distance S hRM c₀ c' hc
    have hTri := S.dF_triangle (layerInitialCenter c₀).val (initialFine S c₀) (initialFine S c')
    have hc₀ : S.dF (layerInitialCenter c₀).val (initialFine S c₀) ≤ 2 := by
      rw [S.dF_comm]
      exact dF_bc_le S (initialFine S c₀)
    have hw : w (layerInitialCenter c₀) ≤ Real.exp (δ * (24 * (S.L : ℝ) + 2)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (hTri.trans ((add_le_add hc₀ hD).trans_eq (by ring))) hδ
    have hj := retained_background_constraint_derivative_bound V₀ hr hCcf hChart B ΔB hB c₀
    unfold retainedAverageLayerWeight
    rw [neg_neg, Real.rpow_one, mul_assoc]
    have hJ : 0 ≤ c₀.ac * ‖J c₀‖ := mul_nonneg c₀.ac_pos.le (norm_nonneg _)
    exact (mul_le_mul hw hj hJ (Real.exp_pos _).le).trans_eq (by ring)
  · have hZero : J c₀ = 0 := retained_background_constraint_derivative_support V₀ B ΔB c₀ c' hAnal hΔB hc
    rw [hZero, norm_zero, mul_zero]
    positivity

end

end CoreLean.RetainedVariational