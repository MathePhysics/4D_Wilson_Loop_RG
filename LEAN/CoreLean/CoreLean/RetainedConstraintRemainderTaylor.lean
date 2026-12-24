module

public import CoreLean.ConcreteAverageWeighted
public import CoreLean.CauchyBanach
public import CoreLean.LinearisingCauchy
public import CoreLean.RemainderLink
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

@[expose] public section

/-! Cauchy's formula for the physical quadratic and cubic layer terms. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete
open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- If a holomorphic ray vanishes linearly, Cauchy's formula bounds its
linear coefficient and the remainder at one. -/
theorem constraintRemainder_ray_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℂ → E} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (hBound : ∀ z : ℂ, ‖z‖ < R → ‖g z‖ ≤ K * ‖z‖) :
    ‖deriv g 0‖ ≤ K ∧ (2 ≤ R → ‖g 1 - deriv g 0‖ ≤ 2 * K / R) := by
  have hR₂ : 0 < R / 2 := by positivity
  have hR₂R : R / 2 < R := by linarith
  refine ⟨?_, ?_⟩
  · have h := CauchyBanach.norm_deriv_le_of_ball hR₂
      (hg.mono (ball_subset_ball hR₂R.le))
      (M := K * (R / 2)) (fun z hz =>
        have hz' := mem_ball_zero_iff.1 hz
        (hBound z (hz'.trans hR₂R)).trans (mul_le_mul_of_nonneg_left hz'.le hK))
    exact h.trans_eq (mul_div_cancel_right₀ K hR₂.ne')
  · intro h₂
    have hg0 : g 0 = 0 := norm_eq_zero.mp
      (le_antisymm (by simpa using hBound 0 (by simpa using hR)) (norm_nonneg _))
    have hRadius : ∀ ρ ∈ Set.Ioo 1 R, ‖g 1 - g 0 - deriv g 0‖ ≤ K / (ρ - 1) := by
      rintro ρ ⟨hρ1, hρR⟩
      have hρ0 : 0 < ρ := by linarith
      have h := Linearising.norm_taylor_two_le_ball hg hρ1 hρR
        (M := K * ρ) (fun z hz => by
          simpa only [hz] using hBound z (hz.symm ▸ hρR))
      refine h.trans_eq ?_
      have hρne : ρ - 1 ≠ 0 := by linarith
      field_simp [hρ0.ne', hρne]
    have ht : Tendsto (fun ρ : ℝ => K / (ρ - 1)) (𝓝[<] R) (𝓝 (K / (R - 1))) :=
      ((continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (by linarith : R - 1 ≠ 0)).tendsto).mono_left nhdsWithin_le_nhds
    have hb : ‖g 1 - g 0 - deriv g 0‖ ≤ K / (R - 1) :=
      ge_of_tendsto ht (by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : (1 : ℝ) < R)] with ρ hρ using hRadius ρ hρ)
    rw [hg0, sub_zero] at hb
    refine hb.trans ?_
    rw [div_le_div_iff₀ (by linarith : 0 < R - 1) hR]
    nlinarith only [mul_nonneg hK (show 0 ≤ R - 2 by linarith)]

private theorem fderiv_twice_const_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (G : E → F) (r : ℂ) : fderiv ℂ (fderiv ℂ (r • G)) = r • fderiv ℂ (fderiv ℂ G) := by
  have h₁ : fderiv ℂ (r • G) = r • fderiv ℂ G := fderiv_const_smul_field (f := G) r
  have h₂ : fderiv ℂ (r • fderiv ℂ G) = r • fderiv ℂ (fderiv ℂ G) :=
    fderiv_const_smul_field (f := fderiv ℂ G) r
  rw [h₁, h₂]

private theorem deriv_fderiv_ray {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : E → F} (h : DifferentiableAt ℂ (fderiv ℂ G) 0) (A B : E) :
    deriv (fun z : ℂ => fderiv ℂ G (z • A) B) 0 = fderiv ℂ (fderiv ℂ G) 0 A B := by
  let ray : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight A
  let ev : (E →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F B
  have hg : HasFDerivAt (fderiv ℂ G) (fderiv ℂ (fderiv ℂ G) 0) (ray 0) := by
    rw [map_zero]
    exact h.hasFDerivAt
  have hi := hg.comp (0 : ℂ) ray.hasFDerivAt
  have ho := ev.hasFDerivAt.comp (0 : ℂ) hi
  simpa only [Function.comp_def, ray, ev, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    ContinuousLinearMap.apply_apply] using ho.hasDerivAt.deriv

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logUnit" => (fun U : GLN => LogM (U : Mat))

/-- The physical remainder of a single layer row. -/
abbrev constraintRemainderRow (U : Cfg) (c : LBond S) (A : Forms) : Mat :=
  (c.ac : ℂ)⁻¹ • RemainderLink.Cseq S (fun _ => True) logUnit U c A

theorem constraintRemainderRow_deriv (U : Cfg) (c : LBond S) (A B : Forms) :
    fderiv ℂ (constraintRemainderRow U c) A B =
      (c.ac : ℂ)⁻¹ • fderiv ℂ (RemainderLink.Cseq S (fun _ => True) logUnit U c) A B := by
  change fderiv ℂ ((c.ac : ℂ)⁻¹ • RemainderLink.Cseq S (fun _ => True) logUnit U c) A B = _
  rw [fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_apply]

/-- The second derivative of the physical remainder is twice its
bilinear quadratic term. -/
theorem constraintRemainderRow_second (U : Cfg) (c : LBond S)
    (h : AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) 0) (A B : Forms) :
    fderiv ℂ (fderiv ℂ (constraintRemainderRow U c)) 0 A B =
      (2 : ℂ) • C2 S (fun _ => True) logUnit U A B c := by
  let F : Forms → Mat := RemainderLink.Cseq S (fun _ => True) logUnit U c
  let r : ℂ := (c.ac : ℂ)⁻¹
  have hd := h.eventually_analyticAt.mono fun _ h' => h'.differentiableAt
  have hQ : C2 S (fun _ => True) logUnit U A B c =
      (((2 * c.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ F) 0 A B :=
    RemainderLink.C2_eq_remainder S (fun _ => True) logUnit U c hd A B
  have hr : (2 : ℂ) * (((2 * c.ac : ℝ) : ℂ))⁻¹ = r := by
    dsimp only [r]
    push_cast
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
  change fderiv ℂ (fderiv ℂ (r • F)) 0 A B = _
  rw [fderiv_twice_const_smul F r, hQ, smul_smul, hr]
  simp only [Pi.smul_apply, smul_apply]

/-- The derivative along a line of the differentiated physical row. -/
theorem constraintRemainderRow_ray_deriv (U : Cfg) (c : LBond S)
    (h : AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) 0) (A B : Forms) :
    deriv (fun z : ℂ => fderiv ℂ (constraintRemainderRow U c) (z • A) B) 0 =
      (2 : ℂ) • C2 S (fun _ => True) logUnit U A B c := by
  have hC : AnalyticAt ℂ (constraintRemainderRow U c) 0 :=
    (h.sub ((RemainderLink.Lseq S (fun _ => True) logUnit U c).analyticAt 0)).fun_const_smul
      (c := (c.ac : ℂ)⁻¹)
  exact (deriv_fderiv_ray hC.fderiv.differentiableAt A B).trans (constraintRemainderRow_second U c h A B)

/-- The derivative of the diagonal quadratic term at a physical row. -/
theorem constraintQuadraticRow_deriv (U : Cfg) (c : LBond S)
    (h : ContDiffAt ℂ 2 (remMap S (fun _ => True) logUnit U c) 0) (A B : Forms) :
    fderiv ℂ (fun X => C2 S (fun _ => True) logUnit U X X c) A B =
      (2 : ℂ) • C2 S (fun _ => True) logUnit U A B c := by
  let C := ((C2 S (fun _ => True) logUnit U).compr₂
    (LinearMap.proj (φ := fun _ : LBond S => Mat) c)).toContinuousBilinearMap
  have hDer := C.hasFDerivAt_of_bilinear (hasFDerivAt_id A) (hasFDerivAt_id A)
  simp only [id_eq] at hDer
  change fderiv ℂ (fun X => C X X) A B = _
  rw [hDer.fderiv]
  change C A B + C B A = _
  change C2 S (fun _ => True) logUnit U A B c + C2 S (fun _ => True) logUnit U B A c = _
  rw [RemainderLink.C2_symm S (fun _ => True) logUnit U c h B A, two_smul]

theorem constraintQuadraticRow_differentiableAt (U : Cfg) (c : LBond S) (A : Forms) :
    DifferentiableAt ℂ (fun X => C2 S (fun _ => True) logUnit U X X c) A := by
  let C := ((C2 S (fun _ => True) logUnit U).compr₂
    (LinearMap.proj (φ := fun _ : LBond S => Mat) c)).toContinuousBilinearMap
  change DifferentiableAt ℂ (fun X => C X X) A
  exact (C.hasFDerivAt_of_bilinear (hasFDerivAt_id A) (hasFDerivAt_id A)).differentiableAt

/-- Use one Cauchy estimate for both the mixed quadratic and cubic row derivatives. -/
theorem constraintRemainderRow_ray_bounds (U : Cfg) (c : LBond S) (A B : Forms)
    (h0 : AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) 0)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hAn : ∀ z : ℂ, ‖z‖ < R → AnalyticAt ℂ (constraintRemainderRow U c) (z • A))
    (hBound : ∀ z : ℂ, ‖z‖ < R → ‖fderiv ℂ (constraintRemainderRow U c) (z • A) B‖ ≤ K * ‖z‖) :
    ‖(2 : ℂ) • C2 S (fun _ => True) logUnit U A B c‖ ≤ K ∧
    (2 ≤ R → ‖fderiv ℂ (fun X => constraintRemainderRow U c X -
      C2 S (fun _ => True) logUnit U X X c) A B‖ ≤ 2 * K / R) := by
  let g (z : ℂ) := fderiv ℂ (constraintRemainderRow U c) (z • A) B
  have hg : DifferentiableOn ℂ g (ball 0 R) := by
    intro z hz
    have hLine : AnalyticAt ℂ (fun t : ℂ => t • A) z := analyticAt_id.smul analyticAt_const
    have hRow := (hAn z (mem_ball_zero_iff.1 hz)).fderiv.comp (f := fun t : ℂ => t • A) hLine
    exact (((ContinuousLinearMap.apply ℂ Mat B).analyticAt _).comp hRow).differentiableAt.differentiableWithinAt
  have h := constraintRemainder_ray_bounds hR hK hg hBound
  have hDer := constraintRemainderRow_ray_deriv U c h0 A B
  change deriv g 0 = _ at hDer
  rw [hDer] at h
  refine ⟨h.1, fun h₂ => ?_⟩
  have hAt := hAn 1 (by simpa using (show (1 : ℝ) < R by linarith))
  rw [one_smul] at hAt
  rw [fderiv_fun_sub hAt.differentiableAt (constraintQuadraticRow_differentiableAt U c A),
    sub_apply, constraintQuadraticRow_deriv U c h0.contDiffAt A B]
  simpa [g] using h.2 h₂

/-- A row chart whose first derivative grows linearly controls the two higher
orders with the same constant. The scale `t` is measured on the row support. -/
theorem constraintRemainderRow_chart_bounds (U : Cfg) (c : LBond S) (A B : Forms)
    (h0 : AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) 0)
    {ρ t K : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hA : ∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t)
    (hChart : ∀ Y : Forms, ∀ u : ℝ, 0 ≤ u → u ≤ ρ →
      (∀ b ∈ layerAverageSupport S c, c.ac * ‖Y b.2 b.1‖ ≤ u) →
      AnalyticAt ℂ (constraintRemainderRow U c) Y ∧
        ‖fderiv ℂ (constraintRemainderRow U c) Y B‖ ≤ K * u) :
    ‖(2 : ℂ) • C2 S (fun _ => True) logUnit U A B c‖ ≤ K * t ∧
    (t ≤ ρ / 2 → ‖fderiv ℂ (fun X => constraintRemainderRow U c X -
      C2 S (fun _ => True) logUnit U X X c) A B‖ ≤ 2 * K * t ^ 2 / ρ) := by
  let R : ℝ := if t = 0 then 2 else ρ / t
  have hR : 0 < R := by dsimp only [R]; split_ifs with h <;> positivity
  have hChart' (z : ℂ) (hz : ‖z‖ < R) := hChart (z • A) (‖z‖ * t) (by positivity)
    (by
      by_cases h : t = 0
      · simpa [h] using hρ.le
      · have ht' := lt_of_le_of_ne ht (Ne.symm h)
        have hz' : ‖z‖ < ρ / t := by simpa [R, h] using hz
        exact ((lt_div_iff₀ ht').1 hz').le)
    (fun b hb => by
      simp only [Pi.smul_apply, norm_smul, mul_left_comm c.ac]
      exact mul_le_mul_of_nonneg_left (hA b hb) (norm_nonneg _))
  have h := constraintRemainderRow_ray_bounds U c A B h0 hR (mul_nonneg hK ht)
    (fun z hz => (hChart' z hz).1) (fun z hz => by
      exact (hChart' z hz).2.trans_eq (by ring))
  refine ⟨h.1, fun hSmall => ?_⟩
  by_cases ht₀ : t = 0
  · simpa [R, ht₀] using h.2 (show 2 ≤ R by simp [R, ht₀])
  · have ht' := lt_of_le_of_ne ht (Ne.symm ht₀)
    have h₂ : 2 ≤ R := by dsimp only [R]; rw [if_neg ht₀, le_div_iff₀ ht']; linarith
    refine (h.2 h₂).trans_eq ?_
    dsimp only [R]
    rw [if_neg ht₀, div_div_eq_mul_div]
    ring

end

end CoreLean.WalkLocal
