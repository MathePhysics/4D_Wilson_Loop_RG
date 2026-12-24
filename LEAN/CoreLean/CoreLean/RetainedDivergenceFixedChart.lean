module

public import CoreLean.RetainedDivergenceFixedAnalytic
public import CoreLean.RetainedDivergenceFixedFieldNorm

@[expose] public section

/-! Joint analytic fixed points in the exact retained field norm. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages PairConcrete Filter Topology Metric
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]


/-- Select the fixed point in coordinates carrying the desired field norm. -/
def retainedFixedInChart {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (T : Y ≃L[ℂ] Z)
    (Φ : E × Y → Y) (a : ℝ) (p : E) : Y :=
  T.symm (retainedDivergenceSelectedFixed (fun q => T (Φ (q.1,T.symm q.2))) a p)

/-- Transport the analytic fixed-point selection through a field norm chart. -/
theorem retained_fixed_in_chart_analytic {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] [FiniteDimensional ℂ Z]
    (T : Y ≃L[ℂ] Z) (n : Y → ℝ) (hT : ∀ x, ‖T x‖ = n x)
    (Φ : E × Y → Y) (p : E) (F B : Y) (f : Y → Y)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hCap : 16 * C * a ≤ 1)
    (hF : n F ≤ a / 2) (hB : n B ≤ a)
    (hEq : ∀ X, Φ (p,X) = F - f (X + B))
    (hA : ∀ X : Y, n X ≤ a → AnalyticAt ℂ Φ (p,X))
    (hf : ∀ X : Y, n X ≤ 4 * a → AnalyticAt ℂ f X)
    (hQ : ∀ X : Y, n X ≤ 4 * a → n (f X) ≤ C * n X^2) :
    AnalyticAt ℂ (retainedFixedInChart T Φ a) p ∧
      ∀ᶠ q in 𝓝 p, Φ (q,retainedFixedInChart T Φ a q) = retainedFixedInChart T Φ a q := by
  let Ψ (q : E × Z) := T (Φ (q.1,T.symm q.2))
  let g (x : Z) := T (f (T.symm x))
  have hTs (x : Z) : n (T.symm x) = ‖x‖ := by
    rw [← hT,T.apply_symm_apply]
  have hΨ (x : Z) : Ψ (p,x) = T F - g (x + T B) := by
    change T (Φ (p,T.symm x)) = T F - T (f (T.symm (x + T B)))
    rw [hEq,map_sub,map_add T.symm,T.symm_apply_apply]
  have hA' (x : Z) (hx : ‖x‖ ≤ a) : AnalyticAt ℂ Ψ (p,x) := by
    have hc : AnalyticAt ℂ (fun q : E × Z => (q.1,T.symm q.2)) (p,x) :=
      analyticAt_fst.prod ((T.symm.toContinuousLinearMap.analyticAt x).comp (f := Prod.snd) analyticAt_snd)
    have h := hA (T.symm x) (by rwa [hTs])
    exact (T.toContinuousLinearMap.analyticAt _).comp (f := fun q : E × Z => Φ (q.1,T.symm q.2))
      (h.comp (f := fun q : E × Z => (q.1,T.symm q.2)) hc)
  have hB' : ‖T B‖ ≤ a := (hT B).trans_le hB
  have hF' : ‖T F‖ ≤ a / 2 := (hT F).trans_le hF
  have hAn (x : Z) (hx : ‖x‖ ≤ 4 * a) : AnalyticAt ℂ g x := by
    have h := hf (T.symm x) (by rwa [hTs])
    exact (T.toContinuousLinearMap.analyticAt _).comp (f := fun y : Z => f (T.symm y))
      (h.comp (f := fun y : Z => T.symm y) (T.symm.toContinuousLinearMap.analyticAt x))
  have hQ' (x : Z) (hx : ‖x‖ ≤ 4 * a) : ‖g x‖ ≤ C * ‖x‖^2 := by
    change ‖T (f (T.symm x))‖ ≤ _
    rw [hT,← hTs x]
    exact hQ _ (by rwa [hTs])
  have hSmall (x : Z) (hx : ‖x‖ ≤ a) : ‖x + T B‖ ≤ 2 * a :=
    (norm_add_le _ _).trans (by linarith only [hx,hB'])
  have hMap (x : Z) (hx : ‖x‖ ≤ a) : ‖Ψ (p,x)‖ < a := by
    rw [hΨ]
    have hx' := hSmall x hx
    have h := (hQ' (x + T B) (hx'.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 2) hC)
    have hsum := (norm_sub_le (T F) (g (x + T B))).trans (add_le_add hF' h)
    exact hsum.trans_lt (by nlinarith only [mul_le_mul_of_nonneg_right hCap ha.le,ha])
  have hD (x : Z) (hx : ‖x‖ ≤ a) : ‖fderiv ℂ (fun z => Ψ (p,z)) x‖ ≤ 1 / 2 := by
    have hdiff : DifferentiableOn ℂ g (ball 0 (4 * a)) := fun x hx =>
      (hAn x (mem_ball_zero_iff.1 hx).le).differentiableAt.differentiableWithinAt
    have hm : ∀ x ∈ ball (0 : Z) (4 * a), ‖g x‖ ≤ C * (4 * a)^2 := fun x hx =>
      (hQ' x (mem_ball_zero_iff.1 hx).le).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hx).le 2) hC)
    have h := CauchyBanach.norm_fderiv_le (show 0 < 4 * a by positivity) hdiff hm
      (X := x + T B) (by linarith only [hSmall x hx])
    have hDer : ‖fderiv ℂ g (x + T B)‖ ≤ 8 * C * a :=
      h.trans_eq (by field_simp [ha.ne']; ring)
    have hgDer := (hAn (x + T B) ((hSmall x hx).trans (by linarith))).differentiableAt.hasFDerivAt
    have hShift : HasFDerivAt (fun z : Z => z + T B) (ContinuousLinearMap.id ℂ Z) x :=
      (hasFDerivAt_id x).add_const (T B)
    have hΦ := (hasFDerivAt_const (T F) x).sub (hgDer.comp x hShift)
    have hΦ' := hΦ.congr_of_eventuallyEq (Filter.Eventually.of_forall hΨ)
    rw [hΦ'.fderiv,ContinuousLinearMap.comp_id,zero_sub]
    exact (norm_neg (fderiv ℂ g (x + T B))).trans_le (hDer.trans (by linarith only [hCap]))
  obtain ⟨hJ,hFix⟩ := retainedDivergence_selected_fixed_analytic Ψ ha hA' hMap hD
  refine ⟨(T.symm.toContinuousLinearMap.analyticAt _).comp hJ,?_⟩
  filter_upwards [hFix] with q h
  change T (Φ (q,T.symm (retainedDivergenceSelectedFixed Ψ a q))) =
    retainedDivergenceSelectedFixed Ψ a q at h
  exact T.injective (h.trans (T.apply_symm_apply _).symm)

/-- The analytic choice takes the previously constructed unique
bounded solution at the base parameter. -/
theorem retained_fixed_in_chart_agrees {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (T : Y ≃L[ℂ] Z) (n : Y → ℝ) (hT : ∀ x, ‖T x‖ = n x)
    (Φ : E × Y → Y) (p : E) (a : ℝ) (W : Y)
    (hW : n W ≤ a) (hFix : Φ (p,W) = W) (hUni : ∀ A, n A ≤ a → Φ (p,A) = A → A = W) :
    retainedFixedInChart T Φ a p = W := by
  let Ψ (q : E × Z) := T (Φ (q.1,T.symm q.2))
  have hFixed : ‖T W‖ ≤ a ∧ Ψ (p,T W) = T W := by
    refine ⟨(hT W).trans_le hW, ?_⟩
    change T (Φ (p,T.symm (T W))) = _
    rw [T.symm_apply_apply,hFix]
  have h : ∃! Z, ‖Z‖ ≤ a ∧ Ψ (p,Z) = Z := by
    refine ⟨T W,hFixed,?_⟩
    intro Z hZ
    have hNorm : n (T.symm Z) ≤ a := (hT (T.symm Z)).symm.trans_le
      ((congrArg norm (T.apply_symm_apply Z)).trans_le hZ.1)
    have he : Φ (p,T.symm Z) = T.symm Z := T.injective (hZ.2.trans (T.apply_symm_apply Z).symm)
    exact (T.apply_symm_apply Z).symm.trans (congrArg T (hUni (T.symm Z) hNorm he))
  change T.symm (retainedDivergenceSelectedFixed Ψ a p) = W
  unfold retainedDivergenceSelectedFixed
  rw [dite_eq_left h, h.unique (Classical.choose_spec h.exists) hFixed, T.symm_apply_apply]

/-- Select the unique physical fixed point after measuring the field
in the order-star norm of the base configuration. -/
def retainedDivergenceChartFixed (hG : G.LieInput) (V : Cfg) (Φ : E × Lie[hG] → Lie[hG])
    (a : ℝ) (p : E) : Lie[hG] :=
  let T := retainedDivergenceFixedFieldEquiv hG V
  T.symm (retainedDivergenceSelectedFixed (fun q => T (Φ (q.1,T.symm q.2))) a p)

/-- The physical selection is analytic at each chart point with a
quadratic Green response and the small forcing bound. -/
theorem retainedDivergence_chart_fixed_analytic (hG : G.LieInput) (V : Cfg)
    (Φ : E × Lie[hG] → Lie[hG]) (p : E) (F B : Lie[hG]) (f : Lie[hG] → Lie[hG])
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hCap : 16 * C * a ≤ 1)
    (hF : landauFieldNorm V (fun _ => 1) F.val ≤ a / 4)
    (hB : landauFieldNorm V (fun _ => 1) B.val ≤ a)
    (hEq : ∀ X, Φ (p,X) = F - f (X + B))
    (hA : ∀ X : Lie[hG], landauFieldNorm V (fun _ => 1) X.val ≤ a → AnalyticAt ℂ Φ (p,X))
    (hf : ∀ X : Lie[hG], landauFieldNorm V (fun _ => 1) X.val ≤ 4 * a → AnalyticAt ℂ f X)
    (hQ : ∀ X : Lie[hG], landauFieldNorm V (fun _ => 1) X.val ≤ 4 * a →
      landauFieldNorm V (fun _ => 1) (f X).val ≤ C * landauFieldNorm V (fun _ => 1) X.val^2) :
    AnalyticAt ℂ (retainedDivergenceChartFixed hG V Φ a) p ∧
      ∀ᶠ q in 𝓝 p, Φ (q,retainedDivergenceChartFixed hG V Φ a q) =
        retainedDivergenceChartFixed hG V Φ a q :=
  retained_fixed_in_chart_analytic (retainedDivergenceFixedFieldEquiv hG V)
    (fun A => landauFieldNorm V (fun _ => 1) A.val) (retainedDivergenceFixedFieldEquiv_norm hG V)
    Φ p F B f ha hC hCap (hF.trans (by linarith only [ha])) hB hEq hA hf hQ

/-- The analytic fixed-point selection agrees with the physical fixed
point proved on the real-radius ball. -/
theorem retainedDivergence_chart_fixed_agrees (hG : G.LieInput) (V : Cfg) (p : E) (a : ℝ)
    (Φ : E × Lie[hG] → Lie[hG]) (φ : Lie[hG] → Form1 N (SequenceAverages.N0 S)) (W : Lie[hG])
    (hΦ : ∀ A : Lie[hG], (Φ (p,A)).val = φ A)
    (hW : RetainedDivergenceFixedOnBall hG V a φ W.val) :
    (retainedDivergenceChartFixed hG V Φ a p).val = W.val := by
  obtain ⟨_,_,_,hWn,hUnique,hFix⟩ := hW
  have hFixed : Φ (p,W) = W := by
    apply Subtype.ext
    change (Φ (p,W)).val = W.val
    rw [hΦ]
    simpa only [retainedLieProjection_self hG W] using hFix
  have hUni (A : Lie[hG]) (hA : landauFieldNorm V (fun _ => 1) A.val ≤ a)
      (hEq : Φ (p,A) = A) : A = W := by
    apply Subtype.ext
    exact hUnique A hA ((hΦ A).symm.trans (congrArg Subtype.val hEq))
  have h := retained_fixed_in_chart_agrees (retainedDivergenceFixedFieldEquiv hG V)
    (fun A => landauFieldNorm V (fun _ => 1) A.val) (retainedDivergenceFixedFieldEquiv_norm hG V)
    Φ p a W hWn hFixed hUni
  exact congrArg Subtype.val h

end

end CoreLean.WalkLocal
