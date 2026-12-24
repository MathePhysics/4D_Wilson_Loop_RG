module

public import CoreLean.FixedPointBall
public import CoreLean.PairDirichletQuadraticAnalytic
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-! Analytic selection of the unique bounded fixed points. -/

namespace CoreLean.WalkLocal

open Filter Metric Topology
open scoped Classical Topology

noncomputable section

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [FiniteDimensional ℂ X]

private theorem retainedDivergence_fixed_partial_derivative {Φ : E × X → X} {p : E} {x : X}
    (hA : AnalyticAt ℂ Φ (p,x)) :
    fderiv ℂ (fun y => Φ (p,y)) x = (fderiv ℂ Φ (p,x)).comp (ContinuousLinearMap.inr ℂ E X) := by
  have hI : HasFDerivAt (fun y : X => (p,y)) (ContinuousLinearMap.inr ℂ E X) x := by
    simpa using ((ContinuousLinearMap.inr ℂ E X).hasFDerivAt (x := x)).const_add (p,(0 : X))
  exact (hA.differentiableAt.hasFDerivAt.comp x hI).fderiv

private theorem retainedDivergence_local_fixed_analytic (Φ : E × X → X) (p : E) (x : X)
    (hA : AnalyticAt ℂ Φ (p,x)) (hFix : Φ (p,x) = x)
    (hD : ‖fderiv ℂ (fun y => Φ (p,y)) x‖ ≤ 1 / 2) :
    ∃ F : E → X, AnalyticAt ℂ F p ∧ F p = x ∧ ∀ᶠ q in 𝓝 p, Φ (q,F q) = F q := by
  let z := (p,x)
  let T := fderiv ℂ Φ z
  let R := T.comp (ContinuousLinearMap.inr ℂ E X)
  let F (q : E × X) := (q.1,q.2 - Φ q)
  let L := (ContinuousLinearMap.fst ℂ E X).prod (ContinuousLinearMap.snd ℂ E X - T)
  have hR : ‖R‖ ≤ 1 / 2 := by
    change ‖(fderiv ℂ Φ (p,x)).comp (ContinuousLinearMap.inr ℂ E X)‖ ≤ _
    rwa [← retainedDivergence_fixed_partial_derivative hA]
  have hF : AnalyticAt ℂ F z := analyticAt_fst.prod (analyticAt_snd.sub hA)
  have hL : HasFDerivAt F L z := hasFDerivAt_fst.prodMk
    (hasFDerivAt_snd.sub hA.differentiableAt.hasFDerivAt)
  have hInj : Function.Injective L := by
    intro q q' hEq
    let w := q - q'
    have hZero : L w = 0 := by rw [show w = q - q' from rfl,map_sub,hEq,sub_self]
    have h₁ : w.1 = 0 := congrArg Prod.fst hZero
    have h₂ : w.2 - T w = 0 := congrArg Prod.snd hZero
    have hw : ContinuousLinearMap.inr ℂ E X w.2 = w := Prod.ext h₁.symm rfl
    have hR' : w.2 = R w.2 := by
      rw [show R w.2 = T (ContinuousLinearMap.inr ℂ E X w.2) from rfl,hw]
      exact sub_eq_zero.1 h₂
    have h := (congrArg norm hR').trans_le ((R.le_opNorm w.2).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _)))
    have h₃ : w.2 = 0 := norm_eq_zero.1 (le_antisymm (by linarith only [h]) (norm_nonneg _))
    exact sub_eq_zero.1 (Prod.ext h₁ h₃)
  let L' := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hInj)
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hInj))
  have hStrict : HasStrictFDerivAt F (L' : (E × X) →L[ℂ] E × X) z := by
    rw [ContinuousLinearEquiv.coe_ofBijective,← hL.fderiv]
    exact hF.hasStrictFDerivAt
  let I := hStrict.localInverse F L' z
  have hAt : F z = (p,0) := Prod.ext rfl (sub_eq_zero.2 hFix.symm)
  have hI : AnalyticAt ℂ I (p,0) := by
    have he : ⇑(hStrict.toOpenPartialHomeomorph F) = F := hStrict.toOpenPartialHomeomorph_coe
    have hA' : AnalyticAt ℂ (hStrict.toOpenPartialHomeomorph F) z := by rwa [he]
    have hDer : fderiv ℂ (hStrict.toOpenPartialHomeomorph F) z = (L' : _ →L[ℂ] _) := by
      rw [he]
      exact hStrict.hasFDerivAt.fderiv
    have h := (hStrict.toOpenPartialHomeomorph F).analyticAt_symm'
      hStrict.mem_toOpenPartialHomeomorph_source hA' hDer
    rwa [he,hAt] at h
  let g (q : E) := (I (q,0)).2
  have hg : AnalyticAt ℂ g p := analyticAt_snd.comp
    (hI.comp (f := fun q : E => (q,(0 : X))) (analyticAt_id.prod analyticAt_const))
  have hInv (q : E) : (I (q,0)).2 = g q := rfl
  have hEq : g p = x := by
    rw [← hInv,← hAt,show I (F z) = z from hStrict.localInverse_apply_image]
  have hT : Tendsto (fun q : E => (q,(0 : X))) (𝓝 p) (𝓝 (F z)) := by
    rw [hAt]
    exact (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨g,hg,hEq,?_⟩
  filter_upwards [hT.eventually hStrict.eventually_right_inverse] with q h
  have h₁ : (I (q,0)).1 = q := congrArg Prod.fst h
  have h₂ : g q - Φ ((I (q,0)).1,g q) = 0 := congrArg Prod.snd h
  rw [h₁] at h₂
  exact (sub_eq_zero.1 h₂).symm

/-- The unique bounded fixed point, selected in the same closed ball
at every parameter. -/
def retainedDivergenceSelectedFixed (Φ : E × X → X) (a : ℝ) (p : E) : X :=
  if h : ∃! x, ‖x‖ ≤ a ∧ Φ (p,x) = x then Classical.choose h.exists else 0

/-- A strict self-map and a strict derivative bound on the physical
ball persist locally, so the selected fixed point is jointly analytic. -/
theorem retainedDivergence_selected_fixed_analytic (Φ : E × X → X) {p : E} {a : ℝ} (ha : 0 < a)
    (hA : ∀ x, ‖x‖ ≤ a → AnalyticAt ℂ Φ (p,x))
    (hMap : ∀ x, ‖x‖ ≤ a → ‖Φ (p,x)‖ < a)
    (hD : ∀ x, ‖x‖ ≤ a → ‖fderiv ℂ (fun y => Φ (p,y)) x‖ ≤ 1 / 2) :
    AnalyticAt ℂ (retainedDivergenceSelectedFixed Φ a) p ∧
      ∀ᶠ q in 𝓝 p, Φ (q,retainedDivergenceSelectedFixed Φ a q) = retainedDivergenceSelectedFixed Φ a q := by
  let U := closedBall (0 : X) a
  let d (z : E × X) := fderiv ℂ (fun y => Φ (z.1,y)) z.2
  have hCompact : IsCompact U := isCompact_closedBall _ _
  have hClose : ∀ᶠ q in 𝓝 p, ∀ x ∈ U,
      AnalyticAt ℂ Φ (q,x) ∧ ‖Φ (q,x)‖ < a ∧ ‖d (q,x)‖ < 3 / 4 := by
    apply hCompact.eventually_forall_of_forall_eventually
    intro x hx
    have hxn : ‖x‖ ≤ a := mem_closedBall_zero_iff.1 hx
    have hax := hA x hxn
    have hb : ‖Φ (p,x)‖ < a := hMap x hxn
    have hd : AnalyticAt ℂ d (p,x) := partial_fderiv_joint_analyticAt hax
    have hd' : ‖d (p,x)‖ < (3 / 4 : ℝ) := (hD x hxn).trans_lt (by norm_num)
    filter_upwards [hax.eventually_analyticAt,
      (continuous_norm.continuousAt.comp hax.continuousAt).eventually_lt continuousAt_const hb,
      (continuous_norm.continuousAt.comp hd.continuousAt).eventually_lt continuousAt_const
        hd'] with q h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  have hExist : ∀ᶠ q in 𝓝 p, ∃! x, ‖x‖ ≤ a ∧ Φ (q,x) = x := by
    filter_upwards [hClose] with q hq
    have hLip : ∀ x y, ‖x‖ ≤ a → ‖y‖ ≤ a → ‖Φ (q,x) - Φ (q,y)‖ ≤ 3 / 4 * ‖x - y‖ := by
      intro x y hx hy
      refine (convex_closedBall (0 : X) a).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z => Φ (q,z)) (f' := fun z => d (q,z)) (C := 3 / 4)
        ?_ ?_ (mem_closedBall_zero_iff.2 hy) (mem_closedBall_zero_iff.2 hx)
      · intro z hz
        have h := (hq z hz).1
        have hI : AnalyticAt ℂ (fun x : X => (q,x)) z := analyticAt_const.prod analyticAt_id
        exact (h.comp (f := fun x : X => (q,x)) hI).differentiableAt.hasFDerivAt.hasFDerivWithinAt
      · intro z hz
        exact (hq z hz).2.2.le
    let T : U → U := fun x => ⟨Φ (q,x.val),mem_closedBall_zero_iff.2 (hq x x.property).2.1.le⟩
    have hT : ContractingWith (3 / 4 : NNReal) T := by
      refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
      exact hLip x.val y.val (mem_closedBall_zero_iff.1 x.property) (mem_closedBall_zero_iff.1 y.property)
    letI : CompleteSpace U := isClosed_closedBall.completeSpace_coe
    obtain ⟨x,hx⟩ := hT.exists_fixedPoint (⟨0,mem_closedBall_self ha.le⟩ : U) (edist_ne_top _ _)
    refine ⟨x.val,⟨mem_closedBall_zero_iff.1 x.property,congrArg Subtype.val hx.1⟩,?_⟩
    intro y hy
    have hY : T (⟨y,mem_closedBall_zero_iff.2 hy.1⟩ : U) = ⟨y,mem_closedBall_zero_iff.2 hy.1⟩ :=
      Subtype.ext hy.2
    exact congrArg Subtype.val (hT.fixedPoint_unique' hY hx.1)
  obtain ⟨x,⟨hx,hFix⟩,hUni⟩ := hExist.self_of_nhds
  obtain ⟨g,hg,hgp,hgFix⟩ := retainedDivergence_local_fixed_analytic Φ p x (hA x hx) hFix (hD x hx)
  have hX : ‖g p‖ < a := by rw [hgp,← hFix]; exact hMap x hx
  have hG : ∀ᶠ q in 𝓝 p, ‖g q‖ < a :=
    (continuous_norm.continuousAt.comp hg.continuousAt).eventually_lt continuousAt_const hX
  have hEq : g =ᶠ[𝓝 p] retainedDivergenceSelectedFixed Φ a := by
    filter_upwards [hExist,hG,hgFix] with q hExists hBound hF
    have hChoose := Classical.choose_spec hExists.exists
    obtain ⟨y,hy,hunique⟩ := hExists
    rw [retainedDivergenceSelectedFixed,dif_pos (show ∃! x, ‖x‖ ≤ a ∧ Φ (q,x) = x from ⟨y,hy,hunique⟩)]
    exact (hunique _ ⟨hBound.le,hF⟩).trans (hunique _ hChoose).symm
  exact ⟨hg.congr hEq, by filter_upwards [hEq,hgFix] with q h h'; rw [← h]; exact h'⟩

end

end CoreLean.WalkLocal
