module

public import CoreLean.RetainedLinearisingPairExtension

@[expose] public section

namespace CoreLean.Linearising.Data

open Filter Metric Topology
open scoped Classical Topology

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/- The derivative of the implicit map has identity on the parameter component
and an invertible diagonal operator on the fixed-point component. -/
private theorem implicit_prod_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : (E × Y) →L[ℂ] Y) (M : Y →L[ℂ] Y) (hD : ∀ v, D (0,v) = M v) (hM : IsUnit M) :
    Function.Bijective ((ContinuousLinearMap.fst ℂ E Y).prod D) := by
  obtain ⟨u, hu⟩ := hM
  let MInv : Y →L[ℂ] Y := ↑u⁻¹
  have hm₁ (z : Y) : M (MInv z) = z := by
    have h := congrArg (fun f : Y →L[ℂ] Y => f z) (Units.mul_inv u)
    simpa only [MInv, hu, mul_apply_eq_comp, one_apply_eq_self] using h
  have hm₂ (z : Y) : MInv (M z) = z := by
    have h := congrArg (fun f : Y →L[ℂ] Y => f z) (Units.inv_mul u)
    simpa only [MInv, hu, mul_apply_eq_comp, one_apply_eq_self] using h
  have hsum (e : E) (z : Y) : D (e,z) = D (e,0) + M z := by
    rw [show (e,z) = (e,0) + (0,z) by simp, map_add, hD]
  constructor
  · rintro ⟨e,z⟩ ⟨e',z'⟩ he
    have he' : e = e' := congrArg Prod.fst he
    have hz : D (e,z) = D (e',z') := congrArg Prod.snd he
    rw [he', hsum e' z, hsum e' z'] at hz
    have hz' := congrArg MInv (add_left_cancel hz)
    exact Prod.ext he' (by simpa only [hm₂] using hz')
  · rintro ⟨e,z⟩
    refine ⟨(e, MInv (z - D (e,0))), Prod.ext rfl ?_⟩
    change D (e, MInv (z - D (e,0))) = z
    rw [hsum, hm₁]
    abel

/-- Implicit inversion for a holomorphic family of the same contractions. -/
theorem extendedFix_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (P : E → Data X Y) {p₀ : E} {A₀ : X} (hB : 1 ≤ (P p₀).B) (hA₀ : ‖A₀‖ ≤ (P p₀).a₃)
    (hRadius : ∀ᶠ p in 𝓝 p₀, (P p).a₃ = (P p₀).a₃)
    (hWide : ∀ᶠ p in 𝓝 p₀, ∀ A, ‖A‖ ≤ 3 * (P p).r₀ / 2 →
      HasFDerivAt (P p).C ((P p).C' A) A ∧ ‖(P p).C' A‖ ≤ (P p).κ' * ‖A‖)
    (hJ : AnalyticAt ℂ (fun q : (E × X) × Y => (P q.1.1).C (q.1.2 - (P q.1.1).H q.2))
      ((p₀,A₀),(P p₀).fix A₀)) :
    AnalyticAt ℂ (fun p : E × X => (P p.1).extendedFix p.2) (p₀,A₀) := by
  let P₀ := P p₀
  let D₀ := P₀.fix A₀
  let r : E × X := (p₀,A₀)
  let u : (E × X) × Y := (r,D₀)
  let F₂ (q : (E × X) × Y) := q.2 - (P q.1.1).C (q.1.2 - (P q.1.1).H q.2)
  let F (q : (E × X) × Y) := (q.1, F₂ q)
  let M : Y →L[ℂ] Y := 1 + (P₀.C' (P₀.T A₀)).comp P₀.H
  have hF₂ : AnalyticAt ℂ F₂ u := analyticAt_snd.sub hJ
  have hF : AnalyticAt ℂ F u := analyticAt_fst.prod hF₂
  have hD := P₀.fix_spec hA₀
  have hT : ‖P₀.T A₀‖ ≤ P₀.r₀ := (P₀.norm_arg_le hA₀ hD.1).trans P₀.cond₁
  let I := ContinuousLinearMap.inr ℂ (E × X) Y
  have hI : HasFDerivAt (fun D : Y => (r,D)) I D₀ :=
    (hasFDerivAt_const r D₀).prodMk (hasFDerivAt_id D₀)
  have hf₂ : HasFDerivAt (fun D : Y => F₂ (r,D)) M D₀ := by
    change HasFDerivAt (fun D : Y => D - P₀.C (A₀ - P₀.H D)) M D₀
    have hA := (hasFDerivAt_const A₀ D₀).sub P₀.H.hasFDerivAt
    have h := (hasFDerivAt_id D₀).sub ((P₀.deriv_C (P₀.T A₀) hT).comp D₀ hA)
    have he : M = ContinuousLinearMap.id ℂ Y - (P₀.C' (P₀.T A₀)).comp (0 - P₀.H) := by
      apply ContinuousLinearMap.ext
      intro z
      change z + P₀.C' (P₀.T A₀) (P₀.H z) = z - P₀.C' (P₀.T A₀) (0 - P₀.H z)
      rw [zero_sub, map_neg, sub_neg_eq_add]
    rw [he]
    change HasFDerivAt (fun D : Y => D - P₀.C (A₀ - P₀.H D))
      (ContinuousLinearMap.id ℂ Y - (P₀.C' (P₀.T A₀)).comp (0 - P₀.H)) D₀ at h
    exact h
  have hpart := (hF₂.differentiableAt.hasFDerivAt.comp D₀ hI).unique hf₂
  let DF := (ContinuousLinearMap.fst ℂ (E × X) Y).prod (fderiv ℂ F₂ u)
  have hFD : HasFDerivAt F DF u := hasFDerivAt_fst.prodMk hF₂.differentiableAt.hasFDerivAt
  have hUnit : IsUnit M := by
    have hn : ‖-((P₀.C' (P₀.T A₀)).comp P₀.H)‖ < 1 := by
      rw [norm_neg]
      exact (P₀.norm_CH_le hA₀).trans_lt (by norm_num)
    simpa only [M, sub_neg_eq_add] using IsUnit.one_sub_of_norm_lt_one hn
  have hDerivY (v : Y) : fderiv ℂ F₂ u (0,v) = M v :=
    congrArg (fun D : Y →L[ℂ] Y => D v) hpart
  have hBij := implicit_prod_bijective (fderiv ℂ F₂ u) M hDerivY hUnit
  let DFa := ContinuousLinearEquiv.ofBijective DF (LinearMap.ker_eq_bot.2 hBij.1) (LinearMap.range_eq_top.2 hBij.2)
  have hStrict : HasStrictFDerivAt F (DFa : ((E × X) × Y) →L[ℂ] ((E × X) × Y)) u := by
    rw [ContinuousLinearEquiv.coe_ofBijective, ← hFD.fderiv]
    exact hF.hasStrictFDerivAt
  have hFu : F u = (r,0) := Prod.ext rfl (sub_eq_zero.2 hD.2.1)
  let ψ := hStrict.localInverse F DFa u
  have hψ : AnalyticAt ℂ ψ (r,0) := by
    have hCoe : ⇑(hStrict.toOpenPartialHomeomorph F) = F := hStrict.toOpenPartialHomeomorph_coe
    have hAna : AnalyticAt ℂ (hStrict.toOpenPartialHomeomorph F) u := by rwa [hCoe]
    have hDer : fderiv ℂ (hStrict.toOpenPartialHomeomorph F) u = (DFa : _ →L[ℂ] _) := by
      rw [hCoe]; exact hStrict.hasFDerivAt.fderiv
    have h := (hStrict.toOpenPartialHomeomorph F).analyticAt_symm' hStrict.mem_toOpenPartialHomeomorph_source hAna hDer
    rwa [hCoe, hFu] at h
  let g (p : E × X) := (ψ (p,0)).2
  have hg : AnalyticAt ℂ g r := analyticAt_snd.comp_of_eq
    (hψ.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) rfl
  have hg₀ : g r = D₀ := by
    change (ψ (r,0)).2 = D₀
    rw [← hFu, show ψ (F u) = u from hStrict.localInverse_apply_image]
  have hSmall : ∀ᶠ p in 𝓝 r, ‖g p‖ ≤ P₀.a₃ :=
    ((continuous_norm.continuousAt.comp hg.continuousAt).eventually_lt continuousAt_const
      (by change ‖g r‖ < P₀.a₃; rw [hg₀]; exact P₀.fix_inside hB hA₀)).mono fun _ h => h.le
  have hNear : ∀ᶠ p : E × X in 𝓝 r, ‖p.2‖ ≤ 3 * P₀.a₃ / 2 :=
    ((continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (by change ‖A₀‖ < 3 * P₀.a₃ / 2; linarith [P₀.a₃_pos])).mono fun _ h => h.le
  have hEmbed : Tendsto (fun p : E × X => (p, (0 : Y))) (𝓝 r) (𝓝 (F u)) := by
    rw [hFu]
    exact (continuous_id.prodMk continuous_const).continuousAt
  have hRight : ∀ᶠ p : E × X in 𝓝 r, F (ψ (p,0)) = (p,0) :=
    hEmbed.eventually hStrict.eventually_right_inverse
  apply hg.congr
  filter_upwards [hSmall, hNear, hRight, continuous_fst.continuousAt.tendsto.eventually hRadius,
    continuous_fst.continuousAt.tendsto.eventually hWide] with p hgp hnp hp hRadiusP hWideP
  have hp₁ : (ψ (p,0)).1 = p := congrArg Prod.fst hp
  have hp₂ : g p = (P p.1).C (p.2 - (P p.1).H (g p)) := by
    have h : g p - (P (ψ (p,0)).1.1).C ((ψ (p,0)).1.2 - (P (ψ (p,0)).1.1).H (g p)) = 0 :=
      congrArg Prod.snd hp
    rw [hp₁] at h
    exact sub_eq_zero.1 h
  rw [← hRadiusP] at hgp hnp
  have he : ∃! D, ‖D‖ ≤ (P p.1).a₃ ∧ D = (P p.1).C (p.2 - (P p.1).H D) :=
    ⟨g p, ⟨hgp, hp₂⟩, fun D hD => (P p.1).extendedFix_locally_unique hWideP hnp hD.1 hgp hD.2 hp₂⟩
  rw [extendedFix, dif_pos he]
  exact ((P p.1).extendedFix_locally_unique hWideP hnp (Classical.choose_spec he.exists).1 hgp
    (Classical.choose_spec he.exists).2 hp₂).symm

end

end CoreLean.Linearising.Data
