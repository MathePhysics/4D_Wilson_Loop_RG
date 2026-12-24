module

public import CoreLean.RetainedTripleSetFixedAnalytic
public import CoreLean.RetainedTripleFixedValues

@[expose] public section

/-! The forced fixed point and its analytic response to both inputs. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The physical fixed-point and decay clauses, using the verified
quadratic and differentiated bounds for the actual source. -/
theorem retainedTripleSet_fixed_consequences (hG : G.LieInput) (Z : Set Torus)
    (V : E → Cfg) (J : E → Forms) (op : E → RetainedTripleSetOperators hG Z)
    (D : E → Forms → Rows[Z]) (src : E × Space[hG,Z] → Source) (q₀ : E)
    {β B θ a CQ CL K C₇ γ : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hCQ : 0 ≤ CQ) (hCL : 0 ≤ CL) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hCap : 16 * (B*CQ) * a ≤ 1) (hCapγ : K*γ ≤ 1/4) (hCapL : 4 * (B*CL) * a ≤ 1)
    (hC₁ : 2*K ≤ C₇) (hC₂ : 8*(B*CQ) ≤ C₇) (hC₃ : 2*K*γ+1 ≤ C₇)
    (hΦAn : ∀ (Abar f A : Space[hG,Z]),
      landauFieldNorm (V q₀) (fun _ => 1) (A+Abar).val ≤ 4*a → AnalyticAt ℂ
      (fun p : (E × Space[hG,Z] × Space[hG,Z]) × Space[hG,Z] =>
        retainedTripleSetFixedMap hG Z (V p.1.1) (J p.1.1) (op p.1.1) (D p.1.1)
          p.1.2.1 p.1.2.2 p.2) ((q₀,Abar,f),A))
    (hOps : RetainedTripleSetOperatorBounds hG Z (V q₀) (op q₀) β B θ) :
    let X := Space[hG,Z]
    let n (w : Bp S → ℝ) := landauFieldNorm (V q₀) w
    let nr (w : Bp S → ℝ) := retainedTripleResponseNorm (V q₀) w β
    let n₀ := n (fun _ => 1)
    let nr₀ := nr (fun _ => 1)
    let ns (w : Bp S → ℝ) (g : Source) := retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) (V q₀) w β g
    let Ng (z : E × X) := retainedTripleSetGradient hG Z (V z.1) (J z.1) (op z.1) (D z.1) z.2
    let Q := fun A : X => (op q₀).green
      (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀) (J q₀) (op q₀) A.val))
    (∀ A : X, n₀ A.val ≤ 4*a →
      AnalyticAt ℂ src (q₀,A) ∧
      (∀ᶠ z in 𝓝 (q₀,A), retainedTripleCompress hG Z (retainedTripleSource (V z.1) (src z)) = Ng z) ∧
      (∀ᶠ z in 𝓝 (q₀,A), RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) (src z)) ∧
      ns (fun _ => 1) (src (q₀,A)) ≤ CQ*n₀ A.val^2 ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ Δ : X,
        ns w (fderiv ℂ (fun A' : X => src (q₀,A')) A Δ) ≤ CL*n₀ A.val*n w Δ.val) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ A : X, nr w (Q A).val ≤ K*γ*n w A.val) →
    let F := retainedTripleSetSelectedFixed hG Z q₀ V J op D a
    ∀ Abar f : X, n₀ Abar.val ≤ a → n₀ f.val ≤ a/4 →
      let z := (q₀,Abar,f)
      let Φ := retainedTripleSetFixedMap hG Z (V q₀) (J q₀) (op q₀) (D q₀) Abar f
      (∀ A : X, n₀ A.val ≤ a → n₀ (Φ A).val ≤ a) ∧
      (∀ A A' : X, n₀ A.val ≤ a → n₀ A'.val ≤ a →
        n₀ (Φ A - Φ A').val ≤ 1/2*n₀ (A-A').val) ∧
      n₀ (F z).val ≤ a ∧ Φ (F z) = F z ∧
      (∀ A : X, n₀ A.val ≤ a → Φ A = A → A = F z) ∧ AnalyticAt ℂ F z ∧
      (∀ᶠ z' in 𝓝 z, retainedTripleSetFixedMap hG Z (V z'.1) (J z'.1) (op z'.1) (D z'.1)
        z'.2.1 z'.2.2 (F z') = F z') ∧
      n₀ (F z).val ≤ 2*n₀ f.val + C₇*(γ*n₀ Abar.val + n₀ Abar.val^2) ∧
      nr₀ (F z + f).val ≤ C₇*(γ*n₀ Abar.val + n₀ Abar.val^2 + n₀ f.val^2) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ δAbar δf : X,
        nr w (fderiv ℂ (fun x : X × X => F (q₀,x.1,x.2)) (Abar,f) (δAbar,δf)).val ≤
          C₇*n w δAbar.val + 2*nr w δf.val := by
  intro X n nr n₀ nr₀ ns Ng Q hSource hQ' F Abar f hAbar hf z Φ
  let V₀ := V q₀
  let op₀ := op q₀
  let W := -f + Q Abar
  let G₀ (A : X) := op₀.green (Ng (q₀,A))
  let g₀ (A : X) := src (q₀,A)
  have hw : landauWeightOfRate (S := S) θ (fun _ => 1) := retainedLinearisingWeight_one θ hθ
  have hw' : landauWeightOfRate (S := S) (θ/2) (fun _ => 1) := retainedLinearisingWeight_one _ (by positivity)
  have hn (A : X) : 0 ≤ n₀ A.val := landauFieldNorm_nonneg V₀ _ (fun _ => zero_le_one) A.val
  have hg (A : X) (hA : n₀ A.val ≤ 4*a) : AnalyticAt ℂ G₀ A := by
    obtain ⟨hs,he,hl,_,_⟩ := hSource A hA
    have hCoord : Tendsto (fun W : X => (q₀,W)) (𝓝 A) (𝓝 (q₀,A)) := (continuous_const.prodMk continuous_id).continuousAt
    have hs₀ : AnalyticAt ℂ g₀ A := hs.comp (f := fun W : X => (q₀,W)) (analyticAt_const.prod analyticAt_id)
    exact (retainedTripleSet_green_derivative hG Z V₀ (J q₀) op₀ (D q₀) g₀ A (0 : X)
      hOps _ hw hs₀ (hCoord.eventually hl) (hCoord.eventually he)).1
  have hG₀ (A : X) (hA : n₀ A.val ≤ 4*a) : nr₀ (G₀ A).val ≤ (B*CQ)*n₀ A.val^2 := by
    obtain ⟨_,he,hl,hb,_⟩ := hSource A hA
    have hEq := congrArg op₀.green he.self_of_nhds
    have h := hOps.response _ hw (g₀ A) hl.self_of_nhds
    change nr₀ (op₀.green (retainedTripleCompress hG Z (retainedTripleSource V₀ (g₀ A)))).val ≤ _ at h
    exact (congrArg (fun Z : X => nr₀ Z.val) hEq).symm.trans_le
      ((h.trans (mul_le_mul_of_nonneg_left hb hB)).trans_eq (by ring))
  have hW : n₀ W.val ≤ a/2 := by
    have hb := (retainedTripleResponseNorm_field_le V₀ (fun _ => 1) hw.1 β (Q Abar).val).trans (hQ' _ hw' Abar)
    have hb' : n₀ (Q Abar).val ≤ a/4 := by
      have h := mul_le_mul hCapγ hAbar (hn Abar) (by norm_num : (0 : ℝ) ≤ 1/4)
      exact (hb.trans h).trans_eq (by ring)
    have he : W.val = (Q Abar).val-f.val := by change -f.val+(Q Abar).val = _; exact neg_add_eq_sub _ _
    have hsub : n₀ ((Q Abar).val-f.val) ≤ n₀ (Q Abar).val+n₀ f.val :=
      landauFieldNorm_sub_le V₀ (fun _ => 1) (fun _ => zero_le_one) (Q Abar).val f.val
    exact (congrArg n₀ he).trans_le (hsub.trans ((add_le_add hb' hf).trans_eq (by ring)))
  let Φa (P : (E × X × X) × X) :=
    retainedTripleSetFixedMap hG Z (V P.1.1) (J P.1.1) (op P.1.1) (D P.1.1) P.1.2.1 P.1.2.2 P.2
  have hΦ (A : X) (hA : n₀ A.val ≤ a) : AnalyticAt ℂ Φa (z,A) := by
    have hSub := landauFieldNorm_sub_le V₀ (fun _ => 1) (fun _ => zero_le_one) A.val (-Abar.val)
    have hAdd : n₀ (A+Abar).val ≤ n₀ A.val+n₀ Abar.val := by
      simpa only [n₀,n,V₀,Submodule.coe_add,sub_neg_eq_add,landauFieldNorm_neg] using hSub
    exact hΦAn Abar f A (hAdd.trans (by linarith only [hA,hAbar,ha]))
  obtain ⟨hMap,hLip,hF,hFix,hUni,hFa,hNear,hSize⟩ :=
    retained_triple_selected_fixed_for hG Z V₀ G₀ W Abar Φa z (fun _ => rfl) ha
      (mul_nonneg hB hCQ) hCap hΦ hg
      (fun A hA => (retainedTripleResponseNorm_field_le V₀ (fun _ => 1) hw.1 β (G₀ A).val).trans (hG₀ A hA)) hW hAbar
  change n₀ (F z).val ≤ a at hF
  obtain ⟨hSize₁,hSize₂⟩ := retained_triple_fixed_sizes_for hG Z V₀ G₀ Q (F z) Abar f
    (mul_nonneg hB hCQ) hK hγ hCap hCapγ hF hAbar hf hFix hSize (hQ' _ hw' Abar) hG₀
  have h₂ : 2*(B*CQ) ≤ C₇ := (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) (mul_nonneg hB hCQ)).trans hC₂
  have h₁ : K ≤ C₇ := (le_mul_of_one_le_left hK (by norm_num : (1 : ℝ) ≤ 2)).trans hC₁
  have hVal : n₀ (F z).val ≤ 2*n₀ f.val + C₇*(γ*n₀ Abar.val+n₀ Abar.val^2) :=
    (hSize₁.trans (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hC₁ (mul_nonneg hγ (hn Abar))))
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))).trans_eq (by ring)
  have hResp : nr₀ (F z + f).val ≤ C₇*(γ*n₀ Abar.val + n₀ Abar.val^2+n₀ f.val^2) :=
    (hSize₂.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hγ (hn Abar)))
      (mul_le_mul_of_nonneg_right hC₂ (add_nonneg (sq_nonneg _) (sq_nonneg _))))).trans_eq (by ring)
  refine ⟨fun A hA => (hMap A hA).trans (by linarith only [ha]),hLip,hF,hFix,hUni,hFa,hNear,hVal,hResp,?_⟩
  intro w hww δAbar δf
  let U := F z + Abar
  let z₀ := (Abar,f)
  let F₀ (x : X × X) := F (q₀,x.1,x.2)
  have hU : n₀ U.val ≤ 2*a := by
    have h := landauFieldNorm_sub_le V₀ (fun _ => 1) (fun _ => zero_le_one) (F z).val (-Abar.val)
    have h' : n₀ U.val ≤ n₀ (F z).val+n₀ Abar.val := by
      simpa only [U,n₀,n,V₀,Submodule.coe_add,sub_neg_eq_add,landauFieldNorm_neg] using h
    exact h'.trans (by linarith only [hF,hAbar])
  have hU₄ := hU.trans (by linarith only [ha] : 2*a ≤ 4*a)
  have hF₀ : AnalyticAt ℂ F₀ z₀ := hFa.comp (f := fun x : X × X => (q₀,x.1,x.2))
    (analyticAt_const.prod analyticAt_id)
  have hFnear : ∀ᶠ x in 𝓝 z₀, retainedTripleSetFixedMap hG Z V₀ (J q₀) op₀ (D q₀) x.1 x.2 (F₀ x) = F₀ x :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto : Tendsto (fun x : X × X => (q₀,x)) (𝓝 z₀) (𝓝 z)).eventually hNear
  have hwθ : landauWeightOfRate θ w := ⟨hww.1,fun y z => (hww.2 y z).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hθ] : θ/2 ≤ θ) (dB_nonneg S y z))) (hww.1 z).le)⟩
  have hCoord : Tendsto (fun A : X => (q₀,A)) (𝓝 U) (𝓝 (q₀,U)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨hs,he,hl,_,hd⟩ := hSource U hU₄
  have hs₀ : AnalyticAt ℂ g₀ U := hs.comp (f := fun A : X => (q₀,A)) (analyticAt_const.prod analyticAt_id)
  have hL (Y : X) : nr w (fderiv ℂ G₀ U Y).val ≤ 1/2*n w Y.val := by
    have hh := (retainedTripleSet_green_derivative hG Z V₀ (J q₀) op₀ (D q₀) g₀ U Y
      hOps w hwθ hs₀ (hCoord.eventually hl) (hCoord.eventually he)).2
    have hsmall : (B*CL)*n₀ U.val ≤ 1/2 := by
      have hu := mul_le_mul_of_nonneg_left hU (mul_nonneg hB hCL)
      linarith only [hu,hCapL]
    exact (hh.trans (mul_le_mul_of_nonneg_left (hd w hww Y) hB)).trans
      (((show B*(CL*n₀ U.val*n w Y.val) = ((B*CL)*n₀ U.val)*(n w Y.val) by ring)).trans_le
        (mul_le_mul_of_nonneg_right hsmall (landauFieldNorm_nonneg V₀ w (fun y => (hww.1 y).le) Y.val)))
  let QL := LinearMap.toContinuousLinearMap (op₀.green ∘ₗ retainedTripleCompress hG Z ∘ₗ
    retainedTripleSetQuadraticOperator hG Z V₀ (J q₀) op₀ ∘ₗ X.subtype)
  have hD := retained_triple_fixed_decay_for hG Z V₀ G₀ QL F₀ Abar f δAbar δf w hww.1
    hF₀ hFnear (hg U hU₄) (hQ' w hww) hL
  exact hD.trans (add_le_add (mul_le_mul_of_nonneg_right (by rwa [← mul_assoc] : 2*(K*γ)+1 ≤ C₇)
    (landauFieldNorm_nonneg V₀ w (fun y => (hww.1 y).le) δAbar.val)) le_rfl)

end

end CoreLean.WalkLocal
