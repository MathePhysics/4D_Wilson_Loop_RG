module

public import CoreLean.RetainedTripleSetFixedConsequences
public import CoreLean.RetainedTripleReconstruction

@[expose] public section

/-! Reconstruction on the physical supported fine space from selected layer data. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The analytic value and weighted derivative of the reconstructed
solution, using the actual selected lift and supported fixed point. -/
theorem retainedTripleSet_solution_consequences (hG : G.LieInput) (Z : Set Torus)
    (V : Cfg) (op : E → RetainedTripleSetOperators hG Z) (q₀ : E)
    (D : E × Forms → Rows[Z]) (F : E × Space[hG,Z] × Space[hG,Z] → Space[hG,Z])
    {β B θ a C K κ γ C₇ : ℝ}
    (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (ha : 0 < a) (hSmall : 4*κ*B*a ≤ 1)
    (hOps : RetainedTripleSetOperatorBounds hG Z V (op q₀) β B θ)
    (hH : ∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hH₀ : ∀ ν, AnalyticAt ℂ (fun q => (op q).H₀ ν) q₀)
    (hCᵥ : 2*B*(1+C*γ+C*a) ≤ C₇) (hC𝒻 : 2*(1+C*a/4) ≤ C₇)
    (hCd : (1+B*K)*((C+1)*B) ≤ C₇) (hCf : (1+B*K)*2 ≤ C₇) :
    let w₀ : Bp S → ℝ := fun _ => 1
    let n (w : Bp S → ℝ) := landauFieldNorm V w
    let nr (w : Bp S → ℝ) := retainedTripleResponseNorm V w β
    let nb := retainedTripleSetLayerNorm (N := N) Z
    (∀ A : Space[hG,Z], n w₀ A.val ≤ 2*a →
      AnalyticAt ℂ D (q₀,A.val) ∧ (∀ c, D (q₀,A.val) c ∈ G.lieC) ∧
      nb w₀ (D (q₀,A.val)) ≤ 2*κ*(n w₀ A.val)^2 ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ X : Space[hG,Z],
        let d := fderiv ℂ (fun W => D (q₀,W)) A.val X.val
        nb w d ≤ K*n w X.val ∧ ∀ c, d c ∈ G.lieC) →
    (∀ Abar f : Space[hG,Z], n w₀ Abar.val ≤ a → n w₀ f.val ≤ a/4 →
      let p := (q₀,Abar,f)
      AnalyticAt ℂ F p ∧ n w₀ (F p).val ≤ a ∧
      nr w₀ (F p+f).val ≤ C*(γ*n w₀ Abar.val+(n w₀ Abar.val)^2+(n w₀ f.val)^2) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ δAbar δf : Space[hG,Z],
        nr w (fderiv ℂ (fun x : Space[hG,Z] × Space[hG,Z] => F (q₀,x.1,x.2)) (Abar,f) (δAbar,δf)).val ≤
          C*n w δAbar.val+2*nr w δf.val) →
    let sol (z : E × Rows[Z] × Space[hG,Z]) :=
      let B := (op z.1).H₀ z.2.1
      let A := F (z.1,B,z.2.2)+B
      A-(op z.1).H (D (z.1,A.val))
    sol (q₀,0,0) = 0 ∧
    ∀ (ν : Rows[Z]) (f : Space[hG,Z]), (∀ c, ν c ∈ G.lieC) → B*nb w₀ ν ≤ a → n w₀ f.val ≤ a/4 →
      AnalyticAt ℂ sol (q₀,ν,f) ∧ nr w₀ (sol (q₀,ν,f)).val ≤ C₇*(nb w₀ ν+nr w₀ f.val) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ (δν : Rows[Z]) (δf : Space[hG,Z]),
        (∀ c, δν c ∈ G.lieC) →
        nr w (fderiv ℂ (fun x : Rows[Z] × Space[hG,Z] => sol (q₀,x.1,x.2)) (ν,f) (δν,δf)).val ≤
          C₇*(nb w δν+nr w δf.val) := by
  intro w₀ n nr nb hD hF sol
  let X := Space[hG,Z]
  let H := fun q : E => (op q).H
  let H₀ := fun q : E => (op q).H₀
  let Fe (z : X × X) := F (q₀,z.1,z.2)
  let D₀ (A : Forms) := D (q₀,A)
  have hw₀ : landauWeightOfRate θ w₀ := retainedLinearisingWeight_one θ hθ
  have hZero : n w₀ (0 : X).val = 0 := by
    simpa only [map_zero,norm_zero] using (retainedTripleFieldEquiv_norm hG Z V (0 : X)).symm
  refine ⟨?_,?_⟩
  · have h₀ := (hF 0 0 (hZero.trans_le ha.le) (hZero.trans_le (by positivity))).2.2.1
    change nr w₀ (F (q₀,0,0)+0).val ≤ C*(γ*n w₀ (0 : X).val+(n w₀ (0 : X).val)^2+(n w₀ (0 : X).val)^2) at h₀
    simp only [hZero,mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at h₀
    have hF₀ : F (q₀,0,0) = 0 := by
      apply (retainedTripleFieldEquiv hG Z V).injective
      rw [map_zero]
      apply norm_le_zero_iff.mp
      rw [retainedTripleFieldEquiv_norm]
      exact (retainedTripleResponseNorm_field_le V w₀ hw₀.1 β _).trans h₀
    have hD₀ := (hD 0 (hZero.trans_le (by positivity))).2.2.1
    change nb w₀ (D (q₀,(0 : X).val)) ≤ 2*κ*(n w₀ (0 : X).val)^2 at hD₀
    simp only [hZero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hD₀
    have hD₀' : D (q₀,(0 : X).val) = 0 := by
      apply (retainedTripleSetLayerScale Z).injective
      rw [map_zero]
      exact norm_le_zero_iff.mp ((retainedTripleSetLayerScale_norm Z _).trans_le hD₀)
    change F (q₀,H₀ q₀ 0,0)+H₀ q₀ 0-H q₀ (D (q₀,(F (q₀,H₀ q₀ 0,0)+H₀ q₀ 0).val)) = 0
    rw [map_zero,hF₀,add_zero,hD₀',map_zero,sub_zero]
  · intro ν f hν hνa hf
    let Abar := H₀ q₀ ν
    let p := (q₀,Abar,f)
    let A := F p+Abar
    have hAbar : n w₀ Abar.val ≤ a :=
      ((retainedTripleResponseNorm_field_le V w₀ hw₀.1 β Abar.val).trans
        (hOps.lift w₀ hw₀ ν hν).2).trans hνa
    obtain ⟨hFa,hF₀,hFr,hFd⟩ := hF Abar f hAbar hf
    have hA : n w₀ A.val ≤ 2*a := by
      have hh := landauFieldNorm_sub_le V w₀ (fun _ => zero_le_one) (F p).val (-Abar.val)
      have hAdd : n w₀ A.val ≤ n w₀ (F p).val+n w₀ Abar.val := by
        simpa only [A,n,Submodule.coe_add,sub_neg_eq_add,landauFieldNorm_neg] using hh
      exact hAdd.trans (by linarith only [hF₀,hAbar])
    obtain ⟨hDa,hLie,hDq,hDw⟩ := hD A hA
    have hSa : AnalyticAt ℂ sol (q₀,ν,f) :=
      retainedTriple_solution_analyticAt_for hG Z H H₀ D F q₀ ν f hH hH₀ hFa hDa
    have hFr' : nr w₀ (F p+f).val ≤ C*(γ*n w₀ Abar.val)+8*(C/8)*((n w₀ Abar.val)^2+(n w₀ f.val)^2) :=
      hFr.trans_eq (by ring)
    have hV := retained_triple_solution_value_for hG Z V (H q₀) (H₀ q₀) D₀ (fun B f => F (q₀,B,f)) ν f
      hθ hB (show 0 ≤ C/8 by positivity) hκ hC hγ nb hOps.lift hν hSmall hLie hνa hf hA hDq hFr'
    have hVal : nr w₀ (sol (q₀,ν,f)).val ≤ C₇*(nb w₀ ν+nr w₀ f.val) := by
      have h₁ : 2*B*(1+C*γ+8*(C/8)*a) ≤ C₇ := by convert hCᵥ using 1 <;> ring
      have h₂ : 2*(1+2*(C/8)*a) ≤ C₇ := by convert hC𝒻 using 1 <;> ring
      have hm : 0 ≤ nb w₀ ν := retainedTripleSetLayerNorm_nonneg Z w₀ (fun _ => zero_le_one) ν
      have hn : 0 ≤ nr w₀ f.val := (landauFieldNorm_nonneg V w₀ (fun _ => zero_le_one) f.val).trans
        (retainedTripleResponseNorm_field_le V w₀ hw₀.1 β f.val)
      exact (hV.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ hm) (mul_le_mul_of_nonneg_right h₂ hn))).trans_eq
        (by ring)
    refine ⟨hSa,hVal,?_⟩
    intro w hw δν δf hδν
    have hwθ : landauWeightOfRate θ w := ⟨hw.1,fun y z => (hw.2 y z).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith only [hθ] : θ/2 ≤ θ) (dB_nonneg S y z))) (hw.1 z).le)⟩
    have hFa' : AnalyticAt ℂ Fe (Abar,f) :=
      hFa.comp (f := fun x : X × X => (q₀,x)) (analyticAt_const.prod analyticAt_id)
    have hDa' : AnalyticAt ℂ D₀ A.val :=
      hDa.comp (f := fun W : Forms => (q₀,W)) (analyticAt_const.prod analyticAt_id)
    have hd := retained_triple_solution_decay_for hG Z V (H q₀) (H₀ q₀) D₀ Fe ν δν f δf
      nb hOps.lift hB hK hC w hwθ hδν hFa' hDa' (hDw w hw) (hFd w hw)
    have hnb : 0 ≤ nb w δν := retainedTripleSetLayerNorm_nonneg Z w (fun y => (hw.1 y).le) δν
    have hnr : 0 ≤ nr w δf.val := (landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) δf.val).trans
      (retainedTripleResponseNorm_field_le V w hw.1 β δf.val)
    have he : (1+B*K)*((C+1)*B*nb w δν+2*nr w δf.val) =
        ((1+B*K)*((C+1)*B))*nb w δν+((1+B*K)*2)*nr w δf.val := by ring
    exact (hd.trans_eq he).trans ((add_le_add (mul_le_mul_of_nonneg_right hCd hnb)
      (mul_le_mul_of_nonneg_right hCf hnr)).trans_eq (by ring))

end

end CoreLean.WalkLocal

