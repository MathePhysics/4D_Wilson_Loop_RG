module

public import CoreLean.RetainedTripleGradientResponse

@[expose] public section

/-! The reconstructed solution and its weighted variation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD

theorem retainedTripleResponseNorm_neg (V : Cfg) (w : Bp S → ℝ) (β : ℝ) (A : Forms) :
    retainedTripleResponseNorm V w β (-A) = retainedTripleResponseNorm V w β A := by
  have hD (i : Fin 4 × Fin 4) (x : Fine) :
      Dfw (aC S) V i.1 ((-A) i.2) x = -(Dfw (aC S) V i.1 (A i.2) x) :=
    congrFun (congrFun ((D0L (aC S) V).map_neg (A i.2)) i.1) x
  have h (Z W : Mat) : ‖-Z - -W‖ = ‖Z - W‖ := by rw [neg_sub_neg,norm_sub_rev]
  simp only [retainedTripleResponseNorm,retainedDivergenceOperatorGradientNorm,
    landauFieldNorm_neg,landauLocalHolderNorm,hD,norm_neg,Ad_neg,h]

theorem retainedTripleResponseNorm_add_le (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (β : ℝ) (A B : Forms) :
    retainedTripleResponseNorm V w β (A+B) ≤
      retainedTripleResponseNorm V w β A + retainedTripleResponseNorm V w β B := by
  have h := retained_divergence_response_norm_sub_le V w hw β A (-B)
  change retainedTripleResponseNorm V w β (A - -B) ≤
    retainedTripleResponseNorm V w β A + retainedTripleResponseNorm V w β (-B) at h
  rwa [sub_neg_eq_add,retainedTripleResponseNorm_neg] at h

/-- Reconstruct the value in the full response norm from the solved
fixed equation and the quadratic layer correction. -/
theorem retained_triple_solution_value_for (hG : G.LieInput) (ΩD : Set Torus) {Row : Type} [Fintype Row] (V : Cfg)
    (H H₀ : (Row → Mat) →ₗ[ℂ] Space[hG,ΩD]) (D : Forms → (Row → Mat))
    (F : Space[hG,ΩD] → Space[hG,ΩD] → Space[hG,ΩD])
    (ν : (Row → Mat)) (f : Space[hG,ΩD]) {β B θ a C K κ γ : ℝ}
    (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (nb₀ : (Bp S → ℝ) → (Row → Mat) → ℝ)
    (hOps : ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : Row → Mat, (∀ c, ν c ∈ G.lieC) →
      retainedTripleResponseNorm V w β (H ν).val ≤ B*nb₀ w ν ∧
      retainedTripleResponseNorm V w β (H₀ ν).val ≤ B*nb₀ w ν)
    (hν : ∀ c, ν c ∈ G.lieC) (hs : 4 * κ * B * a ≤ 1) :
    let w : Bp S → ℝ := fun _ => 1
    let n := landauFieldNorm V w
    let nr := retainedTripleResponseNorm V w β
    let m := nb₀ w ν
    let Abar := H₀ ν
    let A := F Abar f + Abar
    (∀ c, D A.val c ∈ G.lieC) →
    B*m ≤ a → n f.val ≤ a/4 → n A.val ≤ 2*a →
    nb₀ w (D A.val) ≤ 2*κ*n A.val^2 →
    nr (F Abar f+f).val ≤ K*(γ*n Abar.val)+8*C*(n Abar.val^2+n f.val^2) →
    nr (A-H (D A.val)).val ≤
      (2*B*(1+K*γ+8*C*a))*m + (2*(1+2*C*a))*nr f.val := by
  intro w n nr m Abar A hDlie hνa hf hA hD hF
  have hw : landauWeightOfRate θ w := retainedLinearisingWeight_one θ hθ
  have hnr (Z : Space[hG,ΩD]) : n Z.val ≤ nr Z.val := retainedTripleResponseNorm_field_le V w hw.1 β Z.val
  have hAbar : nr Abar.val ≤ B*m := (hOps w hw ν hν).2
  have hA₀ := (hnr Abar).trans hAbar
  have hn (Z : Space[hG,ΩD]) : 0 ≤ n Z.val := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) Z.val
  have hAbar₂ : n Abar.val^2 ≤ a * (B*m) := by
    rw [pow_two]
    exact mul_le_mul (hA₀.trans hνa) hA₀ (hn Abar) ((hn Abar).trans (hA₀.trans hνa))
  have hf₂ : n f.val^2 ≤ a/4 * nr f.val := by
    rw [pow_two]
    exact mul_le_mul hf (hnr f) (hn f) ((hn f).trans hf)
  have hQ : K * (γ * n Abar.val) ≤ (K*γ) * (B*m) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hA₀ (mul_nonneg hK hγ)
  have hAeq : A = (F Abar f + f) + Abar - f := by dsimp only [A]; abel
  have hAdd : nr ((F Abar f + f) + Abar).val ≤ nr (F Abar f + f).val + nr Abar.val :=
    retainedTripleResponseNorm_add_le V w hw.1 β _ _
  have hAresp : nr A.val ≤ (B*(1+K*γ+8*C*a))*m + (1+2*C*a)*nr f.val := by
    have hu : nr A.val ≤ (nr (F Abar f + f).val + nr Abar.val) + nr f.val := by
      rw [hAeq]
      exact (retained_divergence_response_norm_sub_le V w hw.1 β _ _).trans (add_le_add hAdd (le_refl _))
    exact (hu.trans (add_le_add (add_le_add (hF.trans
      (add_le_add hQ (mul_le_mul_of_nonneg_left (add_le_add hAbar₂ hf₂) (by positivity)))) hAbar) (le_refl _))).trans_eq
      (by ring)
  let v := H (D A.val)
  have hv : nr v.val ≤ n A.val := by
    have hh := ((hOps w hw (D A.val) hDlie).1).trans (mul_le_mul_of_nonneg_left hD hB)
    have hA₂ : n A.val^2 ≤ (2*a)*n A.val := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hA (hn A)
    calc
      _ ≤ B * (2*κ*n A.val^2) := hh
      _ ≤ B * (2*κ*((2*a)*n A.val)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA₂ (by positivity)) hB
      _ = (4*κ*B*a) * n A.val := by ring
      _ ≤ 1*n A.val := mul_le_mul_of_nonneg_right hs (hn A)
      _ = _ := one_mul _
  change nr (A-v).val ≤ _
  exact ((retained_divergence_response_norm_sub_le V w hw.1 β _ _).trans
    (add_le_add hAresp ((hv.trans (hnr A)).trans hAresp))).trans_eq (by ring)

/-- Reconstruct the value in the full response norm from the solved
fixed equation and the quadratic layer correction. -/
theorem retained_triple_solution_value (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (F : Space[hG,ΩD] → Space[hG,ΩD] → Space[hG,ΩD])
    (ν : Rows[ΩD]) (f : Space[hG,ΩD]) {β B θ a C K κ γ : ℝ}
    (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hOps : RetainedTripleOperatorBounds hG ΩD V op β B θ)
    (hν : ∀ c, ν c ∈ G.lieC) (hs : 4 * κ * B * a ≤ 1) :
    let w : Bp S → ℝ := fun _ => 1
    let n := landauFieldNorm V w
    let nr := retainedTripleResponseNorm V w β
    let m := retainedLinearisingLayerNorm ΩD w ν
    let Abar := op.H₀ ν
    let A := F Abar f + Abar
    (∀ c, D A.val c ∈ G.lieC) →
    B*m ≤ a → n f.val ≤ a/4 → n A.val ≤ 2*a →
    retainedLinearisingLayerNorm ΩD w (D A.val) ≤ 2*κ*n A.val^2 →
    nr (F Abar f+f).val ≤ K*(γ*n Abar.val)+8*C*(n Abar.val^2+n f.val^2) →
    nr (retainedTripleSolution hG ΩD op D F ν f).val ≤
      (2*B*(1+K*γ+8*C*a))*m + (2*(1+2*C*a))*nr f.val :=
  retained_triple_solution_value_for hG ΩD V op.H op.H₀ D F ν f hθ hB hC hκ hK hγ
    (retainedLinearisingLayerNorm ΩD) hOps.lift hν hs
/-- The weighted derivative of reconstruction applies the true lift to
the derivative of the true layer correction. -/
theorem retained_triple_solution_decay_for (hG : G.LieInput) (ΩD : Set Torus) {Row : Type} [Fintype Row] (V : Cfg)
    (H H₀ : (Row → Mat) →ₗ[ℂ] Space[hG,ΩD]) (D : Forms → (Row → Mat))
    (F : Space[hG,ΩD] × Space[hG,ΩD] → Space[hG,ΩD])
    (ν δν : (Row → Mat)) (f δf : Space[hG,ΩD]) {β B θ C K : ℝ}
    (nb₀ : (Bp S → ℝ) → (Row → Mat) → ℝ)
    (hOps : ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : Row → Mat, (∀ c, ν c ∈ G.lieC) →
      retainedTripleResponseNorm V w β (H ν).val ≤ B*nb₀ w ν ∧
      retainedTripleResponseNorm V w β (H₀ ν).val ≤ B*nb₀ w ν) (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (hν : ∀ c, δν c ∈ G.lieC) :
    let Abar := H₀ ν
    let A := F (Abar,f) + Abar
    let n := landauFieldNorm V w
    let nr := retainedTripleResponseNorm V w β
    let nb := nb₀ w
    let d := fderiv ℂ D A.val
    AnalyticAt ℂ F (Abar,f) → AnalyticAt ℂ D A.val →
    (∀ X : Space[hG,ΩD], nb (d X.val) ≤ K*n X.val ∧ ∀ c, d X.val c ∈ G.lieC) →
    (∀ dAbar df : Space[hG,ΩD], nr (fderiv ℂ F (Abar,f) (dAbar,df)).val ≤ C*n dAbar.val + 2*nr df.val) →
    let fsol := fun z : (Row → Mat) × Space[hG,ΩD] =>
      let U := F (H₀ z.1,z.2)+H₀ z.1; U-H (D U.val)
    nr (fderiv ℂ fsol (ν,f) (δν,δf)).val ≤ (1+B*K)*((C+1)*B*nb δν + 2*nr δf.val) := by
  intro Abar A n nr nb d hF hD hd hF' fsol
  let X := Space[hG,ΩD]
  let L := H₀.toContinuousLinearMap
  let HC := H.toContinuousLinearMap
  let I := X.subtypeL
  let pr₁ := ContinuousLinearMap.fst ℂ (Row → Mat) X
  let pr₂ := ContinuousLinearMap.snd ℂ (Row → Mat) X
  let P := (L.comp pr₁).prod pr₂
  let p := (ν,f)
  let u (z : (Row → Mat) × X) := F (P z) + L z.1
  let dU := (fderiv ℂ F (Abar,f)).comp P + L.comp pr₁
  let δA := fderiv ℂ F (Abar,f) (L δν,δf) + L δν
  have hp : HasFDerivAt P P p := P.hasFDerivAt
  have hu : HasFDerivAt u dU p := (hF.differentiableAt.hasFDerivAt.comp p hp).add
    (L.comp_hasFDerivAt pr₁.hasFDerivAt)
  have hI : HasFDerivAt (fun z => I (u z)) (I.comp dU) p := I.comp_hasFDerivAt hu
  have hT : HasFDerivAt fsol (dU - HC.comp (d.comp (I.comp dU))) p :=
    hu.sub (HC.comp_hasFDerivAt (hD.differentiableAt.hasFDerivAt.comp p hI))
  have he : fderiv ℂ fsol p (δν,δf) = δA - HC (d δA.val) :=
    congrArg (fun W : (Row → Mat) × X →L[ℂ] X => W (δν,δf)) hT.fderiv
  have hδ₀ := (hOps w hw δν hν).2
  have hδ := (retainedTripleResponseNorm_field_le V w hw.1 β (L δν).val).trans hδ₀
  have hA' : nr δA.val ≤ (C+1)*B*nb δν + 2*nr δf.val :=
    ((retainedTripleResponseNorm_add_le V w hw.1 β _ _).trans
      (add_le_add ((hF' (L δν) δf).trans
        (add_le_add (mul_le_mul_of_nonneg_left hδ hC) (le_refl _))) hδ₀)).trans_eq (by ring)
  have hAn := (retainedTripleResponseNorm_field_le V w hw.1 β δA.val).trans hA'
  have hH : nr (HC (d δA.val)).val ≤ B*(K*((C+1)*B*nb δν + 2*nr δf.val)) :=
    ((hOps w hw (d δA.val) (hd δA).2).1).trans
      (mul_le_mul_of_nonneg_left ((hd δA).1.trans (mul_le_mul_of_nonneg_left hAn hK)) hB)
  rw [he]
  exact ((retained_divergence_response_norm_sub_le V w hw.1 β _ _).trans
    (add_le_add hA' hH)).trans_eq (by ring)

/-- The weighted derivative of reconstruction applies the true lift to
the derivative of the true layer correction. -/
theorem retained_triple_solution_decay (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (F : Space[hG,ΩD] × Space[hG,ΩD] → Space[hG,ΩD])
    (ν δν : Rows[ΩD]) (f δf : Space[hG,ΩD]) {β B θ C K : ℝ}
    (hOps : RetainedTripleOperatorBounds hG ΩD V op β B θ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (hν : ∀ c, δν c ∈ G.lieC) :
    let Abar := op.H₀ ν
    let A := F (Abar,f) + Abar
    let n := landauFieldNorm V w
    let nr := retainedTripleResponseNorm V w β
    let nb := retainedLinearisingLayerNorm ΩD w
    let d := fderiv ℂ D A.val
    AnalyticAt ℂ F (Abar,f) → AnalyticAt ℂ D A.val →
    (∀ X : Space[hG,ΩD], nb (d X.val) ≤ K*n X.val ∧ ∀ c, d X.val c ∈ G.lieC) →
    (∀ dAbar df : Space[hG,ΩD], nr (fderiv ℂ F (Abar,f) (dAbar,df)).val ≤ C*n dAbar.val + 2*nr df.val) →
    let fsol := fun z : Rows[ΩD] × Space[hG,ΩD] =>
      retainedTripleSolution hG ΩD op D (fun A f => F (A,f)) z.1 z.2
    nr (fderiv ℂ fsol (ν,f) (δν,δf)).val ≤ (1+B*K)*((C+1)*B*nb δν + 2*nr δf.val) :=
  retained_triple_solution_decay_for hG ΩD V op.H op.H₀ D F ν δν f δf
    (retainedLinearisingLayerNorm ΩD) hOps.lift hB hK hC w hw hν
/-- The reconstructed solution is jointly analytic with its layer
data, forcing and the parameters of the triple. -/
theorem retainedTriple_solution_analyticAt_for {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (ΩD : Set Torus) {Row : Type} [Fintype Row] (H H₀ : E → (Row → Mat) →ₗ[ℂ] Space[hG,ΩD])
    (D : E × Forms → (Row → Mat)) (F : E × Space[hG,ΩD] × Space[hG,ΩD] → Space[hG,ΩD])
    (q₀ : E) (ν : (Row → Mat)) (f : Space[hG,ΩD])
    (hH : ∀ ξ : (Row → Mat), AnalyticAt ℂ (fun q => H q ξ) q₀)
    (hH₀ : ∀ ξ : (Row → Mat), AnalyticAt ℂ (fun q => H₀ q ξ) q₀) :
    let Abar := H₀ q₀ ν
    let A := F (q₀,Abar,f) + Abar
    AnalyticAt ℂ F (q₀,Abar,f) → AnalyticAt ℂ D (q₀,A.val) →
    AnalyticAt ℂ (fun z : E × (Row → Mat) × Space[hG,ΩD] =>
      let U := F (z.1,H₀ z.1 z.2.1,z.2.2)+H₀ z.1 z.2.1; U-H z.1 (D (z.1,U.val)))
      (q₀,ν,f) := by
  intro Abar A hF hD
  let X := Space[hG,ΩD]
  let E' := E × (Row → Mat) × X
  let p : E' := (q₀,ν,f)
  let B (z : E') := H₀ z.1 z.2.1
  let A' (z : E') := F (z.1,B z,z.2.2) + B z
  have h₁ : AnalyticAt ℂ (fun z : E' => z.1) p := analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun z : E' => z.2) p := analyticAt_snd
  have hν : AnalyticAt ℂ (fun z : E' => z.2.1) p := analyticAt_fst.comp (f := fun z : E' => z.2) h₂
  have hf : AnalyticAt ℂ (fun z : E' => z.2.2) p := analyticAt_snd.comp (f := fun z : E' => z.2) h₂
  have hLinear₀ (ξ : (Row → Mat)) : AnalyticAt ℂ (fun z : E' => H₀ z.1 ξ) p :=
    (hH₀ ξ).comp_of_eq (f := fun z : E' => z.1) h₁ rfl
  have hB : AnalyticAt ℂ B p := analyticAt_linearMap_apply hLinear₀ hν
  have hA : AnalyticAt ℂ A' p :=
    (hF.comp (f := fun z : E' => (z.1,B z,z.2.2)) (h₁.prod (hB.prod hf))).add hB
  have hA₀ : AnalyticAt ℂ (fun z : E' => (A' z).val) p :=
    (X.subtypeL.analyticAt A).comp (f := A') hA
  have hLayer : AnalyticAt ℂ (fun z : E' => D (z.1,(A' z).val)) p :=
    hD.comp (f := fun z : E' => (z.1,(A' z).val)) (h₁.prod hA₀)
  have hLinear (ξ : (Row → Mat)) : AnalyticAt ℂ (fun z : E' => H z.1 ξ) p :=
    (hH ξ).comp_of_eq (f := fun z : E' => z.1) h₁ rfl
  exact hA.sub (analyticAt_linearMap_apply hLinear hLayer)

/-- The reconstructed solution is jointly analytic with its layer
data, forcing and the parameters of the triple. -/
theorem retainedTriple_solution_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (ΩD : Set Torus) (op : E → RetainedTripleOperators hG ΩD)
    (D : E × Forms → Rows[ΩD]) (F : E × Space[hG,ΩD] × Space[hG,ΩD] → Space[hG,ΩD])
    (q₀ : E) (ν : Rows[ΩD]) (f : Space[hG,ΩD])
    (hH : ∀ ξ : Rows[ΩD], AnalyticAt ℂ (fun q => (op q).H ξ) q₀)
    (hH₀ : ∀ ξ : Rows[ΩD], AnalyticAt ℂ (fun q => (op q).H₀ ξ) q₀) :
    let Abar := (op q₀).H₀ ν
    let A := F (q₀,Abar,f) + Abar
    AnalyticAt ℂ F (q₀,Abar,f) → AnalyticAt ℂ D (q₀,A.val) →
    AnalyticAt ℂ (fun z : E × Rows[ΩD] × Space[hG,ΩD] =>
      retainedTripleSolution hG ΩD (op z.1) (fun W => D (z.1,W)) (fun B f => F (z.1,B,f)) z.2.1 z.2.2)
      (q₀,ν,f) :=
  retainedTriple_solution_analyticAt_for hG ΩD (fun q => (op q).H) (fun q => (op q).H₀) D F q₀ ν f hH hH₀
end

end CoreLean.WalkLocal
