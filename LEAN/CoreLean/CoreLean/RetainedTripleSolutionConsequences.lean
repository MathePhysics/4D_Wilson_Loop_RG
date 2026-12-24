module

public import CoreLean.RetainedTripleReconstruction
public import CoreLean.RetainedTripleSourceFamily

@[expose] public section

/-! Reconstruction from the bounded analytic triple solution. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The reconstructed values are unaffected by compressing the input of
the correction, since that input already lies on the physical domain. -/
theorem retainedTriple_solution_extension_eq (hG : G.LieInput) (ΩD : Set Torus)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (F : Space[hG,ΩD] → Space[hG,ΩD] → Space[hG,ΩD]) (ν : Rows[ΩD]) (f : Space[hG,ΩD]) :
    retainedTripleSolution hG ΩD op (fun W => D (retainedTripleCompress hG ΩD W).val) F ν f =
      retainedTripleSolution hG ΩD op D F ν f := by
  simp only [retainedTripleSolution,retainedTripleCompress_self]

/-- The uniform bounds on the fixed response yield both quantitative
reconstruction clauses on the supported chart. -/
theorem retainedTriple_solution_consequences (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (op : E → RetainedTripleOperators hG ΩD)
    (D : E × Forms → Rows[ΩD]) (F : E × Space[hG,ΩD] × Space[hG,ΩD] → Space[hG,ΩD])
    (q₀ : E) {β B θ r κ κ' a C C₇ γ : ℝ}
    (hθ : 0 ≤ θ) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (ha : 0 < a) (hSmall : 4*κ*B*a ≤ 1)
    (hRad : 2*a < retainedLinearisingRadius S.L r κ κ' (B*Real.sqrt N))
    (hOps : RetainedTripleOperatorBounds hG ΩD V (op q₀) β B θ)
    (hAn : ∀ W : Forms, u[W] ≤ retainedLinearisingRadius S.L r κ κ' (B*Real.sqrt N) → AnalyticAt ℂ D (q₀,W))
    (hLinear : RetainedLinearisingPairAt ΩD V (retainedTripleLift hG ΩD (op q₀)) (B*Real.sqrt N) θ r κ κ'
      (fun W => D (q₀,W)))
    (hDLie : ∀ W : Forms, W ∈ lieForms hG → u[W] ≤ retainedLinearisingRadius S.L r κ κ' (B*Real.sqrt N) →
      ∀ c, D (q₀,W) c ∈ G.lieC)
    (hH : ∀ ξ : Rows[ΩD], AnalyticAt ℂ (fun q => (op q).H ξ) q₀)
    (hH₀ : ∀ ξ : Rows[ΩD], AnalyticAt ℂ (fun q => (op q).H₀ ξ) q₀)
    (hCᵥ : 2*B*(1+C*γ+C*a) ≤ C₇) (hC𝒻 : 2*(1+C*a/4) ≤ C₇)
    (hCd : (1+B*(12*κ'*a))*((C+1)*B) ≤ C₇) (hCf : (1+B*(12*κ'*a))*2 ≤ C₇) :
    let W : Bp S → ℝ := fun _ => 1
    let n := landauFieldNorm V W
    let nr (w : Bp S → ℝ) := retainedTripleResponseNorm V w β
    let nb (w : Bp S → ℝ) := retainedLinearisingLayerNorm ΩD w
    (∀ Abar f : Space[hG,ΩD], n Abar.val ≤ a → n f.val ≤ a/4 →
      let z := (q₀,Abar,f)
      AnalyticAt ℂ F z ∧ n (F z).val ≤ a ∧
      nr W (F z+f).val ≤ C*(γ*n Abar.val+n Abar.val^2+n f.val^2) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ δAbar δf : Space[hG,ΩD],
        nr w (fderiv ℂ (fun x : Space[hG,ΩD] × Space[hG,ΩD] => F (q₀,x.1,x.2)) (Abar,f) (δAbar,δf)).val ≤
          C*landauFieldNorm V w δAbar.val+2*nr w δf.val) →
    let A (q : E) (ν : Rows[ΩD]) (f : Space[hG,ΩD]) :=
      retainedTripleSolution hG ΩD (op q) (fun W => D (q,(retainedTripleCompress hG ΩD W).val))
        (fun A f => F (q,A,f)) ν f
    ∀ (ν : Rows[ΩD]) (f : Space[hG,ΩD]), (∀ c, ν c ∈ G.lieC) → B*nb W ν ≤ a → n f.val ≤ a/4 →
      AnalyticAt ℂ (fun z : E × Rows[ΩD] × Space[hG,ΩD] => A z.1 z.2.1 z.2.2) (q₀,ν,f) ∧
      nr W (A q₀ ν f).val ≤ C₇*(nb W ν+nr W f.val) ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ δν δf, (∀ c, δν c ∈ G.lieC) →
        nr w (fderiv ℂ (fun x : Rows[ΩD] × Space[hG,ΩD] => A q₀ x.1 x.2)
          (ν,f) (δν,δf)).val ≤ C₇*(nb w δν+nr w δf.val) := by
  intro W n nr nb hF H ν f hν hνa hf
  let X := Space[hG,ΩD]
  let op₀ := op q₀
  let Abar := op₀.H₀ ν
  let z := (q₀,Abar,f)
  let A := F z + Abar
  let R := retainedLinearisingRadius S.L r κ κ' (B*Real.sqrt N)
  let D₀ (Z : Forms) := D (q₀,Z)
  have hW : landauWeightOfRate θ W := retainedLinearisingWeight_one θ hθ
  have hAbar : n Abar.val ≤ a := ((retainedTripleResponseNorm_field_le V W hW.1 β Abar.val).trans
    (hOps.lift W hW ν hν).2).trans hνa
  obtain ⟨hFa,hFa₀,hFr,hFd⟩ := hF Abar f hAbar hf
  have hA : n A.val ≤ 2*a := by
    have h := landauFieldNorm_sub_le V W (fun _ => zero_le_one) (F z).val (-Abar.val)
    have he : n A.val ≤ n (F z).val + n Abar.val := by
      simpa only [A,n,Submodule.coe_add,sub_neg_eq_add,landauFieldNorm_neg] using h
    exact he.trans (by linarith only [hFa₀,hAbar])
  have hU : u[A.val] < R := ((le_max_left _ _).trans hA).trans_lt hRad
  have hDa := hAn A.val hU.le
  have hEq : (fun z : E × Rows[ΩD] × X => H z.1 z.2.1 z.2.2) =
      fun z => retainedTripleSolution hG ΩD (op z.1) (fun W => D (z.1,W)) (fun B f => F (z.1,B,f)) z.2.1 z.2.2 :=
    funext fun z => retainedTriple_solution_extension_eq hG ΩD (op z.1) (fun B => D (z.1,B))
      (fun A f => F (z.1,A,f)) z.2.1 z.2.2
  have h₀ : AnalyticAt ℂ (fun z : E × Rows[ΩD] × X => H z.1 z.2.1 z.2.2) (q₀,ν,f) := by
    rw [hEq]
    exact retainedTriple_solution_analyticAt hG ΩD op D F q₀ ν f hH hH₀ hFa hDa
  have hValue : nb W (D₀ A.val) ≤ 2*κ*n A.val^2 :=
    (hLinear.value_bound A.val hU.le).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (retainedLinearisingValue_nonneg W (fun _ => zero_le_one) A.val) (le_max_left _ _) 2)
      (by positivity))
  have hFr' : nr W (F z + f).val ≤ C*(γ*n Abar.val)+8*(C/8)*(n Abar.val^2+n f.val^2) :=
    hFr.trans_eq (by ring)
  have hV := retained_triple_solution_value hG ΩD V op₀ D₀ (fun B f => F (q₀,B,f)) ν f
    hθ hB (show 0 ≤ C/8 by positivity) hκ hC hγ hOps hν hSmall
    (hDLie A.val (retainedTripleFineSpace_mem_lie hG ΩD A) hU.le) hνa hf hA hValue hFr'
  have he₀ : H q₀ ν f = retainedTripleSolution hG ΩD op₀ D₀ (fun B f => F (q₀,B,f)) ν f :=
    retainedTriple_solution_extension_eq hG ΩD op₀ D₀ (fun B f => F (q₀,B,f)) ν f
  have hV' : nr W (H q₀ ν f).val ≤ C₇ * (nb W ν+nr W f.val) := by
    rw [he₀]
    have h₁ : 2*B*(1+C*γ+8*(C/8)*a) ≤ C₇ := by convert hCᵥ using 1 <;> ring
    have h₂ : 2*(1+2*(C/8)*a) ≤ C₇ := by convert hC𝒻 using 1 <;> ring
    have hm : 0 ≤ nb W ν := retainedLinearisingLayerNorm_nonneg _ _ (fun _ => zero_le_one) _
    have hn : 0 ≤ nr W f.val := (landauFieldNorm_nonneg V W (fun _ => zero_le_one) f.val).trans
      (retainedTripleResponseNorm_field_le V W hW.1 β f.val)
    exact (hV.trans (add_le_add (mul_le_mul_of_nonneg_right h₁ hm) (mul_le_mul_of_nonneg_right h₂ hn))).trans_eq
      (by ring)
  refine ⟨h₀,hV',?_⟩
  intro w hw δν δf hδν
  have hwθ : landauWeightOfRate θ w := ⟨hw.1,fun y z => (hw.2 y z).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hθ] : θ/2 ≤ θ) (dB_nonneg S y z))) (hw.1 z).le)⟩
  have hAn₀ : AnalyticAt ℂ D₀ A.val := hLinear.analytic A.val hU.le
  have hNorm : Continuous (fun Z : Forms => u[Z]) := by
    have he : (fun Z : Forms => u[Z]) = (fun Z : Forms => ‖Z‖) ∘ retainedLinearisingFineScale S :=
      funext fun Z => (retainedLinearisingFineScale_norm Z).symm
    rw [he]
    exact continuous_norm.comp (retainedLinearisingFineScale S).continuous
  have hNear : ∀ᶠ Z : X in 𝓝 A, ∀ c, D₀ Z.val c ∈ G.lieC := by
    have hu : ContinuousAt (fun Z : X => u[Z.val]) A := (hNorm.comp X.subtypeL.continuous).continuousAt
    filter_upwards [hu.eventually_lt continuousAt_const hU] with Z hZ
    exact hDLie Z.val (retainedTripleFineSpace_mem_lie hG ΩD Z) hZ.le
  have hD (Z : X) : nb w (fderiv ℂ D₀ A.val Z.val) ≤ 12*κ'*a*landauFieldNorm V w Z.val ∧
      ∀ c, fderiv ℂ D₀ A.val Z.val c ∈ G.lieC := by
    have h := (hLinear.weighted_derivative A.val hU.le w hwθ Z.val).1
    have hU' : u[A.val] ≤ 2*a := (le_max_left _ _).trans hA
    have hZ : 0 ≤ landauValueNorm w (-1) Z.val := retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) Z.val
    have hNZ : landauValueNorm w (-1) Z.val ≤ landauFieldNorm V w Z.val := le_max_left _ _
    refine ⟨(h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hU' (by positivity)) hNZ hZ
      (by positivity))).trans_eq (by ring), retainedTriple_linearising_derivative_lie hG ΩD D₀ A Z hAn₀ hNear⟩
  let Q (x : X × X) := F (q₀,x.1,x.2)
  have hFa' : AnalyticAt ℂ Q (Abar,f) := hFa.comp (f := fun x : X × X => (q₀,x.1,x.2))
    (analyticAt_const.prod analyticAt_id)
  have hD' := retained_triple_solution_decay hG ΩD V op₀ D₀ Q ν δν f δf hOps hB (by positivity : 0 ≤ 12*κ'*a) hC
    w hwθ hδν hFa' hAn₀ hD (hFd w hw)
  have he : (fun x : Rows[ΩD] × X => H q₀ x.1 x.2) =
      fun x => retainedTripleSolution hG ΩD op₀ D₀ (fun B f => Q (B,f)) x.1 x.2 :=
    funext fun x => retainedTriple_solution_extension_eq hG ΩD op₀ D₀ (fun B f => Q (B,f)) x.1 x.2
  rw [he]
  have hnb : 0 ≤ nb w δν := retainedLinearisingLayerNorm_nonneg _ _ (fun y => (hw.1 y).le) _
  have hnr : 0 ≤ nr w δf.val := (landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) δf.val).trans
    (retainedTripleResponseNorm_field_le V w hw.1 β δf.val)
  have he' : (1+B*(12*κ'*a))*((C+1)*B*nb w δν+2*nr w δf.val) =
      ((1+B*(12*κ'*a))*((C+1)*B))*nb w δν+((1+B*(12*κ'*a))*2)*nr w δf.val := by ring
  exact (hD'.trans_eq he').trans ((add_le_add (mul_le_mul_of_nonneg_right hCd hnb)
    (mul_le_mul_of_nonneg_right hCf hnr)).trans_eq (by ring))

end

end CoreLean.WalkLocal
