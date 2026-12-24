module

public import CoreLean.RetainedTripleRegionalChart
public import CoreLean.RetainedTripleGradientSupport
public import CoreLean.RetainedLinearisingLieFixedPoint

@[expose] public section

/-! The joint relative constraint map for the physical lift of a triple. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet Filter Topology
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The jointly analytic correction is the same pointwise fixed point
that gives the quantitative weighted bounds and preserves the Lie space. -/
theorem retainedTriple_linearising_chart (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (X : E → Forms) (op : E → RetainedTripleOperators hG ΩD) (q₀ : E)
    (hX : AnalyticAt ℂ X q₀)
    (hH : ∀ ν : Rows[ΩD], AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    {β B θ δ ε r η C₂ C₃ C_Q C_K e : ℝ}
    (hB : 1 ≤ B) (hθ : 0 < θ) (hθδ : θ ≤ δ/8) (hr : 0 < r) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    let V (q : E) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (X q))
    let H (q : E) := retainedTripleLift hG ΩD (op q)
    (∀ᶠ q in 𝓝 q₀, RetainedTripleRegionalChart hG ΩD U (X q) δ ε r η C₂ C₃ C_Q C_K e ∧
      RetainedTripleOperatorBounds hG ΩD (V q) (op q) β B θ) →
    let B' := B * Real.sqrt N
    let κ := (C₂+1) * (S.L : ℝ)^2
    let κ' := (C₃+1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let a := retainedLinearisingRadius S.L r κ κ' B'
    ∃ D : E × Forms → Rows[ΩD],
      (∀ A : Forms, u[A] ≤ a → AnalyticAt ℂ D (q₀,A)) ∧
      ∀ᶠ q in 𝓝 q₀, RetainedLinearisingPairAt ΩD (V q) (H q) B' θ r κ κ' (fun A => D (q,A)) ∧
        ∀ A : Forms, A ∈ lieForms hG → u[A] ≤ a → ∀ c, D (q,A) c ∈ G.lieC := by
  intro V H hChart B' κ κ' a
  have hN : 1 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast (show 1 ≤ N from NeZero.pos N)
  have hB' : 1 ≤ B' := one_le_mul_of_one_le_of_one_le hB hN
  have hHa := retainedTripleLift_analyticAt hG ΩD hH
  have hData : ∀ᶠ q in 𝓝 q₀, RetainedLinearisingHBound ΩD (V q) (H q) B' θ ∧
      RetainedConstraintRemainderAt ΩD (V q) δ r η C₂ C₃ C_Q C_K :=
    hChart.mono fun q hq => ⟨retainedTripleLift_bound hG ΩD (V q) (op q) (zero_le_one.trans hB) hq.2,hq.1.remainder⟩
  have hJoint (A : Forms) (hA : (S.L : ℝ) * u[A] ≤ r) : AnalyticAt ℂ
      (fun z : E × Forms => retainedConstraintRemainder ΩD (V z.1) z.2) (q₀,A) := by
    have h₀ := hChart.self_of_nhds
    have hA' := h₀.1.remainderJoint A hA
    have hC : AnalyticAt ℂ (fun z : E × Forms => X z.1) (q₀,A) :=
      hX.comp_of_eq (f := fun z : E × Forms => z.1) analyticAt_fst rfl
    exact hA'.comp (f := fun z : E × Forms => (X z.1,z.2)) (hC.prod analyticAt_snd)
  obtain ⟨D,_,hDa,hDefined⟩ := retainedLinearising_joint_with_pointwise_fixed ΩD V
    (fun q => (H q).toContinuousLinearMap) q₀ hB' hθ.le hθδ hr hC₂ hC₃ hHa hData hJoint
  refine ⟨D,hDa,?_⟩
  filter_upwards [hDefined,hChart] with q hq hqChart
  obtain ⟨hHp,hRp,hDef⟩ := hq
  refine ⟨?_,?_⟩
  · rw [hDef]
    exact retainedLinearisingPairAt_fixedPoint ΩD (H q) hB' hθ hθδ hr hC₂ hC₃ hHp hRp
  · intro A hA hSize c
    have hD := congrFun hDef A
    rw [hD]
    exact retainedLinearisingFixedPoint_mem_lie hG ΩD (H q) (zero_le_one.trans hB') hθ.le hθδ hr hC₂ hC₃
      hHp hRp (fun ν => retainedTripleLift_mem hG ΩD (op q) ν) hqChart.1.remainderLie A hA hSize c

/-- Restrict the ambient correction to the supported space, keeping the
specified closed-ball existence and uniqueness and the physical equation. -/
theorem retainedTriple_linearising_supported (hG : G.LieInput) (ΩD : Set Torus)
    (V : E → Cfg) (op : E → RetainedTripleOperators hG ΩD) (q₀ : E)
    (D : E × Forms → Rows[ΩD]) {B θ r κ κ' a : ℝ}
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hSmall : 2*κ*a ≤ 1)
    (hRad : a < retainedLinearisingRadius S.L r κ κ' B)
    (hAn : ∀ A : Forms, u[A] ≤ retainedLinearisingRadius S.L r κ κ' B → AnalyticAt ℂ D (q₀,A))
    (hLinear : ∀ᶠ q in 𝓝 q₀,
      RetainedLinearisingPairAt ΩD (V q) (retainedTripleLift hG ΩD (op q)) B θ r κ κ'
        (fun A => D (q,A)) ∧
      ∀ A : Forms, A ∈ lieForms hG → u[A] ≤ retainedLinearisingRadius S.L r κ κ' B →
        ∀ c, D (q,A) c ∈ G.lieC) :
    let Dp (z : E × Space[hG,ΩD]) := D (z.1,z.2.val)
    ∀ A : Space[hG,ΩD], u[A.val] ≤ a →
      AnalyticAt ℂ Dp (q₀,A) ∧
      (∀ᶠ z in 𝓝 (q₀,A), Dp z = retainedConstraintRemainder ΩD (V z.1)
        (z.2 - (op z.1).H (Dp z)).val) ∧
      (∀ c, Dp (q₀,A) c ∈ G.lieC) ∧ retainedLinearisingLayerNorm ΩD (fun _ => 1) (Dp (q₀,A)) ≤ a ∧
      ∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lieC) → retainedLinearisingLayerNorm ΩD (fun _ => 1) ν ≤ a →
        ν = retainedConstraintRemainder ΩD (V q₀) (A - (op q₀).H ν).val → ν = Dp (q₀,A) := by
  intro Dp A hA
  let p := (q₀,A)
  let X := Space[hG,ΩD]
  let R := retainedLinearisingRadius S.L r κ κ' B
  have hA' : u[A.val] < R := hA.trans_lt hRad
  have hA₀ : 0 ≤ u[A.val] := retainedLinearisingValue_nonneg _ (fun _ => zero_le_one) A.val
  have hC : AnalyticAt ℂ (fun z : E × X => (z.1,z.2.val)) p :=
    analyticAt_fst.prod ((X.subtypeL.analyticAt A).comp (f := Prod.snd) analyticAt_snd)
  have hNorm : Continuous (fun Z : Forms => u[Z]) := by
    have he : (fun Z : Forms => u[Z]) = (fun Z : Forms => ‖Z‖) ∘ retainedLinearisingFineScale S :=
      funext fun Z => (retainedLinearisingFineScale_norm Z).symm
    rw [he]
    exact continuous_norm.comp (retainedLinearisingFineScale S).continuous
  have hTall : ∀ᶠ z : E × X in 𝓝 p, u[z.2.val] ≤ R := by
    have hFn : Continuous (fun z : E × X => u[z.2.val]) :=
      hNorm.comp (X.subtypeL.continuous.comp continuous_snd)
    have h : ContinuousAt (fun z : E × X => u[z.2.val]) p := hFn.continuousAt
    exact (h.eventually_lt continuousAt_const hA').mono fun _ hZ => hZ.le
  have hTrue := hLinear.self_of_nhds
  have hν := hTrue.2 A.val (retainedTripleFineSpace_mem_lie hG ΩD A) hA'.le
  have hDp : AnalyticAt ℂ Dp p := (hAn A.val hA'.le).comp (f := fun z : E × X => (z.1,z.2.val)) hC
  refine ⟨hDp,?_,hν,?_,?_⟩
  · filter_upwards [(continuous_fst.continuousAt.tendsto : Tendsto (fun z : E × X => z.1) (𝓝 p) (𝓝 q₀)).eventually hLinear,
      hTall] with z hZ hz
    have hLie := hZ.2 z.2.val (retainedTripleFineSpace_mem_lie hG ΩD z.2) hz
    have h := (hZ.1.solves z.2.val hz).2
    change Dp z = retainedConstraintRemainder ΩD (V z.1)
      (z.2.val - retainedTripleLift hG ΩD (op z.1) (Dp z)) at h
    rw [retainedTripleLift_eq hG ΩD (op z.1) (Dp z) hLie] at h
    exact h
  · have h := hTrue.1.value_bound A.val hA'.le
    have hSq : u[A.val]^2 ≤ a*u[A.val] := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hA hA₀
    calc
      _ ≤ 2*κ*u[A.val]^2 := h
      _ ≤ (2*κ*a)*u[A.val] :=
        (mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 2*κ)).trans_eq (by ring)
      _ ≤ 1*u[A.val] := mul_le_mul_of_nonneg_right hSmall hA₀
      _ ≤ a := by rwa [one_mul]
  · intro ν hLie hνrad hνfix
    obtain ⟨ν₀,_,hUni⟩ := hTrue.1.fixed A.val hA'.le
    have hν' : ν = retainedConstraintRemainder ΩD (V q₀)
        (A.val - retainedTripleLift hG ΩD (op q₀) ν) := by
      rw [retainedTripleLift_eq hG ΩD (op q₀) ν hLie]
      exact hνfix
    exact (hUni ν ⟨hνrad.trans hRad.le,hν'⟩).trans
      (hUni (Dp (q₀,A)) (hTrue.1.solves A.val hA'.le)).symm

/-- The supported derivative of the layer correction stays in the
complex Lie row space. -/
theorem retainedTriple_linearising_derivative_lie_for (hG : G.LieInput) (ΩD : Set Torus) {Row : Type} [Fintype Row]
    (D : Forms → (Row → Mat)) (A B : Space[hG,ΩD]) (hD : AnalyticAt ℂ D A.val)
    (hLie : ∀ᶠ X : Space[hG,ΩD] in 𝓝 A, ∀ c, D X.val c ∈ G.lieC) :
    ∀ c, fderiv ℂ D A.val B.val c ∈ G.lieC := by
  let X := Space[hG,ΩD]
  let P := LinearMap.toContinuousLinearMap (piFun hG (Row))
  let d := (fderiv ℂ D A.val).comp X.subtypeL
  have h₁ : HasFDerivAt (fun x : X => D x.val) d A :=
    hD.differentiableAt.hasFDerivAt.comp A X.subtypeL.hasFDerivAt
  have h₂ : HasFDerivAt (fun x : X => P (D x.val)) (P.comp d) A := P.comp_hasFDerivAt h₁
  have he : (fun x : X => P (D x.val)) =ᶠ[𝓝 A] (fun x : X => D x.val) := by
    filter_upwards [hLie] with x hx
    funext c
    exact RelativeAverage.piProj_self hG (hx c)
  have he' : d B = P (d B) := congrArg (fun L : X →L[ℂ] (Row → Mat) => L B)
    (h₁.unique (h₂.congr_of_eventuallyEq he.symm))
  change ∀ c, d B c ∈ G.lieC
  rw [he']
  exact fun c => proj_mem hG (d B c)

/-- The supported derivative of the layer correction stays in the
complex Lie row space. -/
theorem retainedTriple_linearising_derivative_lie (hG : G.LieInput) (ΩD : Set Torus)
    (D : Forms → Rows[ΩD]) (A B : Space[hG,ΩD]) (hD : AnalyticAt ℂ D A.val)
    (hLie : ∀ᶠ X : Space[hG,ΩD] in 𝓝 A, ∀ c, D X.val c ∈ G.lieC) :
    ∀ c, fderiv ℂ D A.val B.val c ∈ G.lieC :=
  retainedTriple_linearising_derivative_lie_for hG ΩD D A B hD hLie
end

end CoreLean.WalkLocal
