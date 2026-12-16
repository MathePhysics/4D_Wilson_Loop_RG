import CoreLean.RetainedSupportedTripleMatch
import CoreLean.RetainedBackgroundTripleSolution

/-! The regional triple and the physical second Dirichlet reconstruction. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  RetainedGauge WalkLocal PairConcrete BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Dir[" Ω "]" => (retainedLayerBonds S Ω → Mat)
local notation "Sel[" Ω "]" => (retainedTripleSetRows Ω → Mat)
local notation "Space[" hG "," Ω "]" => retainedTripleFineSpace hG Ω
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- The regional triple selected by point 26 at the physical Dirichlet
operators and the actual current of the base. -/
def RetainedSupportedTripleAt (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (β B θ γ c₄ κ κ' a C₇ : ℝ) : Prop :=
  let J := current (aC S) hG U
  RetainedTripleSetFixedPointsAt hG ΩD (0 : ℂ) (fun _ => U) (fun _ => (0,0,J))
    (fun _ => retainedSupportedTripleOperators hG ΩD U J) β B θ γ c₄ κ κ' a C₇

private theorem supported_triple_zero_response (U : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β : ℝ) :
    retainedTripleResponseNorm U w β (0 : Forms) = 0 := by
  have h₀ (σ : ℝ) (ι : Type) [Finite ι] [Nonempty ι] :
      landauValueNorm w σ (0 : ι → Site (SequenceAverages.N0 S) → Mat) = 0 := by
    apply le_antisymm
    · apply landauValueNorm_le
      intros
      simp
    · exact solution_holder_norm_nonneg w (fun y => (hw y).le) σ _
  have he : (fun i : Fin 4 × Fin 4 => Dfw (aC S) U i.1 ((0 : Forms) i.2)) =
      (0 : (Fin 4 × Fin 4) → Form0 N (SequenceAverages.N0 S)) := by
    funext i x
    simp [Dfw,Ad]
  rw [retainedTripleResponseNorm,landauFieldNorm,retainedDivergenceOperatorGradientNorm,
    he,h₀,h₀,max_self,retained_divergence_local_norm_zero U w hw β (-2),add_zero]

/-- The regional analytic solution of point 26 equals the physical second
Dirichlet reconstruction on the common small constraint ball. -/
theorem retained_supported_triple_solution_chart (hG : G.LieInput) (ΩD : Set Torus)
    (hΩ : S.IsWide ΩD) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg)
    (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms)
    {β B θ γ c₄ κ κ' a C₇ r₁ a₄ η : ℝ}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (ha : 0 < a) (hC₇ : 0 ≤ C₇) (hη : 0 ≤ η)
    (hTriple : RetainedSupportedTripleAt hG ΩD U β B θ γ c₄ κ κ' a C₇) :
    let J := current (aC S) hG U
    let op := retainedSupportedTripleOperators hG ΩD U J
    let H := retainedLinearisingHpi hG ΩD U J
    let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
    let r₂ := retainedLinearisingRadius S.L c₄ κ κ' B
    RetainedTripleSetOperatorBounds hG ΩD U op β B θ →
    retainedSecondProjectedGreen hG ΩD U J J = 0 →
    (∀ A : Space[hG,ΩD], u[A.val] ≤ r₁ →
      AnalyticAt ℂ D A.val ∧ (∀ c, D A.val c ∈ G.lieC) ∧
      retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A.val) ≤ r₁ ∧
      D A.val = retainedConstraintRemainder ΩD U (A.val-H (D A.val)) ∧
      ∀ ν : Dir[ΩD], (∀ c, ν c ∈ G.lieC) → retainedLinearisingLayerNorm ΩD (fun _ => 1) ν ≤ r₁ →
        ν = retainedConstraintRemainder ΩD U (A.val-H ν) → ν = D A.val) →
    (∀ A : Lie[hG], n[U,A.val] ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A)) →
    B*η ≤ min a₄ a → C₇*(γ*(B*η)+(B*η)^2) ≤ a₄ →
    C₇*(γ*(B*η)+(B*η)^2)+B*η < min r₁ r₂ →
    ∃ Ψ : Sel[ΩD] → Forms, Ψ 0 = 0 ∧
      ∀ ν : Sel[ΩD], (∀ c, ν c ∈ G.lieC) → retainedTripleSetLayerNorm ΩD (fun _ => 1) ν ≤ η →
        Ψ ν = retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀ (retainedSupportedSelectedRestrict ΩD ν) ∧
        AnalyticAt ℂ Ψ ν ∧ retainedTripleResponseNorm U (fun _ => 1) β (Ψ ν) ≤
          C₇*retainedTripleSetLayerNorm ΩD (fun _ => 1) ν ∧
        ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ μ : Sel[ΩD], (∀ c, μ c ∈ G.lieC) →
          retainedTripleResponseNorm U w β (fderiv ℂ Ψ ν μ) ≤ C₇*retainedTripleSetLayerNorm ΩD w μ := by
  intro J op H H₀ r₂ hOps hZeroJ hDir hFixed hBudget₀ hBudget₁ hBudget₂
  let X := Space[hG,ΩD]
  let w₀ : Bp S → ℝ := fun _ => 1
  have hJ : retainedTripleSource U (0,0,J) = J := by
    funext i x
    simp [retainedTripleSource,landauDivergenceCurrent,Ds2,Dbw,Dfw,Ad,D0]
  unfold RetainedSupportedTripleAt RetainedTripleSetFixedPointsAt RetainedTripleSetFixedPointsAtD
    RetainedTripleFixedPointsForAtD at hTriple
  dsimp only at hTriple
  rw [hJ] at hTriple
  obtain ⟨DR,-,hDR,_,_,FR,hFR,hΨ₀,hSol⟩ := hTriple
  let D₂ (W : Forms) := DR (0,retainedTripleCompress hG ΩD W)
  let F (A f : X) := FR (0,A,f)
  let T (ν : Sel[ΩD]) (f : X) :=
    let B := op.H₀ ν
    let A := F B f+B
    A-op.H (D₂ A.val)
  let Ψ (ν : Sel[ΩD]) := (T ν 0).val
  have hRaw (ν : Sel[ΩD]) (hν : ∀ c, ν c ∈ G.lieC) :
      (op.H ν).val = H (retainedSupportedSelectedRestrict ΩD ν) := by
    have hp : piFun hG (retainedTripleSetRows ΩD) ν = ν := by
      funext c
      exact RelativeAverage.piProj_self hG (hν c)
    have h := congrArg (fun K : Sel[ΩD] →ₗ[ℂ] Forms => K ν)
      (retained_supported_triple_lift hG ΩD U J)
    change (op.H (piFun hG (retainedTripleSetRows ΩD) ν)).val = _ at h
    rwa [hp] at h
  have hDR₀ (A : X) (hA : u[A.val] ≤ r₂) :
      AnalyticAt ℂ D₂ A.val ∧
      (∀ c, D₂ A.val c ∈ G.lieC) ∧ retainedTripleSetLayerNorm ΩD w₀ (D₂ A.val) ≤ r₂ ∧
      D₂ A.val = retainedTripleSetRemainder ΩD U
        (A.val-retainedTripleSetLift hG ΩD op (D₂ A.val)) ∧
      ∀ ν : Sel[ΩD], (∀ c, ν c ∈ G.lieC) → retainedTripleSetLayerNorm ΩD w₀ ν ≤ r₂ →
        ν = retainedTripleSetRemainder ΩD U (A.val-retainedTripleSetLift hG ΩD op ν) → ν = D₂ A.val := by
    obtain ⟨hAn,hEq,hLie,hNorm,hUni⟩ := hDR A hA
    let R := (retainedTripleCompress hG ΩD).toContinuousLinearMap
    have hp : R A.val = A := retainedTripleCompress_self hG ΩD A
    have he : D₂ A.val = DR (0,A) := congrArg (fun W : X => DR (0,W)) hp
    have hD' : AnalyticAt ℂ D₂ A.val := by
      let C (Y : Forms) := ((0 : ℂ),R Y)
      have hc : C A.val = (0,A) := congrArg (fun Y : X => ((0:ℂ),Y)) hp
      have hAn' : AnalyticAt ℂ DR (C A.val) := hc.symm ▸ hAn
      exact hAn'.comp (f := C) (analyticAt_const.prod (R.analyticAt _))
    have hH (ν : Sel[ΩD]) (hν : ∀ c, ν c ∈ G.lieC) :
        retainedTripleSetLift hG ΩD op ν = (op.H ν).val :=
      (congrArg (fun K : Sel[ΩD] →ₗ[ℂ] Forms => K ν)
        (retained_supported_triple_lift hG ΩD U J)).trans (hRaw ν hν).symm
    refine ⟨hD',he.symm ▸ hLie,he.symm ▸ hNorm,?_,?_⟩
    · rw [he,hH _ hLie]
      exact hEq.self_of_nhds
    · intro ν hν hνn hνeq
      rw [he]
      apply hUni ν hν hνn
      change ν = retainedTripleSetRemainder ΩD U (A.val-(op.H ν).val)
      rwa [hH ν hν] at hνeq
  refine ⟨Ψ,congrArg Subtype.val hΨ₀,?_⟩
  intro ν hν hνn
  let Abar := op.H₀ ν
  let Z := F Abar 0
  let A := Z+Abar
  have hw₀ := retainedLinearisingWeight_one (S := S) θ hθ
  have hBn : n[U,Abar.val] ≤ B*η :=
    ((retainedTripleResponseNorm_field_le U w₀ hw₀.1 β Abar.val).trans (hOps.lift w₀ hw₀ ν hν).2).trans
      (mul_le_mul_of_nonneg_left hνn hB)
  have hνa : B*retainedTripleSetLayerNorm ΩD w₀ ν ≤ a :=
    (mul_le_mul_of_nonneg_left hνn hB).trans (hBudget₀.trans (min_le_right _ _))
  have hZero : n[U,(0 : X).val] = 0 := by
    simpa only [map_zero,norm_zero] using (retainedTripleFieldEquiv_norm hG ΩD U (0 : X)).symm
  have h0 : n[U,(0 : X).val] ≤ a/4 := hZero.trans_le (by positivity)
  obtain ⟨_,_,_,hEq₀,_,_,_,hSize,_,_⟩ := hFR Abar 0 (hBn.trans (hBudget₀.trans (min_le_right _ _))) h0
  have hZeq : retainedTripleSetFixedMap hG ΩD U J op D₂ Abar 0 Z = Z := by
    simpa only [retainedTripleSetFixedMap,D₂,Z,F,op,J] using hEq₀
  have hZn : n[U,Z.val] ≤ C₇*(γ*(B*η)+(B*η)^2) := by
    change n[U,Z.val] ≤ 2*n[U,(0 : X).val]+C₇*(γ*n[U,Abar.val]+n[U,Abar.val]^2) at hSize
    rw [hZero,mul_zero,zero_add] at hSize
    exact hSize.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hBn hγ)
        (pow_le_pow_left₀ (landauFieldNorm_nonneg U w₀ (fun _ => zero_le_one) Abar.val) hBn 2)) hC₇)
  have hAn : n[U,A.val] < min r₁ r₂ :=
    ((landauFieldNorm_add_le U w₀ (fun _ => zero_le_one) Z.val Abar.val).trans (add_le_add hZn hBn)).trans_lt hBudget₂
  have hNear : ∀ᶠ W : X in 𝓝 A, retainedSupportedSelectedRestrict ΩD (D₂ W.val) = D W.val := by
    have hN : Continuous (fun W : X => n[U,W.val]) :=
      (landauFieldNorm_one_continuous U).comp continuous_subtype_val
    filter_upwards [hN.continuousAt.eventually_lt continuousAt_const hAn] with W hW
    have hV : u[W.val] ≤ n[U,W.val] := le_max_left _ _
    obtain ⟨_,hl₁,hn₁,he₁,hu₁⟩ := hDir W (hV.trans (hW.le.trans (min_le_left _ _)))
    obtain ⟨_,hl₂,hn₂,he₂,hu₂⟩ := hDR₀ W (hV.trans (hW.le.trans (min_le_right _ _)))
    rw [retained_supported_linearising_agreement hG ΩD hΩ hRM U J D D₂ W.val hl₁ hl₂ hn₁ hn₂ he₁ he₂ hu₁ hu₂,
      retainedSupportedSelectedRestrict_extend]
  have hf : (0 : X).val = retainedSecondProjectedGreen hG ΩD U J J := hZeroJ.symm
  have hMap := retained_supported_triple_fixed_map_eq hG ΩD U J D D₂ Abar 0 Z hf
    (hDir A ((le_max_left _ _).trans (hAn.le.trans (min_le_left _ _)))).1
    (hDR₀ A ((le_max_left _ _).trans (hAn.le.trans (min_le_right _ _)))).1 hNear
  let LA : Lie[hG] := ⟨Abar.val,retainedTripleFineSpace_mem_lie hG ΩD Abar⟩
  let LZ : Lie[hG] := ⟨Z.val,retainedTripleFineSpace_mem_lie hG ΩD Z⟩
  have hEq : retainedDivergenceFixedMapZero hG ΩD U J D LA LZ = LZ.val :=
    hMap.symm.trans (congrArg Subtype.val hZeq)
  have hZ : Z.val = F₀ LA := (hFixed LA (hBn.trans (hBudget₀.trans (min_le_left _ _)))).2.2.2.2.1 LZ
    (hZn.trans hBudget₁) hEq
  have hAbar : Abar.val = H₀ (retainedSupportedSelectedRestrict ΩD ν) :=
    retained_supported_triple_H₀ hG ΩD U J ν
  have hRec : Ψ ν = retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀
      (retainedSupportedSelectedRestrict ΩD ν) := by
    have hRel := hNear.self_of_nhds
    have hLie := (hDR₀ A ((le_max_left _ _).trans (hAn.le.trans (min_le_right _ _)))).2.1
    have hLift : (op.H (D₂ A.val)).val = H (D A.val) := (hRaw _ hLie).trans (congrArg H hRel)
    have hP : retainedLieProjection hG Abar.val = LA := retainedLieProjection_self hG LA
    change A.val-(op.H (D₂ A.val)).val = _
    rw [hLift]
    unfold retainedDivergenceFixedSolution
    change A.val-H (D A.val) =
      (F₀ (retainedLieProjection hG (H₀ (retainedSupportedSelectedRestrict ΩD ν)))+
        H₀ (retainedSupportedSelectedRestrict ΩD ν)) -
      H (D (F₀ (retainedLieProjection hG (H₀ (retainedSupportedSelectedRestrict ΩD ν)))+
        H₀ (retainedSupportedSelectedRestrict ΩD ν)))
    rw [← hAbar,hP,← hZ]
    rfl
  obtain ⟨hAnal,hVal,hResp⟩ := hSol ν 0 hν hνa h0
  let incl : Sel[ΩD] →L[ℂ] Sel[ΩD] × X := ContinuousLinearMap.inl ℂ _ _
  have hAt : AnalyticAt ℂ (fun p : Sel[ΩD] × X => T p.1 p.2) (ν,0) := by
    have hc : AnalyticAt ℂ (fun p : Sel[ΩD] × X => ((0:ℂ),p)) (ν,0) := analyticAt_const.prod analyticAt_id
    have hSlice := hAnal.comp hc
    simpa only [Function.comp_def,T,D₂,F,op,J] using hSlice
  have hΨ : AnalyticAt ℂ Ψ ν :=
    (X.subtypeL.analyticAt _).comp_of_eq (hAt.comp_of_eq (incl.analyticAt ν) rfl) rfl
  refine ⟨hRec,hΨ,?_,?_⟩
  · change retainedTripleResponseNorm U w₀ β (Ψ ν) ≤
      C₇*(retainedTripleSetLayerNorm ΩD w₀ ν+retainedTripleResponseNorm U w₀ β (0 : Forms)) at hVal
    rwa [supported_triple_zero_response U w₀ hw₀.1 β,add_zero] at hVal
  · intro w hw μ hμ
    have hDer := (X.subtypeL.hasFDerivAt.comp ν
      (hAt.differentiableAt.hasFDerivAt.comp ν incl.hasFDerivAt)).fderiv
    have he := congrArg (fun L : Sel[ΩD] →L[ℂ] Forms => L μ) hDer
    change fderiv ℂ Ψ ν μ = (fderiv ℂ (fun p : Sel[ΩD] × X => T p.1 p.2) (ν,0) (μ,0)).val at he
    have hd := hResp w hw μ 0 hμ
    change retainedTripleResponseNorm U w β ((fderiv ℂ (fun p : Sel[ΩD] × X => T p.1 p.2)
      (ν,0) (μ,0)).val) ≤ C₇*(retainedTripleSetLayerNorm ΩD w μ+
        retainedTripleResponseNorm U w β (0 : Forms)) at hd
    rwa [← he,supported_triple_zero_response U w hw.1 β,add_zero] at hd

end

end CoreLean.RetainedVariational

