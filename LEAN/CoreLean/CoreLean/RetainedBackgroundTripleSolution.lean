module

public import CoreLean.RetainedBackgroundTripleApplication
public import CoreLean.RetainedDivergenceFixedFieldNorm

@[expose] public section

/-! The common physical background solution selected by points 25 and 27. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  RetainedGauge WalkLocal PairConcrete SFBounds BlockFormDirichlet SmallFieldBlocks Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "X[" hG "]" => retainedTripleFineSpace hG Ω
local notation "nb[" w "," ν "]" => retainedLinearisingLayerNorm Ω w ν
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A

private theorem background_triple_compress_lie (hG : G.LieInput) (A : Forms)
    (hA : ∀ i x, A i x ∈ G.lieC) : (retainedTripleCompress hG Ω A).val = A := by
  funext i x
  change piF1 hG (S.ef ⁻¹' Ω) A i x = A i x
  rw [Set.preimage_univ, piF1_univ_apply S, RelativeAverage.piProj_self hG (hA i x)]

theorem background_triple_zero_norm (U : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (β : ℝ) : retainedTripleResponseNorm U w β (0 : Forms) = 0 := by
  have h₀ (σ : ℝ) (ι : Type) [Finite ι] [Nonempty ι] :
      landauValueNorm w σ (0 : ι → Site (SequenceAverages.N0 S) → Mat) = 0 := by
    apply le_antisymm
    · apply landauValueNorm_le
      intros
      simp
    · exact solution_holder_norm_nonneg w (fun y => (hw y).le) σ _
  have hE : (fun i : Fin 4 × Fin 4 => Dfw (aC S) U i.1 ((0 : Forms) i.2)) =
      (0 : (Fin 4 × Fin 4) → Form0 N (SequenceAverages.N0 S)) := by
    funext i x
    simp [Dfw, Ad]
  unfold retainedTripleResponseNorm landauFieldNorm retainedDivergenceOperatorGradientNorm
  rw [hE, h₀, h₀, max_self, retained_divergence_local_norm_zero U w hw β (-2), add_zero]

private theorem background_triple_linearising_near (hG : G.LieInput) {U : Cfg}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (D₂ : Forms → Rows) {r₂ : ℝ}
    (hD : ∀ A : Forms, (∀ i x, A i x ∈ G.lieC) →
      landauValueNorm (fun _ => 1) (-1) A ≤ r₂ →
      nb[fun _ => 1,D₂ A] ≤ r₂ ∧
      D₂ A = retainedConstraintRemainder Ω U
        (A - retainedLinearisingHpi hG Ω U (current (aC S) hG U) (D₂ A)) ∧
      ∀ ν : Rows, (∀ c, ν c ∈ G.lieC) → nb[fun _ => 1,ν] ≤ r₂ →
        ν = retainedConstraintRemainder Ω U
          (A - retainedLinearisingHpi hG Ω U (current (aC S) hG U) ν) → ν = D₂ A)
    (A : lieForms hG)
    (hA : n[U,A.val] < min r₂ (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)) :
    (fun Z : lieForms hG => D₂ Z.val) =ᶠ[𝓝 A] fun Z => d.D Z.val := by
  let r₁ := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
  have hc : Continuous (fun Z : lieForms hG => n[U,Z.val]) :=
    (landauFieldNorm_one_continuous U).comp continuous_subtype_val
  have hn := hc.continuousAt.eventually_lt continuousAt_const hA
  filter_upwards [hn] with Z hZ
  have hV : landauValueNorm (fun _ => 1) (-1) Z.val ≤ n[U,Z.val] := le_max_left _ _
  have h₁ : landauValueNorm (fun _ => 1) (-1) Z.val ≤ r₁ := hV.trans (hZ.le.trans (min_le_right _ _))
  have h₂ : landauValueNorm (fun _ => 1) (-1) Z.val ≤ r₂ := hV.trans (hZ.le.trans (min_le_left _ _))
  obtain ⟨hn, he, hu⟩ := hD Z.val Z.property h₂
  exact retained_background_linearising_agrees hG d D₂ Z.val Z.property r₂ h₁ hn he hu

/-- A single analytic solution of the canonical triple, agreeing with
the physical critical reconstruction and carrying its weighted response. -/
theorem retained_background_triple_solution_chart (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ a₅ B₅ β B θ γ c₄ κ κ' aTr C₇ η : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hCrit : RetainedCriticalConfigurationsConclusion d a₅ B₅)
    (hU : CriticalField S hG U)
    (hTriple : RetainedBackgroundTripleFixedAt hG U β B θ γ c₄ κ κ' aTr C₇)
    (hOps : RetainedTripleOperatorBounds hG Ω U
      (retainedBackgroundTripleOperators hG Ω U (current (aC S) hG U)) β B θ)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (haTr : 0 < aTr) (hC₇ : 0 ≤ C₇) (hη : 0 ≤ η)
    (hBudget₀ : B * η ≤ min a₄ aTr)
    (hBudget₁ : C₇ * (γ * (B * η) + (B * η)^2) ≤ a₄)
    (hBudget₂ : C₇ * (γ * (B * η) + (B * η)^2) + B * η <
      min (retainedLinearisingRadius S.L c₄ κ κ' B) (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)) :
    ∃ Ψ : Rows → Forms, ∀ ν : Rows, (∀ c, ν c ∈ G.lieC) → nb[fun _ => 1,ν] ≤ η →
      Ψ ν = retainedCriticalSolution d ν ∧ AnalyticAt ℂ Ψ ν ∧
      retainedTripleResponseNorm U (fun _ => 1) β (Ψ ν) ≤ C₇ * nb[fun _ => 1,ν] ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ / 2) w → ∀ δν : Rows, (∀ c, δν c ∈ G.lieC) →
        retainedTripleResponseNorm U w β (fderiv ℂ Ψ ν δν) ≤ C₇ * nb[w,δν] := by
  let J := current (aC S) hG U
  let op := retainedBackgroundTripleOperators hG Ω U J
  let r₂ := retainedLinearisingRadius S.L c₄ κ κ' B
  let w₀ : Bp S → ℝ := fun _ => 1
  have hMove := retained_critical_moved_zero U
  have hSrc : retainedTripleSource U (0,0,J) = J := by
    funext i x
    simp [retainedTripleSource, landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]
  unfold RetainedBackgroundTripleFixedAt RetainedTripleFixedPointsAt RetainedTripleFixedPointsForAt
    RetainedTripleFixedPointsForAtD at hTriple
  dsimp only at hTriple
  rw [hMove, hSrc] at hTriple
  obtain ⟨D, hD, _, _, F, hF, _, hSol⟩ := hTriple
  let D₂ (A : Forms) := D (0, retainedTripleCompress hG Ω A)
  let F₂ (A f : X[hG]) := F (0,A,f)
  let T (ν : Rows) (f : X[hG]) := retainedTripleSolution hG Ω op D₂ F₂ ν f
  let Ψ (ν : Rows) := (T ν 0).val
  have hH := retained_background_triple_lift hG Ω U J
  have hG' := retained_background_triple_green hG Ω U J
  have hJ₀ : retainedSecondProjectedGreen hG Ω U J J = 0 := (hCrit.2.2 hU).2.1
  have hW₀ : landauWeightOfRate θ w₀ := by
    refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
    simpa only [w₀, mul_one] using Real.one_le_exp_iff.2 (mul_nonneg hθ (dB_nonneg S y z))
  have hDU (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC)
      (hAn : landauValueNorm (fun _ => 1) (-1) A ≤ r₂) :
      nb[w₀,D₂ A] ≤ r₂ ∧
      D₂ A = retainedConstraintRemainder Ω U (A - retainedLinearisingHpi hG Ω U J (D₂ A)) ∧
      (∀ c, D₂ A c ∈ G.lieC) ∧
      ∀ ν : Rows, (∀ c, ν c ∈ G.lieC) → nb[w₀,ν] ≤ r₂ →
        ν = retainedConstraintRemainder Ω U (A - retainedLinearisingHpi hG Ω U J ν) → ν = D₂ A := by
    let Z := retainedTripleCompress hG Ω A
    have hZ : Z.val = A := background_triple_compress_lie hG A hA
    have hn : landauValueNorm (fun _ => 1) (-1) Z.val ≤ r₂ := hZ ▸ hAn
    obtain ⟨_, hEq, hLie, hNorm, hUnique⟩ := hD Z hn
    have he : D (0,Z) = retainedConstraintRemainder Ω U (Z - op.H (D (0,Z))).val :=
      Filter.EventuallyEq.eq_of_nhds hEq
    have hOp (ν : Rows) (hν : ∀ c, ν c ∈ G.lieC) :
        (op.H ν).val = retainedLinearisingHpi hG Ω U J ν := (retainedTripleLift_eq hG Ω op ν hν).symm.trans
      (congrArg (fun H : Rows →ₗ[ℂ] Forms => H ν) hH)
    refine ⟨hNorm, ?_, hLie, ?_⟩
    · change D (0,Z) = retainedConstraintRemainder Ω U (Z.val - (op.H (D (0,Z))).val) at he
      rw [hZ, hOp _ hLie] at he
      exact he
    · intro ν hν hνn hνeq
      apply hUnique ν hν hνn
      change ν = retainedConstraintRemainder Ω U (Z.val - (op.H ν).val)
      rw [hZ, hOp ν hν]
      exact hνeq
  refine ⟨Ψ, ?_⟩
  intro ν hν hνn
  let Abar := op.H₀ ν
  have hn₀ : n[U,Abar.val] ≤ B * η :=
    ((retainedTripleResponseNorm_field_le U w₀ hW₀.1 β Abar.val).trans
      ((hOps.lift w₀ hW₀ ν hν).2)).trans (mul_le_mul_of_nonneg_left hνn hB)
  have hnν : B * nb[w₀,ν] ≤ aTr := (mul_le_mul_of_nonneg_left hνn hB).trans
    (hBudget₀.trans (min_le_right _ _))
  have hnbar : n[U,Abar.val] ≤ aTr := hn₀.trans (hBudget₀.trans (min_le_right _ _))
  have hZero : n[U,(0 : Forms)] = 0 := le_antisymm
    ((retainedTripleResponseNorm_field_le U w₀ hW₀.1 β 0).trans_eq (background_triple_zero_norm U w₀ hW₀.1 β))
    (landauFieldNorm_nonneg U w₀ (fun _ => zero_le_one) _)
  have hf : n[U,(0 : X[hG]).val] ≤ aTr / 4 := by change n[U,(0 : Forms)] ≤ _; rw [hZero]; positivity
  have hFix := hF Abar 0 hnbar hf
  have hFixEq : retainedTripleFixedMap hG Ω U J op D₂ Abar 0 (F₂ Abar 0) = F₂ Abar 0 := by
    simpa only [retainedTripleFixedMap, D₂, F₂, op, J] using hFix.2.2.2.1
  have hFn : n[U,(F₂ Abar 0).val] ≤ C₇ * (γ * (B * η) + (B * η)^2) := by
    have h₀ := hFix.2.2.2.2.2.2.2.1
    change n[U,(F₂ Abar 0).val] ≤ 2 * n[U,(0 : Forms)] + C₇ * (γ * n[U,Abar.val] + n[U,Abar.val]^2) at h₀
    rw [hZero, mul_zero, zero_add] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hn₀ hγ) (pow_le_pow_left₀
        (landauFieldNorm_nonneg U w₀ (fun _ => zero_le_one) _) hn₀ 2)) hC₇)
  let A := F₂ Abar 0 + Abar
  let W : lieForms hG := ⟨A.val, retainedTripleFineSpace_mem_lie hG Ω A⟩
  have hAn : n[U,A.val] < min r₂ (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) :=
    ((landauFieldNorm_add_le U w₀ (fun _ => zero_le_one) _ _).trans (add_le_add hFn hn₀)).trans_lt hBudget₂
  have hDn : (fun Z : lieForms hG => D₂ Z.val) =ᶠ[𝓝 W] fun Z => d.D Z.val :=
    background_triple_linearising_near hG d D₂ (fun U hU hn =>
      ⟨(hDU U hU hn).1, (hDU U hU hn).2.1, (hDU U hU hn).2.2.2⟩) W hAn
  have hDlie := (hDU A.val W.property
    ((le_max_left _ _).trans (hAn.le.trans (min_le_left _ _)))).2.2.1
  have hRecon : Ψ ν = retainedCriticalSolution d ν :=
    retained_background_triple_solution_eq_of_small_triple hG U d op D₂ F₂ 0 ν hH
      (retained_background_triple_H₀ hG Ω U J ν) hG' hJ₀.symm (hn₀.trans (hBudget₀.trans (min_le_left _ _)))
      (hFn.trans hBudget₁) hFixEq (by rwa [retainedLieProjection_self hG W]) hDlie
  obtain ⟨hAnS, hV, hResp⟩ := hSol ν 0 hν hnν hf
  let incl : Rows →L[ℂ] (Rows × X[hG]) := ContinuousLinearMap.inl ℂ Rows X[hG]
  have hA' : AnalyticAt ℂ (fun x : Rows × X[hG] => T x.1 x.2) (ν,0) := by
    have hParam : AnalyticAt ℂ (fun x : Rows × X[hG] => ((0:ℂ), x)) (ν,0) := analyticAt_const.prod analyticAt_id
    have hSlice := hAnS.comp hParam
    simpa only [Function.comp_def, T, retainedTripleSolution, D₂, F₂, op] using hSlice
  have hΨ : AnalyticAt ℂ Ψ ν :=
    ((retainedTripleFineSpace hG Ω).subtypeL.analyticAt _).comp_of_eq
      (hA'.comp_of_eq (incl.analyticAt ν) rfl) rfl
  refine ⟨hRecon, hΨ, ?_, ?_⟩
  · have hz := background_triple_zero_norm U w₀ hW₀.1 β
    change retainedTripleResponseNorm U w₀ β (Ψ ν) ≤
      C₇ * (nb[w₀,ν] + retainedTripleResponseNorm U w₀ β (0 : Forms)) at hV
    rwa [hz, add_zero] at hV
  · intro w hw δν hδν
    have hDeriv := ((retainedTripleFineSpace hG Ω).subtypeL.hasFDerivAt.comp ν
      (hA'.differentiableAt.hasFDerivAt.comp ν incl.hasFDerivAt))
    have hDerivEq := congrArg (fun L : Rows →L[ℂ] Forms => L δν) hDeriv.fderiv
    have hwD := hResp w hw δν 0 hδν
    change retainedTripleResponseNorm U w β ((fderiv ℂ (fun x : Rows × X[hG] => T x.1 x.2)
      (ν,0) (δν,0)).val) ≤ C₇ * (nb[w,δν] + retainedTripleResponseNorm U w β (0 : Forms)) at hwD
    rw [background_triple_zero_norm U w hw.1 β, add_zero] at hwD
    change fderiv ℂ Ψ ν δν = (fderiv ℂ (fun x : Rows × X[hG] => T x.1 x.2) (ν,0) (δν,0)).val at hDerivEq
    rwa [hDerivEq]

end

end CoreLean.RetainedVariational
