module

public import CoreLean.RetainedLinearisingAt
public import CoreLean.RetainedLinearisingSetup
public import CoreLean.RetainedLinearisingLieRemainder
public import CoreLean.RetainedLinearisingPairJoint

@[expose] public section

/-! The manuscript linearising transformation at every sufficiently small regular Landau pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockHolonomies WalkBridge Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

private theorem retainedLinearising_norm_consistent (S R : SeqDom) (hL : S.L = R.L) (δ : ℝ) :
    retainedAverageWeightLoss S δ = retainedAverageWeightLoss R δ := by
  simp only [retainedAverageWeightLoss, hL]

private theorem retainedLinearising_analytic_family {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Config N (SequenceAverages.N0 S)) (X J : Forms)
    {α₀ α₁ γ B θ δ c₄ η C₂ C₃ C_Q C_K a₃ : ℝ}
    (hB : 1 ≤ B) (hθ : 0 < θ) (hθδ : θ ≤ δ / 8) (hc₄ : 0 < c₄) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hA : RetainedLinearisingSetupAt hG ΩD U X J α₀ α₁ B θ c₄)
    (hNearby : ∀ (F K : Forms), RegCovFieldOn S Set.univ U F α₁ →
      (∀ i x, F i x ∈ G.lieC) → (∀ i x, K i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖K i x‖ ≤ γ) →
      RetainedLinearisingSetupAt hG ΩD U F K α₀ α₁ B θ c₄) :
    let V := fun F => AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) F)
    let H := fun F K => retainedLinearisingHpi hG ΩD (V F) K
    let κ := (C₂ + 1) * (S.L : ℝ)^2
    let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    (∀ F K : Forms, RetainedLinearisingSetupAt hG ΩD U F K α₀ α₁ B θ c₄ → (∀ i x, F i x ∈ G.lieC) →
      RetainedConstraintRemainderAt ΩD (V F) δ c₄ η C₂ C₃ C_Q C_K) →
    (∀ A : Forms, (S.L : ℝ) * V[A] ≤ c₄ →
      AnalyticAt ℂ (fun q : Forms × Forms => retainedConstraintRemainder ΩD (V q.1) q.2) (X,A)) →
    retainedLinearisingRadius S.L c₄ κ κ' B = a₃ →
    ∀ (D : Forms → (retainedLayerBonds S ΩD → Mat)),
      RetainedLinearisingPairAt ΩD (V X) (H X J) B θ c₄ κ κ' D →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (p₀ : E) (Xf Jf : E → Forms),
      Xf p₀ = X → Jf p₀ = J → AnalyticAt ℂ Xf p₀ → AnalyticAt ℂ Jf p₀ →
      (∀ᶠ p in 𝓝 p₀, RegCovFieldOn S Set.univ U (Xf p) α₁ ∧
        (∀ i x, Xf p i x ∈ G.lieC) ∧ (∀ i x, Jf p i x ∈ G.lieC) ∧
        (∀ i x, vectorBlockSpacing S x ^ 3 * ‖Jf p i x‖ ≤ γ)) →
      ∃ Df : E × Forms → (retainedLayerBonds S ΩD → Mat),
        (∀ᶠ p in 𝓝 p₀, ∀ A : Forms, V[A] ≤ a₃ →
          retainedLinearisingLayerNorm ΩD (fun _ => 1) (Df (p,A)) ≤ a₃ ∧
            Df (p,A) = retainedConstraintRemainder ΩD (V (Xf p)) (A - H (Xf p) (Jf p) (Df (p,A)))) ∧
        ∀ A : Forms, V[A] ≤ a₃ → Df (p₀,A) = D A ∧ AnalyticAt ℂ Df (p₀,A) := by
  intro V H κ κ' hR hJoint hRadius D hPair E _ _ _ p₀ Xf Jf hXf₀ hJf₀ hXfa hJfa hNear
  let Hf (p : E) := (H (Xf p) (Jf p)).toContinuousLinearMap
  let F (p : E) := (Xf p,Jf p)
  let Z (q : Forms × Forms) := (H q.1 q.2).toContinuousLinearMap
  have hZa : AnalyticAt ℂ Z (X,J) := hA.analytic
  have hF : AnalyticAt ℂ F p₀ := hXfa.prod hJfa
  have hF₀ : F p₀ = (X,J) := Prod.ext hXf₀ hJf₀
  have hHf : AnalyticAt ℂ Hf p₀ := hZa.comp_of_eq (f := F) hF hF₀
  have hData : ∀ᶠ p in 𝓝 p₀, RetainedLinearisingHBound ΩD (V (Xf p)) (Hf p).toLinearMap B θ ∧
      RetainedConstraintRemainderAt ΩD (V (Xf p)) δ c₄ η C₂ C₃ C_Q C_K := by
    filter_upwards [hNear] with p hp
    have hp' := hNearby (Xf p) (Jf p) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    exact ⟨hp'.weighted,hR (Xf p) (Jf p) hp' hp.2.1⟩
  have hJoint' (A : Forms) (hAl : (S.L : ℝ) * V[A] ≤ c₄) :
      AnalyticAt ℂ (fun q : E × Forms => retainedConstraintRemainder ΩD (V (Xf q.1)) q.2) (p₀,A) := by
    have hj := hJoint A hAl
    have hf : AnalyticAt ℂ (fun q : E × Forms => (Xf q.1,q.2)) (p₀,A) :=
      (hXfa.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
    exact hj.comp_of_eq (f := fun q : E × Forms => (Xf q.1,q.2)) hf (Prod.ext hXf₀ rfl)
  obtain ⟨Df,hDf,hDfa⟩ := retainedLinearising_joint_of_chart ΩD (fun p => V (Xf p)) Hf p₀ hB hθ.le hθδ
    hc₄ hC₂ hC₃ hHf hData hJoint'
  change (∀ᶠ p in 𝓝 p₀, ∀ A, V[A] ≤ retainedLinearisingRadius S.L c₄ κ κ' B → _) at hDf
  change (∀ A, V[A] ≤ retainedLinearisingRadius S.L c₄ κ κ' B → AnalyticAt ℂ Df (p₀,A)) at hDfa
  rw [hRadius] at hDf hDfa
  refine ⟨Df,hDf,?_⟩
  intro A hAn
  have h₁ := hDf.self_of_nhds A hAn
  have hA' : V[A] ≤ retainedLinearisingRadius S.L c₄ κ κ' B := hAn.trans_eq hRadius.symm
  obtain ⟨ν,-,hUnique⟩ := hPair.fixed A hA'
  have hAt₀ : retainedLinearisingLayerNorm ΩD (fun _ => 1) (Df (p₀,A)) ≤ a₃ ∧
      Df (p₀,A) = retainedConstraintRemainder ΩD (V X) (A - H X J (Df (p₀,A))) := by
    simpa only [Hf,hXf₀,hJf₀,LinearMap.coe_toContinuousLinearMap'] using h₁
  rw [← hRadius] at hAt₀
  exact ⟨(hUnique (Df (p₀,A)) hAt₀).trans (hUnique (D A) (hPair.solves A hA')).symm,hDfa A hAn⟩

/-- The physical first Landau minimiser makes the nonlinear relative
constraint linear on the small complex Lie ball. -/
theorem retained_linearising (R : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    RetainedLinearisingTheorem hG R.L δ₁ := by
  obtain ⟨aR, cR, η, C₂, C₃, C_Q, C_K, haR, hcR, -, -, hC₂, hC₃, -, -, hR⟩ :=
    retained_constraint_remainder G hGc hconn R.L R.three_le_L
  obtain ⟨aJ, cJ, haJ, hcJ, hJoint⟩ := retained_constraint_remainder_joint_chart G hGc hconn R.L R.three_le_L
  obtain ⟨aL, cL, haL, hcL, hLie⟩ := retainedConstraintRemainder_lie_of_wide_regular G hGc hG hconn R.L R.three_le_L
  let aBound := min aR (min aJ aL)
  let c₄ := min cR (min cJ cL)
  have haBound : 0 < aBound := lt_min haR (lt_min haJ haL)
  have hc₄ : 0 < c₄ := lt_min hcR (lt_min hcJ hcL)
  have hRc : c₄ ≤ cR := min_le_left _ _
  have hcJ' : c₄ ≤ cJ := (min_le_right _ _).trans (min_le_left _ _)
  have hLc : c₄ ≤ cL := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M₁, R₁, ϱ, a₂, B, θ, δ, hM₁, hR₁, ha₂, ha₂B, hB, hθ, hδ, hθδ, hSetup⟩ :=
    retainedLinearising_select_setup R G hGc hG hconn haBound hc₄
  let κ := (C₂ + 1) * (R.L : ℝ)^2
  let κ' := (C₃ + 1) * (R.L : ℝ) * retainedAverageWeightLoss R δ
  let a₃ := retainedLinearisingRadius R.L c₄ κ κ' B
  let δ₂ := min θ δ₁
  let C₅ := (1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * R.L / c₄)
  have hLp : 0 < (R.L : ℝ) := by exact_mod_cast R.Lpos
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ' : 0 < κ' := by dsimp only [κ', retainedAverageWeightLoss]; positivity
  have hB₀ := zero_le_one.trans hB
  have ha₃ : 0 < a₃ := (retainedLinearisingRadius_conditions (S := R) hB₀ hc₄ hκ hκ').1
  have hδ₂ : 0 < δ₂ := lt_min hθ hδ₁
  have hC₅ : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  refine ⟨M₁,R₁,ϱ,a₂,a₃,δ₂,C₅,hM₁,hR₁,ha₂,ha₃,hδ₂,min_le_right _ _,hC₅,?_⟩
  intro S hSL hM hRsize hRM hTor ΩD hWide hGrid U α₀ hα₀ hU hReg X J α₁ γ hα₁ hγ hX hXc hJc hJw hSmall
  let V (F : Form1 N (SequenceAverages.N0 S)) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) F)
  let H (F K : Form1 N (SequenceAverages.N0 S)) := retainedLinearisingHpi hG ΩD (V F) K
  have hA := hSetup S hSL hM hRsize hRM hTor ΩD hWide hGrid U α₀ hα₀ hU hReg X J α₁ γ hα₁ hγ hX hXc hJc hJw hSmall
  have hSmall' : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aBound := ((le_add_of_nonneg_right hγ).trans hSmall).trans ha₂B
  have hαR : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aR := hSmall'.trans (min_le_left _ _)
  have hαJ : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aJ := hSmall'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαL : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aL := hSmall'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTwo : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL₂ : (S.L : ℝ) ≤ (S.L : ℝ)^2 := le_self_pow₀ (by exact_mod_cast Nat.one_le_of_lt S.Lpos) (by norm_num)
    have hM₂ : 4 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hA.RM
    linarith only [hL₂,hM₂,Nat.cast_nonneg (α := ℝ) S.L]
  have hSmallR (F K : Form1 N (SequenceAverages.N0 S))
      (hK : RetainedLinearisingSetupAt hG ΩD U F K α₀ α₁ B θ c₄) (hF : ∀ i x, F i x ∈ G.lieC) :
      RetainedConstraintRemainderAt ΩD (V F) δ c₄ η C₂ C₃ C_Q C_K := by
    obtain ⟨hε₀,hεc,hαc,hP⟩ := hK.plaq
    have h := hR S hSL hK.mM hK.R hK.RM ΩD hWide U α₀ _ hα₀ hε₀ hU hK.reg hP
      F α₁ δ hα₁ hδ (fun i x _ => hF i x) hK.cov hαR (hεc.trans hRc) (hαc.trans hRc)
    exact retainedConstraintRemainder_shrink hc₄ hRc hC₃ h
  let hRem := hSmallR X J hA hXc
  let P := retainedLinearisingData ΩD (H X J) hB₀ hθ.le hθδ hc₄ hC₂ hC₃ hA.weighted hRem
  let D := retainedLinearisingFixedPoint ΩD P
  have hLs : (S.L : ℝ) = R.L := by exact_mod_cast hSL
  have hLoss := retainedLinearising_norm_consistent S R hSL δ
  have hκ₀ : P.κ = κ := by change (C₂ + 1) * (S.L : ℝ)^2 = _; rw [hLs]
  have hκ₁ : P.κ' = κ' := by
    change (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ = _
    rw [hLs,hLoss]
  have hRadius : P.a₃ = a₃ := by
    change retainedLinearisingRadius S.L c₄ P.κ P.κ' B = _
    rw [hSL,hκ₀,hκ₁]
  have hC₅' : (1 + P.κ') * (1 + B) * (2 * P.κ + 18 * P.κ' + 72 * S.L / c₄) = C₅ := by
    rw [hκ₀,hκ₁,hLs]
  have hLie' (A : Form1 N (SequenceAverages.N0 S)) (hAc : ∀ i x, A i x ∈ G.lieC) (hAl : (S.L : ℝ) * V[A] ≤ c₄) :=
    hLie S hSL hA.mM hA.R hTwo ΩD hWide U α₀ hα₀ hU hA.reg X α₁ hα₁ (fun i x _ => hXc i x) hA.cov hαL
      A hAc (hAl.trans hLc)
  have hAt := retainedLinearisingAt_of_Hpi hG ΩD U X J hB hθ hθδ (min_le_left θ δ₁) hc₄ hC₂ hC₃ hA.weighted
    hRem hLie' hA.rightInverse
  change RetainedLinearisingAt hG ΩD U X J P.a₃ δ₂
    ((1 + P.κ') * (1 + B) * (2 * P.κ + 18 * P.κ' + 72 * S.L / c₄)) D at hAt
  rw [hRadius,hC₅'] at hAt
  refine ⟨D,hAt,?_⟩
  have hNearPair (F K : Form1 N (SequenceAverages.N0 S)) : RegCovFieldOn S Set.univ U F α₁ →
      (∀ i x, F i x ∈ G.lieC) → (∀ i x, K i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖K i x‖ ≤ γ) →
      RetainedLinearisingSetupAt hG ΩD U F K α₀ α₁ B θ c₄ :=
    fun hF hFc hKc hKw => hSetup S hSL hM hRsize hRM hTor ΩD hWide hGrid U α₀ hα₀ hU hReg F K α₁ γ
      hα₁ hγ hF hFc hKc hKw hSmall
  have hJoint' (A : Form1 N (SequenceAverages.N0 S)) (hAl : (S.L : ℝ) * V[A] ≤ c₄) :=
    hJoint S hSL hA.mM hA.R hTwo ΩD hWide U α₀ hα₀ hU hA.reg X α₁ hα₁ (fun i x _ => hXc i x)
      hA.cov hαJ A (hAl.trans hcJ')
  have hPair := retainedLinearisingPairAt_fixedPoint ΩD (H X J) hB hθ hθδ hc₄ hC₂ hC₃ hA.weighted hRem
  intro E _ _ _ p₀ Xf Jf hXf₀ hJf₀ hXfa hJfa hNear
  exact retainedLinearising_analytic_family hG ΩD U X J hB hθ hθδ hc₄ hC₂ hC₃ hA hNearPair hSmallR hJoint'
    (show retainedLinearisingRadius S.L c₄ P.κ P.κ' B = a₃ from hRadius) D hPair p₀ Xf Jf hXf₀ hJf₀ hXfa hJfa hNear

end

end CoreLean.WalkLocal
