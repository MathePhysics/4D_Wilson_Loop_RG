module

public import CoreLean.RetainedTripleSetOnChart
public import CoreLean.RetainedTripleLinearisingChart

@[expose] public section

/-! Joint selection and physical assembly of the triple on its local chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SFBounds BlockFormDirichlet MultiscaleAverages Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "RN" => S.R*S.L^S.mM
local notation "RM" => ((RN : ℕ) : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Assemble the actual regional fixed points using the local pair
and the quantitative source and force estimates at the base point. -/
theorem retainedTripleSet_fixed_points_at_of_chart (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z Y : Set Torus) (q₀ : E) (V : E → Cfg) (s : E → Source) (op : E → RetainedTripleSetOperators hG Z)
    {β B θ γ ε δ C₂ C₃ C_Q C_K εp α₁ c₄ κ₀ κ₀' a CQ CL K C C₇ : ℝ} {trivial : Prop}
    (ha : 0 < a) (hB : 1 ≤ B) (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hCQ : 0 ≤ CQ) (hCL : 0 ≤ CL)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hε : 0 < ε) (hδ : 0 ≤ δ) (hθδ : θ/2 ≤ δ/8)
    (hC₂₀ : 0 ≤ C₂) (hC₃₀ : 0 ≤ C₃) (hα : α₁ ≤ 1/32)
    (hCap : 16*(B*CQ)*a ≤ 1) (hCapγ : K*γ ≤ 1/4) (hCapL : 4*(B*CL)*a ≤ 1)
    (hC₁ : 2*K ≤ C) (hC₂ : 8*(B*CQ) ≤ C) (hC₃ : 2*K*γ+1 ≤ C) (hCL₇ : CL ≤ C₇) (hC₇ : C ≤ C₇)
    (hCᵥ : 2*B*(1+C*γ+C*a) ≤ C₇) (hC𝒻 : 2*(1+C*a/4) ≤ C₇)
    (hRM : 4*S.L ≤ RN) (hnn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l)
    (hY : ∀ y ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube y ⊆ Y)
    (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀)
    (hs : AnalyticAt ℂ s q₀)
    (hH : ∀ ν : Rows[Z], AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hH₀ : ∀ ν : Rows[Z], AnalyticAt ℂ (fun q => (op q).H₀ ν) q₀)
    (hGreen : ∀ A : Space[hG,Z], AnalyticAt ℂ (fun q => (op q).green A) q₀)
    (hQ : ∀ X W : Forms, AnalyticAt ℂ (fun q => retainedTripleSetQuadratic Z (V q) X W) q₀)
    (hR : ∀ A : Forms, (S.L : ℝ)*u[A] ≤ ε →
      AnalyticAt ℂ (fun z : E × Forms => retainedTripleSetRemainder Z (V z.1) z.2) (q₀,A))
    (hBg : ∀ᶠ q in 𝓝 q₀, RetainedTripleSetBackground (G := G) Z (V q) εp α₁ trivial)
    (hChart : ∀ᶠ q in 𝓝 q₀,
      (∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds (V q) b.val ε C₂ C₃ C_Q C_K) ∧
      RetainedTripleSetOperatorBounds hG Z (V q) (op q) β B θ ∧
      ∀ A : Forms, A ∈ lieForms hG → (S.L : ℝ)*u[A] ≤ ε →
        ∀ b : retainedTripleSetRows Z, retainedTripleSetRemainder Z (V q) A b ∈ G.lieC) :
    let J (q : E) := retainedTripleSource (V q) (s q)
    let κ := (C₂+1)*(S.L : ℝ)^2
    let κ' := (C₃+1)*(S.L : ℝ)^2
    let a₃ := retainedLinearisingRadius S.L c₄ κ₀ κ₀' B
    let KD := 12*C₃*retainedAverageWeightLoss S δ*S.L*a
    let n (w : Bp S → ℝ) := landauFieldNorm (V q₀) w
    let ns (w : Bp S → ℝ) := retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) (V q₀) w β
    let nr (w : Bp S → ℝ) := retainedTripleResponseNorm (V q₀) w β
    4*a ≤ a₃ → a₃ < retainedLinearisingRadius S.L ε κ κ' (B*Real.sqrt N) → 2*κ*a₃ ≤ 1 →
    B*Real.sqrt N*κ*(4*a) ≤ 1 → (S.L : ℝ)*(3*(4*a)) ≤ ε →
    B*Real.sqrt N*(C₃*retainedAverageWeightLoss S δ*((S.L : ℝ)*(3*(4*a)))) ≤ 1/2 →
    (1+B*KD)*((C+1)*B) ≤ C₇ → (1+B*KD)*2 ≤ C₇ →
    (∀ D : Forms → Rows[Z], ∀ A : Space[hG,Z], n (fun _ => 1) A.val ≤ 4*a →
      AnalyticAt ℂ D A.val →
      (D =ᶠ[𝓝 A.val] fun W => retainedTripleSetRemainder Z (V q₀)
        (W-retainedTripleSetLift hG Z (op q₀) (D W))) →
      (∀ c, D A.val c ∈ G.lieC) →
      retainedTripleSetLayerNorm Z (fun _ => 1) (D A.val) ≤ 2*κ*u[A.val]^2 →
      let g (U : Space[hG,Z]) := retainedTripleSetGradientSource hG Z (V q₀) (J q₀) (op q₀) D U.val
      ns (fun _ => 1) (g A) ≤ CQ*(n (fun _ => 1) A.val)^2 ∧
      ∀ w, landauWeightOfRate (θ/2) w → ∀ X : Space[hG,Z],
        ns w (fderiv ℂ g A X) ≤ CL*n (fun _ => 1) A.val*n w X.val) →
    (∀ w, landauWeightOfRate (θ/2) w → ∀ A : Space[hG,Z], nr w ((op q₀).green (retainedTripleCompress hG Z
      (retainedTripleSetQuadraticOperator hG Z (V q₀) (J q₀) (op q₀) A.val))).val ≤ K*γ*n w A.val) →
    RetainedTripleSetFixedPointsAt hG Z q₀ V s op β B θ γ c₄ κ₀ κ₀' a C₇ := by
  intro J κ κ' a₃ KD n ns nr ha₃ hRad hSmall hBκ hBall hKDsmall hCd hCf hEst hForce
  let X := Space[hG,Z]
  let W : Bp S → ℝ := fun _ => 1
  let V₀ := V q₀
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hKD : 0 ≤ KD := by dsimp only [KD,retainedAverageWeightLoss]; positivity
  have hB₀ := zero_le_one.trans hB
  have hRM₂ : 2*S.L ≤ RN := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM
  have hRM₄ : 4*(S.L : ℝ) ≤ RM := by exact_mod_cast hRM
  have ha₃₀ := (show 0 ≤ 4*a by positivity).trans ha₃
  obtain ⟨DA,hDA⟩ := retainedTripleSet_linearising_joint_ambient hG Z V op q₀ hε hC₂₀ hC₃₀ hB hθ
    (by exact_mod_cast hRM₂) hH hChart hR ha₃₀ hRad hSmall
  let D (z : E × X) := DA (z.1,z.2.val)
  let DE (q : E) (A : Forms) := D (q,retainedTripleCompress hG Z A)
  let D₀ (A : Forms) := DA (q₀,A)
  let g (z : E × X) := retainedTripleSetGradientSource hG Z (V z.1) (J z.1) (op z.1)
    (fun U => DA (z.1,U)) z.2.val
  have hRet (A : X) (hA : u[A.val] ≤ a₃) :
      AnalyticAt ℂ D (q₀,A) ∧
      (∀ᶠ z : E × X in 𝓝 (q₀,A), D z = retainedTripleSetRemainder Z (V z.1) (z.2-(op z.1).H (D z)).val) ∧
      (∀ c, D (q₀,A) c ∈ G.lieC) ∧ retainedTripleSetLayerNorm Z W (D (q₀,A)) ≤ a₃ ∧
      ∀ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) → retainedTripleSetLayerNorm Z W ν ≤ a₃ →
        ν = retainedTripleSetRemainder Z (V q₀) (A-(op q₀).H ν).val → ν = D (q₀,A) := by
    obtain ⟨hAn,hEq,hBound,_,hUni⟩ := hDA A.val hA
    let Ψ (z : E × X) := (z.1,z.2.val)
    have hΨ : AnalyticAt ℂ Ψ (q₀,A) := analyticAt_fst.prod (X.subtypeL.analyticAt A |>.comp_of_eq analyticAt_snd rfl)
    have hLie := hEq.self_of_nhds.2 (retainedTripleFineSpace_mem_lie hG Z A)
    refine ⟨hAn.comp (f := Ψ) hΨ,?_,hLie,hBound,hUni (retainedTripleFineSpace_mem_lie hG Z A)⟩
    filter_upwards [hΨ.continuousAt.tendsto.eventually hEq] with z hz
    have hl := hz.2 (retainedTripleFineSpace_mem_lie hG Z z.2)
    have hp : piFun hG (retainedTripleSetRows Z) (D z) = D z := by
      funext c
      exact RelativeAverage.piProj_self hG (hl c)
    have he := hz.1
    change D z = retainedTripleSetRemainder Z (V z.1)
      (z.2.val-((op z.1).H (piFun hG (retainedTripleSetRows Z) (D z))).val) at he
    rwa [hp] at he
  have hDPoint (A : X) (hA : u[A.val] ≤ a₃) :
      AnalyticAt ℂ D₀ A.val ∧
      (D₀ =ᶠ[𝓝 A.val] fun U => retainedTripleSetRemainder Z V₀ (U-retainedTripleSetLift hG Z (op q₀) (D₀ U))) ∧
      (∀ᶠ U : X in 𝓝 A, ∀ c, D₀ U.val c ∈ G.lieC) ∧
      retainedTripleSetLayerNorm Z W (D₀ A.val) ≤ 2*κ*u[A.val]^2 := by
    obtain ⟨hAn,hEq,_,hQuad,_⟩ := hDA A.val hA
    have hCoord : AnalyticAt ℂ (fun U : Forms => (q₀,U)) A.val := analyticAt_const.prod analyticAt_id
    have hSub : Tendsto (fun U : X => (q₀,U.val)) (𝓝 A) (𝓝 (q₀,A.val)) :=
      (continuous_const.prodMk X.subtypeL.continuous).continuousAt
    exact ⟨hAn.comp (f := fun U : Forms => (q₀,U)) hCoord,
      (hCoord.continuousAt.tendsto.eventually hEq).mono (fun _ h => h.1),
      (hSub.eventually hEq).mono (fun U h => h.2 (retainedTripleFineSpace_mem_lie hG Z U)),hQuad⟩
  have hDext (A : X) (hA : n W A.val ≤ 2*a) :
      AnalyticAt ℂ (fun q : E × Forms => DE q.1 q.2) (q₀,A.val) ∧
      (∀ c, DE q₀ A.val c ∈ G.lieC) ∧ retainedTripleSetLayerNorm Z W (DE q₀ A.val) ≤ 2*κ*(n W A.val)^2 ∧
      ∀ w, landauWeightOfRate (θ/2) w → ∀ B' : X,
        let d := fderiv ℂ (DE q₀) A.val B'.val
        retainedTripleSetLayerNorm Z w d ≤ KD*n w B'.val ∧ ∀ c, d c ∈ G.lieC := by
    have h4 := hA.trans (by linarith only [ha] : 2*a ≤ 4*a)
    have hSize : u[A.val] ≤ a₃ := (le_max_left _ _).trans (h4.trans ha₃)
    obtain ⟨hAn,hEq,hLie,hQuad⟩ := hDPoint A hSize
    have hp : retainedTripleCompress hG Z A.val = A := retainedTripleCompress_self hG Z A
    let Ψ (z : E × Forms) := (z.1,(retainedTripleCompress hG Z z.2).val)
    have hΨ : AnalyticAt ℂ Ψ (q₀,A.val) :=
      analyticAt_fst.prod ((LinearMap.toContinuousLinearMap (piF1 hG (S.ef ⁻¹' Z))).analyticAt _
        |>.comp_of_eq analyticAt_snd rfl)
    have hΨp : Ψ (q₀,A.val) = (q₀,A.val) := congrArg (fun U : X => (q₀,U.val)) hp
    have hAn₀ : AnalyticAt ℂ DA (Ψ (q₀,A.val)) := hΨp.symm ▸ (hDA A.val hSize).1
    have he : DE q₀ A.val = D₀ A.val := congrArg (fun U : X => D₀ U.val) hp
    have hN (A : Forms) := retainedLinearisingValue_nonneg W (fun _ => zero_le_one) A
    refine ⟨hAn₀.comp (f := Ψ) hΨ,by rw [he]; exact hLie.self_of_nhds,
      by rw [he]; exact hQuad.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hN _) (le_max_left _ _) 2)
        (by positivity)),?_⟩
    intro w hw B'
    have hwθ : landauWeightOfRate θ w := ⟨hw.1,fun y z => (hw.2 y z).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith only [hθ] : θ/2 ≤ θ) (dB_nonneg S y z))) (hw.1 z).le)⟩
    have hwδ : RetainedAverageWeight S δ w := ⟨hw.1,fun y z => (hw.2 y z).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hθδ (dB_nonneg S y z))) (hw.1 z).le)⟩
    let T := A.val-retainedTripleSetLift hG Z (op q₀) (D₀ A.val)
    let EL := retainedAverageWeightLoss S δ
    have hEL : 0 ≤ EL := by dsimp only [EL,retainedAverageWeightLoss]; positivity
    have hT : landauFieldNorm V₀ W T ≤ 3*n W A.val :=
      (retainedTripleSet_linearising_field_bound hG Z V₀ (op q₀) D₀ A.val hB₀ hθ hκ
        hChart.self_of_nhds.2.1 h4 hBκ hQuad).1
    have hLt : (S.L : ℝ)*u[T] ≤ (S.L : ℝ)*(3*(2*a)) :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans
        (hT.trans (mul_le_mul_of_nonneg_left hA (by norm_num)))) (Nat.cast_nonneg _)
    have hLt' : (S.L : ℝ)*u[T] ≤ (S.L : ℝ)*(3*(4*a)) :=
      mul_le_mul_of_nonneg_left ((le_max_left _ _).trans
        (hT.trans (mul_le_mul_of_nonneg_left h4 (by norm_num)))) (Nat.cast_nonneg _)
    have hIn : (B*Real.sqrt N)*(C₃*EL*((S.L : ℝ)*u[T])) ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLt' (mul_nonneg hC₃₀ hEL))
        (mul_nonneg hB₀ (Real.sqrt_nonneg _))).trans hKDsmall
    have hTan := retainedTripleSet_linearising_tangent_bound hG Z V₀ (op q₀) D₀ A.val B'.val hAn hEq
      hC₃₀ hB₀ hδ hRM₄ hChart.self_of_nhds.1 hChart.self_of_nhds.2.1 w hwδ hwθ (hLt'.trans hBall) hIn
    have hDer := (retainedTripleSet_projected_correction hG Z A hAn).2 B'
    change retainedTripleSetLayerNorm Z w (fderiv ℂ (DE q₀) A.val B'.val) ≤ _ ∧ _
    change fderiv ℂ (DE q₀) A.val B'.val = fderiv ℂ D₀ A.val B'.val at hDer
    rw [hDer]
    refine ⟨hTan.1.trans ?_,retainedTriple_linearising_derivative_lie_for hG Z D₀ A B' hAn hLie⟩
    have hz : landauValueNorm w (-1) B'.val ≤ n w B'.val := le_max_left _ _
    have hD : 2*(C₃*EL*((S.L : ℝ)*u[T])) ≤ KD :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLt (mul_nonneg hC₃₀ hEL))
        (by norm_num)).trans_eq (by dsimp only [KD,EL]; ring)
    exact mul_le_mul hD hz (retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) B'.val) hKD
  have hGerm (A : X) (hA : n W A.val ≤ 4*a) :=
    retainedTripleSet_gradient_source_joint hG hCarrier Z Y V s op DA q₀ A hnn hRM₂ hY hV hs
      (hDA A.val ((le_max_left _ _).trans (hA.trans ha₃))).1 hH hQ hα hBg
  have hCompare (A : X) (hA : n W A.val ≤ 4*a) :=
    retainedTripleSet_gradient_projected_germ hG Z V J op DA q₀ A
      (hDA A.val ((le_max_left _ _).trans (hA.trans ha₃))).1
  have hSym := hChart.mono fun q hq => retainedTripleSetQuadratic_symm Z (V q) hq.1
  -- the values of `D` in `𝔤^c` near the base point, and its size at the base point
  have hExtra : ∀ A : X, u[A.val] ≤ a₃ →
      (∀ᶠ z in 𝓝 (q₀,A), ∀ c, D z c ∈ G.lieC) ∧
        retainedTripleSetLayerNorm Z W (D (q₀,A)) ≤ u[A.val] := by
    intro A hA
    obtain ⟨_,hEq,_,hQuad,_⟩ := hDA A.val hA
    let Ψ (z : E × X) := (z.1,z.2.val)
    have hΨ : AnalyticAt ℂ Ψ (q₀,A) :=
      analyticAt_fst.prod (X.subtypeL.analyticAt A |>.comp_of_eq analyticAt_snd rfl)
    refine ⟨?_,?_⟩
    · filter_upwards [hΨ.continuousAt.tendsto.eventually hEq] with z hz
      exact hz.2 (retainedTripleFineSpace_mem_lie hG Z z.2)
    · have hu0 : 0 ≤ u[A.val] := retainedLinearisingValue_nonneg W (fun _ => zero_le_one) A.val
      have h2κ : 2*κ*u[A.val] ≤ 1 :=
        (mul_le_mul_of_nonneg_left hA (by linarith only [hκ] : (0 : ℝ) ≤ 2*κ)).trans hSmall
      calc retainedTripleSetLayerNorm Z W (D (q₀,A)) ≤ 2*κ*u[A.val]^2 := hQuad
        _ = u[A.val]*(2*κ*u[A.val]) := by ring
        _ ≤ u[A.val]*1 := mul_le_mul_of_nonneg_left h2κ hu0
        _ = u[A.val] := mul_one _
  refine ⟨D,hExtra,retainedTripleSet_fixed_points_at_assembly hG Z q₀ V s op D g ha hB hθ hγ hCQ hCL hK hKD hC hκ
    hCap hCapγ hCapL hC₁ hC₂ hC₃ hCL₇ hC₇ ?_ hCᵥ hC𝒻 hCd hCf hChart.self_of_nhds.2.1 hH hH₀
    hRet hDext ?_ ?_ hForce⟩
  · have hN : 1 ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      exact_mod_cast (show 1 ≤ N from Nat.succ_le_of_lt (NeZero.pos N))
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB₀ hN) hκ) (show 0 ≤ 4*a by positivity)
    exact (show 4*κ*B*a ≤ (B*Real.sqrt N)*κ*(4*a) by nlinarith only [h]).trans hBκ
  · intro Abar f A hA
    exact retainedTripleSet_fixed_map_analyticAt hG Z Y V s (D := DE) q₀ Abar f A hY hV hs hH hQ hSym hGreen
      ((hGerm (A+Abar) hA).2.1.congr (hCompare _ hA))
  · intro A hA
    obtain ⟨hg,_,hG⟩ := hGerm A hA
    obtain ⟨hAn,hEq,hLie,hQuad⟩ := hDPoint A ((le_max_left _ _).trans (hA.trans ha₃))
    have hBounds := hEst D₀ A hA hAn hEq hLie.self_of_nhds hQuad
    exact ⟨hg,((hG.and (hCompare A hA)).mono fun _ hz => hz.1.2.trans hz.2),
      hG.mono (fun _ h => h.1),hBounds.1,hBounds.2⟩

end

end CoreLean.WalkLocal

