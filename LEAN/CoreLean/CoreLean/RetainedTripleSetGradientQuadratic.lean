module

public import CoreLean.RetainedTripleSetGradientBounds
public import CoreLean.RetainedTripleSetTangent

@[expose] public section

/-! The unweighted source budget on the supported triple. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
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
local notation "p[" A "]" => landauValueNorm (fun _ => 1) (-3) A
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "RM" => ((S.R*S.L^S.mM : ℕ) : ℝ)

/-- Combine the physical cubic action, Hessian, current moments and
selected-row transposes to bound the actual nonlinear source. -/
theorem retainedTripleSet_gradient_quadratic (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms)
    (D : Forms → Rows[Z]) (A : Space[hG,Z]) (hD : AnalyticAt ℂ D A.val)
    (hEq : D =ᶠ[𝓝 A.val] fun X => retainedTripleSetRemainder Z V (X - retainedTripleSetLift hG Z op (D X)))
    {β B θ δ ε η C₂ C₃ C_Q C_K κ εp α₁ c₆ γ Csum a : ℝ} {trivial : Prop}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hθδ : θ ≤ δ/8) (ha : 0 ≤ a)
    (hη : 0 < η) (hηε : η ≤ ε) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hκ : 0 ≤ κ)
    (hεp : 0 ≤ εp) (hα₀ : 0 ≤ α₁) (hα : α₁ ≤ 1/32)
    (hc₆ : 0 ≤ c₆) (hc₆s : c₆ ≤ min (1/512) (48*Real.sqrt N)⁻¹)
    (hSmall : Real.sqrt N*εp + 10*(S.L : ℝ)^2*α₁ ≤ c₆/(S.L : ℝ)^2)
    (hRM : 8*(S.L : ℝ)^2 ≤ RM) (hRM' : S.L ≤ S.R*S.L^S.mM)
    (hCsum : 0 ≤ Csum) (hγ : 0 ≤ γ)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ*dB S y c))) ≤ Csum)
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hData : RetainedTripleSetData (G := G) (retainedTripleSetEnlargement Z) V s β γ)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (hLie : ∀ c, D A.val c ∈ G.lieC)
    (hQuad : retainedTripleSetLayerNorm Z (fun _ => 1) (D A.val) ≤ 2*κ*u[A.val]^2) :
    let w : Bp S → ℝ := fun _ => 1
    let n := landauFieldNorm V w A.val
    let J := retainedTripleSource V s
    let E := retainedAverageWeightLoss S δ
    let B' := B*Real.sqrt N
    let BT := 4*(N : ℝ)*B*Real.sqrt N*Csum
    let CF := retainedTripleSetConstant (N := N) (S := S) δ c₆ B
    let CΔ := (N : ℝ)*B'*Csum*(64+4*(252*(N : ℝ)*Real.sqrt N*S.L*c₆*E))
    let CJ := (N : ℝ)*B'*Csum*(36+8*(S.L : ℝ)^2*Real.exp (6*θ))*γ
    let C₀ := 4*(56*Real.sqrt N*(S.L : ℝ)^3+72*(S.L : ℝ)^3+6*(1024*N)*(S.L : ℝ)^4)
    let K₁ := 16*(N : ℝ)*(E*(C_K*(3*S.L)))
    let Kq := 16*(N : ℝ)*(2*C_Q*E^2)*(2*B'*κ)
    let K₃ := 16*(N : ℝ)*(E*(2*C_K*(3*S.L)^2/η))
    let CM := 3*CΔ + BT*(9*C₀*a)
    let CC := Kq + K₃ + (2*K₁)*BT*K₁
    n ≤ a → B'*κ*a ≤ 1 →
    3*a ≤ (48*Real.sqrt N)⁻¹/(2*S.L) → (S.L : ℝ)*(3*a) ≤ η/8 → BT*(K₁*a) ≤ 1/2 →
    retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) V w β
      (retainedTripleSetGradientSource hG Z V J op D A.val) ≤
      (2*κ*CF+9*C₀+Real.sqrt N*((2*K₁)*CM+CC*CJ))*n^2 := by
  intro w n J E B' BT CF CΔ CJ C₀ K₁ Kq K₃ CM CC hna haκ haC haT haBT
  let H := retainedTripleSetLift hG Z op
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Y₀ := retainedTripleSetEnlargement Z
  let T : Space[hG,Z] := A-op.H (piFun hG (retainedTripleSetRows Z) (D A.val))
  let F := retainedTripleHessianSources hG Z V (H (D A.val))
  let Y := N0 (aC S) hG V T.val
  let μ₁ := Ht (Y+Δ T.val)
  let μ₂ := Ht J
  let nRow : Rows[Z] → ℝ := retainedTripleLayerOrderThreeNormOn (retainedTripleSetRows Z) w
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
  have hLpos : 0 < (S.L : ℝ) := (by norm_num : (0 : ℝ) < 1).trans_le hL
  have hRM₄ : 4 * (S.L : ℝ) ≤ RM :=
    (show 4 * (S.L : ℝ) ≤ 8 * (S.L : ℝ)^2 by nlinarith only [hL]).trans hRM
  have hRM₁ : 1 ≤ S.R*S.L^S.mM := (Nat.succ_le_of_lt S.Lpos).trans hRM'
  have hn : 0 ≤ n := landauFieldNorm_nonneg V w (fun _ => zero_le_one) A.val
  have hE : 0 ≤ E := by dsimp only [E,retainedAverageWeightLoss]; positivity
  have hB' : 0 ≤ B' := mul_nonneg hB (Real.sqrt_nonneg _)
  have hBT : 0 ≤ BT := by dsimp only [BT]; positivity
  have hCF : 0 ≤ CF := by dsimp only [CF,retainedTripleSetConstant,retainedAverageWeightLoss]; positivity
  have hCΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hCJ : 0 ≤ CJ := by dsimp only [CJ]; positivity
  have hw : landauWeightOfRate θ w := retainedLinearisingWeight_one θ hθ
  have hwδ : RetainedAverageWeight S δ w :=
    retainedLinearisingWeight_one (δ/8) (div_nonneg hδ (by norm_num))
  have hQ : retainedTripleSetLayerNorm Z w (D A.val) ≤ (2*κ)*n^2 :=
    hQuad.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (retainedLinearisingValue_nonneg w (fun _ => zero_le_one) A.val) (le_max_left _ _) 2)
      (mul_nonneg (by norm_num) hκ))
  obtain ⟨hT,hLift⟩ := retainedTripleSet_linearising_field_bound hG Z V op D A.val hB hθ hκ hOp hna haκ hQuad
  have hDisp : u[T.val-A.val] ≤ (2*B'*κ)*n^2 := by
    have he : T.val-A.val = -H (D A.val) := by change A.val-H (D A.val)-A.val = _; abel
    rw [he]
    have hNeg (U : Forms) : u[-U] = u[U] := by simp only [landauValueNorm,Pi.neg_apply,norm_neg]
    rw [hNeg]
    exact (le_max_left _ _).trans hLift
  have hTc : landauFieldNorm V w T.val ≤ (48*Real.sqrt N)⁻¹/(2*S.L) :=
    hT.trans ((mul_le_mul_of_nonneg_left hna (by norm_num)).trans haC)
  have hTs : (S.L : ℝ)*u[T.val] ≤ η/8 := by
    apply le_trans _ haT
    exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans
      (hT.trans (mul_le_mul_of_nonneg_left hna (by norm_num)))) hLpos.le
  have hπ : piFun hG (retainedTripleSetRows Z) (D A.val) = D A.val := by
    funext c
    exact proj_eq hG (hLie c) (by simp [ntr])
  have hF : retainedTripleSetSourceNorm Y₀ V w β F ≤ (2*κ*CF)*n^2 := by
    change retainedTripleSetSourceNorm Y₀ V w β (retainedTripleHessianSources hG Z V
      (op.H (piFun hG (retainedTripleSetRows Z) (D A.val))).val) ≤ _
    rw [hπ]
    exact ((retainedTripleSet_hessian_sources_bound hG hCarrier Z V op hRM₁ hεp hα₀ hc₆
      (hc₆s.trans (min_le_left _ _)) hSmall hθ hθδ hBg hOp w hw (D A.val) hLie).trans
      (mul_le_mul_of_nonneg_left hQ hCF)).trans_eq (by ring)
  have hSmall₀ : Real.sqrt N*εp+10*α₁ ≤ c₆/(S.L : ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_right hL₂ hα₀
    nlinarith only [h,hSmall]
  have hSmall₁ := hSmall₀.trans ((div_le_self hc₆ hL₂).trans (hc₆s.trans (min_le_left _ _)))
  have hp₁ : Real.sqrt N*εp ≤ 1/512 := by nlinarith only [hSmall₁,hα₀]
  have hp₂ : α₁ ≤ 1/512 := by nlinarith only [hSmall₁,mul_nonneg (Real.sqrt_nonneg N) hεp]
  have hp₃ : (S.L : ℝ)^2*(Real.sqrt N*εp+10*α₁) ≤ (48*Real.sqrt N)⁻¹ := by
    have he := mul_le_mul_of_nonneg_left hSmall₀ (sq_nonneg (S.L : ℝ))
    have hCancel : (S.L : ℝ)^2*(c₆/(S.L : ℝ)^2) = c₆ := by field_simp [hLpos.ne']
    rw [hCancel] at he
    exact he.trans (hc₆s.trans (min_le_right _ _))
  have hY : p[piF1 hG (S.ef ⁻¹' Z) Y] ≤ (9*C₀)*n^2 := by
    have hT₀ := landauFieldNorm_nonneg V w (fun _ => zero_le_one) T.val
    exact ((retainedTripleSet_cubic_value_bound hG hCarrier Z V hBg hεp hα₀ hp₁ hp₂ hp₃ hRM' T hTc).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT₀ hT 2) hC₀)).trans_eq (by ring)
  have hRow (ν : Rows[Z]) :
      retainedTripleSetLayerOrderThreeNorm Z w ν = nRow ν :=
    retainedTripleSetLayerOrderThreeNorm_eq Z w (fun _ => zero_le_one) ν
  have hJ : nRow μ₂ ≤ CJ := by
    rw [← hRow]
    exact retainedTripleSet_current_transpose_bound hG hCarrier Z V op hBg hα hRM hB hθ hCsum hγ hOp hSum
      s.1 s.2.1 s.2.2 hData
  have hM : nRow μ₁ ≤ CM*n := by
    rw [← hRow]
    have h := retainedTripleSet_hessian_cubic_transpose_bound hG hCarrier Z V op hBg hεp hα₀ hc₆ hc₆s
      hSmall hRM hRM' hB hθ hδ hCsum hOp hSum T hTc
    have hT₀ := landauFieldNorm_nonneg V w (fun _ => zero_le_one) T.val
    have hN : n^2 ≤ a*n := by nlinarith only [mul_le_mul_of_nonneg_right hna hn]
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hT hCΔ)
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hT₀ hT 2).trans
          (show (3*n)^2 ≤ 9*(a*n) by nlinarith only [hN])) hC₀) hBT)).trans_eq
      (by dsimp only [CM]; ring))
  have hHt (U : Forms) : nRow (Ht U) ≤ BT*p[U] := by
    rw [← hRow]
    exact retainedTripleSet_value_transpose_bound hG hCarrier Z V op hBg hα hRM hB hθ hCsum
      (solution_holder_norm_nonneg w (fun _ => zero_le_one) (-3) U) hOp
      (σ := 0) (fun c => by simpa only [sub_zero] using hSum c) w (retainedLinearisingWeight_one 0 le_rfl) U
      (retainedTripleSet_value_le Y₀ w (fun _ => one_pos) (-3) U)
  let C := 16*(N : ℝ)*(E*(C_K*((S.L : ℝ)*u[T.val])))
  have hC : C ≤ K₁*n := by
    have ht := mul_le_mul_of_nonneg_left ((show u[T.val] ≤ landauFieldNorm V w T.val from le_max_left _ _).trans hT) hLpos.le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hCK) hE)
      (by positivity : 0 ≤ 16*(N : ℝ))).trans_eq (by dsimp only [K₁]; ring)
  have hInv : BT*C ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (hC.trans (mul_le_mul_of_nonneg_left hna hK₁)) hBT).trans haBT
  have hAdj W ν := retainedTripleSetLiftTranspose_pair hG Z op W ν
  have hμ₁ := (retainedTripleSet_actual_weighted_transposes Z V H Ht hAdj D A.val A.val hD hEq
    hδ hη hηε hCQ hCK hBT hRM₄ hChart (retainedTripleSetQuadratic_symm Z V hChart)
    w hwδ hwδ hHt hHt hTs hInv μ₁).1
  have hμ₂ := retainedTripleSet_cubic_first_transpose Z V H Ht hAdj D A.val hD hEq
    hδ hη hηε hCQ hCK hBT hRM₄ hChart hwδ hHt (hTs.trans (by linarith only [hη])) hInv μ₂
  let d := retainedTripleSetConstraintTranspose Z (fderiv ℂ D A.val).toLinearMap μ₁
  let e := retainedTripleSetConstraintTranspose Z
    (fderiv ℂ (fun X => D X-retainedTripleSetQuadratic Z V X X) A.val).toLinearMap μ₂
  have hd : p[d] ≤ ((2*K₁)*CM)*n^2 := by
    have hC' : 0 ≤ C := by dsimp only [C]; positivity [constraintSize_nonneg T.val]
    change p[d] ≤ 2*C*nRow μ₁ at hμ₁
    exact (hμ₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num)) hM
      (retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) w μ₁)
      (by positivity))).trans_eq (by ring)
  have he : p[e] ≤ (CC*CJ)*n^2 := by
    let U := 16*(N : ℝ)*(2*C_Q*E^2*u[T.val-A.val])
    let V₃ := 16*(N : ℝ)*(E*(2*C_K*((S.L : ℝ)*u[T.val])^2/η))
    change p[e] ≤ (U+V₃+(2*C)*BT*C)*nRow μ₂ at hμ₂
    have hU : U ≤ Kq*n^2 := by
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDisp (by positivity : 0 ≤ 2*C_Q*E^2))
        (by positivity : 0 ≤ 16*(N : ℝ))).trans_eq (by dsimp only [Kq]; ring)
    have hV : V₃ ≤ K₃*n^2 := by
      have ht := mul_le_mul_of_nonneg_left ((show u[T.val] ≤ landauFieldNorm V w T.val from le_max_left _ _).trans hT) hLpos.le
      have h := pow_le_pow_left₀ (constraintSize_nonneg T.val) ht 2
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*C_K)) hη.le)
        hE) (by positivity : 0 ≤ 16*(N : ℝ))).trans_eq (by dsimp only [K₃]; ring)
    have hC' : 0 ≤ C := by dsimp only [C]; positivity [constraintSize_nonneg T.val]
    have hProd : (2*C)*BT*C ≤ ((2*K₁)*BT*K₁)*n^2 := by
      have h : (2*C)*BT*C ≤ (2*(K₁*n))*BT*(K₁*n) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) hBT)
        hC hC' (by positivity)
      exact h.trans_eq (by ring)
    have hSum' : U+V₃+(2*C)*BT*C ≤ CC*n^2 :=
      (add_le_add (add_le_add hU hV) hProd).trans_eq (by dsimp only [CC]; ring)
    have hNonneg : 0 ≤ CC*n^2 := by dsimp only [CC,Kq,K₃]; positivity
    exact (hμ₂.trans (mul_le_mul hSum' hJ
      (retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) w μ₂) hNonneg)).trans_eq (by ring)
  have hId : piF1 hG (S.ef ⁻¹' Z) F.2.2 = F.2.2 := piF1_idem hG _ _
  have h := retainedTripleSet_gradient_source_norm hG Z Y₀ V w (fun _ => one_pos) β F Y d e hId
  exact (h.trans (add_le_add (add_le_add hF hY)
    (mul_le_mul_of_nonneg_left (add_le_add hd he) (Real.sqrt_nonneg _)))).trans_eq (by ring)

end

end CoreLean.WalkLocal

