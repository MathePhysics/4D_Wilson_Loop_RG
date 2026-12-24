module

public import CoreLean.RetainedTripleSetGradientQuadratic
public import CoreLean.RetainedTripleSetGradientCubicTangent
public import CoreLean.RetainedTripleSetTangent
public import CoreLean.RetainedTripleSetGradientJoint

@[expose] public section

/-! The weighted derivative budget for the supported triple source. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  SmallFieldBlocks SFBounds BlockFormDirichlet MultiscaleAverages Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "u[" w "," X "]" => landauValueNorm w (-1) X
local notation "p[" w "," X "]" => landauValueNorm w (-3) X
local notation "RM" => ((S.R*S.L^S.mM : ℕ) : ℝ)

/-- The second and cubic transpose bounds give the derivative budget
for the actual source on the enlarged set. -/
theorem retainedTripleSet_gradient_weighted (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg)
    (hnn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l)
    (hRM₂ : 2*S.L ≤ S.R*S.L^S.mM)
    (op : RetainedTripleSetOperators hG Z)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms)
    (D : Forms → Rows[Z]) (A X₀ : Space[hG,Z]) (hD : AnalyticAt ℂ D A.val)
    (hEq : D =ᶠ[𝓝 A.val] fun X => retainedTripleSetRemainder Z V (X - retainedTripleSetLift hG Z op (D X)))
    {β B θ δ ε η C₂ C₃ C_Q C_K κ εp α₁ c₆ γ Csum a : ℝ} {trivial : Prop}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hθδ : θ ≤ δ/8) (ha : 0 ≤ a)
    (hη : 0 < η) (hηε : η ≤ ε) (hC₃ : 0 ≤ C₃) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hκ : 0 ≤ κ)
    (hεp : 0 ≤ εp) (hα₀ : 0 ≤ α₁) (hα : α₁ ≤ 1/32)
    (hc₆ : 0 ≤ c₆) (hc₆s : c₆ ≤ min (1/512) (48*Real.sqrt N)⁻¹)
    (hSmall : Real.sqrt N*εp + 10*(S.L : ℝ)^2*α₁ ≤ c₆/(S.L : ℝ)^2)
    (hRM : 8*(S.L : ℝ)^2 ≤ RM) (hRM' : S.L ≤ S.R*S.L^S.mM)
    (hCsum : 0 ≤ Csum) (hγ : 0 ≤ γ)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ/2)*dB S y c))) ≤ Csum)
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hData : RetainedTripleSetData (G := G) (retainedTripleSetEnlargement Z) V s β γ)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (hQuad : retainedTripleSetLayerNorm Z (fun _ => 1) (D A.val) ≤ 2*κ*u[fun _ => 1,A.val]^2)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (θ/2) w) :
    let w₀ : Bp S → ℝ := fun _ => 1
    let n := landauFieldNorm V w₀ A.val
    let m := landauFieldNorm V w X₀.val
    let J := retainedTripleSource V s
    let E := retainedAverageWeightLoss S δ
    let B' := B*Real.sqrt N
    let BT := 4*(N : ℝ)*B*Real.sqrt N*Csum
    let CF := retainedTripleSetConstant (N := N) (S := S) δ c₆ B
    let CΔ := (N : ℝ)*B'*Csum*(64+4*(252*(N : ℝ)*Real.sqrt N*S.L*c₆*E))
    let CJ := (N : ℝ)*B'*Csum*(36+8*(S.L : ℝ)^2*Real.exp (6*θ))*γ
    let C₀ := 4*(56*Real.sqrt N*(S.L : ℝ)^3+72*(S.L : ℝ)^3+6*(1024*N)*(S.L : ℝ)^4)
    let EL := Real.exp ((θ/2)*(4+3*(S.L : ℝ)))
    let CN := 24*Real.sqrt N*C₀*EL
    let K₁ := 16*(N : ℝ)*(E*(C_K*(3*S.L)))
    let K₂ := 16*(N : ℝ)*(4*C_K*E^2)
    let Kq := 16*(N : ℝ)*(2*C_Q*E^2)
    let KD := C₃*E*(3*S.L)
    let K₃ := 16*(N : ℝ)*((8/η)*C_K*E^2*(3*S.L)*2) + Kq*(2*B'*KD)
    let CM := 3*CΔ+BT*(9*C₀*a)
    let CM' := 2*CΔ+BT*(CN*a)
    let CC := 2*(K₃+Kq*BT*K₁+(2*K₁)*BT*K₂)
    n ≤ a → B'*κ*a ≤ 1 →
    4*(3*a) ≤ 1/(48*Real.sqrt N)/(2*S.L) → (S.L : ℝ)*(3*a) ≤ η/8 →
    B'*(KD*a) ≤ 1/2 → BT*(K₁*a) ≤ 1/2 →
    retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) V w β
      (fderiv ℂ (fun U : Space[hG,Z] => retainedTripleSetGradientSource hG Z V J op D U.val) A X₀) ≤
      (CF*Real.sqrt N*(2*KD)+CN+Real.sqrt N*(4*K₂*CM+2*K₁*CM'+CC*CJ))*(n*m) := by
  intro w₀ n m J E B' BT CF CΔ CJ C₀ EL CN K₁ K₂ Kq KD K₃ CM CM' CC hna haκ haC haT haD haBT
  let H := retainedTripleSetLift hG Z op
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let V' := retainedTripleSetContinuation Z V
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Y₀ := retainedTripleSetEnlargement Z
  let T (A' : Space[hG,Z]) := A'-op.H (piFun hG (retainedTripleSetRows Z) (D A'.val))
  let d := fderiv ℂ D A.val
  let X := X₀-op.H (piFun hG (retainedTripleSetRows Z) (d X₀.val))
  let F := retainedTripleHessianSources hG Z V (H (d X₀.val))
  let Y (A' : Space[hG,Z]) := N0 (aC S) hG V (T A').val
  let Yw (A' : Space[hG,Z]) := N0 (aC S) hG V' (T A').val
  let Y' := fderiv ℂ Yw A X₀
  let μ₁ := Ht (Y A + Δ (T A).val)
  let μ₂ := Ht J
  let μ₁' := Ht (Y'+Δ X.val)
  let nRow (v : Bp S → ℝ) : Rows[Z] → ℝ := retainedTripleLayerOrderThreeNormOn (retainedTripleSetRows Z) v
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : 0 < (S.L : ℝ) := (by norm_num : (0 : ℝ) < 1).trans_le hL
  have hRM₄ : 4*(S.L : ℝ) ≤ RM := (show 4*(S.L : ℝ) ≤ 8*(S.L : ℝ)^2 by nlinarith only [hL]).trans hRM
  have hRM₁ : 1 ≤ S.R*S.L^S.mM := (Nat.succ_le_of_lt S.Lpos).trans hRM'
  have hn : 0 ≤ n := landauFieldNorm_nonneg V w₀ (fun _ => zero_le_one) A.val
  have hm : 0 ≤ m := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) X₀.val
  have hN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hE : 0 ≤ E := by dsimp only [E,retainedAverageWeightLoss]; positivity
  have hB' : 0 ≤ B' := mul_nonneg hB hN
  have hBT : 0 ≤ BT := by dsimp only [BT]; positivity
  have hCF : 0 ≤ CF := by dsimp only [CF,retainedTripleSetConstant,retainedAverageWeightLoss]; positivity
  have hCΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hCN : 0 ≤ CN := by dsimp only [CN,EL]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hKq : 0 ≤ Kq := by dsimp only [Kq]; positivity
  have hKD : 0 ≤ KD := by dsimp only [KD]; positivity
  have hCJ : 0 ≤ CJ := by dsimp only [CJ]; positivity
  have hw₀ : landauWeightOfRate θ w₀ := retainedLinearisingWeight_one θ hθ
  have hw₀δ : RetainedAverageWeight S δ w₀ :=
    retainedLinearisingWeight_one (δ/8) (div_nonneg hδ (by norm_num))
  have hθ' : θ/2 ≤ θ := by linarith only [hθ]
  have hθδ' : θ/2 ≤ δ/8 := hθ'.trans hθδ
  have hRate (r : ℝ) (hr : θ/2 ≤ r) : landauWeightOfRate r w :=
    ⟨hw.1,fun y z => (hw.2 y z).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hr (dB_nonneg S y z))) (hw.1 z).le)⟩
  have hwδ : RetainedAverageWeight S δ w := hRate (δ/8) hθδ'
  have hSum₀ c : (∑ y : Bp S, Real.exp (-(θ*dB S y c))) ≤ Csum :=
    (sum_exp_rate_le _ (fun y => dB_nonneg S y c) hθ').trans (hSum c)
  have hSumw c : (∑ y : Bp S, Real.exp (-((θ-θ/2)*dB S y c))) ≤ Csum := by
    rw [show θ-θ/2 = θ/2 by ring]
    exact hSum c
  have hT : landauFieldNorm V w₀ (T A).val ≤ 3*n :=
    (retainedTripleSet_linearising_field_bound hG Z V op D A.val hB hθ hκ hOp hna haκ hQuad).1
  have hTc₄ : 4*landauFieldNorm V w₀ (T A).val ≤ 1/(48*Real.sqrt N)/(2*S.L) :=
    (mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hna (by norm_num))) (by norm_num)).trans haC
  have hTc : landauFieldNorm V w₀ (T A).val ≤ (48*Real.sqrt N)⁻¹/(2*S.L) := by
    have h := landauFieldNorm_nonneg V w₀ (fun _ => zero_le_one) (T A).val
    rw [one_div] at hTc₄
    linarith only [h,hTc₄]
  have ht : (S.L : ℝ)*u[w₀,(T A).val] ≤ (3*S.L)*n :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hT) hLpos.le).trans_eq (by ring)
  have hTs : (S.L : ℝ)*u[w₀,(T A).val] ≤ η/8 :=
    (ht.trans (mul_le_mul_of_nonneg_left hna (by positivity))).trans (by convert haT using 1 <;> ring)
  let CD := C₃*E*((S.L : ℝ)*u[w₀,(T A).val])
  have hCD : 0 ≤ CD := by dsimp only [CD]; positivity [constraintSize_nonneg (T A).val]
  have hCD' : CD ≤ KD*n :=
    (mul_le_mul_of_nonneg_left ht (mul_nonneg hC₃ hE)).trans_eq (by dsimp only [KD]; ring)
  have hInvD : B'*CD ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (hCD'.trans (mul_le_mul_of_nonneg_left hna hKD)) hB').trans haD
  have hTan := retainedTripleSet_linearising_tangent_bound hG Z V op D A.val X₀.val hD hEq hC₃ hB hδ
    hRM₄ hChart hOp w hwδ (hRate θ hθ') (hTs.trans ((show η/8 ≤ η by linarith only [hη]).trans hηε)) hInvD
  have hQty : retainedTripleSetLayerNorm Z w (d X₀.val) ≤ (2*KD)*(n*m) := by
    refine hTan.1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hCD' (by norm_num))
      (show u[w,X₀.val] ≤ m from le_max_left _ _)
      (retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) X₀.val) (by positivity)).trans_eq ?_)
    ring
  have hX : landauFieldNorm V w X.val ≤ 2*m := hTan.2.1
  have hZ : u[w,X₀.val-X.val] ≤ (2*B'*KD)*(n*m) := by
    have he : X₀.val-X.val = H (d X₀.val) := by change X₀.val-(X₀.val-H (d X₀.val)) = _; abel
    rw [he]
    exact (hTan.2.2.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hCD' (mul_nonneg (by norm_num) hB'))
      (show u[w,X₀.val] ≤ m from le_max_left _ _)
      (retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) X₀.val) (by positivity))).trans_eq (by ring)
  have hF : retainedTripleSetSourceNorm Y₀ V w β F ≤ (CF*Real.sqrt N*(2*KD))*(n*m) := by
    let ν := piFun hG (retainedTripleSetRows Z) (d X₀.val)
    have hf := retainedTripleSet_hessian_sources_bound hG hCarrier Z V op hRM₁ hεp hα₀ hc₆
      (hc₆s.trans (min_le_left _ _)) hSmall hθ hθδ hBg hOp w (hRate θ hθ') ν (fun c => proj_mem hG _)
    have hν := (retainedTripleSetLayerNorm_pi_le hG Z w hw.1 (d X₀.val)).trans (mul_le_mul_of_nonneg_left hQty hN)
    exact (hf.trans (mul_le_mul_of_nonneg_left hν hCF)).trans_eq (by ring)
  have hRow (v : Bp S → ℝ) (hv : ∀ y, 0 ≤ v y) (ν : Rows[Z]) :
      retainedTripleSetLayerOrderThreeNorm Z v ν = nRow v ν :=
    retainedTripleSetLayerOrderThreeNorm_eq Z v hv ν
  have hJ : nRow w₀ μ₂ ≤ CJ := by
    rw [← hRow w₀ (fun _ => zero_le_one)]
    exact retainedTripleSet_current_transpose_bound hG hCarrier Z V op hBg hα hRM hB hθ hCsum hγ hOp hSum₀
      s.1 s.2.1 s.2.2 hData
  have hM : nRow w₀ μ₁ ≤ CM*n := by
    rw [← hRow w₀ (fun _ => zero_le_one)]
    have h := retainedTripleSet_hessian_cubic_transpose_bound hG hCarrier Z V op hBg hεp hα₀ hc₆ hc₆s
      hSmall hRM hRM' hB hθ hδ hCsum hOp hSum₀ (T A) hTc
    have hT₀ := landauFieldNorm_nonneg V w₀ (fun _ => zero_le_one) (T A).val
    have hN' : n^2 ≤ a*n := by nlinarith only [mul_le_mul_of_nonneg_right hna hn]
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hT hCΔ)
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hT₀ hT 2).trans
          (show (3*n)^2 ≤ 9*(a*n) by nlinarith only [hN'])) hC₀) hBT)).trans_eq
      (by dsimp only [CM]; ring))
  have hCubic := retainedTripleSet_gradient_cubic_tangent hG hCarrier Z V op D A X₀ hD
    hB hθ (show 0 ≤ θ/2 by positivity) hθδ' hεp hα₀ hα hc₆ hc₆s hSmall hRM hRM₁ hCsum hSumw
    hBg hOp w hw hTc₄
  let C₁ := 4*(56*Real.sqrt N*(S.L : ℝ)^3+72*(S.L : ℝ)^3+6*(512*N)*(S.L : ℝ)^4)
  have hCore : (4*Real.sqrt N*C₁*EL)*landauFieldNorm V w₀ (T A).val*landauFieldNorm V w X.val ≤ CN*(n*m) := by
    have hC₁ : C₁ ≤ C₀ := by dsimp only [C₁,C₀]; nlinarith only [Nat.cast_nonneg (α := ℝ) N,sq_nonneg ((S.L : ℝ)^2)]
    have hEL : 0 ≤ EL := (Real.exp_pos _).le
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ (by positivity : 0 ≤ 4*Real.sqrt N))
        hEL) (landauFieldNorm_nonneg V w₀ (fun _ => zero_le_one) (T A).val)
    have h₂ : (4*Real.sqrt N*C₁*EL)*landauFieldNorm V w₀ (T A).val ≤ (4*Real.sqrt N*C₀*EL)*(3*n) :=
      h₁.trans (mul_le_mul_of_nonneg_left hT (by dsimp only [EL]; positivity))
    exact (mul_le_mul h₂ hX (landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) X.val)
      (by dsimp only [EL]; positivity)).trans_eq (by dsimp only [CN]; ring)
  have hY : p[w,piF1 hG (S.ef ⁻¹' Z) Y'] ≤ CN*(n*m) := hCubic.2.1.trans hCore
  have hM' : nRow w μ₁' ≤ CM'*m := by
    rw [← hRow w (fun y => (hw.1 y).le)]
    have h := hCubic.2.2.trans (add_le_add (mul_le_mul_of_nonneg_left hCore hBT) (mul_le_mul_of_nonneg_left hX hCΔ))
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hna hm) hCN) hBT) le_rfl).trans_eq
      (by dsimp only [CM']; ring))
  have hHt (v : Bp S → ℝ) (σ : ℝ) (hv : landauWeightOfRate σ v)
      (hvSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ-σ)*dB S y c))) ≤ Csum)
      (U : Forms) : nRow v (Ht U) ≤ BT*p[v,U] := by
    rw [← hRow v (fun y => (hv.1 y).le)]
    exact retainedTripleSet_value_transpose_bound hG hCarrier Z V op hBg hα hRM hB hθ hCsum
      (solution_holder_norm_nonneg v (fun y => (hv.1 y).le) (-3) U) hOp hvSum v hv U
      (retainedTripleSet_value_le Y₀ v hv.1 (-3) U)
  let C := 16*(N : ℝ)*(E*(C_K*((S.L : ℝ)*u[w₀,(T A).val])))
  let K := 16*(N : ℝ)*(2*C_K*E^2*u[w,X.val])
  let Q := 16*(N : ℝ)*(2*C_Q*E^2*u[w,X₀.val])
  let Kc := 16*(N : ℝ)*((8/η)*C_K*E^2*((S.L : ℝ)*u[w₀,(T A).val])*u[w,X.val]) +
    16*(N : ℝ)*(2*C_Q*E^2*u[w,X₀.val-X.val])
  have hC : C ≤ K₁*n :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hCK) hE)
      (by positivity : 0 ≤ 16*(N : ℝ))).trans_eq (by dsimp only [K₁]; ring)
  have huX : u[w,X.val] ≤ 2*m := (le_max_left _ _).trans hX
  have hK : K ≤ K₂*m :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huX (by positivity : 0 ≤ 2*C_K*E^2))
      (by positivity : 0 ≤ 16*(N : ℝ))).trans_eq (by dsimp only [K₂]; ring)
  have hQ' : Q ≤ Kq*m := by
    dsimp only [Q]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hKq
  have hKc : Kc ≤ K₃*(n*m) := by
    have hTprod := mul_le_mul ht huX (retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) X.val)
      (by positivity : 0 ≤ 3*(S.L : ℝ)*n)
    have hct := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTprod
      (by positivity : 0 ≤ (8/η)*C_K*E^2)) (by positivity : 0 ≤ 16*(N : ℝ))
    have hct' : 16*(N : ℝ)*((8/η)*C_K*E^2*((S.L : ℝ)*u[w₀,(T A).val])*u[w,X.val]) ≤
        16*(N : ℝ)*((8/η)*C_K*E^2*((3*S.L)*n)*(2*m)) := by simpa only [mul_assoc] using hct
    dsimp only [Kc]
    rw [← mul_assoc (16*(N : ℝ)) (2*C_Q*E^2)]
    exact (add_le_add hct' (mul_le_mul_of_nonneg_left hZ hKq)).trans_eq (by dsimp only [K₃]; ring)
  have hInv : BT*C ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (hC.trans (mul_le_mul_of_nonneg_left hna hK₁)) hBT).trans haBT
  have hAdj U ν := retainedTripleSetLiftTranspose_pair hG Z op U ν
  have tr (μ : Rows[Z]) := retainedTripleSet_actual_weighted_transposes Z V H Ht hAdj D A.val X₀.val hD hEq
    hδ hη hηε hCQ hCK hBT hRM₄ hChart (retainedTripleSetQuadratic_symm Z V hChart)
    w hwδ hw₀δ (hHt w (θ/2) hw hSumw)
    (hHt w₀ 0 (retainedLinearisingWeight_one 0 le_rfl) (fun c => by simpa only [sub_zero] using hSum₀ c))
    hTs hInv μ
  let U := retainedTripleSetConstraintTranspose Z (fderiv ℂ (fderiv ℂ D) A.val X₀.val).toLinearMap μ₁
  let W := retainedTripleSetConstraintTranspose Z d.toLinearMap μ₁'
  let U₃ := retainedTripleSetConstraintTranspose Z (fderiv ℂ (fderiv ℂ
    (fun Q => D Q-retainedTripleSetQuadratic Z V Q Q)) A.val X₀.val).toLinearMap μ₂
  have hU : p[w,U] ≤ (4*K₂*CM)*(n*m) := by
    have h := (tr μ₁).2.1
    change p[w,U] ≤ 4*K*nRow w₀ μ₁ at h
    exact (h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK (by norm_num)) hM
      (retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) w₀ μ₁) (by positivity))).trans_eq (by ring)
  have hW : p[w,W] ≤ (2*K₁*CM')*(n*m) := by
    have h := (tr μ₁').1
    change p[w,W] ≤ 2*C*nRow w μ₁' at h
    exact (h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hC (by norm_num)) hM'
      (retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) w μ₁') (by positivity))).trans_eq (by ring)
  have hU₃ : p[w,U₃] ≤ (CC*CJ)*(n*m) := by
    have h := (tr μ₂).2.2
    change p[w,U₃] ≤ (2*(Kc+Q*BT*C+(2*C)*BT*K))*nRow w₀ μ₂ at h
    have hC₀' : 0 ≤ C := by dsimp only [C]; positivity [constraintSize_nonneg (T A).val]
    have hK₀ : 0 ≤ K := by dsimp only [K]; positivity [retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) X.val]
    have h₁ : Q*BT*C ≤ (Kq*m)*BT*(K₁*n) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hQ' hBT) hC hC₀' (by positivity)
    have h₂ : (2*C)*BT*K ≤ (2*(K₁*n))*BT*(K₂*m) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) hBT) hK hK₀ (by positivity)
    have hS : 2*(Kc+Q*BT*C+(2*C)*BT*K) ≤ CC*(n*m) :=
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hKc h₁) h₂) (by norm_num)).trans_eq
        (by dsimp only [CC]; ring)
    have hCC : 0 ≤ CC*(n*m) := by dsimp only [CC,K₃]; positivity
    exact (h.trans (mul_le_mul hS hJ
      (retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) w₀ μ₂) hCC)).trans_eq (by ring)
  have hUW : p[w,U+W] ≤ (4*K₂*CM+2*K₁*CM')*(n*m) := by
    have h := retainedTripleValueNorm_sub_le w (fun y => (hw.1 y).le) (-3) U (-W)
    have hNeg : p[w,-W] = p[w,W] := by simp only [landauValueNorm,Pi.neg_apply,norm_neg]
    rw [sub_neg_eq_add,hNeg] at h
    exact (h.trans (add_le_add hU hW)).trans_eq (by ring)
  have hId : piF1 hG (S.ef ⁻¹' Z) F.2.2 = F.2.2 := piF1_idem hG _ _
  let J' := retainedTripleSource V' s
  let F' := retainedTripleHessianSources hG Z V' (H (d X₀.val))
  let Δ' := hessLin (aC S) hG (aC_ne S) V'
  have hSource := retainedTripleSet_gradient_source_derivative hG Z V' J' op D A X₀ hD hCubic.1
  have hsEq : (fun A : Space[hG,Z] => retainedTripleSetGradientSource hG Z V J op D A.val) =
      fun A => retainedTripleSetGradientSource hG Z V' J' op D A.val := by
    funext A
    exact (retainedTripleSetContinuation_gradient_source hG Z V s op D A hnn hRM₂).symm
  have hFF : F' = F := retainedTripleSetContinuation_hessian_sources hG Z V
    (op.H (piFun hG (retainedTripleSetRows Z) (d X₀.val)))
  have hμ₂ : Ht J' = μ₂ :=
    retainedTripleSetLiftTranspose_compress_congr hG Z op (retainedTripleSetContinuation_current hG Z V s)
  have hμ₁ : Ht (Yw A+Δ' (T A).val) = μ₁ := by
    apply retainedTripleSetLiftTranspose_compress_congr hG Z op
    change retainedTripleCompress hG Z (Yw A+Δ' (T A).val) =
      retainedTripleCompress hG Z (Y A+Δ (T A).val)
    rw [map_add,map_add,retainedTripleSetContinuation_cubic_source,retainedTripleSetContinuation_hessian]
  have hμ₁' : Ht (Y'+Δ' X.val) = μ₁' := by
    apply retainedTripleSetLiftTranspose_compress_congr hG Z op
    change retainedTripleCompress hG Z (Y'+Δ' X.val) = retainedTripleCompress hG Z (Y'+Δ X.val)
    rw [map_add,map_add,retainedTripleSetContinuation_hessian]
  rw [hsEq]
  rw [hSource]
  have hQeq : (fun X => D X-retainedTripleSetQuadratic Z V' X X) =
      fun X => D X-retainedTripleSetQuadratic Z V X X := by
    funext X
    exact congrArg (fun C => D X-C) ((retainedTripleSetContinuation_averages Z V hnn hRM₂ X).2 X)
  change retainedTripleSetSourceNorm Y₀ V w β
    (-F'.1,-F'.2.1,piF1 hG (S.ef ⁻¹' Z)
      (Y'-F'.2.2-(retainedTripleSetConstraintTranspose Z
        (fderiv ℂ (fderiv ℂ D) A.val X₀.val).toLinearMap (Ht (Yw A+Δ' (T A).val))+
          retainedTripleSetConstraintTranspose Z d.toLinearMap (Ht (Y'+Δ' X.val))) -
          retainedTripleSetConstraintTranspose Z (fderiv ℂ (fderiv ℂ
            (fun X => D X-retainedTripleSetQuadratic Z V' X X)) A.val X₀.val).toLinearMap (Ht J'))) ≤ _
  rw [hFF,hμ₁,hμ₁',hQeq,hμ₂]
  have h := retainedTripleSet_gradient_source_norm hG Z Y₀ V w hw.1 β F Y' (U+W) U₃ hId
  exact (h.trans (add_le_add (add_le_add hF hY)
    (mul_le_mul_of_nonneg_left (add_le_add hUW hU₃) hN))).trans_eq (by ring)

end

end CoreLean.WalkLocal

