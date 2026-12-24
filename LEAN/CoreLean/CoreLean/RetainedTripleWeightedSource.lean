module

public import CoreLean.RetainedTripleCubicSource
public import CoreLean.RetainedTripleWeightedTranspose

@[expose] public section

/-! The weighted derivative of the physical source triple. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet RetainedVariational Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD
local notation "p[" w "," A "]" => landauValueNorm w (-3) A
local notation "u[" w "," A "]" => landauValueNorm w (-1) A
local notation "t[" A "]" => ((S.L : ℝ) * u[fun _ => 1,A])
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- The derivative assembles the weighted constraint transposes with the
two lift moments and the physical Hessian sources of the triple. -/
theorem retained_triple_weighted_source_at (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (op : RetainedTripleOperators hG ΩD)
    (D : Forms → Rows[ΩD]) (F : Rows[ΩD] →ₗ[ℂ] Source) (A B : Space[hG,ΩD])
    (hD : AnalyticAt ℂ D A.val)
    {β δ ε η C₂ C₃ C_Q C_K BT CN CF CM CM' CJ CZ : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 < η) (hηε : η ≤ ε) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hBT : 0 ≤ BT)
    (hCM : 0 ≤ CM) (hCM' : 0 ≤ CM') (hCJ : 0 ≤ CJ)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hChart : ConstraintRemainderRowBounds V ε C₂ C₃ C_Q C_K)
    (hSym : ∀ X Y : Forms, retainedConstraintQuadratic ΩD V X Y = retainedConstraintQuadratic ΩD V Y X)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (h₁ : RetainedAverageWeight S δ (fun _ => 1)) :
    let H := retainedTripleLift hG ΩD op
    let Ht := retainedDivergenceLiftTranspose ΩD H
    let Δ := hessLin (aC S) hG (aC_ne S) V
    let T (Z : Space[hG,ΩD]) := Z.val - H (D Z.val)
    let Y (Z : Space[hG,ΩD]) := N0 (aC S) hG V (T Z)
    let d := fderiv ℂ D A.val
    let X := B.val - H (d B.val)
    let n := landauFieldNorm V (fun _ => 1) A.val
    let m := landauFieldNorm V w B.val
    let Y' := fderiv ℂ Y A B
    let Q := fun src : Source => retainedDivergenceOperatorSourceNorm V w β src.1 src.2.1 src.2.2
    let n₀ := retainedTripleLayerOrderThreeNorm (N := N) ΩD (fun _ => 1)
    let nw := retainedTripleLayerOrderThreeNorm (N := N) ΩD w
    let E := retainedAverageWeightLoss S δ
    let K₁ := 16 * (N : ℝ) * (E * (C_K * (3 * S.L)))
    let K₂ := 16 * (N : ℝ) * (2 * C_K * E^2 * 4)
    let Kq := 16 * (N : ℝ) * (2 * C_Q * E^2)
    let K₃ := 16 * (N : ℝ) * ((8 / η) * C_K * E^2 * (3 * S.L) * 4) + Kq * CZ
    D =ᶠ[𝓝 A.val] (fun Z => retainedConstraintRemainder ΩD V (Z - H (D Z))) →
    (∀ Z, nw (Ht Z) ≤ BT * p[w,Z]) → (∀ Z, n₀ (Ht Z) ≤ BT * p[fun _ => 1,Z]) →
    t[T A] ≤ η / 8 → BT * (K₁ * n) ≤ 1/2 →
    landauFieldNorm V (fun _ => 1) (T A) ≤ 3 * n → landauFieldNorm V w X ≤ 4 * m →
    u[w,B.val - X] ≤ CZ * (n * m) →
    AnalyticAt ℂ Y A → p[w,piF1 hG (S.ef ⁻¹' ΩD) Y'] ≤ CN * (n * m) →
    Q (F (d B.val)) ≤ CF * (n * m) →
    n₀ (Ht (Y A + Δ (T A))) ≤ CM * n → n₀ (Ht J) ≤ CJ → nw (Ht (Y' + Δ X)) ≤ CM' * m →
    Q (fderiv ℂ (fun Z : Space[hG,ΩD] => retainedTripleGradientSource hG ΩD V J op D F Z.val) A B) ≤
      ((1 + Real.sqrt N) * CF + CN + Real.sqrt N *
        (4 * K₂ * CM + 2 * K₁ * CM' + (2 * (K₃ + Kq * BT * K₁ + (2 * K₁) * BT * K₂)) * CJ)) * (n * m) := by
  intro H Ht Δ T Y d X n m Y' Q n₀ nw E K₁ K₂ Kq K₃
    hEq hHt hHt₀ ht hInv hT hX hZ hY hN hF hM hJ hM'
  let C := 16 * (N : ℝ) * (E * (C_K * t[T A]))
  let K := 16 * (N : ℝ) * (2 * C_K * E^2 * u[w,X])
  let KQ := 16 * (N : ℝ) * (2 * C_Q * E^2 * u[w,B.val])
  let KC := 16 * (N : ℝ) * ((8 / η) * C_K * E^2 * t[T A] * u[w,X]) +
    16 * (N : ℝ) * (2 * C_Q * E^2 * u[w,B.val-X])
  have hn : 0 ≤ n := landauFieldNorm_nonneg V _ (fun _ => zero_le_one) A.val
  have hm : 0 ≤ m := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) B.val
  have hE : 0 ≤ E := by dsimp only [E,retainedAverageWeightLoss]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity [constraintSize_nonneg (T A)]
  have hK : 0 ≤ K := by dsimp only [K]; positivity [retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) X]
  have hC₁ : C ≤ K₁ * n := by
    have hu := (show u[fun _ => 1,T A] ≤ landauFieldNorm V (fun _ => 1) (T A) from le_max_left _ _).trans hT
    calc
      _ ≤ 16 * (N : ℝ) * (E * (C_K * ((S.L : ℝ) * (3 * n)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hCK) hE) (by positivity)
      _ = _ := by dsimp only [K₁]; ring
  have hK₂ : K ≤ K₂ * m := by
    have hu := (show u[w,X] ≤ landauFieldNorm V w X from le_max_left _ _).trans hX
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 2 * C_K * E^2 by positivity)) (by positivity : 0 ≤ 16 * (N : ℝ))).trans_eq
      (by dsimp only [K₂]; ring)
  have hKq₀ : 0 ≤ Kq := by dsimp only [Kq]; positivity
  have hKQ : KQ ≤ Kq * m := by
    dsimp only [KQ]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hKq₀
  have hKC : KC ≤ K₃ * (n*m) := by
    have hu := (show u[fun _ => 1,T A] ≤ landauFieldNorm V (fun _ => 1) (T A) from le_max_left _ _).trans hT
    have hv := (show u[w,X] ≤ landauFieldNorm V w X from le_max_left _ _).trans hX
    have htv : t[T A] * u[w,X] ≤ ((S.L : ℝ) * (3 * n)) * (4 * m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hv
        (retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) X) (by positivity)
    have hCubic := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htv
      (show 0 ≤ (8 / η) * C_K * E^2 by positivity)) (show 0 ≤ 16 * (N : ℝ) by positivity)
    have hL : 16 * (N : ℝ) * ((8 / η) * C_K * E^2 * t[T A] * u[w,X]) ≤
      16 * (N : ℝ) * ((8 / η) * C_K * E^2 * ((S.L : ℝ) * (3 * n)) * (4 * m)) := by
      simpa only [mul_assoc] using hCubic
    dsimp only [KC]
    rw [← mul_assoc (16 * (N : ℝ)) (2 * C_Q * E^2)]
    exact (add_le_add hL (mul_le_mul_of_nonneg_left hZ hKq₀)).trans_eq (by dsimp only [K₃]; ring)
  have hInv' : BT * C ≤ 1/2 := (mul_le_mul_of_nonneg_left hC₁ hBT).trans hInv
  have tr (μ : Rows[ΩD]) := retained_triple_actual_weighted_transposes ΩD V H Ht
    (retainedDivergence_liftTranspose_pair ΩD H) D A.val B.val hD hEq
    hδ hη hηε hCQ hCK hBT hRM hChart hSym w hw h₁ hHt hHt₀ ht hInv' μ
  let μ₁ := Ht (Y A + Δ (T A))
  let μ₂ := Ht J
  let μ₁' := Ht (Y' + Δ X)
  have h₂ := (tr μ₁).2.1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hK₂ (by norm_num))
    hM (retainedTripleLayerOrderThreeNorm_nonneg ΩD _ μ₁) (by positivity))
  have hμ := (tr μ₁').1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hC₁ (by norm_num))
    hM' (retainedTripleLayerOrderThreeNorm_nonneg ΩD w μ₁') (by positivity))
  have h₃ := (tr μ₂).2.2
  have hOne : KQ * BT * C ≤ (Kq * m) * BT * (K₁ * n) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hKQ hBT) hC₁ hC (by positivity)
  have hTwo : (2 * C) * BT * K ≤ (2 * (K₁ * n)) * BT * (K₂ * m) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ (by norm_num)) hBT)
      hK₂ hK (by positivity)
  have hK₃₀ : 0 ≤ K₃ * (n*m) := by
    refine hKC.trans' ?_
    dsimp only [KC]
    positivity [constraintSize_nonneg (T A),retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) X,
      retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) (B.val-X)]
  have hSum : 0 ≤ K₃ * (n*m) + (Kq * m) * BT * (K₁ * n) + (2 * (K₁ * n)) * BT * (K₂ * m) :=
    add_nonneg (add_nonneg hK₃₀ (by positivity)) (by positivity)
  have h₃' := h₃.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hKC hOne) hTwo)
      (by norm_num)) hJ (retainedTripleLayerOrderThreeNorm_nonneg ΩD _ μ₂) (mul_nonneg (by norm_num) hSum))
  exact retainedTriple_gradient_source_derivative_le hG ΩD V J op D F A B hD w hw.1 hY hF hN
    (h₂.trans_eq (by ring))
    (hμ.trans_eq (by ring))
    (h₃'.trans_eq (by ring))

/-- At a fixed physical triple the weighted gradient estimate uses the
same local radius tests as the unweighted estimate, with the second
constraint derivative and the regional cubic gradient cutoffs. -/
theorem retained_triple_gradient_weighted (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (J : Forms) (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (F : Rows[ΩD] →ₗ[ℂ] Source) (A B' : Space[hG,ΩD])
    {β B θ δ ε η C₂ C₃ C_Q C_K r κ κ' e a Csum CF₀ CJ : ℝ}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hθδ : θ / 2 ≤ δ / 8)
    (hη : 0 < η) (hηε : η ≤ ε) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K)
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (he : 0 ≤ e) (heh : e ≤ 1/2) (hCsum : 0 ≤ Csum)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hRM₀ : S.L ≤ S.R * S.L ^ S.mM)
    (hV : ∀ i x, V i x ∈ G.complexified) (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hTr : ∀ i x (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V i x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (e * (a0 S / sp S.L S.k j)^2))
    (hESmall : (S.L : ℝ)^2 * e ≤ (48 * Real.sqrt N)⁻¹)
    (hASmall : 4 * (3 * a) ≤ (48 * Real.sqrt N)⁻¹ / (2 * S.L))
    (hTsmall : (S.L : ℝ) * (3 * a) ≤ η/8)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ/2) * dB S y c))) ≤ Csum)
    (hOps : RetainedTripleOperatorBounds hG ΩD V op β B θ)
    (hChart : ConstraintRemainderRowBounds V ε C₂ C₃ C_Q C_K)
    (hSym : ∀ X Y : Forms, retainedConstraintQuadratic ΩD V X Y = retainedConstraintQuadratic ΩD V Y X)
    (hLinear : RetainedLinearisingPairAt ΩD V (retainedTripleLift hG ΩD op) (B * Real.sqrt N) θ r κ κ' D)
    (hA₃ : a < retainedLinearisingRadius S.L r κ κ' (B * Real.sqrt N))
    (hSmall : κ * (B * Real.sqrt N) * a ≤ 1) (hCF : 0 ≤ CF₀) (hCJ : 0 ≤ CJ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (θ / 2) w) :
    let H := retainedTripleLift hG ΩD op
    let Ht := retainedDivergenceLiftTranspose ΩD H
    let ν := fderiv ℂ D A.val B'.val
    let n := landauFieldNorm V (fun _ => 1) A.val
    let m := landauFieldNorm V w B'.val
    let Q := fun src : Source => retainedDivergenceOperatorSourceNorm V w β src.1 src.2.1 src.2.2
    let BT := 4 * (N : ℝ) * B * Real.sqrt N * Csum
    let E := retainedAverageWeightLoss S δ
    let EL := Real.exp ((θ/2) * (4 + 3 * (S.L : ℝ)))
    let C₀ := 4 * (56 * Real.sqrt N * (S.L : ℝ)^3 + 72 * (S.L : ℝ)^3 + 6 * (1024 * N) * (S.L : ℝ)^4)
    let CN := 48 * Real.sqrt N * C₀ * EL
    let CΔ (s : ℝ) := (N : ℝ) * (B * Real.sqrt N) * Csum *
      (64 + 4 * ((252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * e) * s))
    let CM := BT * (9 * C₀) * a + 3 * CΔ 1
    let CM' := BT * CN * a + 4 * CΔ EL
    let K₁ := 16 * (N : ℝ) * (E * (C_K * (3 * S.L)))
    let K₂ := 16 * (N : ℝ) * (2 * C_K * E^2 * 4)
    let Kq := 16 * (N : ℝ) * (2 * C_Q * E^2)
    let CZ := 6 * κ' * (B * Real.sqrt N)
    let K₃ := 16 * (N : ℝ) * ((8 / η) * C_K * E^2 * (3 * S.L) * 4) + Kq * CZ
    n ≤ a → BT * (K₁ * a) ≤ 1/2 →
    Q (F ν) ≤ CF₀ * retainedLinearisingLayerNorm ΩD w ν →
    retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) (Ht J) ≤ CJ →
    Q (fderiv ℂ (fun Z : Space[hG,ΩD] => retainedTripleGradientSource hG ΩD V J op D F Z.val) A B') ≤
      ((1 + Real.sqrt N) * (CF₀ * (6 * κ')) + CN + Real.sqrt N *
        (4 * K₂ * CM + 2 * K₁ * CM' + (2 * (K₃ + Kq * BT * K₁ + (2 * K₁) * BT * K₂)) * CJ)) * (n * m) := by
  intro H Ht ν n m Q BT E EL C₀ CN CΔ CM CM' K₁ K₂ Kq CZ K₃ hn hInv hF hJ
  let T := A.val - H (D A.val)
  let X := B'.val - H ν
  let Y (Z : Space[hG,ΩD]) := N0 (aC S) hG V (Z.val - H (D Z.val))
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let W : Bp S → ℝ := fun _ => 1
  have hθh : 0 ≤ θ/2 := by positivity
  have hwθ : landauWeightOfRate θ w := ⟨hw.1,fun y z => (hw.2 y z).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hθ] : θ/2 ≤ θ) (dB_nonneg S y z))) (hw.1 z).le)⟩
  have hwδ : RetainedAverageWeight S δ w := ⟨hw.1,fun y z => (hw.2 y z).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθδ (dB_nonneg S y z)))
      (hw.1 z).le)⟩
  have hWθ : landauWeightOfRate θ W := retainedLinearisingWeight_one θ hθ
  have hWδ : RetainedAverageWeight S δ W := retainedLinearisingWeight_one (δ/8) (by positivity)
  have hA := (show u[W,A.val] ≤ n from le_max_left _ _).trans_lt (hn.trans_lt hA₃)
  have hD := hLinear.analytic A.val hA.le
  have hEq := retainedDivergence_linearising_local_equation ΩD V H D hLinear A.val hA
  have hRN : 0 ≤ B * Real.sqrt N := by positivity
  have hLift := fun ξ => retainedTripleLift_response_bound hG ΩD V op hB hOps W hWθ ξ
  obtain ⟨_, _, hT⟩ := retainedDivergence_small_linearising_field ΩD V H D A.val hRN hκ hSmall hn
    (hLinear.value_bound A.val hA.le) hLift
  have hTₐ : landauFieldNorm V W T ≤ 3 * a :=
    hT.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
  have ha : 0 ≤ a := (landauFieldNorm_nonneg V W (fun _ => zero_le_one) A.val).trans hn
  obtain ⟨hν, hX⟩ := hLinear.weighted_derivative A.val hA.le w hwθ B'.val
  have hν' : retainedLinearisingLayerNorm ΩD w ν ≤ (6 * κ') * (n * m) :=
    hν.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (le_max_left _ _) (le_max_left _ _)
          (retainedLinearisingValue_nonneg w (fun y => (hw.1 y).le) B'.val)
          (landauFieldNorm_nonneg V W (fun _ => zero_le_one) A.val)) (by positivity))
  have hF' : Q (F ν) ≤ (CF₀ * (6 * κ')) * (n*m) :=
    (hF.trans (mul_le_mul_of_nonneg_left hν' hCF)).trans_eq (by ring)
  have hZ : u[w,B'.val-X] ≤ CZ * (n*m) := by
    rw [show B'.val-X = H ν by dsimp only [X]; abel]
    have hH := retainedTripleLift_bound hG ΩD V op hB hOps w hwθ ν
    exact ((le_max_left _ _).trans (hH.trans (mul_le_mul_of_nonneg_left hν' hRN))).trans_eq
      (by dsimp only [CZ]; ring)
  have hSum₁ (c : Bp S) : (∑ y : Bp S, Real.exp (-(θ * dB S y c))) ≤ Csum :=
    (sum_exp_rate_le _ (fun y => dB_nonneg S y c) (by linarith only [hθ] : θ/2 ≤ θ)).trans (hSum c)
  have hSum₀' (c : Bp S) : (∑ y : Bp S, Real.exp (-((θ - 0) * dB S y c))) ≤ Csum := by
    simpa only [sub_zero] using hSum₁ c
  have hSum' (c : Bp S) : (∑ y : Bp S, Real.exp (-((θ - θ/2) * dB S y c))) ≤ Csum := by
    rw [show θ-θ/2 = θ/2 by ring]
    exact hSum c
  have hW₀ : landauWeightOfRate 0 W := retainedLinearisingWeight_one 0 le_rfl
  have hHt₀ (Z : Forms) := retainedTripleLiftTranspose_value_bound hG ΩD V op hB hθ hOps hV hTrans
    hRM hCsum hSum₀' W hW₀ Z
  have hHt (Z : Forms) := retainedTripleLiftTranspose_value_bound hG ΩD V op hB hθ hOps hV hTrans
    hRM hCsum hSum' w hw Z
  have hRM₁ : 1 ≤ S.R * S.L ^ S.mM := (Nat.succ_le_of_lt S.Lpos).trans hRM₀
  have hBT : 0 ≤ BT := by dsimp only [BT]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hCN : 0 ≤ CN := by dsimp only [CN,EL]; positivity
  have hCΔ (s : ℝ) (hs : 0 ≤ s) : 0 ≤ CΔ s := by dsimp only [CΔ]; positivity
  have hTlie : T ∈ lieForms hG := (lieForms hG).sub_mem (retainedTripleFineSpace_mem_lie hG ΩD A)
    (retainedTripleLift_mem hG ΩD op (D A.val))
  have hN₀ := retained_cubic_gradient_regional S hG (S.ef ⁻¹' ΩD) hRM₀ V hV he hESmall
    hP hTr ⟨T,hTlie⟩ (hTₐ.trans (by linarith only [hASmall,ha]))
  have hN : p[W,P (Y A)] ≤ (9 * C₀) * n^2 :=
    (hN₀.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (landauFieldNorm_nonneg V W (fun _ => zero_le_one) T) hT 2) hC₀)).trans_eq (by ring)
  obtain ⟨hY,hY'⟩ := retainedTriple_cubic_source_derivative hG ΩD V op D A B'
    hD hV hRM₁ he (by simpa only [one_div] using hESmall) hP hTr w hθh hw
    ((mul_le_mul_of_nonneg_left hTₐ (by norm_num)).trans (by simpa only [one_div] using hASmall))
  have hCoeff : 4 * Real.sqrt N *
      (4 * (56 * Real.sqrt N * (S.L : ℝ)^3 + 72 * (S.L : ℝ)^3 + 6 * (512 * N) * (S.L : ℝ)^4)) * EL ≤
        4 * Real.sqrt N * C₀ * EL := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.exp_pos _).le
    dsimp only [C₀]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right (by norm_num : (512 : ℝ) ≤ 1024) (Nat.cast_nonneg _)
  have hY'' : p[w,P (fderiv ℂ Y A B')] ≤ CN * (n*m) := by
    have ht₀ := landauFieldNorm_nonneg V W (fun _ => zero_le_one) T
    have hx₀ := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) X
    have hC' : 0 ≤ 4 * Real.sqrt N * C₀ * EL := by dsimp only [EL]; positivity
    have hC'' : 0 ≤ 4 * Real.sqrt N * C₀ * EL * (3 * n) :=
      mul_nonneg hC' (mul_nonneg (by norm_num) (landauFieldNorm_nonneg V W (fun _ => zero_le_one) A.val))
    exact (hY'.trans (mul_le_mul (mul_le_mul hCoeff hT ht₀ hC') hX hx₀ hC'')).trans_eq
      (by dsimp only [CN]; ring)
  have hD₀ : retainedTripleLayerOrderThreeNorm ΩD W (Ht (hessOp (aC S) hG V T)) ≤
      CΔ 1 * landauFieldNorm V W T := by
    have h := retainedTriple_hessian_transpose_bound hG ΩD V op hB hθ (σ := 0) le_rfl
      hCsum he heh hOps hV hTrans (fun i x Z => (hTr i x Z).1) hRM hRM₁ hP hSum₀' W hW₀ T
    simpa only [CΔ,zero_mul,Real.exp_zero] using h
  have hDw := retainedTriple_hessian_transpose_bound hG ΩD V op hB hθ hθh hCsum he heh
    hOps hV hTrans (fun i x Z => (hTr i x Z).1) hRM hRM₁ hP hSum' w hw X
  have hn₀ : 0 ≤ n := landauFieldNorm_nonneg V W (fun _ => zero_le_one) A.val
  have hM : retainedTripleLayerOrderThreeNorm ΩD W (Ht (Y A + hessLin (aC S) hG (aC_ne S) V T)) ≤ CM * n := by
    have h := retainedTriple_gradient_first_moment hG ΩD V op W (Y A) T hBT hN hHt₀ hD₀
    have hSq : n^2 ≤ a*n := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hn hn₀
    exact (h.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq
      (by positivity)) hBT) (mul_le_mul_of_nonneg_left hT (hCΔ 1 zero_le_one)))).trans_eq (by dsimp only [CM]; ring)
  have hM' : retainedTripleLayerOrderThreeNorm ΩD w (Ht (fderiv ℂ Y A B' + hessLin (aC S) hG (aC_ne S) V X)) ≤
      CM' * m := by
    have h := retainedTriple_gradient_first_moment hG ΩD V op w (fderiv ℂ Y A B') X hBT hY'' hHt hDw
    have hnm : n*m ≤ a*m := mul_le_mul_of_nonneg_right hn
      (landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) B'.val)
    exact (h.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnm hCN) hBT)
      (mul_le_mul_of_nonneg_left hX (hCΔ EL (Real.exp_pos _).le)))).trans_eq (by dsimp only [CM',CΔ,EL]; ring)
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁,E,retainedAverageWeightLoss]; positivity
  have hInv' : BT * (K₁ * n) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hK₁) hBT).trans hInv
  have hRM' : 4 * (S.L : ℝ) ≤ RM :=
    (show 4 * (S.L : ℝ) ≤ 8 * (S.L : ℝ)^2 by nlinarith only
      [show 1 ≤ (S.L : ℝ) from Nat.one_le_cast.mpr (Nat.succ_le_of_lt S.Lpos)]).trans hRM
  have hTa : t[T] ≤ η/8 :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hTₐ) (Nat.cast_nonneg _)).trans hTsmall
  have hCM : 0 ≤ CM := by dsimp only [CM]; positivity [hCΔ 1 zero_le_one]
  have hCM' : 0 ≤ CM' := by dsimp only [CM']; positivity [hCΔ EL (Real.exp_pos _).le]
  exact retained_triple_weighted_source_at hG ΩD V J op D F A B' hD
    hδ hη hηε hCQ hCK hBT hCM hCM' hCJ hRM' hChart hSym w hwδ hWδ
    hEq hHt hHt₀ hTa hInv' hT hX hZ hY hY'' hF' hM hJ hM'

end

end CoreLean.WalkLocal
