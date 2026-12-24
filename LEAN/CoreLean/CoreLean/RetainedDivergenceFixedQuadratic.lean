module

public import CoreLean.RetainedDivergenceFixedMoments
public import CoreLean.RetainedDivergenceFixedSourceBounds
public import CoreLean.RetainedDivergenceFixedLinearising

@[expose] public section

/-! The quadratic Hölder estimate for the actual retained gradient sources. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet RetainedVariational
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "p[" A "]" => landauValueNorm (fun _ => 1) (-3) A
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

private theorem retainedDivergence_fixed_vertex_estimates (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg θ Bd κRef γb CT α₁ β γ CQ : ℝ}
    (hθ : 0 ≤ θ)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κRef γb CT α₁ β γ CQ) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := landauDivergenceCurrent V K ψ p
    let q := retainedFunctionalData ΩD V J
    let w : Bp S → ℝ := fun _ => 1
    let E := retainedAverageWeightLoss S δ
    let EL := retainedHolderNeighbourConstant S δ
    ∀ (ν : Rows[ΩD]) (v : Forms), piF1 hG (S.ef ⁻¹' ΩD) v = v →
      (∀ M : ℝ, 0 ≤ M → retainedLinearisingLayerNorm ΩD w ν ≤ M →
        p[QseqStar S (fun _ => True) LogU V
          (retainedLayerInverseL hG ΩD V (dirichletGpi S hG q) (extendLayerData S ν))] ≤
          (16 * (N : ℝ) * CQ * E * Bd) * M) ∧
      p[constraintOp S (fun _ => True) LogU V 1 v] ≤ (32 * (N : ℝ) * CQ * E^2) * V[v] ∧
      landauLocalHolderNorm V w β (-2) (fun _ : Unit => retainedFunctionalGauge hG ΩD V v) ≤
        ((1 + 4 * EL * Bg) * 80 * (S.L : ℝ)^2 * EL) * retainedDivergenceOperatorGradientNorm V w β v ∧
      retainedDivergenceOperatorSourceNorm V w β (retainedDivergenceVertexTensorL hG q K v)
        (retainedDivergenceVertexScalarL hG q K ψ p v) (retainedDivergenceVertexValueL hG q K ψ p v) ≤
        landauFieldNorm V w v := by
  intro V J q w E EL ν v hvP
  obtain ⟨k,s,m,hVertex,hBounds⟩ := hOps.2.2.2.2
  obtain ⟨hV,hRows⟩ := hBounds w 0 le_rfl (div_nonneg hθ (by norm_num)) (retainedLinearisingWeight_one 0 le_rfl)
  obtain ⟨hVert,hQv,hRv⟩ := hV v hvP
  have hv := hVertex v
  refine ⟨fun M hM hν => hRows ν M hM ((retainedLinearisingLayerNorm_le ΩD w ν hM).1 hν),hQv,hRv,?_⟩
  have hk : retainedDivergenceVertexTensorL hG q K v = k v := hv.1.symm
  have hs : retainedDivergenceVertexScalarL hG q K ψ p v = s v :=
    (retainedDivergenceVertexScalarL_apply hG q K ψ p v).trans hv.2.1.symm
  have hm : retainedDivergenceVertexValueL hG q K ψ p v = m v := hv.2.2.1.symm
  rw [hk,hs,hm]
  exact hVert

private theorem retainedDivergence_fixed_sources_quadratic_finish (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms) (D : Forms → Rows[ΩD])
    {δ Bg θ Bd κRef γb CT α₁ β γ CQ κ C₀ Cν Cm Cder Ccub CJ CM : ℝ}
    (hθ : 0 ≤ θ)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κRef γb CT α₁ β γ CQ)
    (hκ : 0 ≤ κ) (hC₀ : 0 ≤ C₀) (hCder : 0 ≤ Cder) (hCcub : 0 ≤ Ccub)
    (hCM : 0 ≤ CM) (A : Forms) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := landauDivergenceCurrent V K ψ p
    let H := retainedLinearisingHpi hG ΩD V J
    let q := retainedFunctionalData ΩD V J
    let PL := piF1 hG q.ΩD
    let Ht := retainedLinearisingHpiTranspose hG ΩD V J
    let Δ := hessLin (aC S) hG (aC_ne S) V
    let Cπ := dirichletDeltaPi S hG q
    let n := landauFieldNorm V (fun _ => 1) A
    let v := H (D A)
    let T := A - v
    let E := retainedAverageWeightLoss S δ
    let EL := retainedHolderNeighbourConstant S δ
    let CR := (1 + 4 * EL * Bg) * 80 * (S.L : ℝ)^2 * EL
    let CQv := 32 * (N : ℝ) * CQ * E^2
    let CQstar := 16 * (N : ℝ) * CQ * E * Bd
    let S₀ := retainedDivergenceFixedSourcesZero hG ΩD V J K ψ p D A
    let S₁ := retainedDivergenceFixedSourcesOne hG ΩD V J D A
    0 ≤ CR → 0 ≤ CQv →
    9 * C₀ ≤ CM → CQstar * (2 * κ) ≤ CM → CQv * Cν ≤ CM → CR * Cν ≤ CM →
    Cder * Cm ≤ CM → Ccub * CJ ≤ CM → Cν ≤ CM →
    retainedDivergenceFixedResponse V β v ≤ Cν * n^2 →
    landauFieldNorm V (fun _ => 1) T ≤ 3 * n →
    p[PL (N0 (aC S) hG V T)] ≤ C₀ * landauFieldNorm V (fun _ => 1) T^2 →
    retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A) ≤ (2 * κ) * n^2 →
    retainedLayerOrderThreeNorm ΩD (Ht J) ≤ CJ →
    retainedLayerOrderThreeNorm ΩD (Ht (N0 (aC S) hG V T + Δ T)) ≤ Cm * n →
    retainedLayerOrderThreeNorm ΩD (Ht (N0 (aC S) hG V T + (Δ - Cπ) T)) ≤ Cm * n →
    (∀ z : Rows[ΩD], p[retainedConstraintTranspose ΩD (fderiv ℂ D A).toLinearMap z] ≤
      Cder * n * retainedLayerOrderThreeNorm ΩD z) →
    (∀ z : Rows[ΩD], p[retainedConstraintTranspose ΩD
      (fderiv ℂ (fun W => D W - retainedConstraintQuadratic ΩD V W W) A).toLinearMap z] ≤
      Ccub * n^2 * retainedLayerOrderThreeNorm ΩD z) →
    retainedDivergenceOperatorSourceNorm V (fun _ => 1) β S₀.1 S₀.2.1 S₀.2.2 ≤ (7 * CM) * n^2 ∧
    retainedDivergenceOperatorSourceNorm V (fun _ => 1) β S₁.1 S₁.2.1 S₁.2.2 ≤ (7 * CM) * n^2 := by
  intro V J H q PL Ht Δ Cπ n v T E EL CR CQv CQstar S₀ S₁
    hCR hCQv hCapN hCapQs hCapQv hCapR hCapD hCapD₃ hCapV hv hT hT₂ hD₀ hJ₁ hμ' hμπ' hDt hD₃t
  have hn : 0 ≤ n := landauFieldNorm_nonneg V _ (fun _ => zero_le_one) A

  let M := CM * n^2
  have hn₂ : 0 ≤ n^2 := sq_nonneg _
  have hM : 0 ≤ M := mul_nonneg hCM hn₂
  have hN₀ : p[PL (N0 (aC S) hG V T)] ≤ M := by
    as_aux_lemma =>
      refine hT₂.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (landauFieldNorm_nonneg V _ (fun _ => zero_le_one) T) hT 2) hC₀).trans ?_)
      calc C₀ * (3 * n)^2 = (9 * C₀) * n^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCapN hn₂
  let w : Bp S → ℝ := fun _ => 1
  have hvP : piF1 hG (S.ef ⁻¹' ΩD) v = v := retainedDivergence_Hpi_supported hG ΩD V J (D A)
  obtain ⟨hQs,hQv,hRv,hVert⟩ := retainedDivergence_fixed_vertex_estimates hG ΩD U X K ψ p hθ hOps (D A) v hvP
  have hvn : landauFieldNorm V w v ≤ Cν * n^2 :=
    (retainedDivergenceFixedResponse_field_le V β v).trans hv
  have hvval : V[v] ≤ Cν * n^2 := (show V[v] ≤ landauFieldNorm V w v from le_max_left _ _).trans hvn
  have hvg : retainedDivergenceOperatorGradientNorm V w β v ≤ Cν * n^2 :=
    (le_add_of_nonneg_left (landauFieldNorm_nonneg V w (fun _ => zero_le_one) v)).trans hv
  have hQS := hQs ((2 * κ) * n^2) (mul_nonneg (mul_nonneg (by norm_num) hκ) hn₂) hD₀
  have hQs : p[QseqStar S (fun _ => True) LogU V
      (retainedLayerInverseL hG ΩD V (dirichletGpi S hG q) (extendLayerData S (D A)))] ≤ M := by
    refine hQS.trans ?_
    change CQstar * (2 * κ * n^2) ≤ M
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCapQs hn₂
  have hQvBudget : CQv * V[v] ≤ M := by
    calc
      _ ≤ CQv * (Cν * n^2) := mul_le_mul_of_nonneg_left hvval hCQv
      _ = (CQv * Cν) * n^2 := (mul_assoc ..).symm
      _ ≤ M := mul_le_mul_of_nonneg_right hCapQv hn₂
  have hRvBudget : CR * retainedDivergenceOperatorGradientNorm V w β v ≤ M := by
    calc
      _ ≤ CR * (Cν * n^2) := mul_le_mul_of_nonneg_left hvg hCR
      _ = (CR * Cν) * n^2 := (mul_assoc ..).symm
      _ ≤ M := mul_le_mul_of_nonneg_right hCapR hn₂
  have hQv' := hQv.trans hQvBudget
  have hRv' := hRv.trans hRvBudget
  have hBudgetV : landauFieldNorm V w v ≤ M :=
    hvn.trans (mul_le_mul_of_nonneg_right hCapV hn₂)
  have hVert' := hVert.trans hBudgetV
  have hTd (z : Rows[ΩD]) (hz : retainedLayerOrderThreeNorm ΩD z ≤ Cm * n) :
      p[retainedConstraintTranspose ΩD (fderiv ℂ D A).toLinearMap z] ≤ M := by
    refine (hDt z).trans ((mul_le_mul_of_nonneg_left hz (mul_nonneg hCder hn)).trans ?_)
    calc Cder * n * (Cm * n) = (Cder * Cm) * n^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCapD hn₂
  have hTd₃ : p[retainedConstraintTranspose ΩD
      (fderiv ℂ (fun W => D W - retainedConstraintQuadratic ΩD V W W) A).toLinearMap (Ht J)] ≤ M := by
    refine (hD₃t _).trans ((mul_le_mul_of_nonneg_left hJ₁ (mul_nonneg hCcub hn₂)).trans ?_)
    calc Ccub * n^2 * CJ = (Ccub * CJ) * n^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCapD₃ hn₂
  have hSame := retainedLayerExtendL_eq ΩD (D A)
  rw [← hSame] at hQs
  have hSource := retainedDivergence_fixed_source_bounds hG ΩD V K ψ p D A β M hM
  have hSource₁ := hSource hN₀ hQs
  have hQv'' : p[constraintOp S (fun _ => True) LogU V 1 v] ≤ M := by
    with_reducible exact hQv'
  have hRv'' : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun _ : Unit => retainedFunctionalGauge hG ΩD V v) ≤ M := by
    with_reducible exact hRv'
  have hTμ := hTd (Ht (N0 (aC S) hG V T + Δ T)) hμ'
  have hTμπ := hTd (Ht (N0 (aC S) hG V T + (Δ - Cπ) T)) hμπ'
  have hFinal :
      retainedDivergenceOperatorSourceNorm V (fun _ => 1) β S₀.1 S₀.2.1 S₀.2.2 ≤ 7 * M ∧
      retainedDivergenceOperatorSourceNorm V (fun _ => 1) β S₁.1 S₁.2.1 S₁.2.2 ≤ 6 * M := by
    with_reducible exact hSource₁ hQv'' hRv'' hTμ hTμπ hTd₃ hVert'
  exact ⟨hFinal.1.trans_eq (by dsimp only [M]; ring),
    (hFinal.2.trans (mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 7) hM)).trans_eq (by dsimp only [M]; ring)⟩

/-- The source coefficient depends on the lattice ratio and numerical
parameters before choosing a sequence, domain or perturbation. -/
def retainedDivergenceFixedQuadraticCoefficient (L N : ℕ)
    (δ Bg θ Bd CQ r₃ C₂ C_Q C_Q' ε a' Csum : ℝ) : ℝ :=
  let B := max 1 Bd
  let κ := (C₂ + 1) * (L : ℝ)^2
  let K₁ := 16 * (N : ℝ) * C_Q' * L
  let BT := 4 * (N : ℝ) * B * Csum
  let C₀ := 4 * (56 * Real.sqrt N * (L : ℝ)^3 + 72 * (L : ℝ)^3 + 6 * (1024 * N) * (L : ℝ)^4)
  let CD := 252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (L : ℝ)^3 * ε
  let CU := (N : ℝ) * B * Csum * (64 + 4 * CD)
  let CP := (N : ℝ) * B * Csum * (36 + 8 * (L : ℝ)^2)
  let CJ := (N : ℝ) * B * Csum * (36 + 8 * (L : ℝ)^2 * Real.exp (6 * (θ / 2)))
  let Cm := 3 * (BT * C₀ * (3 * a') + CU + CP)
  let Kq := 32 * (N : ℝ) * C_Q * L
  let K₃ := (2 * (L : ℝ) / r₃) * K₁
  let Cν := 2 * κ * B
  let Cder := 6 * K₁
  let Ccub := Kq * Cν + 9 * K₃ + 18 * BT * K₁^2
  let E := (L : ℝ)^3 * Real.exp (δ * L)
  let EL := (L : ℝ)^10 * Real.exp (δ * (L : ℝ)^4)
  let CR := (1 + 4 * EL * Bg) * 80 * (L : ℝ)^2 * EL
  let CQv := 32 * (N : ℝ) * CQ * E^2
  let CQstar := 16 * (N : ℝ) * CQ * E * Bd
  7 * (9 * C₀ + CQstar * (2 * κ) + CQv * Cν + CR * Cν + Cder * Cm + Ccub * CJ + Cν)
/-- The two source triples of the physical gradient formulas satisfy a
quadratic estimate with a constant fixed before the perturbing field. -/
theorem retainedDivergence_fixed_sources_quadratic (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms) (D : Forms → Rows[ΩD])
    {δ Bg θ Bd κRef γb CT α₁ β γ CQ r r₃ C₂ C₃ C_Q C_Q' ε a' Csum : ℝ}
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hBd : 0 ≤ Bd) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hCQ : 0 ≤ CQ) (hBg : 0 ≤ Bg) (hr₃ : 0 < r₃) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hCQ₁ : 0 ≤ C_Q) (hCQ₂ : 0 ≤ C_Q') (hε : 0 ≤ ε) (hεh : ε ≤ 1 / 2) (ha' : 0 < a') (hCsum : 0 ≤ Csum)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hRM' : 1 ≤ S.toDomSeq.RM) (hRM₀ : S.L ≤ S.R * S.L^S.mM)
    (hεsmall : (S.L : ℝ)^2 * ε ≤ (48 * Real.sqrt N)⁻¹)
    (hsmall₀ : 3 * a' ≤ (48 * Real.sqrt N)⁻¹ / (2 * S.L))
    (hsmall₁ : (S.L : ℝ) * (3 * a') < r) (hsmall₃ : (S.L : ℝ) * (3 * a') ≤ r₃ / 2)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ / 2) * dB S y c))) ≤ Csum)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κRef γb CT α₁ β γ CQ) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := landauDivergenceCurrent V K ψ p
    let H := retainedLinearisingHpi hG ΩD V J
    let B := max 1 Bd
    let κ := (C₂ + 1) * (S.L : ℝ)^2
    let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let a₃ := retainedLinearisingRadius S.L r κ κ' B
    (∀ i x, V i x ∈ G.complexified) →
    (∀ y : Bp S, VectorBlockTransports S V y 2) →
    (∀ i x (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V i x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
    (∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (ε * (a0 S / sp S.L S.k j)^2)) →
    (RetainedPairDivergenceWitness G V J β γ K ψ p) →
    (RetainedConstraintRemainderAt ΩD V δ r r₃ C₂ C₃ C_Q C_Q') →
    (RetainedLinearisingPairAt ΩD V H B (θ / 2) r κ κ' D) →
    a' < a₃ → κ * B * a' ≤ 1 →
    let K₁ := 16 * (N : ℝ) * C_Q' * S.L
    let BT := 4 * (N : ℝ) * B * Csum
    BT * K₁ * (3 * a') ≤ 1 / 2 →
    let C₄ := retainedDivergenceFixedQuadraticCoefficient S.L N δ Bg θ Bd CQ r₃ C₂ C_Q C_Q' ε a' Csum
    0 ≤ C₄ ∧ ∀ A : lieForms (n := SequenceAverages.N0 S) hG,
      let n := landauFieldNorm V (fun _ => 1) A.val
      let S₀ := retainedDivergenceFixedSourcesZero hG ΩD V J K ψ p D A.val
      let S₁ := retainedDivergenceFixedSourcesOne hG ΩD V J D A.val
      n ≤ a' →
      retainedDivergenceOperatorSourceNorm V (fun _ => 1) β S₀.1 S₀.2.1 S₀.2.2 ≤ C₄ * n^2 ∧
      retainedDivergenceOperatorSourceNorm V (fun _ => 1) β S₁.1 S₁.2.1 S₁.2.2 ≤ C₄ * n^2 := by
  intro V J H B κ κ' a₃ hV hTrans hAd hP hWit hR hLinear ha₃ hSmall K₁ BT hBTsmall C₄
  let q := retainedFunctionalData ΩD V J
  let PL := piF1 hG q.ΩD
  let Ht := retainedLinearisingHpiTranspose hG ΩD V J
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Cπ := dirichletDeltaPi S hG q
  let C₀ := 4 * (56 * Real.sqrt N * (S.L : ℝ)^3 + 72 * (S.L : ℝ)^3 + 6 * (1024 * N) * (S.L : ℝ)^4)
  let CD := 252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * ε
  let CU := (N : ℝ) * B * Csum * (64 + 4 * CD)
  let CP := (N : ℝ) * B * Csum * (36 + 8 * (S.L : ℝ)^2)
  let CJ := (N : ℝ) * B * Csum * (36 + 8 * (S.L : ℝ)^2 * Real.exp (6 * (θ / 2)))
  let Cm := 3 * (BT * C₀ * (3 * a') + CU + CP)
  let Kq := 32 * (N : ℝ) * C_Q * S.L
  let K₃ := (2 * (S.L : ℝ) / r₃) * K₁
  let Cν := 2 * κ * B
  let Cder := 6 * K₁
  let Ccub := Kq * Cν + 9 * K₃ + 18 * BT * K₁^2
  let E := retainedAverageWeightLoss S δ
  let EL := retainedHolderNeighbourConstant S δ
  let CR := (1 + 4 * EL * Bg) * 80 * (S.L : ℝ)^2 * EL
  let CQv := 32 * (N : ℝ) * CQ * E^2
  let CQstar := 16 * (N : ℝ) * CQ * E * Bd
  let CM := 9 * C₀ + CQstar * (2 * κ) + CQv * Cν + CR * Cν + Cder * Cm + Ccub * CJ + Cν
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hBT : 0 ≤ BT := by dsimp only [BT]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hCU : 0 ≤ CU := by dsimp only [CU,CD]; positivity
  have hCP : 0 ≤ CP := by dsimp only [CP]; positivity
  have hCm : 0 ≤ Cm := by dsimp only [Cm]; positivity
  have hCJ : 0 ≤ CJ := by dsimp only [CJ]; positivity
  have hKq : 0 ≤ Kq := by dsimp only [Kq]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp only [K₃]; positivity
  have hCν : 0 ≤ Cν := by dsimp only [Cν]; positivity
  have hCder : 0 ≤ Cder := by dsimp only [Cder]; positivity
  have hCcub : 0 ≤ Ccub := by dsimp only [Ccub]; positivity
  have hE : 0 ≤ E := by dsimp only [E,retainedAverageWeightLoss]; positivity
  have hEL : 0 ≤ EL := by dsimp only [EL,retainedHolderNeighbourConstant]; positivity
  have hCR : 0 ≤ CR := by dsimp only [CR]; positivity
  have hCQv : 0 ≤ CQv := by dsimp only [CQv]; positivity
  have hCQstar : 0 ≤ CQstar := by dsimp only [CQstar]; positivity
  have hCM : 0 ≤ CM := by dsimp only [CM]; positivity
  have hCaps : 9 * C₀ ≤ CM ∧ CQstar * (2 * κ) ≤ CM ∧ CQv * Cν ≤ CM ∧ CR * Cν ≤ CM ∧
      Cder * Cm ≤ CM ∧ Ccub * CJ ≤ CM ∧ Cν ≤ CM := by
    have hm₀ : 0 ≤ 9 * C₀ := by positivity
    have hm₁ : 0 ≤ CQstar * (2 * κ) := by positivity
    have hm₂ : 0 ≤ CQv * Cν := by positivity
    have hm₃ : 0 ≤ CR * Cν := by positivity
    have hm₄ : 0 ≤ Cder * Cm := by positivity
    have hm₅ : 0 ≤ Ccub * CJ := by positivity
    dsimp only [CM]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hm₀,hm₁,hm₂,hm₃,hm₄,hm₅,hCν]
  obtain ⟨hCapN,hCapQs,hCapQv,hCapR,hCapD,hCapD₃,hCapV⟩ := hCaps
  obtain ⟨hH,hLift⟩ := retainedDivergence_linearising_lift_from_operators hG ΩD U X K ψ p hθ hOps
  obtain ⟨k,s,m,hVertex,hVertexBounds⟩ := hOps.2.2.2.2
  have hk (v : Forms) : k v = retainedDivergenceVertexTensorL hG q K v := (hVertex v).1
  have hs (v : Forms) : s v = retainedDivergenceVertexScalarL hG q K ψ p v :=
    (hVertex v).2.1.trans (retainedDivergenceVertexScalarL_apply hG q K ψ p v).symm
  have hm (v : Forms) : m v = retainedDivergenceVertexValueL hG q K ψ p v := (hVertex v).2.2.1
  have hVertexEq (v : Forms) : Cπ v = landauDivergenceCurrent V (k v) (s v) (m v) := (hVertex v).2.2.2
  have hAnti (v : Forms) (i j : Fin 4) (x : Site (SequenceAverages.N0 S)) : k v i j x = -k v j i x := by
    rw [hk]
    change Complex.I • brk (K i j x) (dirichletGaugeFunction S hG q v x) =
      -(Complex.I • brk (K j i x) (dirichletGaugeFunction S hG q v x))
    rw [hWit.2.1 i j x,← neg_one_smul ℂ (K j i x),brk_smul_left,neg_one_smul,smul_neg]
  have hHt := retainedDivergence_Hpi_transpose_value hG ΩD V J hV hTrans hRM hB (by positivity) hCsum hSum hH
  have hJ := retainedDivergence_current_transpose_bound hG ΩD V K ψ p
    (B := B) (θ := θ / 2) (Csum := Csum) (β := β) (γ := γ)
    hV hTrans hRM hB (by positivity) hCsum hγ hSum hWit hH
  with_reducible change retainedLayerOrderThreeNorm ΩD (Ht J) ≤ CJ * γ at hJ
  have hJ₁ : retainedLayerOrderThreeNorm ΩD (Ht J) ≤ CJ :=
    hJ.trans ((mul_le_mul_of_nonneg_left hγ₁ hCJ).trans_eq (mul_one CJ))
  have hC₄ : C₄ = 7 * CM := rfl
  refine ⟨hC₄.symm ▸ mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) hCM,?_⟩
  intro A n S₀ S₁ hA
  let v := H (D A.val)
  let T := A.val - v
  have hn : 0 ≤ n := landauFieldNorm_nonneg V _ (fun _ => zero_le_one) A.val
  have hA₁ : V[A.val] < a₃ := (le_max_left _ _).trans_lt (hA.trans_lt ha₃)
  have hTlie : T ∈ lieForms hG := (lieForms hG).sub_mem A.property
    (retainedLinearisingHpi_mem hG ΩD V J (D A.val))
  let T' : lieForms hG := ⟨T,hTlie⟩
  obtain ⟨hv,hTv,hT⟩ := retainedDivergence_small_linearising_field ΩD V H D A.val
    hB hκ hSmall hA (hLinear.value_bound A.val hA₁.le) hLift
  have hTsize : landauFieldNorm V (fun _ => 1) T ≤ 3 * a' := hT.trans (mul_le_mul_of_nonneg_left hA (by norm_num))
  have hTval : V[T] ≤ 3 * n := (le_max_left _ _).trans hT
  have hTval₀ := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) T
  have hr : (S.L : ℝ) * V[T] < r :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hTsize) (by positivity)).trans_lt hsmall₁
  have hr₃' : (S.L : ℝ) * V[T] ≤ r₃ / 2 :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hTsize) (by positivity)).trans hsmall₃
  have hBT' : BT * (K₁ * V[T]) ≤ 1 / 2 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hTsize) (mul_nonneg hBT hK₁)).trans hBTsmall
  have hT₂ := retained_cubic_gradient_regional S hG q.ΩD hRM₀ V hV hε hεsmall hP hAd T'
    (hTsize.trans hsmall₀)
  have hHess := retainedDivergence_Hpi_transpose_hessian hG ΩD V J hV hTrans
    (fun i x Z => (hAd i x Z).1) hRM hRM' hε hεh hB (by positivity : 0 ≤ θ / 2) hCsum hP hSum hH T
  have hCorr := retainedDivergence_Hpi_transpose_first_correction hG ΩD V J k s m hB
    (by positivity : 0 ≤ θ / 2) hCsum hV hTrans hRM hSum hH hAnti hVertexEq
    (fun w hw u hu => (hVertexBounds w (θ / 2) (by positivity) le_rfl hw).1 u hu |>.1) T'
  obtain ⟨hμ,hμπ⟩ := retainedDivergence_Hpi_transpose_potential_inputs hG ΩD V J T'
    hC₀ hBT hCP hTsize hT₂ hHt hHess hCorr
  have hμ' := hμ.trans ((mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq
    (show (BT * C₀ * (3 * a') + CU + CP) * (3 * n) = Cm * n by dsimp only [Cm]; ring))
  have hμπ' := hμπ.trans ((mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq
    (show (BT * C₀ * (3 * a') + CU + CP) * (3 * n) = Cm * n by dsimp only [Cm]; ring))
  have hDeq := retainedDivergence_linearising_local_equation ΩD V H D hLinear A.val hA₁
  have hDA := hLinear.analytic A.val hA₁.le
  have ht (z : Rows[ΩD]) := retainedDivergence_actual_linearising_transposes_of_size hG ΩD V J D A.val
    (n := n) (Cν := Cν) hr₃ hCQ₁ hCQ₂ hBT hR hDA hDeq hHt hr hr₃' hBT' hTval hTv z
  have hDt (z : Rows[ΩD]) : p[retainedConstraintTranspose ΩD (fderiv ℂ D A.val).toLinearMap z] ≤
      Cder * n * retainedLayerOrderThreeNorm ΩD z := (ht z).1
  have hD₃t (z : Rows[ΩD]) : p[retainedConstraintTranspose ΩD
      (fderiv ℂ (fun W => D W - retainedConstraintQuadratic ΩD V W W) A.val).toLinearMap z] ≤
      Ccub * n^2 * retainedLayerOrderThreeNorm ΩD z := (ht z).2
  have hD₀ : retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A.val) ≤ (2 * κ) * n^2 :=
    (hLinear.value_bound A.val hA₁.le).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (retainedLinearisingValue_nonneg _ (fun _ => zero_le_one) A.val) (le_max_left _ _) 2)
      (by positivity))
  rw [hC₄]
  have hFinish := retainedDivergence_fixed_sources_quadratic_finish hG ΩD U X K ψ p D
    (κ := κ) (C₀ := C₀) (Cν := Cν) (Cm := Cm) (Cder := Cder) (Ccub := Ccub) (CJ := CJ) (CM := CM)
    hθ hOps hκ hC₀ hCder hCcub hCM A.val
  with_reducible exact (hFinish hCR hCQv hCapN hCapQs hCapQv hCapR hCapD hCapD₃ hCapV
    hv hT hT₂ hD₀ hJ₁ hμ' hμπ' hDt hD₃t)

end

end CoreLean.WalkLocal
