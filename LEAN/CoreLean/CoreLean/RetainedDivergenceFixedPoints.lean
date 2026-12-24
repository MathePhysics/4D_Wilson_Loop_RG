module

public import CoreLean.RetainedDivergenceFixedPointsAt
public import CoreLean.RetainedDivergenceFixedRadii
public import CoreLean.RetainedDivergenceFixedRemainderChart
public import CoreLean.RetainedDivergenceOperatorChart

@[expose] public section

/-! Uniform physical divergence-form fixed points and reconstructions. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete SmallFieldBlocks SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors[" S "]" => Form2 N (SequenceAverages.N0 S)
local notation "Chart[" S "]" => Forms[S] × Tensors[S] × Scalars[S] × Forms[S]
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

theorem fixed_bg_ratio {S T : SeqDom} (hL : S.L = T.L) (δ B : ℝ) :
    retainedGlobalBoundConstant S δ B = retainedGlobalBoundConstant T δ B := by
  simp only [retainedGlobalBoundConstant,Summation.ContSeq.c1,
    show S.toContSeq.L = S.L from rfl,show T.toContSeq.L = T.L from rfl,hL]

/-- The selected fixed points and their actual operators and remainder chart at the same radius. -/
def RetainedDivergenceFixedPointsWithOperatorsTheorem (hG : G.LieInput) (L : ℕ) (cAvg c₆ cS : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair θ ϱ : ℝ),
    0 < cPair ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧
    ∀ β : ℝ, 0 < β → β < 1 →
    ∃ cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ : ℝ,
      0 < cDiv ∧ cDiv ≤ cPair ∧ 1 ≤ Bd ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧
      0 < a₃' ∧ a₃' ≤ retainedLinearisingRadius L c₄ κ κ' Bd ∧
      0 < a₄ ∧ a₄ ≤ a₃' / 4 ∧ 0 ≤ C₄ ∧ 1 ≤ C₆ ∧
      ∀ (S : SeqDom) (hL : S.L = L)
        (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
        (X : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
        (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
        (α₀ α₁ εp γ : ℝ),
        let P' : RetainedPropagatorCorollaryParameters S.L := hL.symm ▸ P
        let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
        0 ≤ γ → γ ≤ cDiv →
        RetainedPairBackgroundSetting (S := S) G ΩD U X P' cPair cAvg c₆ cS θ ϱ α₀ α₁ εp →
        (10 * S.L ^ S.mM < S.L ^ S.mT ∨
          (P'.size.m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
        RetainedPairDivergenceWitness (S := S) G V (landauDivergenceCurrent (S := S) V K ψ p) β γ K ψ p →
        RetainedDivergenceFixedPointsAt (S := S) hG ΩD U X K ψ p β γ Bd (θ / 2) c₄ κ κ' a₃' a₄ C₄ C₆ ∧
        ∃ a CQ κRef γb CT₀ CP CT r₃ C₂ C₃ C_Q C_Q' : ℝ,
          0 ≤ C₂ ∧ 0 ≤ C₃ ∧
          κ = (C₂ + 1) * (S.L : ℝ)^2 ∧
          κ' = (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S P.rate ∧
          RetainedDivergenceOperatorChartAt hG P ΩD U X α₀ α₁ a θ CQ κRef γb CT₀ CP CT ∧
          RetainedDivergenceOperatorsAt (S := S) hG ΩD U X K ψ p P.rate
            (retainedGlobalBoundConstant S P.rate (P.coefficient N)) θ Bd κRef γb CT₀ α₁ β γ CQ ∧
          RetainedConstraintRemainderAt ΩD V P.rate c₄ r₃ C₂ C₃ C_Q C_Q'
/-- The fixed points with uniform constants for their actual operators. -/
def RetainedDivergenceFixedPointsOnUniformChartTheorem (hG : G.LieInput) (L : ℕ) (cAvg c₆ cS : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair θ ϱ CQ κRef γb CT₀ : ℝ),
    0 < cPair ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧ 3 ≤ CQ ∧ 1 ≤ κRef ∧ 0 < γb ∧ 0 ≤ CT₀ ∧
    ∀ β : ℝ, 0 < β → β < 1 →
    ∃ cDiv Bd c₄ κ κ' a₃' a₄ C₄ C₆ : ℝ,
      0 < cDiv ∧ cDiv ≤ cPair ∧ 1 ≤ Bd ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧
      0 < a₃' ∧ a₃' ≤ retainedLinearisingRadius L c₄ κ κ' Bd ∧
      0 < a₄ ∧ a₄ ≤ a₃' / 4 ∧ 0 ≤ C₄ ∧ 1 ≤ C₆ ∧
      ∀ (S : SeqDom) (hL : S.L = L)
        (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
        (X : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
        (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
        (α₀ α₁ εp γ : ℝ),
        let P' : RetainedPropagatorCorollaryParameters S.L := hL.symm ▸ P
        let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
        0 ≤ γ → γ ≤ cDiv →
        RetainedPairBackgroundSetting (S := S) G ΩD U X P' cPair cAvg c₆ cS θ ϱ α₀ α₁ εp →
        (10 * S.L ^ S.mM < S.L ^ S.mT ∨
          (P'.size.m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
        RetainedPairDivergenceWitness (S := S) G V (landauDivergenceCurrent (S := S) V K ψ p) β γ K ψ p →
        RetainedDivergenceFixedPointsAt (S := S) hG ΩD U X K ψ p β γ Bd (θ / 2) c₄ κ κ' a₃' a₄ C₄ C₆ ∧
        ∃ a CP CT r₃ C₂ C₃ C_Q C_Q' : ℝ,
          0 ≤ C₂ ∧ 0 ≤ C₃ ∧
          κ = (C₂ + 1) * (S.L : ℝ)^2 ∧
          κ' = (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S P.rate ∧
          RetainedDivergenceOperatorChartAt hG P ΩD U X α₀ α₁ a θ CQ κRef γb CT₀ CP CT ∧
          RetainedDivergenceOperatorsAt (S := S) hG ΩD U X K ψ p P.rate
            (retainedGlobalBoundConstant S P.rate (P.coefficient N)) θ Bd κRef γb CT₀ α₁ β γ CQ ∧
          RetainedConstraintRemainderAt ΩD V P.rate c₄ r₃ C₂ C₃ C_Q C_Q'
/-- **The fixed points at a second entry in divergence form.**
All coefficients and radii are chosen before the sequence and the physical
fields, on the same chart as the divergence operators. -/
theorem retained_divergence_fixed_points_on_uniform_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (T : SeqDom)
    {cAvg c₆ cS : ℝ} (hcAvg : 0 < cAvg) (hc₆ : 0 ≤ c₆) (hc₆small : c₆ ≤ 1 / 512)
    (hc₆cubic : c₆ ≤ (48 * Real.sqrt N)⁻¹) (hcS : cS ≤ retainedVectorSchauderGaugeCutoff N) :
    RetainedDivergenceFixedPointsOnUniformChartTheorem hG T.L cAvg c₆ cS := by
  obtain ⟨aD,haD,hDiv⟩ := retained_landau_divergence_with_global_constants_positive_uniform hG hGc hconn T.three_le_L
  obtain ⟨aR,r,r₃,C₂,C₃,C_Q,C_Q',haR,hr,hr₃,hC₂,hC₃,hCQ₁,hCQ₂,hRem⟩ :=
    retainedDivergence_fixed_remainder_chart G hGc hG hconn T.L T.three_le_L
  let a := min aD aR
  have ha : 0 < a := lt_min haD haR
  have hDiv' : RetainedLandauDivergenceCanonicalAt hG T.L a := by
    intro β δ B₀ Bβ B'₀ B'β hβ hβ₁ hδ hB₀ hBβ hB'₀ S hSL hRad hm hRM ΩD hWide
      U α₀ hα₀ hU hReg X hX α₁ hα₁ hSmall hCov hSize
    exact hDiv hβ hβ₁ hδ hB₀ hBβ hB'₀ S hSL hRad hm hRM ΩD hWide U α₀ hα₀ hU hReg X hX
      α₁ hα₁ hSmall hCov (hSize.trans (min_le_left _ _))
  have hChart := retained_divergence_operator_uniform_chart G hGc hG hconn T.L T.L_odd T.three_le_L hcAvg ha c₆ cS
  obtain ⟨P,cPair,θ,ϱ,CQ,κRef,γb,CT,CP,CR,hcPair,hθ,hδ,hθr,hCQ,hκRef,hγb,hCT,hPerf,hOperators⟩ :=
    retained_divergence_operators_with_chart hG hGc hconn T hcS hChart hDiv'
  refine ⟨P,cPair,θ,ϱ,CQ,κRef,γb,CT,hcPair,hθ,hδ,hθr,hCQ,hκRef,hγb,hCT,?_⟩
  intro β hβ hβ₁
  obtain ⟨cDiv,Bd,hcDiv,hcPair',hBd,hOps⟩ := hOperators β hβ hβ₁
  let cDiv' := min cDiv 1
  let δ := P.rate
  let Bg := retainedGlobalBoundConstant T δ (P.coefficient N)
  let κ := (C₂ + 1) * (T.L : ℝ)^2
  let κ' := (C₃ + 1) * (T.L : ℝ) * retainedAverageWeightLoss T δ
  let a₃ := retainedLinearisingRadius T.L r κ κ' Bd
  let Csum := T.toContSeq.c1 1 (θ / 2)
  let BT := 4 * (N : ℝ) * Bd * Csum
  let K₁ := 16 * (N : ℝ) * C_Q' * T.L
  let ε₀ := (48 * Real.sqrt N)⁻¹
  let ε := c₆ / (T.L : ℝ)^2
  have hL : 0 < (T.L : ℝ) := by exact_mod_cast T.Lpos
  have hL₁ : (1 : ℝ) ≤ T.L := by exact_mod_cast Nat.one_le_of_lt T.Lpos
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ' : 0 < κ' := by dsimp only [κ',retainedAverageWeightLoss]; positivity
  have hBg : 0 ≤ Bg := by dsimp only [Bg,retainedGlobalBoundConstant,Summation.ContSeq.c1]; positivity
  have hCsum : 0 ≤ Csum := by dsimp only [Csum,Summation.ContSeq.c1]; positivity
  have hBd₀ : 0 ≤ Bd := zero_le_one.trans hBd
  have hBT : 0 ≤ BT := by dsimp only [BT]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hCQ₀ : 0 ≤ CQ := (by norm_num : (0 : ℝ) ≤ 3).trans hCQ
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hε₀ : 0 < ε₀ := inv_pos.2 (mul_pos (by norm_num) (Real.sqrt_pos.2 hN))
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε₁ : ε ≤ 1 / 512 := by
    apply (div_le_iff₀ (pow_pos hL 2)).2
    exact hc₆small.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL₁))
  have hεh : ε ≤ 1 / 2 := hε₁.trans (by norm_num)
  have hεsmall : (T.L : ℝ)^2 * ε ≤ ε₀ := by
    calc
      (T.L : ℝ)^2 * ε = c₆ := mul_div_cancel₀ _ (pow_ne_zero 2 hL.ne')
      _ ≤ ε₀ := hc₆cubic
  have ha₃ : 0 < a₃ := (retainedLinearisingRadius_conditions (S := T) hBd₀ hr hκ hκ').1
  obtain ⟨a',ha',ha₃',hκa,hεa,hra,hr₃a,hBTa⟩ :=
    retainedDivergence_fixed_gradient_radius hL hε₀ ha₃ hκ.le hBd₀ hr hr₃ hBT hK₁
  let C₄raw := retainedDivergenceFixedQuadraticCoefficient T.L N δ Bg θ Bd CQ r₃ C₂ C_Q C_Q' ε a' Csum
  let C₄ := Real.sqrt N * C₄raw
  let C_F := 3 * Bd + Bd^2 * retainedAverageWeightLoss T δ ^ 2
  have hC₄ : 0 ≤ C₄ := mul_nonneg (Real.sqrt_nonneg _) (retainedDivergence_fixed_coefficient_nonneg T.L N
    hBg hBd₀ hCQ₀ hr₃ hC₂ hCQ₁ hCQ₂ hε ha'.le hCsum)
  have hCF : 0 ≤ C_F := by dsimp only [C_F]; positivity
  obtain ⟨a₄,C₆,ha₄,ha₄₁,ha₄a,hC₆,hCap,hFCap,hRCap,hHCap⟩ :=
    retainedDivergence_fixed_solution_radius ha' hBd₀ hC₄ hCF hκ.le hBd₀
  refine ⟨cDiv',Bd,r,κ,κ',a',a₄,C₄,C₆,lt_min hcDiv zero_lt_one,(min_le_left _ _).trans hcPair',
    hBd,hr,hκ,hκ',ha',ha₃'.le,ha₄,?_,hC₄,hC₆,?_⟩
  · linarith only [ha₄a]
  intro S hSL ΩD U X K ψ p α₀ α₁ εp γ P' V hγ hγc hBgd hWalk hWitness
  have hγ₁ : γ ≤ 1 := hγc.trans (min_le_right _ _)
  obtain ⟨hChart,hOp⟩ := hOps S hSL ΩD U X K ψ p α₀ α₁ εp γ hγ (hγc.trans (min_le_left _ _)) hBgd hWalk hWitness
  obtain ⟨_,hU,hReg,hα₀,_,hP,hα₁,hX,hCov,hεp,_,_,_,_,hTotal,_⟩ := hBgd
  have hRate := (uniform_divergence_rate_cast (N := N) hSL P).1
  have hCoeff := (uniform_divergence_rate_cast (N := N) hSL P).2
  have hS : (S.L : ℝ) = T.L := by exact_mod_cast hSL
  have hE : retainedAverageWeightLoss S δ = retainedAverageWeightLoss T δ := by
    simp only [retainedAverageWeightLoss,hS]
  have hBg' : retainedGlobalBoundConstant S δ (P.coefficient N) = Bg := fixed_bg_ratio hSL δ _
  rw [hRate,hCoeff,hBg'] at hOp
  have hRM₀ : S.L ≤ S.R * S.L^S.mM := by
    have h := hChart.sizeNat
    omega
  have hRM₁ : 1 ≤ S.toDomSeq.RM := by
    change (1 : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ)
    exact_mod_cast (Nat.one_le_of_lt S.Lpos).trans hRM₀
  have hRM₂ : 4 * S.L^2 ≤ S.R * S.L^S.mM := by
    have h := hChart.size
    exact_mod_cast (show 4 * (S.L : ℝ)^2 ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) by nlinarith only [h,sq_nonneg (S.L : ℝ)])
  obtain ⟨hR,hRLie,hRA⟩ := hRem S hSL hChart.exponent hChart.radius hRM₂ ΩD hChart.wide U α₀ hα₀ hU hReg
    X α₁ δ hα₁ hδ hX hCov (hChart.small.trans (min_le_right _ _))
  have hTotal' : Real.sqrt N * εp + 10 * (S.L : ℝ)^2 * α₁ ≤ ε := by
    simpa only [hS,ε] using hTotal
  obtain ⟨hAd,hP'⟩ := retainedDivergence_fixed_local_data hG ΩD U X hU hα₁ hεp hChart.wideFine hRM₀
    hChart.smallPerturbation hTotal' hε₁ hX hCov hP
  let q₀ : Chart[S] := (X,K,ψ,p)
  let Z := Chart[S] × Forms[S]
  let E (z : Z) := (z.1.1,z.2)
  have hChartE (A : Forms[S]) : AnalyticAt ℂ E (q₀,A) :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have hRA' (A : Forms[S]) (hA : (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) A ≤ r) :=
    (hRA A hA).fun_comp (f := E) (hChartE A)
  have hProp := (hChart.propagator β hβ hβ₁).analytic
  have hGp (f : Scalars[S]) := (hProp.1 f).fun_comp (f := (Prod.fst : Chart[S] → Forms[S]))
    (analyticAt_fst : AnalyticAt ℂ Prod.fst q₀)
  have hPs (f : Scalars[S]) := (hProp.2.2.1 f).fun_comp (f := (Prod.fst : Chart[S] → Forms[S]))
    (analyticAt_fst : AnalyticAt ℂ Prod.fst q₀)
  have hRs (f : Scalars[S]) := (hProp.2.2.2.1 f).fun_comp (f := (Prod.fst : Chart[S] → Forms[S]))
    (analyticAt_fst : AnalyticAt ℂ Prod.fst q₀)
  have hSum (c : Bp S) := retainedDivergence_fixed_block_sum S T hSL (div_pos hθ (by norm_num)) hChart.separationLayer c
  have hθδ : θ / 2 ≤ δ / 8 := by linarith only [hθr,hδ]
  have hκeq : (C₂ + 1) * (S.L : ℝ)^2 = κ := by rw [hS]
  have hκ'eq : (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ = κ' := by rw [hS,hE]
  have ha₃eq : retainedLinearisingRadius S.L r κ κ' (max 1 Bd) = a₃ := by rw [hSL,max_eq_right hBd]
  have hC₄eq : Real.sqrt N * retainedDivergenceFixedQuadraticCoefficient S.L N δ Bg θ Bd CQ r₃
      C₂ C_Q C_Q' ε a' Csum = C₄ := by rw [hSL]
  have hFixed := retained_divergence_fixed_points_at hG ΩD U X K ψ p hδ.le hθ hθδ hBd₀ hγ hγ₁
    hCQ₀ hBg hr hr₃ hC₂ hC₃ hCQ₁ hCQ₂ hε hεh ha' ha₄ ha₄₁ hCsum hC₆ ha₄a
    hChart.size hRM₁ hRM₀ (hS.symm ▸ hεsmall) (hS.symm ▸ hεa) (hS.symm ▸ hra) (hS.symm ▸ hr₃a)
    hSum hOp hChart.averageAnalytic
  dsimp only at hFixed
  rw [hκeq,hκ'eq,ha₃eq,hC₄eq,max_eq_right hBd,hE,hS] at hFixed
  refine ⟨hFixed ha₃' hκa hBTa hCap hFCap hRCap hHCap hChart.complex hChart.transports
    hAd hP' hWitness hR
    (fun A hA hn => hRLie A hA (by rw [hS]; exact hn))
    (fun A hn => hRA' A (by rw [hS]; exact hn)) hChart.vectorAverage hGp hPs hRs, ?_⟩
  refine ⟨a,CP,CR,r₃,C₂,C₃,C_Q,C_Q',hC₂,hC₃,hκeq.symm,hκ'eq.symm,hChart,?_,hR⟩
  rw [hBg']
  exact hOp

/-- The fixed points and their operators with the original public witnesses. -/
theorem retained_divergence_fixed_points_with_operators (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (T : SeqDom)
    {cAvg c₆ cS : ℝ} (hcAvg : 0 < cAvg) (hc₆ : 0 ≤ c₆) (hc₆small : c₆ ≤ 1 / 512)
    (hc₆cubic : c₆ ≤ (48 * Real.sqrt N)⁻¹) (hcS : cS ≤ retainedVectorSchauderGaugeCutoff N) :
    RetainedDivergenceFixedPointsWithOperatorsTheorem hG T.L cAvg c₆ cS := by
  obtain ⟨P,cPair,θ,ϱ,CQ,κRef,γb,CT,hcPair,hθ,hδ,hθr,_,_,_,_,h⟩ :=
    retained_divergence_fixed_points_on_uniform_chart G hGc hG hconn T hcAvg hc₆ hc₆small hc₆cubic hcS
  refine ⟨P,cPair,θ,ϱ,hcPair,hθ,hδ,hθr,?_⟩
  intro β hβ hβ₁
  obtain ⟨cDiv,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,hcDiv,hDivP,hBd,hc₄,hκ,hκ',ha₃',ha₃r,
    ha₄,ha₄',hC₄,hC₆,hFixed⟩ := h β hβ hβ₁
  refine ⟨cDiv,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,hcDiv,hDivP,hBd,hc₄,hκ,hκ',ha₃',ha₃r,
    ha₄,ha₄',hC₄,hC₆,?_⟩
  intro S hL ΩD U X K ψ p α₀ α₁ εp γ _ _ hγ hγc hBg hWalk hWitness
  obtain ⟨hF,a,CP,CR,r₃,C₂,C₃,C_Q,C_Q',hAt⟩ :=
    hFixed S hL ΩD U X K ψ p α₀ α₁ εp γ hγ hγc hBg hWalk hWitness
  exact ⟨hF,a,CQ,κRef,γb,CT,CP,CR,r₃,C₂,C₃,C_Q,C_Q',hAt⟩

/-- The original divergence-form fixed-point conclusion. -/
theorem retained_divergence_fixed_points (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (T : SeqDom)
    {cAvg c₆ cS : ℝ} (hcAvg : 0 < cAvg) (hc₆ : 0 ≤ c₆) (hc₆small : c₆ ≤ 1 / 512)
    (hc₆cubic : c₆ ≤ (48 * Real.sqrt N)⁻¹) (hcS : cS ≤ retainedVectorSchauderGaugeCutoff N) :
    RetainedDivergenceFixedPointsTheorem hG T.L cAvg c₆ cS := by
  obtain ⟨P, cPair, θ, ϱ, hcPair, hθ, hδ, hθr, h⟩ := retained_divergence_fixed_points_with_operators
    G hGc hG hconn T hcAvg hc₆ hc₆small hc₆cubic hcS
  refine ⟨P, cPair, θ, ϱ, hcPair, hθ, hδ, hθr, ?_⟩
  intro β hβ hβ₁
  obtain ⟨cDiv, Bd, c₄, κ, κ', a₃', a₄, C₄, C₆, hcDiv, hDivP, hBd, hc₄, hκ, hκ', ha₃', ha₃r,
    ha₄, ha₄', hC₄, hC₆, hFixed⟩ := h β hβ hβ₁
  refine ⟨cDiv, Bd, c₄, κ, κ', a₃', a₄, C₄, C₆, hcDiv, hDivP, hBd, hc₄, hκ, hκ', ha₃', ha₃r,
    ha₄, ha₄', hC₄, hC₆, ?_⟩
  intro S hL ΩD U X K ψ p α₀ α₁ εp γ _ _ hγ hγc hBackground hWalk hSource
  exact (hFixed S hL ΩD U X K ψ p α₀ α₁ εp γ hγ hγc hBackground hWalk hSource).1

end

end CoreLean.WalkLocal
