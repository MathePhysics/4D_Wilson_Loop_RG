import CoreLean.PairDirichletG1

/-! The weighted contraction and its projected quadratic input at an actual regular pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SFBounds SmallFieldBlocks CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" S "," V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, (SeqDom.ef S) ⁻¹' ΩD⟩ : Data S N)
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)
local notation "spacing[" S "," p "]" => (a0 S * aB S p)
local notation "weight[" S "," ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" S "," p "]" =>
  Blk (SeqDom.toDomSeq S) ((SeqDom.toDomSeq S).sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3900000 in
-- Pass the same projected quadratic input to the contraction and to the later cutoff estimate.
/-- The full correction and its projected quadratic source in the weighted
norm at a pair with a bound on the transposed first-order current. -/
theorem retained_landau_full_contraction_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ (S : SeqDom), S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)),
        (∀ ρ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X ρ x ∈ G.lieC) →
      ∀ α : ℝ, 0 ≤ α → 32 * (S.L : ℝ) * α ≤ 1 →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α →
        (S.L : ℝ) ^ S.mM * α₀ + α ≤ a →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      ∀ {r ρ β₀ ε B₀ Bβ B'₀ B'β c C γ γ₂ : ℝ},
        PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β →
        RetainedPropagatorInvertible hG ΩD V →
        0 ≤ r → 0 ≤ ρ → ρ ≤ (r / 2) / 8 →
        4 * Real.log S.L ≤ ((r / 2) / 8) * RM[S] →
        (∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c) →
        8 * (S.L : ℝ)^2 ≤ RM[S] → (∀ p : Bp S, VectorBlockTransports S V p C) →
        1 ≤ C → 0 ≤ B₀ → 0 ≤ Bβ → 0 ≤ B'₀ →
        0 ≤ ε → ε ≤ β₀ → ε ≤ 1 →
      ∀ (J : Form1 N (SequenceAverages.N0 S)), 0 ≤ γ → 0 ≤ γ₂ →
        (∀ i x, V i x ∈ G.complexified) → (∀ i x, J i x ∈ G.lieC) →
        (∀ (p : Bp S) i x, x ∈ block[S,p] → spacing[S,p]^3 * ‖J i x‖ ≤ γ) →
        (∀ b : LBond S, b.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD V J b‖ ≤ γ₂) →
      let d := data[S,V,J,ΩD]
      let Cπ := dirichletDeltaPi S hG d
      let C₂ := 48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * γ₂
      let G₀ := GsD S hG (fun _ => True) logM V 1 d.ΩD (aC_ne S)
      let P := piF1 hG d.ΩD
      let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
      let CP := 1 + B * (1 + B) * (4 * C * (S.L : ℝ)^2 *
        Real.exp ((2 * (Real.log S.L / RM[S]) + ρ) * (S.L + 4)))
      let q := dirichletG1ContractionCoefficient S N ρ α C B₀ Bβ B'₀ c K γ γ₂
      ∀ (base : Bp S) (A : Form1 N (SequenceAverages.N0 S)), P A = A →
        dirichletWeightedFieldNorm V ρ base (G₀ ((Cπ + dirichletDelta2pi hG ΩD V J) A)) ≤
          q * dirichletWeightedFieldNorm V ρ base A ∧
        ∀ i x, fineAveragingWeight S ρ 3 base x *
          ‖dirichletDelta2 hG ΩD V J (dirichletPcal hG d A) i x‖ ≤
          (C₂ * CP) * dirichletWeightedFieldNorm V ρ base A := by
  obtain ⟨a, K, ha, hK, hQuadratic⟩ :=
    dirichletDelta2_weighted_of_wide_regular G hGc hG hconn L hL
  refine ⟨a, K, ha, hK, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg₀ X hXc α hα hαs hReg hSmall V
    r ρ β₀ ε B₀ Bβ B'₀ B'β c C γ γ₂ hPBounds hUnit hr hρ hρr hScale hSum hRM hTrans
    hC hB₀ hBβ hB'₀ hε hε₀ hε₁ J hγ hγ₂ hV hJ hJw hJ₂ d Cπ C₂ G₀ P B CP q base
  let size := dirichletWeightedFieldNorm V ρ base
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum base)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hCP : 0 ≤ CP := by dsimp only [CP, B]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂, averagingWeightLoss]; positivity
  have hProj (A : Form1 N (SequenceAverages.N0 S)) (hPA : P A = A) (i : Fin 4)
      (x : Site (SequenceAverages.N0 S)) :
      fineAveragingWeight S ρ 1 base x * ‖dirichletPcal hG d A i x‖ ≤ CP * size A := by
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : x ∈ block[S,y] := mem_blk_bc S x
    have hLie (j : Fin 4) (z : Site (SequenceAverages.N0 S)) : A j z ∈ G.lieC := by
      rw [← hPA]
      exact QLieC.piF1_mem hG _ _ j z
    rw [fineAveragingWeight_eq_of_mem_block hx, Real.rpow_one]
    exact retained_dirichlet_Pcal_weighted_value hG hPBounds hr hρ hρr hScale hSum hTrans hC
      hB₀ hV base A J (dirichletWeightedFieldNorm_nonneg V ρ base A) hLie le_rfl y i x hx
  have hQuad := hQuadratic S hSL hR hn hWide U α₀ hα₀ hU hReg₀ X hXc α hα hReg hSmall J
    hγ₂ hρ hJ₂ base
  have hContract := retained_dirichlet_G1_correction_contraction hG hUnit J hV base
    hC₂ hCP
    (retained_dirichlet_first_order_contraction hG hPBounds hUnit hr hρ hρr hScale hSum hRM
      hTrans hC hB₀ hBβ hB'₀ hε hε₀ hε₁ hWide hU X hα hαs hReg rfl J hγ hV hJ base hJw)
    hProj hQuad
    (fun A M hM hLie hA => retained_dirichlet_G_PcalT_weighted hG hPBounds hr hρ hρr hScale hSum
      hRM hTrans hC hB₀ hBβ hB'₀ hε hε₀ hε₁ hWide hU X hα hαs hReg rfl base A J hM hLie hA)
  intro A hA
  refine ⟨hContract A hA, fun i x => ?_⟩
  have h := hQuad (dirichletPcal hG d A) (CP * size A)
    (mul_nonneg hCP (dirichletWeightedFieldNorm_nonneg V ρ base A)) (hProj A hA) i x
  exact h.trans_eq (by ring)

end

end CoreLean.WalkLocal
