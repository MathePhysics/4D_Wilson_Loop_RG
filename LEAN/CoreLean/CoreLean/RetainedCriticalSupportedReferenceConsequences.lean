module

public import CoreLean.RetainedCriticalSupportedSliceReference

@[expose] public section

/-! The converse and zero critical solutions at the actual supported reference. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete ConcretePairing
  RetainedGauge BlockFormDirichlet WalkLocal SFBounds Set CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun V : Matˣ => LogM (V : Mat))
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A

/-- A small real supported critical field is the precise second fixed
reconstruction at its retained nonlinear data. -/
theorem retained_critical_supported_reference_converse (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (hAlg : RetainedCriticalSupportedOperatorAlgebra hG ΩD U)
    (D : Forms → Rows[ΩD]) (F₀ : Lie[hG] → Forms)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD))
    (hRM : 4*S.L ≤ S.R*S.L^S.mM)
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {Bd θ c₄ κ κ' C₅ ρ a a₄ B_H q ε : ℝ}
    (hC₅ : 0 ≤ C₅) (hBH : 0 ≤ B_H) (hq : 0 ≤ q) (ha : 0 ≤ a) :
    let W := S.ef ⁻¹' ΩD
    let P := piF1 hG W
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
    let K := retainedFunctionalGauge hG ΩD U
    let r := retainedLinearisingRadius S.L c₄ κ κ' Bd
    let σ := 2*a+C₅*(2*a)^2
    let Ψ (A : Forms) := restrictSupport S W (AverageHolo.moveC U (aC S • A))
    a ≤ r/4 → (2+2*q*B_H)*a ≤ a₄ → 2*a < ρ → ρ ≤ r → 3*ρ ≤ ε →
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D →
    RetainedLinearisingPairAt ΩD U H Bd θ c₄ κ κ' D →
    RetainedFunctionalAtBackground hG ΩD U J r D →
    RetainedPotentialProperties hG r (fun A : Lie[hG] => retainedPotential hG ΩD U J D A.val) →
    (∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] < r → ∀ c, D A c ∈ G.lie) →
    (∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → v[A] ≤ a → ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie) →
    (∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie) →
    (∀ A : Forms, P A = A → ∀ c : retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC) →
    (∀ A : Forms, retainedLinearisingLayerNorm ΩD (fun _ => 1) (retainedLinearisingAverage ΩD U A) ≤ q*v[A]) →
    (∀ b : Rows[ΩD], (∀ c, b c ∈ G.lieC) → n[U,H₀ b] ≤ B_H*retainedLinearisingLayerNorm ΩD (fun _ => 1) b) →
    (∀ A : Lie[hG], n[U,A.val] ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A)) →
    SupportedConstraintChart hG S W (restrictSupport S W U) ε →
    (∀ A : Forms, n[U,A] ≤ σ → IsSupportedRealForm S G W A →
      SupportedCriticalField S hG W (Ψ A) →
      StationaryInSupportedDataFibre S G W
        (restrictSupport S W (constraintChartMove S (supportedConfigValue S W (restrictSupport S W U)) A))) →
    ∀ A : Forms, P A = A → (∀ μ x, A μ x ∈ G.lie) → K A = 0 → n[U,A] ≤ a →
      SupportedCriticalField S hG W (Ψ A) →
      A = retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀ (retainedLinearisingConstraint ΩD U A) := by
  intro W P J H H₀ K r σ Ψ har ha₄ haρ hρ hε hLin hPair hFunc hPot hD hC hQR hQC hQnorm hLift hFixed hChart hStat
  have hRM₂ : 2*S.L ≤ S.R*S.L^S.mM := by omega
  have hKH := (retained_critical_supported_reference_gauge hG ΩD U hAlg).1
  have hDρ (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lie) (hv : v[A] < ρ) :
      ∀ c, D A c ∈ G.lie := hD A hA (hv.trans_le hρ)
  have hAtPot (A : Lie[hG]) (hA : v[A.val] < ρ) :
      AnalyticAt ℂ (fun X : Lie[hG] => retainedPotential hG ΩD U J D X.val) A :=
    hPot.1 A (hA.trans_le hρ)
  have hVar := retained_critical_supported_kernel_equation_of_stationarity S hG ΩD U hU hRM hn D
    (b := 2*a) hC₅ hCollar hWide hLin hPair hAlg.liftPiReal hDρ hChart hFunc hAtPot haρ hρ hε hStat
  have hUnit₀ := hAlg.units.2.2
  have hLayerc : IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (cinv P (dirichletGcOperator hG ΩD U J)))) := hAlg.layerSecond
  with_reducible
    exact retained_critical_supported_converse_of_variation S hG ΩD U hWide hRM₂ hBH hq har ha₄ D F₀
      hLin hAlg.liftPiReal hKH (fun A _ => hC A) hQR hQC hQnorm hLift hFixed
      hUnit₀ hAlg.layerZero hAlg.fineSecond hLayerc hVar

/-- The actual zero-data reconstruction vanishes at a supported critical reference. -/
theorem retained_critical_supported_reference_zero (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (hAlg : RetainedCriticalSupportedOperatorAlgebra hG ΩD U) (D : Forms → Rows[ΩD]) (F₀ : Lie[hG] → Forms)
    (hWide : S.IsWide ΩD) (hCollar : SupportCollar S (S.ef ⁻¹' ΩD)) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    {r θ C₅ a₄ : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a₄) :
    let W := S.ef ⁻¹' ΩD
    let J := current (aC S) hG U
    let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D →
    RetainedPotentialProperties hG r (fun A : Lie[hG] => retainedPotential hG ΩD U J D A.val) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie) →
    (∀ A : Forms, piF1 hG W A = A → ∀ c : retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC) →
    (∀ A : Lie[hG], n[U,A.val] ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A)) →
    SupportedCriticalField S hG W (restrictSupport S W U) →
    retainedFluctuationCovariance hG ΩD U J J = 0 ∧ retainedSecondProjectedGreen hG ΩD U J J = 0 ∧
      retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀ 0 = 0 := by
  intro W J H₀ hLin hPot hQR hQC hFixed hCrit
  have hv : v[(0 : Forms)] = 0 := by rw [←retainedLinearisingFineScale_norm,map_zero,norm_zero]
  have hN := hLin.1 0 (fun _ _ => (G.lieCSubmodule hG).zero_mem) (hv.trans_le hr)
  have hD : D 0 = 0 := by
    have hBound := hN.2.2.2.2.2.1
    rw [hv,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,←retainedLinearisingLayerScale_norm] at hBound
    exact (retainedLinearisingLayerScale ΩD).injective
      ((norm_le_zero_iff.mp hBound).trans ((retainedLinearisingLayerScale ΩD).map_zero).symm)
  have hN₀ : retainedPotentialGradient hG (fun A : Lie[hG] => retainedPotential hG ΩD U J D A.val) 0 = 0 :=
    hPot.2.2.2.1
  with_reducible
    exact retained_critical_zero_supported hG ΩD U hWide hCollar hRM hAlg.units hQR hQC ha D F₀
      hAlg.fineSecond hAlg.layerSecond hAlg.fine hAlg.layer hAlg.covQ hFixed hD hN₀ hCrit

end

end CoreLean.RetainedVariational
