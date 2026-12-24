module

public import CoreLean.RetainedCriticalSupportedOperatorAlgebra
public import CoreLean.RetainedCriticalSupportedConfigurations
public import CoreLean.RetainedCriticalSlicePotentialReal

@[expose] public section

/-! The first supported minimum from the actual real reference algebra. -/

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
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A

/-- The two retained lifts satisfy the physical gauge equation on the support. -/
theorem retained_critical_supported_reference_gauge (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (hAlg : RetainedCriticalSupportedOperatorAlgebra hG ΩD U) :
    let W := S.ef ⁻¹' ΩD
    let P := piF1 hG W
    let J := current (aC S) hG U
    let K := retainedFunctionalGauge hG ΩD U
    let H := retainedLinearisingHpi hG ΩD U J
    let H₁ := dirichletH1 hG ΩD U J ∘ₗ retainedLayerExtendL ΩD
    K ∘ₗ H = 0 ∧ (∀ b : Rows[ΩD], P (H₁ b) = H₁ b ∧ K (H₁ b) = 0) := by
  intro W P J K H H₁
  have hL := hAlg.currentClauses rfl
  have hπ (b : Rows[ΩD]) : K (H b) = 0 := by
    have hAt := LinearMap.congr_fun hL.2.2.1.2.2.2 (retainedLayerExtendL ΩD b)
    have hP : P (H b) = H b := retainedDivergence_Hpi_supported hG ΩD U J b
    rw [LinearMap.comp_apply, LinearMap.zero_apply, retainedLandauDs, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply] at hAt
    have hP' : piF1 hG (S.ef ⁻¹' ΩD) (dirichletHpi hG ΩD U (current (aC S) hG U) (retainedLayerExtendL ΩD b)) =
        dirichletHpi hG ΩD U (current (aC S) hG U) (retainedLayerExtendL ΩD b) := hP
    rw [hP', retainedFluctuation_RsD_piF0] at hAt
    exact hAt
  refine ⟨LinearMap.ext hπ,?_⟩
  intro b
  have hP : P (H₁ b) = H₁ b := P_cinv (T := dirichletG1Operator hG ΩD U J) (piF1_idem hG W) _
  have hAt := LinearMap.congr_fun hL.2.2.2.1.2.2.2 (retainedLayerExtendL ΩD b)
  refine ⟨hP,?_⟩
  change (RsD S hG (fun _ => True) logM U 1 W) (piF0 hG W (Ds1L (aC S) U (P (H₁ b)))) = 0 at hAt
  rw [hP,retainedFluctuation_RsD_piF0] at hAt
  exact hAt

/-- The supported first slice uses the actual real Landau identities and
the actual nonlinear potential at the continued field. -/
theorem retained_critical_supported_reference_slice_minimum (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set Torus) (U : Cfg) (D : Forms → Rows[ΩD]) (F₁ : Lie[hG] → Forms)
    (b : Rows[ΩD]) (hb : ∀ c, b c ∈ G.lie)
    (hU : LatticeKappa.IsGField G U) (hAlg : RetainedCriticalSupportedOperatorAlgebra hG ΩD U)
    {r a₄ : ℝ} (ha₄ : 0 < a₄) (hr : 2*a₄ < r)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hRM : 2*S.L ≤ S.R*S.L^S.mM) :
    let W := S.ef ⁻¹' ΩD
    let P := piF1 hG W
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let B := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
    let X := F₁ (retainedLieProjection hG B)+B
    let f (A : Lie[hG]) := retainedPotentialPi hG ΩD U J D A.val
    let E (A : Forms) := (action (AverageHolo.moveC U (aC S • (A-H (D A))))).re
    RetainedFunctionalAtBackground hG ΩD U J r D → RetainedPotentialProperties hG r f →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → v[A] < r → ∀ c, D A c ∈ G.lie) →
    (∀ A : Forms, P A = A → ∀ c : retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie) →
    n[U,B] ≤ a₄ →
    (∀ A : Lie[hG], n[U,A.val] ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D A) (F₁ A)) →
    X ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b ∧
      ∀ A ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b, A ≠ X → E X < E A := by
  intro W P J H B X f E hFunc hPot hD hQ hQreal hBn hFixed
  let F := dirichletG1 hG ΩD U J
  let Fπ := dirichletGpi S hG (retainedFunctionalData ΩD U J)
  have hF (A : Forms) : P (F A) = F A := P_cinv (T := dirichletG1Operator hG ΩD U J) (piF1_idem hG W) A
  have hFpos (A : Forms) (hA : P A = A) (hAr : ∀ i x, A i x ∈ G.lie) (hne : A ≠ 0) :
      0 < (⟪F A,A⟫).re := by
    have hM : F ∈ ({Fπ,F} : Set (Module.End ℂ Forms)) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact ((hAlg.currentClauses rfl).2.2.2.2 hU).2.1 F hM A hA hAr hne
  have hJ (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : J μ x ∈ G.lie := by
    have h := supportCurrent_mem_lie hG Set.univ U hU μ x
    rwa [supportCurrent_univ S hG U] at h
  have hScalar (A : Forms) (hAr : ∀ μ x, A μ x ∈ G.lie) (hAv : v[A] < r) :
      (retainedPotentialPi hG ΩD U J D A).im = 0 :=
    retainedCritical_potential_pi_real_on_domain hG ΩD U hU D A hAr hAlg.liftPiReal
      (hD A hAr hAv) (hAlg.quadraticReal A hAr) hAlg.deltaPiReal
  have hGrad (A : Lie[hG]) (hAr : ∀ μ x, A.val μ x ∈ G.lie) (hAv : v[A.val] < r) :
      ∀ μ x, retainedPotentialGradient hG f A μ x ∈ G.lie :=
    retainedCritical_potential_pi_gradient_real_on_domain hG ΩD U D A hAr hAv hScalar (hPot.1 A hAv)
  have hQB : retainedLinearisingAverage ΩD U B = b := by
    funext c
    change Qseq S (fun _ => True) logM U (dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)) c.val = b c
    rw [retainedLayerExtendL_eq]
    exact retained_landau_layer_rightInverse hG ΩD U F hAlg.layer hF hQ b
      (fun c => G.lie_subset_lieC (hb c)) c
  have hB := (retained_critical_supported_reference_gauge hG ΩD U hAlg).2 b
  have hBP : P B = B := by simpa only [LinearMap.comp_apply] using hB.1
  have hBK : retainedFunctionalGauge hG ΩD U B = 0 := by simpa only [LinearMap.comp_apply] using hB.2
  have hQr (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) (c : retainedLayerBonds S ΩD) :
      retainedLinearisingAverage ΩD U A c ∈ G.lieC :=
    G.lie_subset_lieC (hQreal A hA c.val)
  with_reducible
    exact retained_critical_supported_slice_minimum hG hGc ΩD U D F₁ b ha₄ hr hRM hWide hAlg.units
      hAlg.fine hAlg.layer hAlg.cov hAlg.fixes hAlg.rangeReal hAlg.precisionReal hFpos
      hFunc hPot hJ hGrad hQr
      hBP (hAlg.liftOneReal b hb) hQB hBK hBn hFixed

end

end CoreLean.RetainedVariational
