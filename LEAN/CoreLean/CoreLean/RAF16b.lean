module

public import CoreLean.RAF16a
public import CoreLean.RetainedFluctuationPropagatorReal

@[expose] public section

/-! # `prop:action-fluctuation`, RAF16b: `⟨𝒜₁, Γ𝔄⟩ = 0`

Proof of `prop:action-fluctuation`, *the functional*: "`Γ = G₁^{-1} − DRD^* − Q^*𝖺Q`, so that `Γ𝔄` lies in the range of
`Q^*`, and `⟨𝒜₁, Γ𝔄⟩` is the pairing of `Q𝒜₁ = 0` with a function on the bonds of the layers". In the library
`Γ = T₁ − D0L∘R∘Ds1L − Q^*Q` with `T₁ = dirichletG1Operator` (`Δ_𝖺 = DeltaAD`), `𝔄 = H₁ν = F₁(Q^*Lν)`, and `𝒜₁ = 𝔊X`
(RAF15). For `𝔊X = F₁W`: `⟨F₁W, T₁F₁Y⟩ = ⟨W, F₁T₁F₁Y⟩ = ⟨W, F₁Y⟩ = ⟨𝔊X, Y⟩` (`dirichletG1_symm`, `cinv_T_cinv`), and
`⟨𝔊X, Q^*μ⟩ = 0` (RAF16a); `RDs1L H₁ν = 0` (the Landau gauge identities); so `⟨𝔊X, ΓH₁ν⟩ = 0`.
* `covariance_eq_F1`, `F1_T_F1`, `covariance_pair_T1`, `RDs_H1_zero`, `Gamma_eq`, `covariance_pair_Gamma_H1`, `fixedOne_pair_Gamma_lift`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge RetainedVariational SFBounds ConcretePairing CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
variable {Ω : Set (Tor (ellT S.L S.mT))}
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- `𝔊X = F₁W`. -/
theorem covariance_eq_F1 (hG : G.LieInput) (U : Cfg) (J X : Forms) :
    retainedFluctuationCovariance hG Ω U J X = dirichletG1 hG Ω U J
      (X - retainedFluctuationD hG Ω U (RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω)
          (retainedFluctuationDs hG Ω U (dirichletG1 hG Ω U J X))) -
        QseqStar S (fun _ => True) logM U (retainedLayerInverseL hG Ω U (dirichletG1 hG Ω U J)
          (retainedFluctuationQ hG Ω U (dirichletG1 hG Ω U J X)))) := by
  unfold retainedFluctuationCovariance dirichletH1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]

/-- `F₁T₁F₁ = F₁`. -/
theorem F1_T_F1 (hG : G.LieInput) (U : Cfg) (J Y : Forms)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J))) :
    dirichletG1 hG Ω U J (dirichletG1Operator hG Ω U J (dirichletG1 hG Ω U J Y)) = dirichletG1 hG Ω U J Y := by
  unfold dirichletG1
  exact cinv_T_cinv (piF1_idem hG (S.ef ⁻¹' Ω)) hFine Y

/-- `⟨𝔊X, T₁F₁Y⟩ = ⟨𝔊X, Y⟩`. -/
theorem covariance_pair_T1 (hG : G.LieInput) {U : Cfg} {J : Forms}
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J))) (X Y : Forms) :
    pairForm1 (aC S) (retainedFluctuationCovariance hG Ω U J X)
      (dirichletG1Operator hG Ω U J (dirichletG1 hG Ω U J Y)) =
    pairForm1 (aC S) (retainedFluctuationCovariance hG Ω U J X) Y := by
  rw [covariance_eq_F1, dirichletG1_symm hG hUnits J _ _ hFine, F1_T_F1 hG U J _ hFine,
    ← dirichletG1_symm hG hUnits J _ _ hFine, ← covariance_eq_F1]

/-- **`RD^*H₁ = 0`** (the Landau gauge identities). -/
theorem RDs_H1_zero (hG : G.LieInput) {U : Cfg} {J : Forms} (hJ : J = current (aC S) hG U)
    (hCurrent : RetainedLandauCurrentClauses hG Ω U J) (ν : LBond S → Mat) :
    RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω) (Ds1L (aC S) U (dirichletH1 hG Ω U J ν)) = 0 := by
  have hI := ((hCurrent hJ).2.2.2.1).2.2.2
  have h := LinearMap.congr_fun hI ν
  have hPH : piF1 hG (S.ef ⁻¹' Ω) (dirichletH1 hG Ω U J ν) = dirichletH1 hG Ω U J ν :=
    P_cinv (piF1_idem hG (S.ef ⁻¹' Ω)) _
  have h' : RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω)
      (piF0 hG (S.ef ⁻¹' Ω) (Ds1L (aC S) U (piF1 hG (S.ef ⁻¹' Ω) (dirichletH1 hG Ω U J ν)))) = 0 := h
  rw [hPH, retainedFluctuation_RsD_piF0] at h'
  exact h'

/-- `Γ = T₁ − D0L∘R∘Ds1L − Q^*Q`. -/
theorem Gamma_eq (hG : G.LieInput) (U : Cfg) (J Y : Forms) :
    (hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U J) -
      dirichletDelta2pi hG Ω U J) Y =
    dirichletG1Operator hG Ω U J Y -
      D0L (aC S) U (RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω) (Ds1L (aC S) U Y)) -
      SequenceAverages.constraintOp S (fun _ => True) logM U ((1 : ℝ) : ℂ) Y := by
  unfold dirichletG1Operator DeltaAD
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]
  abel

/-- **`⟨𝔊X, ΓH₁ν⟩ = 0`.** -/
theorem covariance_pair_Gamma_H1 (hG : G.LieInput) {U : Cfg}
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U (current (aC S) hG U))))
    (hCurrent : RetainedLandauCurrentClauses hG Ω U (current (aC S) hG U))
    (hWide : WideDom S (S.ef ⁻¹' Ω)) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hCQ : retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U (current (aC S) hG U) = 0)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC) (X : Forms) (ν : LBond S → Mat) :
    pairForm1 (aC S) (retainedFluctuationCovariance hG Ω U (current (aC S) hG U) X)
      ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
        dirichletDelta2pi hG Ω U (current (aC S) hG U)) (dirichletH1 hG Ω U (current (aC S) hG U) ν)) = 0 := by
  set J := current (aC S) hG U with hJdef
  set F := dirichletG1 hG Ω U J with hFdef
  set T := dirichletG1Operator hG Ω U J with hTdef
  set Y := QseqStar S (fun _ => True) logM U (retainedLayerInverseL hG Ω U F ν) with hYdef
  have hH : dirichletH1 hG Ω U J ν = F Y := rfl
  rw [Gamma_eq, hH]
  simp only [map_sub]
  -- (a) the term of `T₁`
  have ha : pairForm1 (aC S) (retainedFluctuationCovariance hG Ω U J X) (T (F Y)) = 0 := by
    rw [covariance_pair_T1 hG hUnits hFine X Y]
    exact covariance_pair_Qstar hG hWide hRM hCQ hQc X _
  -- (b) the term of `DRD^*`
  have hb : RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω) (Ds1L (aC S) U (F Y)) = 0 := by
    rw [← hH]
    exact RDs_H1_zero hG rfl hCurrent ν
  -- (c) the term of `Q^*Q`
  have hc : pairForm1 (aC S) (retainedFluctuationCovariance hG Ω U J X)
      (SequenceAverages.constraintOp S (fun _ => True) logM U ((1 : ℝ) : ℂ) (F Y)) = 0 := by
    unfold SequenceAverages.constraintOp
    simp only [LinearMap.comp_apply]
    exact covariance_pair_Qstar hG hWide hRM hCQ hQc X _
  rw [ha, hb, map_zero, map_zero, hc]
  simp

/-- **`⟨𝒜₁, Γ𝔄⟩ = 0`**, for `𝒜₁ = 𝒜₁(A)` the first fixed point and `𝔄 = H₁b`. -/
theorem fixedOne_pair_Gamma_lift (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U (current (aC S) hG U))))
    (hCurrent : RetainedLandauCurrentClauses hG Ω U (current (aC S) hG U))
    (hWide : WideDom S (S.ef ⁻¹' Ω)) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hCQ : retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U (current (aC S) hG U) = 0)
    (hQc : ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC)
    (A : Lie[hG]) (hA : landauFieldNorm U (fun _ => 1) A.val ≤ a₄) (b : retainedLayerBonds S Ω → Mat) :
    pairForm1 (aC S) (d.F₁ A)
      ((hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData Ω U (current (aC S) hG U)) -
        dirichletDelta2pi hG Ω U (current (aC S) hG U)) (retainedCriticalLiftOne hG U b)) = 0 := by
  have hfix := (d.fixed A hA).2
  have e := hfix.2.2.2.2.2
  rw [← e]
  unfold retainedDivergenceFixedMapOne
  have hL : retainedCriticalLiftOne hG U b =
      dirichletH1 hG Ω U (current (aC S) hG U) (retainedLayerExtendL Ω b) := rfl
  rw [hL]
  simp only [LinearMap.map_sub₂, LinearMap.map_neg₂]
  rw [covariance_pair_Gamma_H1 hG hUnits hFine hCurrent hWide hRM hCQ hQc,
    covariance_pair_Gamma_H1 hG hUnits hFine hCurrent hWide hRM hCQ hQc, neg_zero, sub_zero]

end

end CoreLean.WalkLocal
