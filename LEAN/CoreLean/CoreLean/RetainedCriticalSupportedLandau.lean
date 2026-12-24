module

public import CoreLean.RetainedCriticalSupportedMinimum
public import CoreLean.RetainedPlaquetteFieldsLandau
public import CoreLean.RetainedNestedDirichlet

@[expose] public section

/-! Application of the supported Landau theorem to critical-slice comparison. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete RetainedGauge
  BlockFormDirichlet WalkLocal SFBounds Set LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The regional Landau bounds on the supported bonds control the full first-order norm. -/
theorem retained_supported_field_norm_of_regional (ΩD : Set Torus) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (U : Cfg) (hU : LatticeKappa.IsGField G U) (Y : Forms) {C : ℝ} (hC : 0 ≤ C)
    (hSupport : ∀ μ x, x ∉ bondsOf (S.ef ⁻¹' ΩD) μ → Y μ x = 0)
    (hReg : ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → x ∈ bondsOf (S.ef ⁻¹' ΩD) μ →
      sp S.L S.k j * ‖Y μ x‖ ≤ C ∧
        ∀ ν, (sp S.L S.k j)^2 * ‖Dfw (aC S) U ν (Y μ) x‖ ≤ C) :
    landauFieldNorm U (fun _ => 1) Y ≤ C := by
  have hsp (x : Fine) : vectorBlockSpacing S x = sp S.L S.k (S.toDomSeq.sc x) := by
    simp only [vectorBlockSpacing,sp,a0,mul_comm]
  have hVal (μ : Fin 4) (x : Fine) : vectorBlockSpacing S x * ‖Y μ x‖ ≤ C := by
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
    · rw [hsp]
      exact (hReg (S.toDomSeq.sc x) (S.toDomSeq.sc_le x) μ x (S.ef_mem_sc x) hx).1
    · rw [hSupport μ x hx,norm_zero,mul_zero]
      exact hC
  have hInv : ‖(aC S)⁻¹‖ = (a0 S)⁻¹ := by
    rw [norm_inv,aC,Complex.norm_real,Real.norm_of_nonneg (a0_pos S).le]
  have hD (μ ν : Fin 4) (x : Fine) : vectorBlockSpacing S x^2 * ‖Dfw (aC S) U ν (Y μ) x‖ ≤ C := by
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
    · rw [hsp]
      exact (hReg (S.toDomSeq.sc x) (S.toDomSeq.sc_le x) μ x (S.ef_mem_sc x) hx).2 ν
    have hOff := retained_nested_outside_scale_zero ΩD hWide μ x hx
    have hNo : x ∉ S.toDomSeq.Ω 1 := fun h => hOff (Or.inl h)
    have hsc : S.toDomSeq.sc x = 0 := by
      have h := (S.toDomSeq.mem_iff x 1).not.mp hNo
      omega
    have ha : sp S.L S.k 0 = a0 S := by simp only [sp,a0,pow_zero,one_mul]
    have hs : vectorBlockSpacing S x = a0 S := by rw [hsp,hsc,ha]
    rw [Dfw,hSupport μ x hx,sub_zero,norm_smul,hInv,G.opNorm_Ad (hU ν x),hs]
    have hCoef : (a0 S)^2 * (a0 S)⁻¹ = a0 S := by
      rw [pow_two,mul_assoc,mul_inv_cancel₀ (a0_pos S).ne',mul_one]
    rw [← mul_assoc,hCoef]
    have hy : a0 S ≤ vectorBlockSpacing S (x+unit _ ν) := by
      rw [hsp,← ha]
      exact S.sp_mono (Nat.zero_le (S.toDomSeq.sc (x+unit _ ν)))
    exact (mul_le_mul_of_nonneg_right hy (norm_nonneg _)).trans (hVal μ (x+unit _ ν))
  refine max_le ?_ ?_
  · apply landauValueNorm_le
    intro μ x
    simpa only [landauSiteWeight,one_mul,neg_neg,Real.rpow_one] using hVal μ x
  · apply landauValueNorm_le
    intro p x
    simpa only [landauSiteWeight,one_mul,neg_neg,Real.rpow_ofNat] using hD p.2 p.1 x

/-- The representative given by the supported Landau theorem has the
actual nonlinear retained data and the action of the input field. -/
theorem retained_critical_supported_landau_representative_with_gauge (hG : G.LieInput) (ΩD : Set Torus)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (U V : Cfg) (hU : LatticeKappa.IsGField G U)
    {ε B₂ : ℝ} (hSize : 0 ≤ B₂*ε) (hLandau : RetainedPlaquetteLandauSupportedAt hG ΩD U V ε B₂) :
    let W := S.ef ⁻¹' ΩD
    ∃ (Y : Forms) (u : Fine → Matˣ), piF1 hG W Y = Y ∧ (∀ μ x, Y μ x ∈ G.lie) ∧
      retainedFunctionalGauge hG ΩD U Y = 0 ∧
      landauFieldNorm U (fun _ => 1) Y ≤ B₂*ε ∧
      (∀ c : retainedLayerBonds S ΩD, retainedLinearisingConstraint ΩD U Y c =
        constraintField S .mean (layerData S V) (layerData S U) c.val) ∧
      supportAction S W (restrictSupport S W V) =
        supportAction S W (restrictSupport S W (AverageHolo.moveC U (aC S • Y))) ∧
      (∀ x, u x ∈ G.carrier) ∧ RetainedGauge.Admissible S .mean U u ∧
      restrictSupport S W (V.gauge (fun x => (u x)⁻¹)) =
        restrictSupport S W (AverageHolo.moveC U (aC S • Y)) := by
  intro W
  obtain ⟨u,Y,hu,_,hAdm,hYr,hYs,hMove,hGauge,hReg,hData⟩ := hLandau
  have hP : piF1 hG W Y = Y := by
    funext μ x
    change (bondsOf W μ).indicator (fun y => piProj hG (Y μ y)) x = Y μ x
    by_cases hx : x ∈ bondsOf W μ
    · rw [Set.indicator_of_mem hx,proj_of_mem hG (G.lie_subset_lieC (hYr μ x))]
    · rw [Set.indicator_of_notMem hx,hYs μ x hx]
  have hAct : restrictSupport S W (V.gauge (fun x => (u x)⁻¹)) =
      restrictSupport S W (AverageHolo.moveC U (aC S • Y)) := by
    funext b
    exact hMove b.val.1 b.val.2 b.property
  have hY : landauFieldNorm U (fun _ => 1) Y ≤ B₂*ε :=
    retained_supported_field_norm_of_regional ΩD hWide U hU Y hSize hYs
      (fun j hj μ x hx hw => ⟨(hReg j hj μ x hx hw).1,(hReg j hj μ x hx hw).2.1⟩)
  refine ⟨Y,u,hP,hYr,hGauge,hY,hData,?_,hu,hAdm,hAct⟩
  · rw [← hAct,supportAction_gauge]

theorem retained_critical_supported_landau_representative (hG : G.LieInput) (ΩD : Set Torus)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (U V : Cfg) (hU : LatticeKappa.IsGField G U)
    {ε B₂ : ℝ} (hSize : 0 ≤ B₂*ε) (hLandau : RetainedPlaquetteLandauSupportedAt hG ΩD U V ε B₂) :
    let W := S.ef ⁻¹' ΩD
    ∃ Y : Forms, piF1 hG W Y = Y ∧ (∀ μ x, Y μ x ∈ G.lie) ∧
      retainedFunctionalGauge hG ΩD U Y = 0 ∧
      landauFieldNorm U (fun _ => 1) Y ≤ B₂*ε ∧
      (∀ c : retainedLayerBonds S ΩD, retainedLinearisingConstraint ΩD U Y c =
        constraintField S .mean (layerData S V) (layerData S U) c.val) ∧
      supportAction S W (restrictSupport S W V) =
        supportAction S W (restrictSupport S W (AverageHolo.moveC U (aC S • Y))) := by
  obtain ⟨Y, _, hP, hYr, hGauge, hY, hData, hAct, _, _, _⟩ :=
    retained_critical_supported_landau_representative_with_gauge hG ΩD hWide U V hU hSize hLandau
  exact ⟨Y, hP, hYr, hGauge, hY, hData, hAct⟩

end

end CoreLean.RetainedVariational
