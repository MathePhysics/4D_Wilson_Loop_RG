module

public import CoreLean.RetainedCriticalMovedCurve
public import CoreLean.RetainedFunctional

@[expose] public section

/-! The physical critical converse obtained from the actual
linearisation, the real constraint chart, and the second inverse. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete
  RetainedGauge RetainedVariational BlockFormDirichlet CompressedInverse SequenceSymmetry SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "P[" hG "]" => piF1 hG (S.ef ⁻¹' Ω)
local notation "𝑣[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "𝑛[" U ", " A "]" => landauFieldNorm U (fun _ => 1) A
local notation "⟪" A ", " B "⟫" => pairForm1 (aC S) A B
set_option quotPrecheck false in
local notation "Δₐ[" hG ", " U "]" =>
  DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω) (aC_ne S)

/-- Recovery of the second physical solution from a small real critical
configuration satisfying the Landau constraint. -/
theorem retained_critical_converse_at (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ a ρ t q : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hCharts : RetainedCriticalChartsAt S G U t) (hBH : 0 ≤ B_H) (hq : 0 ≤ q)
    (ha : 0 ≤ a)
    (hTwo : 2 * a < ρ) (hChartSize : 3 * ρ ≤ t)
    (ha₃ : a ≤ retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B / 4)
    (hρ : ρ ≤ retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
    (ha₄ : (2 + 2 * q * B_H) * a ≤ a₄)
    (hH : ∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x,
      retainedLinearisingHpi hG Ω U (current (aC S) hG U) ν i x ∈ G.lie)
    (hKH : retainedFunctionalGauge hG Ω U ∘ₗ retainedLinearisingHpi hG Ω U (current (aC S) hG U) = 0)
    (hQreal : ∀ B : Forms, (∀ i x, B i x ∈ G.lie) → ∀ c, Q[U] B c ∈ G.lie)
    (hQ : ∀ B : Forms, P[hG] B = B → ∀ c : retainedLayerBonds S Ω, Q[U] B c.val ∈ G.lieC)
    (hQbound : ∀ B : Forms,
      retainedLinearisingLayerNorm Ω (fun _ => 1) (retainedLinearisingAverage Ω U B) ≤ q * 𝑣[B])
    (hRealT : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑣[A] < ρ →
      ∀ i x, retainedCriticalTransform d A i x ∈ G.lie) :
    let J := current (aC S) hG U
    let r := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let F := cinv P[hG] Δₐ[hG, U]
    let T := dirichletGcOperator hG Ω U J
    let C₅ := (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * S.L / d.c₄)
    0 ≤ C₅ → RetainedPropagatorInvertible hG Ω U →
    RetainedLandauCurrentClauses hG Ω U J →
    RetainedPotentialProperties hG r (fun X : Lie[hG] => retainedPotential hG Ω U J d.D X.val) →
    IsUnit (ckern P[hG] Δₐ[hG, U]) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U F (ΩD := Ω))) →
    IsUnit (ckern P[hG] T) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (cinv P[hG] T) (ΩD := Ω))) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑛[U, A] ≤ 2 * a + C₅ * (2 * a)^2 →
      𝑣[A] < t → CriticalField S hG (AverageHolo.moveC U (aC S • A)) →
      StationaryInDataFibre S G (constraintChartMove S U A)) →
    ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → retainedFunctionalGauge hG Ω U A = 0 →
      𝑛[U, A] ≤ a → CriticalField S hG (AverageHolo.moveC U (aC S • A)) →
      A = retainedCriticalSolution d (retainedLinearisingConstraint Ω U A) := by
  intro J r F T C₅ hC₅ hInv hCurrent hPot hUF hLF hUT hLT hStation
  have hMove := retained_critical_moved_zero U
  have hBase : RetainedLinearisingAt hG Ω U 0 J r d.θ C₅ d.D := d.base_linearising
  have hFit : RetainedFunctionalAtBackground hG Ω U J r d.D := by
    have hXInv : RetainedPropagatorInvertible hG Ω (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms))) := by
      rwa [hMove]
    have hXCurrent : RetainedLandauCurrentClauses hG Ω
        (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms))) J := by rwa [hMove]
    have h := retained_functional hG Ω U 0 J r d.θ C₅ d.D hBase hXInv hXCurrent
    unfold RetainedFunctionalAt at h
    rwa [hMove] at h
  have hTConstraint (B : Forms) (hB : ∀ i x, B i x ∈ G.lie) (hBv : 𝑣[B] < ρ) :
      relativeAverage S U (retainedCriticalTransform d B) = Q[U] B := by
    have h := hBase.2.2.1
    dsimp only at h
    rw [hMove] at h
    have hb := (h B (fun i x => G.lie_subset_lieC (hB i x)) (hBv.le.trans hρ)).1
    funext c
    let z := retainedCriticalTorusRow c
    have he := congrFun hb z
    change retainedLinearisingConstraint Ω U (retainedCriticalTransform d B) z = Q[U] B c at he
    rwa [retained_critical_torus_constraint] at he
  have hTsize (B : Forms) (hBv : 𝑣[B] < ρ) :
      𝑣[retainedCriticalTransform d B] < t :=
    ((d.linearising.transform_bound B (hBv.le.trans hρ)).2.trans_lt
      (mul_lt_mul_of_pos_left hBv (by norm_num))).trans_le hChartSize
  have hTchart (B : Forms) (hB : ∀ i x, B i x ∈ G.lie) (hBv : 𝑣[B] < ρ) :
      let Z := retainedCriticalTransform d B
      LatticeKappa.IsGField G (constraintChartMove S U Z) ∧
      (∀ i x, AnalyticAt ℂ (fun A => (constraintChartMove S U A i x : Mat)) Z) ∧
      ∀ D : Forms, (∀ i x, D i x ∈ G.lie) → 𝑣[D] < ρ →
        relativeAverage S U Z = relativeAverage S U (retainedCriticalTransform d D) →
        layerData S (constraintChartMove S U Z) =
          layerData S (constraintChartMove S U (retainedCriticalTransform d D)) := by
    intro Z
    have hc := hCharts.realAnalytic Z (hRealT B hB hBv) (hTsize B hBv)
    refine ⟨hc.1, hc.2, fun D _ hDv hEq => ?_⟩
    exact (hCharts.same_data_iff Z (retainedCriticalTransform d D) (hTsize B hBv) (hTsize D hDv)).mpr hEq
  have ha_t : a < t := by linarith only [ha, hTwo, hChartSize]
  apply retained_critical_converse_of_variation hG U d hBH hq ha₃ ha₄ hH
    (fun B hB hBv => hCharts.remainder_real B hB (hBv.trans_lt ha_t)) hKH
    hQreal hQ (fun B _ _ => hQbound B) hUF hLF hUT hLT
  intro B hB hBv hBn hCrit D hD hDQ
  let Bₗ : Lie[hG] := ⟨B, fun i x => G.lie_subset_lieC (hB i x)⟩
  let Dₗ : Lie[hG] := ⟨D, fun i x => G.lie_subset_lieC (hD i x)⟩
  have hBρ : 𝑣[B] < ρ := hBv.trans_lt hTwo
  let A := retainedCriticalTransform d B
  have hAreal : ∀ i x, A i x ∈ G.lie := hRealT B hB hBρ
  have hAₙ : 𝑛[U, A] ≤ 2 * a + C₅ * (2 * a)^2 := by
    have hs := (hBase.2.2.1 B (fun i x => G.lie_subset_lieC (hB i x)) (hBρ.le.trans hρ)).2
    change 𝑛[AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms)), _] ≤ _ at hs
    rw [hMove] at hs
    have hΔ : 𝑛[U, A - B] ≤ C₅ * 𝑣[B]^2 := hs
    have hBv₀ := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) B
    have hΔ' := hΔ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBv₀ hBv 2) hC₅)
    have he := (landauFieldNorm_add_le U _ (fun _ => zero_le_one) B (A - B)).trans (add_le_add hBn hΔ')
    rwa [add_comm B, sub_add_cancel] at he
  have hStat := hStation A hAreal hAₙ (hTsize B hBρ) hCrit
  have hAct := retained_critical_kernel_variation_of_chart hG U d Bₗ Dₗ hB hD hDQ hBρ
    (le_min hρ hρ) (fun X hX hv => ⟨hRealT X hX hv, hTConstraint X hX hv⟩)
    hTchart hStat hFit (hPot.1 Bₗ (hBρ.trans_le hρ))
  have hBP : P[hG] B = B := retained_critical_torus_piF1 hG B Bₗ.property
  have hDP : P[hG] D = D := retained_critical_torus_piF1 hG D Dₗ.property
  let data := retainedFunctionalData Ω U J
  have hSym : ⟪B, (hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG Ω U J) D⟫ =
      ⟪D, (hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG Ω U J) B⟫ := by
    simp only [LinearMap.sub_apply, map_sub]
    rw [pairForm1_symm _ B (hessLin _ _ _ _ D), hess_symm S hG data D B hDP hBP,
      pairForm1_symm _ B (dirichletDelta2 hG Ω U J D), dirichletDelta2, symOp_symm (pairForm1_symm _)]
  have hL : Bₗ = retainedLieProjection hG B := (retainedLieProjection_self hG Bₗ).symm
  let N₀ := retainedPotentialGradient hG (fun X : Lie[hG] => retainedPotential hG Ω U J d.D X.val)
  let q := J + (hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG Ω U J) B
  change ⟪D, q + N₀ (retainedLieProjection hG B)⟫ = 0
  have hEq := congrArg (fun X : Lie[hG] => ⟪D, q + N₀ X⟫) hL.symm
  exact hEq.trans (hAct hSym)

end

end CoreLean.WalkLocal