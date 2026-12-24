module

public import CoreLean.RetainedVectorCommutatorFactorMixedL2
public import CoreLean.RetainedVectorCommutatorFactorSecondL2

@[expose] public section

/-! All six block L² inequalities of the physical vector factor. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

set_option maxHeartbeats 3400000 in
/-- The physical vector value and all five differentiated weighted
block L² norms with the common manuscript constant. -/
theorem retained_vector_factor_block_l2 {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hqD : (toDomainsDirichlet S hM hR hD).InD q)
    (U W : Config N (SequenceAverages.N0 S)) {δ Ch B₀ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch) :
    let hq := inD_of_inDdir S hM hR hD hqD
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let h := hWDir S hM hR hD q
    let c := cubeC hM hR (q := q)
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    let F : Module.End ℂ Forms := HL (N := N) h * K * HL h
    RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD →
    RetainedWalkCubeLeibniz U q.1 c →
    (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1) →
    (∀ b d κ ν z, S.ef z ∈ ΩD →
      ‖walkCubeCutoffDifference b κ (walkUnitRealCutoffDifference d ν h) z‖ ≤ Ch / (sM S q.1)^2) →
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    (∀ ν z, z ∉ nearD T D → (W ν z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalBlockL2Claims (S := T) hG Ω W δ B₀ →
    WalkIdentities.IsAdj (pairForm1 (aC S)) F F →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch p y →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch p p →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      retainedVectorUnitSource (G := G) (S.ef ⁻¹' ΩD) (↑block[p] : Set Fine) Λ →
      ∀ (g : Fine → ℝ), (∀ x, x ∉ block[y] → g x = 0) → ∀ (b d : Bool) (κ ν : Fin 4),
      let C := retainedVectorUnitConstant S.L N Ch δ * B₀ * ‖g‖ * Real.exp (-(δ * dB S y p)) * retainedVectorUnitL2 Λ
      let D₁ := vectorSignedDiff (T := S) b (aC S) U κ
      let D₂ := vectorSignedDiff (T := S) d (aC S) U ν
      retainedVectorUnitL2 (fun i => HL g (F (Λ i))) ≤ C * spacing[y]^2 ∧
      retainedVectorUnitL2 (fun i => HL g (D₁ (F (Λ i)))) ≤ C * spacing[y] ∧
      retainedVectorUnitL2 (fun i => HL g (F (D₁ (Λ i)))) ≤ C * spacing[y] ∧
      retainedVectorUnitL2 (fun i => HL g (D₁ (D₂ (F (Λ i))))) ≤ C ∧
      retainedVectorUnitL2 (fun i => HL g (D₁ (F (D₂ (Λ i))))) ≤ C ∧
      retainedVectorUnitL2 (fun i => HL g (F (D₁ (D₂ (Λ i))))) ≤ C := by
  intro hq T Ω D h c K F hGeo hLeib hFirst hSecond hUW hW hOp hPhys hSymm y p hy hp hNear hNearRev hNearP
    ι _ Λ hΛ g hg b d κ ν C D₁ D₂
  let a := spacing[y]
  let Q := Real.exp (-(δ * dB S y p))
  let Eu := Real.exp (34 * (S.L : ℝ) * δ)
  let Cn := retainedVectorUnitConstant S.L N Ch δ
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hEu : 1 ≤ Eu := Real.one_le_exp (by positivity)
  have hLE := one_le_mul_of_one_le_of_one_le hL hEu
  have hCh₀ := zero_le_one.trans hCh
  have hRoom : (Ch / sM S q.1) * a ≤ Ch := hNear.2.2.2.2.2
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hQ : 0 ≤ Q := Real.exp_nonneg _
  have hNorm : 0 ≤ retainedVectorUnitL2 Λ := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨hC₁, _, hC₃⟩ := retained_vector_factor_pointwise_constants (S := S) (N := N) (NeZero.pos N) hδ hCh
  have hOne : 1 ≤ Cn := by change 1 ≤ retainedVectorUnitConstant S.L N Ch δ; linarith only [hCh, hC₁]
  have hFive : 5 * Ch ≤ Cn := by
    have H : 12 * Ch ≤ 12 * Ch * S.L * Eu := by
      nlinarith only [le_mul_of_one_le_right (show 0 ≤ 12 * Ch by positivity) hLE]
    change 5 * Ch ≤ retainedVectorUnitConstant S.L N Ch δ
    linarith only [H, hC₃, hCh]
  have hh (z : Fine) : |h z| ≤ 1 := by
    have H := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
    exact (abs_of_nonneg H.1).trans_le H.2
  have hSrc (i : ι) : VecUnits.SuppIn (↑block[p] : Set Fine) (Λ i) := (hΛ i).2
  have hV := retained_vector_factor_value_l2 hG hM hR hme heM hD hqD U W hδ hB₀
    hGeo hOp hPhys y p hy hp ι Λ hSrc g hg
  have hDF := retained_vector_factor_DF_l2 hG hM hR hme heM hD hqD U W hδ hB₀ hCh
    hGeo hLeib hFirst hUW hOp hPhys y p hy hp hRoom ι Λ hSrc g hg b κ
  have hS (d : Bool) (ν : Fin 4) := retained_vector_factor_FD_DFD_l2 hG hM hR hme heM hD hqD U W hδ hB₀ hCh
    hGeo hLeib hFirst hUW hOp hPhys y p hy hp hNear hNearP ι Λ hΛ g hg b d κ ν
  have hSecondAt := retained_vector_factor_DDF_l2_at hG hM hR hme heM hq hGeo hδ hB₀ hCh
    hUW hW hOp hPhys hLeib h hh hFirst hSecond
  have hOut (ζ : Fine → ℝ) (hζ : ∀ z, z ∉ block[y] → ζ z = 0)
      (J : Forms) (hJ : VecUnits.SuppIn (↑block[p] : Set Fine) J) :
      physicalVectorL2 (HL ζ (D₁ (D₂ (F J)))) ≤ (5 * Ch * B₀ * Q) * ‖ζ‖ * physicalVectorL2 J :=
    (hSecondAt y p hy hp hNear ζ hζ J hJ b d κ ν).trans_eq (by dsimp only [Q]; ring)
  have hOutRev (ζ : Fine → ℝ) (hζ : ∀ z, z ∉ block[p] → ζ z = 0)
      (J : Forms) (hJ : VecUnits.SuppIn (↑block[y] : Set Fine) J) :
      physicalVectorL2 (HL ζ (vectorSignedDiff (!d) (aC S) U ν (vectorSignedDiff (!b) (aC S) U κ (F J)))) ≤
        (5 * Ch * B₀ * Q) * ‖ζ‖ * physicalVectorL2 J := by
    have H := hSecondAt p y hp hy hNearRev ζ hζ J hJ (!d) (!b) ν κ
    have hSym : dB S p y = dB S y p := S.dF_comm _ _
    rw [hSym] at H
    exact H.trans_eq (by dsimp only [Q]; ring)
  obtain ⟨hDDF, hFDD⟩ := retained_vector_factor_second_l2_families F U hSymm y p b d κ ν
    (by positivity : 0 ≤ 5 * Ch * B₀ * Q) hOut hOutRev g hg Λ hSrc
  have hSD : ((5 * Ch * B₀ * Q) * ‖g‖) * retainedVectorUnitL2 Λ ≤ C := by
    change _ ≤ Cn * B₀ * ‖g‖ * Q * retainedVectorUnitL2 Λ
    calc
      _ = (5 * Ch) * B₀ * ‖g‖ * Q * retainedVectorUnitL2 Λ := by ring
      _ ≤ _ := by gcongr
  refine ⟨hV.trans ?_, hDF.trans ?_, (hS b κ).1, hDDF.trans hSD, (hS d ν).2, hFDD.trans hSD⟩
  · change B₀ * ‖g‖ * a^2 * Q * retainedVectorUnitL2 Λ ≤ (Cn * B₀ * ‖g‖ * Q * retainedVectorUnitL2 Λ) * a^2
    calc
      _ = (1 * B₀ * ‖g‖ * Q * retainedVectorUnitL2 Λ) * a^2 := by ring
      _ ≤ _ := by gcongr
  · change 2 * Ch * B₀ * ‖g‖ * a * Q * retainedVectorUnitL2 Λ ≤ (Cn * B₀ * ‖g‖ * Q * retainedVectorUnitL2 Λ) * a
    calc
      _ = ((2 * Ch) * B₀ * ‖g‖ * Q * retainedVectorUnitL2 Λ) * a := by ring
      _ ≤ _ := by gcongr

end

end CoreLean.WalkLocal
