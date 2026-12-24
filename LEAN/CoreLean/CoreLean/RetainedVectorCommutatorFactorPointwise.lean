module

public import CoreLean.RetainedVectorCommutatorFactor
public import CoreLean.RetainedVectorCommutatorFactorSource

@[expose] public section

/-! The block-supported pointwise estimates of the localized vector factor. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds SmallFieldBlocks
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

omit [NeZero N] in
/-- The coefficients from the three pointwise calculations are bounded
by the common constant of the walk-unit estimates. -/
theorem retained_vector_factor_pointwise_constants (hN : 1 ≤ N) {δ Ch : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) :
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
    let C := retainedVectorUnitConstant S.L N Ch δ
    2 * Ch ≤ C ∧ 1 + 2 * Nc * Ch * E ≤ C ∧ 1 + 4 * Ch + 12 * Ch * S.L * E ≤ C := by
  intro E Nc C
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hNc' : (1 : ℝ) ≤ 8 * (S.L : ℝ) + 2 := by linarith
  have hNc : 1 ≤ Nc := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hNc')
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hCn := consts_le_Cn (Nn := N) (by exact_mod_cast hN) hNc hCh hL hE
  exact ⟨hCn.1, hCn.2.1, hCn.2.2.1⟩

set_option maxHeartbeats 1600000 in
/-- All three pointwise inequalities on the physical vector factor with
the common manuscript coefficient. -/
theorem retained_vector_factor_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hqD : (toDomainsDirichlet S hM hR hD).InD q)
    (U₀ U W : Config N (SequenceAverages.N0 S)) {δ β ε Ch B₀ Bβ B'₀ B'β : ℝ}
    (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch) :
    let hq := inD_of_inDdir S hM hR hD hqD
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    let h := hWDir S hM hR hD q
    let c := cubeC hM hR (q := q)
    let Glocal : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    let F : Module.End ℂ Forms := HL (N := N) h * Glocal * HL h
    let C := retainedVectorUnitConstant S.L N Ch δ
    RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD →
    RetainedWalkCubeLeibniz U q.1 c →
    (∀ b κ x, ‖walkCubeCutoffDifference b κ h x‖ ≤ Ch / sM S q.1) →
    (∀ x, S.ef x ∈ ΩD →
      ‖WalkCommutators.lapF (aC S) (fun z => (h z : ℂ)) x‖ ≤ 4 * Ch / (sM S q.1)^2) →
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalPropagatorClaims (S := T) hG Ω U₀ W δ β ε B₀ Bβ B'₀ B'β →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch p p →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      retainedVectorUnitSource (G := G) (S.ef ⁻¹' ΩD) (↑block[p] : Set Fine) Λ →
      ∀ (b : Bool) (κ : Fin 4) (i : ι) (μ : Fin 4) (x : Fine), x ∈ block[y] →
      let E := Real.exp (-(δ * dB S y p))
      ‖vectorSignedDiff b (aC S) U κ (F (Λ i)) μ x‖ ≤ C * B₀ * spacing[y] * E * ‖Λ‖ ∧
      ‖F (vectorSignedDiff b (aC S) U κ (Λ i)) μ x‖ ≤ C * B₀ * spacing[y] * E * ‖Λ‖ ∧
      ‖Lap (aC S) U (F (Λ i) μ) x‖ ≤ C * B₀ * E * ‖Λ‖ := by
  intro hq T Ω D h c Glocal F C hGeo hLeib hFirst hSecond hUW hOp hPhys y p hy hp hNear hNearP
    ι _ Λ hSrc b κ i μ x hx E
  obtain ⟨hDF, hLap⟩ := retained_vector_factor_DF_Lap_pointwise hG hM hR hme heM hD hqD U₀ U W hδ hB₀ hCh
    hGeo hLeib hFirst hSecond hUW hOp hPhys y p hy hp hNear ι Λ (fun i => (hSrc i).2) b κ i μ x hx
  have hFD := retained_vector_factor_FD_pointwise hG hM hR hme heM hD hqD U₀ U W hδ hB₀ hCh
    hGeo hLeib hFirst hUW hOp hPhys y p hy hp hNear hNearP ι Λ hSrc b κ i μ x hx
  change ‖F (vectorSignedDiff b (aC S) U κ (Λ i)) μ x‖ ≤ _ at hFD
  obtain ⟨hC₁, hC₂, hC₃⟩ := retained_vector_factor_pointwise_constants (S := S) (N := N)
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) hδ hCh
  have ha : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hE : 0 ≤ E := Real.exp_nonneg _
  refine ⟨hDF.trans ?_, hFD.trans ?_, hLap.trans ?_⟩
  · gcongr
  · gcongr
  · gcongr

end

end CoreLean.WalkLocal
