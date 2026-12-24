module

public import CoreLean.RetainedWalkUnitsBlockOutputL2
public import CoreLean.RetainedWalkUnitsCutoffSourceL2

@[expose] public section

/-! The input and mixed signed derivatives of the physical scalar factor. -/
namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxHeartbeats 2400000 in
/-- The cutoff source profiles give the input and mixed bounds with the
same decay exponent and without differentiating the output weight. -/
theorem retained_walk_unit_FD_DFD_blockL2 {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} {hq : (toDomains S hM hR).InD q}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ β ε Ch B₀ Bβ Bε₀ Bεβ : ℝ} (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hCh : 1 ≤ Ch)
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (hNearP : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch p p)
    (hLeib : RetainedWalkCubeLeibniz U q.1 (cubeC hM hR (q := q)))
    (h : Fine → ℝ) (hh : ∀ z, |h z| ≤ 1)
    (hFirst : ∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ Ch / sM S q.1)
    (g : Fine → ℝ) (f : J) (hfLie : ∀ z, f z ∈ G.lieC)
    (hf : ∀ z, z ∉ block[p] → f z = 0) (hfDom : ∀ z ∉ S.ef ⁻¹' ΩD, f z = 0)
    (b d : Bool) (κ ν : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ i z, z ∈ nearD T D → U i z = W i z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let a := a0 S * aB S y
    let n := 3 * (8 * (S.L : ℝ) + 2)^4
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let C := (1 + 2 * n * Ch * E) * B₀ * Real.exp (-(δ * dB S y p)) * (‖g‖ * physicalScalarBlockL2 p f)
    let v : J := Gp T hG (fun _ => True) logM U 1 D (hmulL h (signedDiff (T := S) d (aC S) U ν f))
    let Δ := signedDiff (T := S) b (aC S) U κ
    physicalScalarBlockL2 y (hmulL g (hmulL h v)) ≤ C * a ∧
    physicalScalarBlockL2 y (hmulL g (Δ (hmulL h v))) ≤ (1 + Ch) * C := by
  intro T Ω D hUW hOps hBounds a n E C v Δ
  let R := Real.exp (-(δ * dB S y p))
  let m := Ch / sM S q.1
  let P := (1 + 2 * n * Ch * E) * B₀ * R
  let B := physicalScalarBlockL2 p f
  have hB := retained_walk_unit_blockL2_nonneg p f
  have hP : 0 ≤ P := by dsimp only [P, R, E, n]; positivity
  have hC : 0 ≤ C := mul_nonneg hP (mul_nonneg (norm_nonneg g) hB)
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) (sM_pos (S := S) q.1).le
  have hb (u : Fine → ℝ) := retained_walk_unit_cutoff_source_blockL2 hG hM hR hme heM hGeo
    hδ hB₀ hCh hUc y p hy hp hNear hNearP hLeib h hh hFirst u f hfLie hf hfDom b d κ ν hUW hOps hBounds
  have hWeight (u : Fine → ℝ) {Z : ℝ} (hU : ‖u‖ ≤ ‖g‖ * Z) : P * (‖u‖ * B) ≤ Z * C :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU hB) hP).trans_eq (by
      change P * ((‖g‖ * Z) * B) = Z * (P * (‖g‖ * B)); ac_rfl)
  let g₀ : Fine → ℝ := fun z => g z * h z
  let g₁ : Fine → ℝ := fun z => g z * h (walkCubeShift b κ z)
  let g₂ : Fine → ℝ := fun z => g z * walkUnitRealCutoffDifference b κ h z
  have hg₀ := hWeight g₀ (retained_walk_unit_weight_norm g h zero_le_one hh)
  have hg₁ := hWeight g₁ (retained_walk_unit_weight_norm g _ zero_le_one (fun z => hh _))
  have hg₂ := hWeight g₂ (retained_walk_unit_weight_norm g _ hm (fun z => by
    have H := hFirst b κ z
    rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H))
  constructor
  · have he : hmulL g (hmulL h v) = hmulL g₀ v := by
      funext z
      change (g z : ℂ) • ((h z : ℂ) • v z) = ((g z * h z : ℝ) : ℂ) • v z
      rw [smul_smul, Complex.ofReal_mul]
    rw [he]
    exact (hb g₀).1.trans (mul_le_mul_of_nonneg_right (hg₀.trans_eq (one_mul _)) ha)
  · rw [retained_walk_unit_signed_output_product hLeib g h v b κ]
    have h₁ := (hb g₁).2.trans (hg₁.trans_eq (one_mul _))
    have h₂ := (hb g₂).1.trans (mul_le_mul_of_nonneg_right hg₂ ha)
    refine (retained_walk_unit_blockL2_add y _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have hRoom := mul_le_mul_of_nonneg_right hNear.2.2.2.2.2 hC
    calc
      C + (m * C) * a = C + (m * a) * C := by ring
      _ ≤ C + Ch * C := add_le_add le_rfl hRoom
      _ = (1 + Ch) * C := by ring

end

end CoreLean.WalkLocal
