module

public import CoreLean.RetainedVectorCommutatorFactorSourceL2

@[expose] public section

/-! The input and mixed derivative estimates of the physical vector factor. -/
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
private theorem mixed_l2_product_weight (y : Bp S) (g φ : Fine → ℝ)
    (hg : ∀ x, x ∉ block[y] → g x = 0) {m : ℝ} (hm : 0 ≤ m) (hφ : ∀ x, |φ x| ≤ m) :
    (∀ x, x ∉ block[y] → g x * φ x = 0) ∧ ‖fun x => g x * φ x‖ ≤ ‖g‖ * m := by
  constructor
  · intro x hx
    rw [hg x hx, zero_mul]
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hm)).2 fun x => ?_
    rw [norm_mul, Real.norm_eq_abs (φ x)]
    exact mul_le_mul (norm_le_pi_norm g x) (hφ x) (abs_nonneg _) (norm_nonneg _)

omit [NeZero N] in
private theorem mixed_l2_constant {δ Ch : ℝ} (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch) (hN : 1 ≤ N) :
    let E := Real.exp (34 * (S.L : ℝ) * δ)
    let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
    let C := 1 + 2 * Nc * Ch * E
    C * (1 + Ch) ≤ retainedVectorUnitConstant S.L N Ch δ := by
  intro E Nc C
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNc' : (1 : ℝ) ≤ 8 * (S.L : ℝ) + 2 := by linarith
  have hNc : 1 ≤ Nc := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hNc')
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  let Z := Nc * Ch * E
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hNc hCh) hE
  have hC : C ≤ 3 * Z := by
    change 1 + 2 * Nc * Ch * E ≤ 3 * (Nc * Ch * E)
    have hZ' : 1 ≤ Nc * Ch * E := hZ
    linarith only [hZ']
  have h2 : (1 + Ch) ≤ 2 * Ch := by linarith
  have hBig : 1 ≤ (N : ℝ) * (S.L : ℝ)^6 := one_le_mul_of_one_le_of_one_le hN' (one_le_pow₀ hL)
  calc
    _ ≤ (3 * Z) * (2 * Ch) := mul_le_mul hC h2 (by linarith) (by positivity)
    _ = 6 * (Nc * Ch^2 * E) := by dsimp only [Z]; ring
    _ ≤ ((2^10 : ℝ) * ((N : ℝ) * (S.L : ℝ)^6)) * (Nc * Ch^2 * E) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [hBig]
    _ = _ := by unfold retainedVectorUnitConstant; dsimp only [Nc, E]; ring

set_option maxHeartbeats 4500000 in
/-- The signed input difference and the mixed signed differences of the
physical vector factor, in the family block L² norm. -/
theorem retained_vector_factor_FD_DFD_l2 {G : GaugeGroup N} (hG : G.LieInput)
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
    let m := Ch / sM S q.1
    let K : Module.End ℂ Forms := GsD T hG (fun _ => True) logM U 1 D (aC_ne T)
    let F : Module.End ℂ Forms := HL (N := N) h * K * HL h
    RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD →
    RetainedWalkCubeLeibniz U q.1 c →
    (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ m) →
    (∀ ν z, z ∈ nearD T D → U ν z = W ν z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    VectorPhysicalBlockL2Claims (S := T) hG Ω W δ B₀ →
    ∀ y p : Bp S, y.1 ∈ tcube S q.1 c 0 → p.1 ∈ tcube S q.1 c 0 →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch y p →
      RetainedWalkCubeNeighbourhood q.1 c δ Ch p p →
      ∀ (ι : Type) [Fintype ι] (Λ : ι → Forms),
      retainedVectorUnitSource (G := G) (S.ef ⁻¹' ΩD) (↑block[p] : Set Fine) Λ →
      ∀ (g : Fine → ℝ), (∀ x, x ∉ block[y] → g x = 0) → ∀ (b d : Bool) (κ ν : Fin 4),
      let C := retainedVectorUnitConstant S.L N Ch δ * B₀ * ‖g‖ * Real.exp (-(δ * dB S y p))
      let FD := fun i => F (vectorSignedDiff d (aC S) U ν (Λ i))
      retainedVectorUnitL2 (fun i => HL g (FD i)) ≤ C * retainedVectorUnitL2 Λ * spacing[y] ∧
      retainedVectorUnitL2 (fun i => HL g (vectorSignedDiff b (aC S) U κ (FD i))) ≤ C * retainedVectorUnitL2 Λ := by
  intro hq T Ω D h c m K F hGeo hLeib hFirst hUW hOp hPhys y p hy hp hNear hNearP ι _ Λ hSrc g hg b d κ ν C FD
  let Q := Real.exp (-(δ * dB S y p))
  let E := Real.exp (34 * (S.L : ℝ) * δ)
  let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
  let C' := 1 + 2 * Nc * Ch * E
  let Cn := retainedVectorUnitConstant S.L N Ch δ
  let a := spacing[y]
  have hC' : 0 ≤ C' := by dsimp only [C', Nc, E]; positivity
  have hCn : C' * (1 + Ch) ≤ Cn := mixed_l2_constant (S := S) hδ hCh (NeZero.pos N)
  have hC'le : C' ≤ Cn :=
    (le_mul_of_one_le_right hC' (by linarith only [hCh] : 1 ≤ 1 + Ch)).trans hCn
  have hC : 0 ≤ C := by
    change 0 ≤ Cn * B₀ * ‖g‖ * Q
    have hCn₀ := hC'.trans hC'le
    dsimp only [Q]
    positivity
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hm : 0 ≤ m := div_nonneg (zero_le_one.trans hCh) (sM_pos (S := S) q.1).le
  have hRoom : m * a ≤ Ch := hNear.2.2.2.2.2
  have hh (z : Fine) : |h z| ≤ 1 := by
    have H := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
    exact (abs_of_nonneg H.1).trans_le H.2
  let φ := walkUnitRealCutoffDifference b κ h
  have hφ (z : Fine) : |φ z| ≤ m := by
    have H := hFirst b κ z
    rwa [← walkUnitRealCutoffDifference_cast, Complex.norm_real, Real.norm_eq_abs] at H
  let g₀ := fun z => g z * h z
  let g₁ := fun z => g z * h (walkCubeShift b κ z)
  let g₂ := fun z => g z * φ z
  obtain ⟨hg₀, hg₀n⟩ := mixed_l2_product_weight y g h hg zero_le_one hh
  obtain ⟨hg₁, hg₁n⟩ := mixed_l2_product_weight y g (fun z => h (walkCubeShift b κ z)) hg zero_le_one (fun z => hh _)
  obtain ⟨hg₂, hg₂n⟩ := mixed_l2_product_weight y g φ hg hm hφ
  rw [mul_one] at hg₀n hg₁n
  have hLocal (i : ι) (ζ : Fine → ℝ) (hζ : ∀ x, x ∉ block[y] → ζ x = 0) :=
    retained_vector_local_cutoff_source_l2 hG hM hR hme heM hq hGeo hδ hB₀ hUW hOp hPhys hLeib
      h hh hFirst y p hy hp hNear hNearP ζ hζ (Λ i) (hSrc i).2
      (fun μ z hz => (hSrc i).1.2 μ z (fun hz' => hz hz'.1)) b d κ ν
  have hMul (i : ι) : HL g (FD i) = HL g₀ (K (HL h (vectorSignedDiff d (aC S) U ν (Λ i)))) := by
    change HL g (HL h (K (HL h (vectorSignedDiff d (aC S) U ν (Λ i))))) = _
    rw [VecUnits.HL_mul]
  have hScale (J A : Forms) {B : ℝ} (hJ : physicalVectorL2 J ≤ B * physicalVectorL2 A) :
      VecUnits.n2 J ≤ B * VecUnits.n2 A := by
    apply le_of_mul_le_mul_left _ (pow_pos (a0_pos S) 2)
    exact hJ.trans_eq (by unfold physicalVectorL2; ring)
  constructor
  · rw [mul_right_comm]
    refine retained_vector_unitL2_family _ _ (mul_nonneg hC ha) fun i => hScale _ _ ?_
    rw [hMul i]
    have H := (hLocal i g₀ hg₀).1
    have hn := physicalVectorL2_nonneg (Λ i)
    refine H.trans ?_
    calc
      _ ≤ C' * a * (B₀ * ‖g‖ * Q * physicalVectorL2 (Λ i)) := by gcongr
      _ ≤ Cn * a * (B₀ * ‖g‖ * Q * physicalVectorL2 (Λ i)) := by gcongr
      _ = _ := by change _ = ((Cn * B₀ * ‖g‖ * Q) * a) * _; ring
  · refine retained_vector_unitL2_family _ _ hC fun i => hScale _ _ ?_
    let v := K (HL h (vectorSignedDiff d (aC S) U ν (Λ i)))
    have hSplit : HL g (vectorSignedDiff b (aC S) U κ (FD i)) =
        HL g₁ (vectorSignedDiff b (aC S) U κ v) + HL g₂ v :=
      retained_vector_signed_output_product hLeib g h v b κ
    rw [hSplit]
    have hSub (J P : Forms) : physicalVectorL2 (J + P) ≤ physicalVectorL2 J + physicalVectorL2 P := by
      unfold physicalVectorL2
      exact (mul_le_mul_of_nonneg_left (VecUnits.n2_add J P) (sq_nonneg (a0 S))).trans_eq (mul_add _ _ _)
    refine (hSub _ _).trans ((add_le_add (hLocal i g₁ hg₁).2 (hLocal i g₂ hg₂).1).trans ?_)
    let X := B₀ * ‖g‖ * Q * physicalVectorL2 (Λ i)
    have hn := physicalVectorL2_nonneg (Λ i)
    have hX : 0 ≤ X := by dsimp only [X, Q]; positivity
    calc
      _ ≤ C' * X + C' * a * (B₀ * (‖g‖ * m) * Q * physicalVectorL2 (Λ i)) := by
        dsimp only [X, Q]
        gcongr
      _ = (C' * (1 + m * a)) * X := by dsimp only [X]; ring
      _ ≤ (C' * (1 + Ch)) * X := by gcongr
      _ ≤ Cn * X := mul_le_mul_of_nonneg_right hCn hX
      _ = _ := by change _ = (Cn * B₀ * ‖g‖ * Q) * _; dsimp only [X]; ring

end

end CoreLean.WalkLocal
