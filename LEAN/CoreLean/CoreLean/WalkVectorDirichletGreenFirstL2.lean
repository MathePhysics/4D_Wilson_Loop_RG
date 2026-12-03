import CoreLean.WalkVectorDirichletSecondSourceL2
import CoreLean.WalkVectorDirichletL2Series

/-! Physical first-gradient bounds for the compressed vector inverse. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks VecUnits WalkBridge PartitionUnity
  SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 3500000 in
/-- The inverse-spacing Neumann profile cancels the intermediate source
spacing of the first approximation. This leaves the physical spacing
of the input block in the first-gradient estimate. -/
theorem vector_dirichlet_green_gradient_l2_of_remainder
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hUnit : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)))
    {Ccut ρ τ C b δ c : ℝ} (hCcut : 0 ≤ Ccut) (hLip : ∀ x z, |prof x - prof z| ≤ Ccut * |x - z|)
    (hτ : 0 ≤ τ) (hρ : 2 * τ ≤ ρ) (hC : 0 ≤ C) (hb : 0 ≤ b) (hc : 0 ≤ c) (hSmall : b * S.L * c < 1)
    (hRate : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) + 2 * τ ≤ δ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C)
    (hAd : ∀ i x Z, hs (Ad (U i x)⁻¹ Z) ≤ 2 * hs Z)
    (y p : Bp S) (eD : Bool) (ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let s := SequenceAverages.a0 S
    let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
    let K := 48 * C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)
    let Γ := if eD then 1 else 2 * Real.exp (2 * τ * (S.L + 4)) * c
    ‖LinearMap.toContinuousLinearMap R‖ < 1 →
    (∀ z p' : Bp S, ∀ f : Forms, SuppIn (↑(block(p'.1)) : Set Fine) f →
      n2 (restr (↑(block(z.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF z.1 p'.1)) * n2 f) →
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorSignedDiff eD (s : ℂ) U ν (cinv P Δ J))) ≤
      Γ * K * c / (1 - b * S.L * c) * (s * aB S p) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  classical
  dsimp only
  intro hNorm hRow
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let A := Asop S hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
  let Z : Forms →L[ℂ] Forms := ∑' n : ℕ, (LinearMap.toContinuousLinearMap R) ^ n
  let s := SequenceAverages.a0 S
  let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
  let K := 48 * C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)
  let M := (s * aB S p) * n2 J
  let W := K * c * (M / (1 - b * S.L * c))
  let Bk (z : Bp S) : Set Fine := ↑(block(z.1))
  have ha : 0 < s * aB S p := mul_pos (SequenceAverages.a0_pos S) (aB_pos S p)
  have hM₀ : 0 ≤ M := mul_nonneg ha.le (n2_nonneg J)
  have hScale : 0 ≤ M / (1 - b * S.L * c) := div_nonneg hM₀ (sub_nonneg.mpr hSmall.le)
  have hW : 0 ≤ W := by dsimp only [W, K, k]; positivity
  have hSrc (z : Bp S) : n2 (restr (Bk z) J) ≤
      (s * aB S z)⁻¹ * M * Real.exp (-(τ * S.dF z.1 p.1)) := by
    by_cases hz : z = p
    · subst z
      rw [S.dF_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
      have he : (s * aB S p)⁻¹ * M = n2 J := by
        dsimp only [M]
        rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      rw [he]
      exact n2_restr_le _ _
    · have hZero : restr (Bk z) J = 0 := by
        funext i x
        by_cases hx : x ∈ Bk z
        · rw [show restr (Bk z) J i x = J i x by simp [restr, hx]]
          apply hJ i x
          intro ht
          exact hz (Subtype.ext ((bc_of_mem_blk S.toDomSeq z.2 hx).symm.trans (bc_of_mem_blk S.toDomSeq p.2 ht)))
        · simp [restr, hx]
      rw [hZero, n2_zero]
      have h := mul_pos (SequenceAverages.a0_pos S) (aB_pos S z)
      positivity
  have hZ := vector_remainder_neumann_l2_inverse_spacing_profile R hb hτ hc hM₀
    hSmall hNorm hRate hRow p hsum J hSrc
  have hInv := (vector_series_cubes hM hR hme heM hD hG U (by omega) hRM hn
    (fun q hq => (hKernel q hq).1) hUnit hNorm).2
  have hF (z : Bp S) : n2 (restr (Bk z) (vectorDfw (s : ℂ) U ν (cinv P Δ J))) ≤
      W * Real.exp (-(τ * S.dF z.1 p.1)) := by
    rw [hInv]
    exact vector_dirichlet_first_approx_Dfw_l2_profile hM hR hme heM hD hG U hM3
      hCcut hLip hτ (le_refl (2 * τ)) hρ hC hScale ν (fun q hq => (hKernel q hq).2)
      z p (hsum z) (Z J) hZ
  cases eD
  · have hRMS : 1 ≤ S.R * S.L ^ S.mM := by
      have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have h : (1 : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith only [hL, hRM]
      exact_mod_cast h
    have h := vector_operator_backward_output_l2 U (s : ℂ) ν hRMS hW hτ hsum (hAd ν)
      y p (cinv P Δ J) hF
    refine h.trans_eq ?_
    dsimp only [W, M]
    simp only [Bool.false_eq_true, ite_false]
    ring
  · refine (hF y).trans_eq ?_
    dsimp only [W, M]
    simp only [ite_true]
    ring


open SequenceSymmetry ConcretePairing PairConcrete CriticalSequence

set_option maxHeartbeats 3500000 in
/-- The first source-gradient bound follows from symmetry of the actual
compressed inverse and the first output bound with the opposite sign. -/
theorem vector_dirichlet_green_source_gradient_l2_of_remainder
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hUnit : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)))
    {Ccut ρ τ C b δ c : ℝ} (hCcut : 0 ≤ Ccut) (hLip : ∀ x z, |prof x - prof z| ≤ Ccut * |x - z|)
    (hτ : 0 ≤ τ) (hρ : 2 * τ ≤ ρ) (hC : 0 ≤ C) (hb : 0 ≤ b) (hc : 0 ≤ c) (hSmall : b * S.L * c < 1)
    (hRate : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) + 2 * τ ≤ δ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C)
    (hAd : ∀ i x Z, hs (Ad (U i x)⁻¹ Z) ≤ 2 * hs Z)
    (y p : Bp S) (eD : Bool) (ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let s := SequenceAverages.a0 S
    let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
    let K := 48 * C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)
    let Γ := if !eD then 1 else 2 * Real.exp (2 * τ * (S.L + 4)) * c
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    UnitG' S hG d → UnitMD S hG d →
    ‖LinearMap.toContinuousLinearMap R‖ < 1 →
    (∀ z p' : Bp S, ∀ f : Forms, SuppIn (↑(block(p'.1)) : Set Fine) f →
      n2 (restr (↑(block(z.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF z.1 p'.1)) * n2 f) →
    n2 (restr (↑(block(y.1)) : Set Fine) (cinv P Δ (vectorSignedDiff eD (s : ℂ) U ν J))) ≤
      Γ * K * c / (1 - b * S.L * c) * (s * aB S y) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  dsimp only
  intro hGS hMS hNorm hRow
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let a := aC S
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
  let s := SequenceAverages.a0 S
  let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
  let K := 48 * C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)
  let Γ : ℝ := if !eD then 1 else 2 * Real.exp (2 * τ * (S.L + 4)) * c
  let M := Γ * K * c / (1 - b * S.L * c) * (s * aB S y) * Real.exp (-(τ * S.dF y.1 p.1))
  have hΓ : 0 ≤ Γ := by dsimp only [Γ]; split_ifs <;> positivity
  have hM₀ : 0 ≤ M := by
    have ha := SequenceAverages.a0_pos S
    have hy := aB_pos S y
    have hh := sub_nonneg.mpr hSmall.le
    dsimp only [M, K, k]
    positivity
  have hKG : IsUnit (ckern P Δ) := (vector_series_cubes hM hR hme heM hD hG U
    (by omega) hRM hn (fun q hq => (hKernel q hq).1) hUnit hNorm).1
  have hSymm (f g : Forms) : pairForm1 a (cinv P Δ f) g = pairForm1 a f (cinv P Δ g) :=
    GsD_symm S hG d hGS hMS hKG f g
  refine vector_first_source_l2_of_symmetric (cinv P Δ) U a (aC_ne S) eD ν y p hM₀ hSymm ?_ J hJ
  intro f hf
  have hOut := vector_dirichlet_green_gradient_l2_of_remainder hG hM hR hme heM hD U hM3
    hRM hn hUnit hCcut hLip hτ hρ hC hb hc hSmall hRate hsum hKernel hAd p y (!eD) ν f hf hNorm hRow
  rw [S.dF_comm p.1 y.1] at hOut
  exact hOut

end WalkLocal
end CoreLean

