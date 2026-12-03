import CoreLean.WalkVectorDirichletSecondApproxL2
import CoreLean.WalkVectorDirichletZeroOrderL2Series
import CoreLean.WalkVectorDirichletRemainderBlockL2

/-! Order-zero bounds for two output differences of the full compressed Green operator. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks VecUnits WalkBridge PartitionUnity
  SequenceOperators CompressedInverse SequenceSymmetry ConcretePairing PairConcrete CriticalSequence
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

set_option maxHeartbeats 3300000 in
/-- Two physical signed output differences of the compressed vector Green
inverse. The undifferentiated source passes through the zero-order Neumann
profile before applying the differentiated first approximation. -/
theorem vector_dirichlet_green_signed_second_l2_of_remainder
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hUnit : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)))
    (b₁ b₂ : Bool) {C₁ C₂ ρ ρ₂ τ C B₂ b δ c γ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hτ : 0 ≤ τ) (hρ₂ : 2 * τ ≤ ρ₂) (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂) (hγ : 0 ≤ γ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hSmall : b * c < 1) (hRate : 2 * τ ≤ δ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      2 * τ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧
      ClippedVectorGradientL2Kernel T U P b₁ ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * γ)) ∧
      ClippedVectorGradientL2Kernel T U P b₂ ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * γ)) ∧
      ClippedVectorSignedSecondL2Kernel T U P b₁ b₂ ρ₂ B₂)
    (y p : Bp S) (κ ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let s := SequenceAverages.a0 S
    let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * (k * S.L) + j * (S.L : ℝ) ^ 2)
    ‖LinearMap.toContinuousLinearMap R‖ < 1 →
    (∀ z p' : Bp S, ∀ f : Forms, SuppIn (↑(block(p'.1)) : Set Fine) f →
      n2 (restr (↑(block(z.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF z.1 p'.1)) * n2 f) →
    n2 (restr (↑(block(y.1)) : Set Fine)
      (vectorSignedDiff b₁ (s : ℂ) U κ (vectorSignedDiff b₂ (s : ℂ) U ν (cinv P Δ J)))) ≤
      48 * K * c / (1 - b * c) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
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
  let G₀ := WalkIdentities.G0 H F
  let s := SequenceAverages.a0 S
  let Q : Op := vectorSignedDiff b₁ (s : ℂ) U κ * vectorSignedDiff b₂ (s : ℂ) U ν * G₀
  let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
  let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
  let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * (k * S.L) + j * (S.L : ℝ) ^ 2)
  let Bk (z : Bp S) : Set Fine := ↑(block(z.1))
  have hK : 0 ≤ K := by dsimp only [K, k, j]; positivity
  have hJ₀ (z : Bp S) : n2 (restr (Bk z) J) ≤ n2 J * Real.exp (-(τ * S.dF z.1 p.1)) := by
    by_cases hz : z = p
    · subst z
      simpa only [S.dF_self, mul_zero, neg_zero, Real.exp_zero, mul_one] using (n2_restr_le (Bk p) J)
    · have hZero : restr (Bk z) J = 0 := by
        funext i x
        by_cases hx : x ∈ Bk z
        · rw [show restr (Bk z) J i x = J i x by simp [restr, hx]]
          apply hJ i x
          intro ht
          exact hz (Subtype.ext ((bc_of_mem_blk S.toDomSeq z.2 hx).symm.trans (bc_of_mem_blk S.toDomSeq p.2 ht)))
        · simp [restr, hx]
      rw [hZero, n2_zero]
      exact mul_nonneg (n2_nonneg _) (Real.exp_nonneg _)
  have hZ := vector_remainder_neumann_l2_profile R hb hτ hc (n2_nonneg J) hSmall hNorm hRate
    hRow p hsum J hJ₀
  have hQ (z p' : Bp S) (f : Forms) (hf : SuppIn (Bk p') f) :
      n2 (restr (Bk z) (Q f)) ≤ (48 * K) * Real.exp (-((2 * τ) * S.dF z.1 p'.1)) * n2 f := by
    have h := vector_dirichlet_first_approx_signed_second_l2 hM hR hme heM hD hG U hM3 b₁ b₂ hC₁ hC₂ hLip hDiff
      (show 0 ≤ 2 * τ by positivity) hρ₂ hC hB₂ hγ (fun q hq => (hKernel q hq).2) z p' κ ν f hf
    exact h.trans_eq (by change 48 * (K * _ * n2 f) = _; ring)
  have hM₀ : 0 ≤ n2 J / (1 - b * c) := div_nonneg (n2_nonneg J) (sub_nonneg.mpr hSmall.le)
  have hB : 0 ≤ 48 * K := by positivity
  have hBound := vector_operator_l2_profile Q hB hτ hM₀ (le_refl (2 * τ)) hQ y p (hsum y) (Z J) hZ
  have hInv := (vector_series_cubes hM hR hme heM hD hG U (by omega) hRM hn
    (fun q hq => (hKernel q hq).1) hUnit hNorm).2
  change n2 (restr (Bk y) (vectorSignedDiff b₁ (s : ℂ) U κ (vectorSignedDiff b₂ (s : ℂ) U ν (cinv P Δ J)))) ≤
    48 * K * c / (1 - b * c) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J
  rw [hInv]
  refine hBound.trans_eq ?_
  ring

set_option maxHeartbeats 3200000 in
/-- The full signed second-output block bound with norm contraction and the
remainder row derived from the forward and transposed factor bounds. -/
theorem vector_dirichlet_green_signed_second_l2_of_factors
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (b₁ b₂ : Bool) {C₁ C₂ ρ ρ₂ τ C B₂ b δ c γ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hτ : 0 ≤ τ) (hρ₂ : 2 * τ ≤ ρ₂) (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂) (hγ : 0 ≤ γ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hSmall : (48 * (N : ℝ) ^ 2 * b) * c ≤ 1 / 2) (hRate : 2 * τ ≤ δ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      2 * τ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧
      ClippedVectorGradientL2Kernel T U P b₁ ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * γ)) ∧
      ClippedVectorGradientL2Kernel T U P b₂ ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * γ)) ∧
      ClippedVectorSignedSecondL2Kernel T U P b₁ b₂ ρ₂ B₂)
    (y p : Bp S) (κ ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let V := vectorDirichletFactor hM hR hme heM hD hG U
    let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
    let s := SequenceAverages.a0 S
    let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * γ * (k * S.L) + j * (S.L : ℝ) ^ 2)
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    UnitG' S hG d → UnitMD S hG d →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q))) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(P * V q) f i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), P f = f → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(P * Vt q) f i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    n2 (restr (↑(block(y.1)) : Set Fine)
      (vectorSignedDiff b₁ (s : ℂ) U κ (vectorSignedDiff b₂ (s : ℂ) U ν (cinv P Δ J)))) ≤
      48 * K * c / (1 - (48 * (N : ℝ) ^ 2 * b) * c) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  dsimp only
  intro hGS hMS hCube hV hVt
  let B := 48 * (N : ℝ) ^ 2 * b
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hδ : τ ≤ δ := by linarith only [hτ, hRate]
  have hSum (z : Bp S) : ∑ p : Bp S, Real.exp (-(δ * S.dF z.1 p.1)) ≤ c :=
    (Finset.sum_le_sum fun _ _ => Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hδ (S.dF_nonneg _ _)))).trans (hsum z)
  obtain ⟨hNorm, hRow⟩ := vector_dirichlet_remainder_contracting_rows hG hM hR hme heM hD
    U hU hM3 hb hc hSmall hSum hGS hMS hCube hV hVt
  exact vector_dirichlet_green_signed_second_l2_of_remainder hG hM hR hme heM hD U hM3 hRM hn
    (fun q hq => (hCube q hq).2.2) b₁ b₂ hC₁ hC₂ hLip hDiff hτ hρ₂ hC hB₂ hγ hB hc
    (hSmall.trans_lt (by norm_num)) hRate hsum hKernel y p κ ν J hJ hNorm hRow

set_option maxHeartbeats 3300000 in
/-- Two physical forward output differences of the compressed vector Green
inverse. The undifferentiated source passes through the zero-order Neumann
profile before applying the differentiated first approximation. -/
theorem vector_dirichlet_green_Dfw_Dfw_l2_of_remainder
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hUnit : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)))
    {C₁ C₂ ρ ρ₂ τ C B₂ b δ c : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hτ : 0 ≤ τ) (hρ₂ : 2 * τ ≤ ρ₂) (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hSmall : b * c < 1) (hRate : 2 * τ ≤ δ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      2 * τ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧ ClippedVectorSecondL2Kernel T U P ρ₂ B₂)
    (y p : Bp S) (κ ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let R := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let s := SequenceAverages.a0 S
    let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * (k * S.L) + j * (S.L : ℝ) ^ 2)
    ‖LinearMap.toContinuousLinearMap R‖ < 1 →
    (∀ z p' : Bp S, ∀ f : Forms, SuppIn (↑(block(p'.1)) : Set Fine) f →
      n2 (restr (↑(block(z.1)) : Set Fine) (R f)) ≤ b * Real.exp (-(δ * S.dF z.1 p'.1)) * n2 f) →
    n2 (restr (↑(block(y.1)) : Set Fine)
      (vectorDfw (s : ℂ) U κ (vectorDfw (s : ℂ) U ν (cinv P Δ J)))) ≤
      48 * K * c / (1 - b * c) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  dsimp only
  intro hNorm hRow
  have hAll (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      2 * τ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧
      ClippedVectorGradientL2Kernel T U P true ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * 1)) ∧
      ClippedVectorGradientL2Kernel T U P true ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * 1)) ∧
      ClippedVectorSignedSecondL2Kernel T U P true true ρ₂ B₂ := by
    obtain ⟨hRT, hRate, hVal, hSecond⟩ := hKernel q hq
    have hRow := clipped_vector_forward_gradient_row _ _ hVal
    exact ⟨hRT, hRate, hVal, by simpa only [mul_one] using hRow, by simpa only [mul_one] using hRow, hSecond⟩
  simpa only [vectorSignedDiff, ite_true, mul_one] using
    (vector_dirichlet_green_signed_second_l2_of_remainder hG hM hR hme heM hD U hM3 hRM hn hUnit
      true true (γ := 1) hC₁ hC₂ hLip hDiff hτ hρ₂ hC hB₂ zero_le_one hb hc hSmall hRate hsum hAll
      y p κ ν J hJ hNorm hRow)

set_option maxHeartbeats 3200000 in
/-- The full two-forward-output block bound with norm contraction and the
remainder row derived from the forward and transposed factor bounds. -/
theorem vector_dirichlet_green_Dfw_Dfw_l2_of_factors
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    {C₁ C₂ ρ ρ₂ τ C B₂ b δ c : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hτ : 0 ≤ τ) (hρ₂ : 2 * τ ≤ ρ₂) (hC : 0 ≤ C) (hB₂ : 0 ≤ B₂)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hSmall : (48 * (N : ℝ) ^ 2 * b) * c ≤ 1 / 2) (hRate : 2 * τ ≤ δ)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      2 * τ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧ ClippedVectorSecondL2Kernel T U P ρ₂ B₂)
    (y p : Bp S) (κ ν : Fin 4) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let V := vectorDirichletFactor hM hR hme heM hD hG U
    let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
    let s := SequenceAverages.a0 S
    let k := 776 * max C₁ 3 * (S.L : ℝ) + 3
    let j := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let K := B₂ + C * Real.exp (4 * ρ) * S.L * (6 * S.L * (k * S.L) + j * (S.L : ℝ) ^ 2)
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    UnitG' S hG d → UnitMD S hG d →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q))) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(P * V q) f i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ q (p : Bp S) (f : Forms) (m : ℝ), P f = f → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → f i x = 0) →
      ∀ i x, ‖(P * Vt q) f i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    n2 (restr (↑(block(y.1)) : Set Fine)
      (vectorDfw (s : ℂ) U κ (vectorDfw (s : ℂ) U ν (cinv P Δ J)))) ≤
      48 * K * c / (1 - (48 * (N : ℝ) ^ 2 * b) * c) * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  dsimp only
  intro hGS hMS hCube hV hVt
  have hAll (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      2 * τ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U P ρ C ∧
      ClippedVectorGradientL2Kernel T U P true ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * 1)) ∧
      ClippedVectorGradientL2Kernel T U P true ρ
        (SequenceAverages.a0 T ^ 2 * C * Real.exp (4 * ρ) * (3 * T.L * 1)) ∧
      ClippedVectorSignedSecondL2Kernel T U P true true ρ₂ B₂ := by
    obtain ⟨hRT, hRate, hVal, hSecond⟩ := hKernel q hq
    have hRow := clipped_vector_forward_gradient_row _ _ hVal
    exact ⟨hRT, hRate, hVal, by simpa only [mul_one] using hRow, by simpa only [mul_one] using hRow, hSecond⟩
  simpa only [vectorSignedDiff, ite_true, mul_one] using
    (vector_dirichlet_green_signed_second_l2_of_factors hG hM hR hme heM hD U hU hM3 hRM hn
      true true (γ := 1) hC₁ hC₂ hLip hDiff hτ hρ₂ hC hB₂ zero_le_one hb hc hSmall hRate hsum hAll
      y p κ ν J hJ hGS hMS hCube hV hVt)

end WalkLocal
end CoreLean

