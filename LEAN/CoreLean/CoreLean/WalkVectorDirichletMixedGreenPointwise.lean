module

public import CoreLean.WalkVectorDirichletHolderMixedGreen
public import CoreLean.WalkVectorDirichletMixedPointwise
public import CoreLean.WalkVectorDirichletMixedPointwiseSeries

@[expose] public section

/-! Pointwise and one-site output bounds for the mixed vector Green series. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "CLM" => Forms →L[ℂ] Forms
/-- Pointwise mixed convergence for the compressed Green operator.
The final gradient row is taken from the undifferentiated block
estimates and shifted for the backward stencil. -/
theorem vector_dirichlet_green_mixed_pointwise
    (U : Config N (SequenceAverages.N0 S)) (b d : Bool) (hM3 : 3 ≤ S.mM) (p : Bp S) (i κ ν : Fin 4) (x : Fine)
    {ρ τ σ Bv Bg C₁ c cR bR m M₀ : ℝ}
    (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ bR) (hc : 0 ≤ c) (hcR : 0 ≤ cR)
    (hm : 0 ≤ m) (hM₀ : 0 ≤ M₀)
    (hRate : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ / 2)
    (hστ : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ τ / 2)
    (hsmall : bR * (S.L : ℝ) * cR < 1)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (J : Forms) :
    let a := SequenceAverages.a0 S
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let A := Asop S hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let R : Op := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    let Rc := LinearMap.toContinuousLinearMap R
    let Z : CLM := ∑' n : ℕ, Rc ^ n
    let G₀ := WalkIdentities.G0 H F
    let D₁ := vectorSignedDiff b (a : ℂ) U κ
    let Jd := vectorSignedDiff d (a : ℂ) U ν J
    ‖Rc‖ < 1 → cinv P Δ = G₀ * (Z : Op) →
    (∀ (z : Bp S) (f : Forms) (n : ℝ), (∀ i x, ‖f i x‖ ≤ n) →
      (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      ∀ i x, ‖R f i x‖ ≤ bR * Real.exp (-(τ * S.dF (bc S.toDomSeq x) z.1)) * n) →
    (∀ k x, ‖R Jd k x‖ ≤ m * (vectorBlockSpacing S x) ^ (-1 : ℤ) *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) →
    ‖D₁ (G₀ Jd) i x‖ ≤ M₀ →
    let B := (if b then 1 else 2 * (S.L : ℝ) * Real.exp (ρ * (S.L + 4))) *
      (48 * vectorCutoffGradientConstant S N Bv Bg ρ C₁)
    Summable (fun n : ℕ => ‖D₁ (G₀ ((Rc ^ n) Jd)) i x‖) ∧
      ‖D₁ (cinv P Δ Jd) i x‖ ≤ M₀ + (B * S.L * c * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m) /
        (1 - bR * S.L * cR) := by
  dsimp only
  intro hNorm hInv hRemainder hFirstR hLeading
  let a := SequenceAverages.a0 S
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let A := Asop S hG U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let R : Op := P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
  let G₀ := WalkIdentities.G0 H F
  let D₁ := vectorSignedDiff b (a : ℂ) U κ
  let Jd := vectorSignedDiff d (a : ℂ) U ν J
  have hInv' : cinv P Δ = G₀ * ((∑' n : ℕ, (LinearMap.toContinuousLinearMap R) ^ n : CLM) : Op) := hInv
  let C := 48 * vectorCutoffGradientConstant S N Bv Bg ρ C₁
  let B := (if b then 1 else 2 * (S.L : ℝ) * Real.exp (ρ * (S.L + 4))) * C
  have hC : 0 ≤ C := by dsimp only [C, vectorCutoffGradientConstant]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; split_ifs <;> positivity
  let Q := D₁ * G₀
  have hRows (z : Bp S) (f : Forms) (n : ℝ) (hn : ∀ i x, ‖f i x‖ ≤ n)
      (hSrc : ∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) (i : Fin 4) (x : Fine) :
      ‖Q f i x‖ ≤ vectorBlockSpacing S x * B * Real.exp (-(ρ * S.dF (bc S.toDomSeq x) z.1)) * n := by
    have hn₀ := (norm_nonneg _).trans (hn i x)
    have hFw (t : Fine) : ‖vectorDfw (a : ℂ) U κ (G₀ f) i t‖ ≤
        (C * n) * vectorBlockSpacing S t ^ 1 * Real.exp (-(ρ * S.dF (bc S.toDomSeq t) z.1)) := by
      have he := vector_dirichlet_first_approx_Dfw_single hG hM hR hme heM hD U hM3
        hBv hBg hρ hC₁ hLip hKernel z f hn₀ hn hSrc i κ t
      refine he.trans_eq ?_
      dsimp only [C, vectorBlockSpacing, a]
      rw [pow_one]
      ring
    have he := vector_signed_pointwise_of_forward U b z (G₀ f) 1 i κ hρ
      (mul_nonneg hC hn₀) hLink hFw x
    change ‖D₁ (G₀ f) i x‖ ≤ _
    refine he.trans_eq ?_
    simp only [pow_one]
    dsimp only [B]
    ring
  have h := vector_mixed_pointwise_right_neumann Q R p i x
    hσ hB hb hc hcR hm hM₀ hRate hστ hsmall hNorm hsumR hsum hRemainder hRows Jd hFirstR hLeading
  refine ⟨h.1, ?_⟩
  change ‖D₁ (cinv P Δ Jd) i x‖ ≤ _
  rw [hInv', mul_apply_eq_comp]
  exact h.2

/-- On a one-site output block the mixed cutoff seminorms are
summable from the pointwise series bound at its centre. -/
theorem vector_mixed_holder_scale_zero_of_pointwise
    (U : Config N (SequenceAverages.N0 S)) (y : Bp S) (hy : S.toDomSeq.sc y.1 = 0)
    (ζ : Fine → ℝ) {β A Z₀ Zβ B : ℝ} (hA : 0 ≤ A) (hZ₀ : 0 ≤ Z₀) (hB : 0 ≤ B)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (hTrans : VectorBlockTransports S U y A)
    (v : ℕ → Fine → Mat) (f : Fine → Mat)
    (hSum : Summable (fun n => ‖v n y.1‖)) (hf : ‖f y.1‖ ≤ B) :
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • v n x)) ∧
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • f x) ≤
        (A + 1) * Z₀ * B := by
  refine ⟨?_, cutoff_holder_scale_zero_le U f y hy ζ hA hZ₀ hB hζ hTrans hf⟩
  refine Summable.of_nonneg_of_le (fun _ => holderNorm_nonneg) ?_ (hSum.mul_left ((A + 1) * Z₀))
  intro n
  exact cutoff_holder_scale_zero_le U (v n) y hy ζ hA hZ₀ (norm_nonneg _) hζ hTrans le_rfl

end WalkLocal
end CoreLean
