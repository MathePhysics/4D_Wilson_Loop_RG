import CoreLean.WalkVectorDirichletHolderSourceLeft
import CoreLean.WalkVectorDirichletSourceFirst

/-! Source Hölder estimates of the full compressed inverse from transposed remainder rows. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SmallFieldDecay VecUnits Transports WalkBridge PartitionUnity
  SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "CLM" => Forms →L[ℂ] Forms
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 3400000 in
-- Translate the input for the forward sign, then apply the established pointwise row.
/-- The order-one pointwise profile of the first approximation with either
signed source difference on an enlarged input block. -/
theorem vector_dirichlet_first_approx_signed_source_profile
    (U : Config N (SequenceAverages.N0 S)) (d : Bool)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hM3 : 3 ≤ S.mM)
    {Bv Bg ρ σ C c : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg ∧
        ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c)
    (p : Bp S) (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSupp : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0)
    (i κ : Fin 4) (x : Fine) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    ‖WalkIdentities.G0 H F (vectorSignedDiff d (a : ℂ) U κ J) i x‖ ≤
      (48 * vectorCutoffSourceConstant S N Bv ρ σ C * c *
        (2 * m * Real.exp (σ * (8 * S.L + 2)))) * vectorBlockSpacing S x *
        Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let G₀ := WalkIdentities.G0 H F
  let a := SequenceAverages.a0 S
  let W := 2 * m * Real.exp (σ * (8 * S.L + 2))
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hApply (f : Forms) (hf : ∀ i x, ‖f i x‖ ≤ W *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) :
      ‖G₀ (vectorDbw (a : ℂ) U κ f) i x‖ ≤
        (48 * vectorCutoffSourceConstant S N Bv ρ σ C * c * W) * vectorBlockSpacing S x *
          Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
    have h := vector_dirichlet_first_approx_source_Dbw hG hM hR hme heM hD U hRM hM3
      hBv hBg hρ hσ hσρ hC hc hLip (fun ν x Z => (hAd ν x Z).2) hKernel p f hW hf i κ x
    exact h.trans_eq (by unfold vectorBlockSpacing; ring)
  have hp : 0 < aB S p := aB_pos _ _
  cases d
  · apply hApply
    intro k z
    apply vector_enlarged_source_weight p J hRM hσ (by positivity)
    · intro i x; exact (hJ i x).trans (by linarith only [hm])
    · intro i x hx
      have ht : 2 * aB S p ≤ (Blocks.dinf x p.1 : ℝ) := by dsimp only [aB]; exact_mod_cast hx
      exact hSupp i x (by linarith only [ht, hp])
  · change ‖G₀ (vectorDfw (a : ℂ) U κ J) i x‖ ≤ _
    rw [vectorDfw_eq_Dbw_shift, map_neg, Pi.neg_apply, Pi.neg_apply, norm_neg]
    apply hApply
    intro k z
    let J' : Forms := fun i x => Tsh true U κ (J i) x
    change ‖J' k z‖ ≤ _
    apply vector_enlarged_source_weight p J' hRM hσ (by positivity)
    · intro i x
      change ‖Ad (U κ x) (J i (x + unit _ κ))‖ ≤ 2 * m
      exact ((hAd κ x _).1).trans (mul_le_mul_of_nonneg_left (hJ i _) (by norm_num))
    · intro i t ht
      have h₁ := SFBounds.dinf_add_unit' S t κ
      have h₂ := Blocks.dinf_triangle t (t + unit _ κ) p.1
      rw [Blocks.dinf_comm t (t + unit _ κ)] at h₂
      have hP : 1 ≤ S.L ^ S.toDomSeq.sc p.1 := one_le_pow₀ (by have := S.Lpos; omega)
      have hd : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf (t + unit _ κ) p.1 := by omega
      have h := hSupp i (t + unit _ κ) (by dsimp only [aB]; exact_mod_cast hd)
      simp [J', Tsh, h, Ad]


set_option maxHeartbeats 4300000 in
-- Combine the actual first approximation with the transposed Hölder rows.
/-- The source Hölder estimate for the full compressed vector inverse at
positive output scale, given the block rows of the transposed remainder.
The individual terms of the left Neumann series are summable in the
cutoff Hölder seminorm. -/
theorem vector_dirichlet_green_signed_source_holder_of_rows
    (U : Config N (SequenceAverages.N0 S)) (d : Bool) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ σ C₁ Bv Bg B A c Z₀ Zβ τ rH b cR BH cH : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hC₁ : 0 ≤ C₁) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hy : 1 ≤ S.toDomSeq.sc y.1) (hTrans : VectorBlockTransports S U y A)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hLocal : ∀ q (hq' : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq') hme heM
      let P := vectorCubeGreen hM hR hme heM hD hG U q
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U P Bv Bg ∧ ClippedVectorSignedSourceHolderKernel T U P d β σ B ∧
      (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c))
    (hb : 0 ≤ b) (hcR : 0 ≤ cR) (hBH : 0 ≤ BH) (hcH : 0 ≤ cH)
    (hRate : σ ≤ (rH - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2)
    (hστ : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ τ / 2)
    (hsmall : b * (S.L : ℝ) * cR < 1)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (hsumH : ∑ z : Bp S,
      Real.exp (-((rH - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * dB S y z)) ≤ cH)
    (i ν : Fin 4) (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m)
    (hSrc : ∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) :
    let a := SequenceAverages.a0 S
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let Rt : Op := ∑ q, P * vectorDirichletFactorT hG hM hR hme heM hD U q * P
    let Rc := LinearMap.toContinuousLinearMap Rt
    let Z : CLM := ∑' n : ℕ, Rc ^ n
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let G₀ := WalkIdentities.G0 H F
    let Jd := vectorSignedDiff d (a : ℂ) U ν J
    let s := a * aB S y
    let m₀ := 48 * vectorCutoffSourceConstant S N Bv ρ σ C₁ * c *
      (2 * m * Real.exp (σ * (8 * S.L + 2)))
    let M₀ := 48 * vectorSourceHolderFactorConstant S.L N C₁ ρ σ Bv Bg B A c Z₀ Zβ *
      s * Real.exp (-(σ * dB S y p)) * m
    ‖Rc‖ < 1 → cinv P Δ = (Z : Op) * G₀ →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖Rt J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ (z : Bp S) (f : Forms) (m : ℝ), 0 ≤ m → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Rt f i x) ≤
        BH * Real.exp (-(rH * dB S y z)) * m) →
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • ((Rc ^ n) (G₀ Jd)) i x)) ∧
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • cinv P Δ Jd i x) ≤
      M₀ + ((BH * S.L * s) * cH * Real.exp (-(σ * dB S y p)) * m₀) / (1 - b * S.L * cR) := by
  dsimp only
  intro hNorm hInv hRemainder hRows
  let a := SequenceAverages.a0 S
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let Rt : Op := ∑ q, P * vectorDirichletFactorT hG hM hR hme heM hD U q * P
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let G₀ := WalkIdentities.G0 H F
  let Jd := vectorSignedDiff d (a : ℂ) U ν J
  let m₀ := 48 * vectorCutoffSourceConstant S N Bv ρ σ C₁ * c *
      (2 * m * Real.exp (σ * (8 * S.L + 2)))
  let M₀ := 48 * vectorSourceHolderFactorConstant S.L N C₁ ρ σ Bv Bg B A c Z₀ Zβ *
      (a * aB S y) * Real.exp (-(σ * dB S y p)) * m
  have hA₀ := zero_le_one.trans hA
  have ha := SequenceAverages.a0_pos S
  have haY := aB_pos S y
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀, vectorSourceHolderFactorConstant]; positivity
  have hm₀ : 0 ≤ m₀ := by dsimp only [m₀, vectorCutoffSourceConstant]; positivity
  have hLeading := vector_dirichlet_first_approx_signed_source_holder hM hR hme heM hD hG
    U d hM3 hβ₀ hβ₁ hρ hσ hσρ hC₁ hBv hBg hB hc hA hZ₀ hZβ hLip hAd y p hy hTrans ζ hζ
    hLocal i ν J m hm hJ hSrc
  have hPointwise (j : Fin 4) (x : Fine) : ‖G₀ Jd j x‖ ≤
      m₀ * vectorBlockSpacing S x * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
    refine vector_dirichlet_first_approx_signed_source_profile hG hM hR hme heM hD
      U d hRM hM3 hBv hBg hρ hσ hσρ hC₁ hc hLip hAd ?_ p J m hm hJ hSrc j ν x
    intro q hq
    obtain ⟨_, hr, hk, _, hs⟩ := hLocal q hq
    exact ⟨hr, hk, hs⟩
  obtain ⟨hSumm, hBound⟩ := vector_holder_left_neumann_of_rows U Rt y p i ζ hσ hBH hb hcH hcR
    hm₀ hM₀ hRate hστ hsmall hNorm hsumR hsumH hRemainder hRows (G₀ Jd) hPointwise hLeading
  refine ⟨hSumm, ?_⟩
  rw [hInv]
  exact hBound

end WalkLocal
end CoreLean

