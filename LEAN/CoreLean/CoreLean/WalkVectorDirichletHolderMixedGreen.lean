module

public import CoreLean.WalkVectorDirichletMixedRemainder
public import CoreLean.WalkVectorDirichletHolderMixedSeries

@[expose] public section

/-! Convergence of the mixed vector Green series. -/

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
/-- The mixed derivative of the compressed vector Green operator and
absolute summation of the cutoff Hölder seminorms. The leading mixed
term and the first differentiated remainder supply the separate
inputs to the right Neumann sum. -/
theorem vector_dirichlet_green_mixed_holder_of_rows
    (U : Config N (SequenceAverages.N0 S)) (b d : Bool) (y p : Bp S) (i κ ν : Fin 4)
    (ζ : Fine → ℝ) {β ρ τ σ B c cR bR m M₀ : ℝ}
    (hσ : 0 ≤ σ) (hB : 0 ≤ B) (hb : 0 ≤ bR) (hc : 0 ≤ c) (hcR : 0 ≤ cR)
    (hm : 0 ≤ m) (hM₀ : 0 ≤ M₀)
    (hRate : σ ≤ (ρ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2)
    (hστ : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ τ / 2)
    (hsmall : bR * (S.L : ℝ) * cR < 1)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (hsum : ∑ z : Bp S, Real.exp (-((ρ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) /
        2 * dB S y z)) ≤ c)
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
    (∀ (z : Bp S) (f : Forms) (n : ℝ), 0 ≤ n → (∀ i x, ‖f i x‖ ≤ n) →
      (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (G₀ f) i x) ≤
        B * (a * aB S y) * Real.exp (-(ρ * dB S y z)) * n) →
    (∀ k x, ‖R Jd k x‖ ≤ m * (vectorBlockSpacing S x) ^ (-1 : ℤ) *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))) →
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (G₀ Jd) i x) ≤ M₀ →
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (G₀ ((Rc ^ n) Jd)) i x)) ∧
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (cinv P Δ Jd) i x) ≤
      M₀ + (B * S.L * c * Real.exp (-(σ * dB S y p)) * m) / (1 - bR * S.L * cR) := by
  dsimp only
  intro hNorm hInv hRemainder hRows hFirstR hLeading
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
  have h := vector_mixed_holder_right_neumann U (D₁ * G₀) R y p i ζ
    hσ hB hb hc hcR hm hM₀ hRate hστ hsmall hNorm hsumR hsum hRemainder hRows Jd hFirstR hLeading
  refine ⟨h.1, ?_⟩
  change holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • D₁ (cinv P Δ Jd) i x) ≤ _
  rw [hInv', mul_apply_eq_comp]
  exact h.2

end WalkLocal
end CoreLean
