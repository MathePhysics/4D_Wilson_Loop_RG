module

public import CoreLean.WalkVectorDirichletHolderMixedUniform
public import CoreLean.WalkVectorDirichletMixedThreshold

@[expose] public section

/-! The mixed clipped Green kernel at different input and output exponents. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

/-- A mixed cutoff kernel with its input and output exponents specified
separately. -/
def ClippedVectorMixedHolderAt (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (b d : Bool)
    (β βs ρ C : ℝ) : Prop :=
  ∀ (y p : Bp T),
    ∀ (i κ ν : Fin 4) (J : Form1 N (SequenceAverages.N0 T)) (m B : ℝ), 0 ≤ m → 0 ≤ B →
      (∀ i x, aB T p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
      (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i, holderNorm T.L (T.toDomSeq.sc p.1) U βs (fun (_ : Unit) x => J i x) ≤ B) →
      ∀ (ζ : Site (SequenceAverages.N0 T) → ℝ) (Z₀ Zβ : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ →
        BlockHolderCutoff T y β ζ Z₀ Zβ →
        let a := SequenceAverages.a0 T
        let f (x : Site (SequenceAverages.N0 T)) := (ζ x : ℂ) •
          vectorSignedDiff b (a : ℂ) U κ (P (vectorSignedDiff d (a : ℂ) U ν J)) i x
        let K := C * (Z₀ + Zβ) * Real.exp (-(ρ * dB T y p)) * (B + m)
        (1 ≤ T.toDomSeq.sc y.1 →
          holderNorm T.L (T.toDomSeq.sc y.1) U β (fun (_ : Unit) x => f x) ≤ K) ∧
          ∀ x, ‖f x‖ ≤ K

set_option maxHeartbeats 2000000 in
-- The cutoff transfer instantiates both rows of the mixed kernel at changing block scales.
/-- Use a common intermediate exponent for the source and the kernel's
cutoff tests, then recover the requested smaller output exponent.
The resulting coefficient is uniform even when the output exponent is zero. -/
theorem clipped_vector_mixed_holder_exponent_gain (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (b d : Bool)
    {β β' βs ρ C : ℝ} (hβ : 0 ≤ β) (hββ' : β ≤ β') (hβ' : β' ≤ 1) (hβs : β' ≤ βs)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hRM : 8 * (T.L : ℝ) ^ 2 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hPath : ∀ y : Bp T, VectorBlockTransports T U y 2)
    (hKernel : ClippedVectorMixedHolderKernel T U P b d β' ρ C) :
    ClippedVectorMixedHolderAt T U P b d β βs ρ
      ((13 * (T.L : ℝ) + 1) * 5 * C * Real.exp (ρ * (8 * T.L + 2))) := by
  intro y p i κ ν J m B hm hB hSupp hJ hJh ζ Z₀ Zβ hZ₀ hZβ hζ
  let a := SequenceAverages.a0 T
  let F := fun x => vectorSignedDiff b (a : ℂ) U κ (P (vectorSignedDiff d (a : ℂ) U ν J)) i x
  let H := C * (1 + 4) * (B + m)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hTrans x x' (γ : List (Bond (SequenceAverages.N0 T)))
      (hLen : Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc y.1) (hγ : IsShortest x x' γ)
      (hx : (Blocks.dinf x' y.1 : ℝ) < aB T y) :
      ‖Ad (U.hol γ) (F x')‖ ≤ 2 * ‖F x'‖ := by
    have hEnd : Blocks.dinf (pend x γ) y.1 < T.L ^ T.toDomSeq.sc y.1 := by
      rw [hγ.2.1]
      dsimp only [aB] at hx
      exact_mod_cast hx
    exact hPath y x γ (Or.inr hEnd) hγ.1 (hγ.2.2.trans_le hLen) _
  have hJh' j := (walk_holder_le_of_le_exponent U (T.toDomSeq.sc p.1) hβs (J j)).trans (hJh j)
  have hStrong z w (hw : BlockHolderCutoff T z β' w 1 4) :
      (1 ≤ T.toDomSeq.sc z.1 →
        holderNorm T.L (T.toDomSeq.sc z.1) U β' (fun (_ : Unit) x => (w x : ℂ) • F x) ≤
          H * Real.exp (-(ρ * dB T z p))) ∧
      ∀ x, ‖(w x : ℂ) • F x‖ ≤ H * Real.exp (-(ρ * dB T z p)) := by
    obtain ⟨hHolder, hPoint⟩ := hKernel z p i κ ν J m B hm hB hSupp hJ hJh' w 1 4
      (by norm_num) (by norm_num) hw
    have hEq : C * (1 + 4) * Real.exp (-(ρ * dB T z p)) * (B + m) =
        H * Real.exp (-(ρ * dB T z p)) := by dsimp only [H]; ring
    exact ⟨fun hz => (hHolder hz).trans_eq hEq, fun x => (hPoint x).trans_eq hEq⟩
  have h := block_holder_cutoff_weaken T U y p F hβ hββ' hβ' hH (by norm_num : (0 : ℝ) ≤ 2)
    hρ hRM hTrans hStrong ζ hZ₀ hZβ hζ
  dsimp only at h ⊢
  have hEq : (4 * (T.L : ℝ) * (2 + 1) + T.L + 1) * (Z₀ + Zβ) *
        (H * Real.exp (ρ * (8 * T.L + 2)) * Real.exp (-(ρ * dB T y p))) =
      ((13 * (T.L : ℝ) + 1) * 5 * C * Real.exp (ρ * (8 * T.L + 2))) *
        (Z₀ + Zβ) * Real.exp (-(ρ * dB T y p)) * (B + m) := by
    dsimp only [H]
    norm_num
    <;> ring
  refine ⟨fun _ => h.1.trans_eq hEq, fun x => (h.2 x).trans ?_⟩
  rw [← hEq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hL : 1 ≤ (T.L : ℝ) := by exact_mod_cast T.Lpos
  have hD : 1 ≤ 4 * (T.L : ℝ) * (2 + 1) + T.L + 1 := by linarith
  exact (le_add_of_nonneg_right hZβ).trans (le_mul_of_one_le_left (add_nonneg hZ₀ hZβ) hD)

/-- The manuscript exponent gain uses an intermediate exponent in
the fixed interval from ε / 2 to max β₀ (1 / 2). -/
theorem clipped_vector_mixed_holder_on_range (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (b d : Bool)
    {β β₀ ε ρ C : ℝ} (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (hβ₁ : β₀ < 1)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hRM : 8 * (T.L : ℝ) ^ 2 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hPath : ∀ y : Bp T, VectorBlockTransports T U y 2)
    (hKernel : ∀ β' : ℝ, ε / 2 ≤ β' → β' ≤ max β₀ (1 / 2) →
      ClippedVectorMixedHolderKernel T U P b d β' ρ C) :
    ClippedVectorMixedHolderAt T U P b d β (β + ε) ρ
      ((13 * (T.L : ℝ) + 1) * 5 * C * Real.exp (ρ * (8 * T.L + 2))) := by
  let β' := max β (ε / 2)
  have hβ' : β' ≤ max β₀ (1 / 2) := max_le_max hβ₀ (by linarith only [hε₁])
  have hMax : max β₀ (1 / 2 : ℝ) ≤ 1 := max_le hβ₁.le (by norm_num)
  have hSource : β' ≤ β + ε := max_le (by linarith only [hε]) (by linarith only [hε, hβ])
  exact clipped_vector_mixed_holder_exponent_gain T U P b d hβ (le_max_left _ _)
    (hβ'.trans hMax) hSource hρ hC hRM hPath (hKernel β' (le_max_right _ _) hβ')


end WalkLocal
end CoreLean
