import CoreLean.WalkVectorDirichletHolderCommon
import CoreLean.WalkScalarDirichletGlobalHolder

/-! Local and global cutoff Hölder norms of the vector Green operator. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SFBounds SequenceOperators VecUnits Transports CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The one-sided and mixed vector cutoff bounds in both transports and
at the largest scale. -/
def VectorWalkFullHolderClaims (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ V : Config N (SequenceAverages.N0 S))
    (β₀ ε C C' r : ℝ) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let a := SequenceAverages.a0 S
  let P := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let F := cinv P Δ
  ∀ β : ℝ, 0 ≤ β → β ≤ β₀ → ∀ (y z : Bp S) (b d : Bool) (i κ ν : Fin 4)
    (J : Form1 N (SequenceAverages.N0 S)) (m : ℝ), 0 ≤ m →
    (∀ i x, ‖J i x‖ ≤ m) → (∀ i x, aB S z ≤ (Blocks.dinf x z.1 : ℝ) → J i x = 0) →
    ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) (Z₀ Zβ : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ →
    BlockHolderCutoff S y β ζ Z₀ Zβ →
    let D₁ := vectorSignedDiff b (a : ℂ) V κ
    let Jd := vectorSignedDiff d (a : ℂ) V ν J
    let E := (Z₀ + Zβ) * Real.exp (-(r * dB S y z))
    let cut (g : Form1 N (SequenceAverages.N0 S)) := fun x => (ζ x : ℂ) • g i x
    ScalarCutoffHolderBound U₀ V y β (cut (D₁ (F J))) (C * (a * aB S y) * E * m) ∧
    ScalarCutoffHolderBound U₀ V y β (cut (F Jd)) (C * (a * aB S y) * E * m) ∧
    (β + ε ≤ 1 → ∀ H : ℝ, 0 ≤ H →
      (∀ i, holderNorm S.L (S.toDomSeq.sc z.1) U₀ (β + ε) (fun (_ : Unit) x => J i x) ≤ H) →
      ScalarCutoffHolderBound U₀ V y β (cut (D₁ (F Jd))) (C' * E * (H + m)))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2900000 in
/-- The real cutoff estimate also bounds the supremum. The shared
transport comparison transfers the local estimate to the complex field,
and the largest-scale estimate retains its physical spacing factor. -/
theorem vector_walk_full_holder_of_local (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ V : Config N (SequenceAverages.N0 S))
    {β₀ ε C C' r : ℝ} (hβ₀ : β₀ < 1) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hSize : ∀ y : Bp S, 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    (hLocal : VectorWalkHolderClaims S hG ΩD U₀ V β₀ ε (C / 3) (C' / 3) r)
    (hTransfer : RetainedWalkHolderTransferClaims S U₀ V) :
    VectorWalkFullHolderClaims S hG ΩD U₀ V β₀ ε C C' r := by
  unfold VectorWalkFullHolderClaims
  intro D a P Δ F β hβ hβ' y z b d i κ ν J m hm hJ hJs ζ Z₀ Zβ hZ₀ hZβ hζ D₁ Jd E cut
  have hβ₁ := (hβ'.trans_lt hβ₀).le
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have ha := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hLift (f : Site (SequenceAverages.N0 S) → Mat)
      (hSupp : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → f x = 0)
      {H : ℝ} (hH₀ : 0 ≤ H)
      (hH : holderNorm S.L (S.toDomSeq.sc y.1) U₀ β (fun (_ : Unit) x => f x) ≤ H) :
      ScalarCutoffHolderBound U₀ V y β f (3 * H) := by
    have hSup (x) : ‖f x‖ ≤ H :=
      (holderNorm_dominates_sup_on_block y U₀ hβ (hSize y) f hSupp x).trans hH
    have hNorm : ‖f‖ ≤ H := (pi_norm_le_iff_of_nonneg hH₀).2 hSup
    have hh := hTransfer y β hβ hβ₁ f hSupp
    have hcmp := hh.1 H H hH₀ hSup hH
    exact ⟨(add_le_add hcmp hNorm).trans_eq (by ring), (hh.2.2 H hH₀ hH).2⟩
  have hSupp (g : Form1 N (SequenceAverages.N0 S)) (x) (hx : S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1) :
      cut g x = 0 := by dsimp only [cut]; rw [hζ.supported x hx, Complex.ofReal_zero, zero_smul]
  have hh := hLocal β hβ hβ' y z b d i κ ν J m hm hJ hJs ζ Z₀ Zβ hZ₀ hZβ hζ
  let H := (C / 3) * (Z₀ + Zβ) * ((a * aB S y) * Real.exp (-(r * dB S y z)) * m)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have he : 3 * H = C * (a * aB S y) * E * m := by dsimp only [H, E]; ring
  rw [← he]
  refine ⟨hLift _ (hSupp _) hH hh.1, hLift _ (hSupp _) hH hh.2.1, ?_⟩
  intro hβε H' hH' hMod
  let K := (C' / 3) * (Z₀ + Zβ) * Real.exp (-(r * dB S y z)) * (H' + m)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have he' : 3 * K = C' * E * (H' + m) := by dsimp only [K, E]; ring
  rw [← he']
  exact hLift _ (hSupp _) hK (hh.2.2 hβε H' hH' hMod)

end CoreLean.WalkLocal
