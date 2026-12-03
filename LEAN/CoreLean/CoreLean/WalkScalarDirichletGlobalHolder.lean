import CoreLean.WalkScalarDirichletHolderBounds
import CoreLean.WalkGlobalHolderTransfer

/-! The local and global cutoff Hölder estimates of the scalar walks. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds Transports CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- The two Hölder norms of a cutoff output, with the physical spacing
in the largest-scale norm. -/
def ScalarCutoffHolderBound (U₀ V : Config N (SequenceAverages.N0 S))
    (y : Bp S) (β : ℝ) (g : Form) (H : ℝ) : Prop :=
  (holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => g x) + ‖g‖ ≤ H) ∧
  holderNorm S.L S.k U₀ β (fun (_ : Unit) x => g x) ≤
    (SequenceAverages.a0 S * aB S y) ^ (-β) * H

/-- The scalar Hölder profiles in the complex block transports and the
real global transports, for every signed difference. -/
def ScalarWalkFullHolderClaims (U₀ V : Config N (SequenceAverages.N0 S))
    (β₀ η C_w B₁ B₂ r : ℝ) : Prop :=
  let M := (S.L : ℝ) ^ S.mM
  ∀ (q : Cube) (l : List Cube),
    (toDomainsDirichlet S hM hR hD).InD q → (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l) →
  ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
    ∀ (y p : Bp S) (ζ : Fine → ℝ) {Z₀ Zβ : ℝ}, 0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
  ∀ (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4) (f : Form) {A B : ℝ},
    0 ≤ A → 0 ≤ B → (∀ x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → f x = 0) → (∀ x, ‖f x‖ ≤ A) →
    ∀ Dω : ℝ, 0 ≤ Dω →
      let H := hCDir (N := N) S hM hR hD
      let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
        (scalarCubeOp hM hR hme heM hD V r)
      let Δ := DeltaS S.toDomSeq V (Wf S V)
      let P := (Z₀ + Zβ) * (C_w / M) ^ l.length * Real.exp (-(r * Dω))
      (WalksG.IsLow (ptsB hM hR) (dB S) l y p Dω →
        ScalarCutoffHolderBound U₀ V y β (fun x => (ζ x : ℂ) • Dd s V κ (WalksG.walkTerm Δ H G q l f) x)
          (B₁ * aB S y * P * A)) ∧
      (WalksG.IsLow (ptsB hM hR) (dB S) (q :: l).reverse.tail y p Dω →
        ScalarCutoffHolderBound U₀ V y β
          (fun x => (ζ x : ℂ) • scalarDirichletWalkT hM hR hme heM hD V q l (Dd s V κ f) x)
          (B₁ * aB S y * P * A)) ∧
      (WalksG.IsLow (ptsB hM hR) (dB S) l y p Dω → β + η ≤ 1 →
        holderNorm S.L (S.toDomSeq.sc p.1) U₀ (β + η) (fun (_ : Unit) => f) ≤ B →
        ScalarCutoffHolderBound U₀ V y β
          (fun x => (ζ x : ℂ) • Dd s V κ (WalksG.walkTerm Δ H G q l (Dd t V ν f)) x)
          (B₂ * P * (B + A)))

set_option maxRecDepth 5300 in
set_option maxHeartbeats 3500000 in
/-- Use the source transport comparison and the cutoff transfer to
obtain the local and global scalar norms with the same constants. -/
theorem scalar_walk_full_holder_of_local (U₀ V : Config N (SequenceAverages.N0 S))
    {β₀ η C_w B₁ B₂ r : ℝ} (hβ₁ : β₀ < 1) (hη : 0 < η)
    (hC_w : 0 ≤ C_w) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hLocal : ScalarWalkHolderClaims S hM hR hme heM hD V β₀ η C_w (B₁ / 4) (B₂ / 16) r)
    (hTransfer : RetainedWalkHolderTransferClaims S U₀ V) :
    ScalarWalkFullHolderClaims hM hR hme heM hD U₀ V β₀ η C_w B₁ B₂ r := by
  unfold ScalarWalkFullHolderClaims
  intro M q l hq hLast β hβ hβb y p ζ Z₀ Zβ hZ₀ hZβ hζ s κ t ν f A B hA hB hf hfA Dω hDω H G Δ P
  have hβ' := (hβb.trans_lt hβ₁).le
  have hP : 0 ≤ P := by dsimp only [P, M]; positivity
  have hy₀ := (aB_pos S y).le
  have hOne (g : Form) (hSupp : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → g x = 0)
      {K : ℝ} (hK : 0 ≤ K) (hKg : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) x => g x) ≤ K)
      {J : ℝ} (hJ : 4 * K ≤ J) : ScalarCutoffHolderBound U₀ V y β g J := by
    have hh := (hTransfer y β hβ hβ' g hSupp).2.1 K hK hKg
    exact ⟨hh.1.trans ((by linarith only [hK] : 2 * K ≤ 4 * K).trans hJ),
      hh.2.trans (mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg
        (mul_nonneg (SequenceAverages.a0_pos S).le hy₀) _))⟩
  have hSupp (g : Form) (x : Fine) (hx : S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1) :
      (ζ x : ℂ) • g x = 0 := by rw [hζ.supported x hx, Complex.ofReal_zero, zero_smul]
  let K := (B₁ / 4) * aB S y * P * A
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hKJ : 4 * K ≤ B₁ * aB S y * P * A := by dsimp only [K]; exact le_of_eq (by ring)
  have hh := hLocal q l hq hLast β hβ hβb y p ζ hZ₀ hZβ hζ s κ t ν f hA hB hf hfA Dω hDω
  refine ⟨fun hLow => hOne _ (hSupp _) hK (hh.1 hLow) hKJ,
    fun hLow => hOne _ (hSupp _) hK (hh.2.1 hLow) hKJ, ?_⟩
  intro hLow hβη hReal
  have hSupp' (x : Fine) (hx : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1) : f x = 0 :=
    hf x (by unfold aB; exact_mod_cast hx)
  have hInput := (hTransfer p (β + η) (by positivity) hβη f hSupp').1 A B hA hfA hReal
  have hMixed := hLocal q l hq hLast β hβ hβb y p ζ hZ₀ hZβ hζ s κ t ν f
    hA (add_nonneg hB hA) hf hfA Dω hDω
  let K' := (B₂ / 16) * P * ((B + A) + 3 * A)
  have hK' : 0 ≤ K' := by dsimp only [K']; positivity
  have hK'J : 4 * K' ≤ B₂ * P * (B + A) := by
    calc
      _ = (B₂ * P) * (((B + A) + 3 * A) / 4) := by dsimp only [K']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hB]) (mul_nonneg hB₂ hP)
  exact hOne _ (hSupp _) hK' (hMixed.2.2 hLow hInput) hK'J

end CoreLean.WalkLocal
