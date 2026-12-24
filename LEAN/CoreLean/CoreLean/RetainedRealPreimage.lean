module

public import CoreLean.RetainedRealPreimageStatement

@[expose] public section

/-! The explicit real preimage under the actual linearising transformation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)

/-- The preimage identity uses the real remainder only at the image
field where the fixed-point equation evaluates it. -/
theorem retained_real_preimage_of_remainder (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (A A' : Forms) (hA : ∀ i x, A i x ∈ G.lie)
    (hH : ∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lie) → ∀ i x, retainedLinearisingHpi hG ΩD V J ν i x ∈ G.lie)
    (hC : ∀ c, retainedConstraintRemainder ΩD V A c ∈ G.lie)
    (hT : A' - retainedLinearisingHpi hG ΩD V J (retainedConstraintRemainder ΩD V A) = A)
    (hX : retainedLinearisingAverage ΩD V A' = retainedLinearisingConstraint ΩD V A) :
    let H := retainedLinearisingHpi hG ΩD V J
    let Rd := RsD S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V 1
      (S.ef ⁻¹' ΩD) ∘ₗ Ds1L (aC S) V
    (∀ i x, A' i x ∈ G.lie) ∧
    retainedLinearisingAverage ΩD V A' = retainedLinearisingConstraint ΩD V A ∧
    (Rd A = 0 → Rd ∘ₗ H = 0 → Rd A' = 0) := by
  intro H Rd
  let C := retainedConstraintRemainder ΩD V
  have hInv : A' = A + H (C A) := eq_add_of_sub_eq hT
  refine ⟨?_, hX, ?_⟩
  · intro i x
    rw [hInv]
    exact hG.add_mem _ (hA i x) _ (hH (C A) hC i x)
  · intro hRd hRdH
    have hz : Rd (H (C A)) = 0 := DFunLike.congr_fun hRdH (C A)
    rw [hInv, map_add, hRd, hz, add_zero]

/-- The fixed-point equation recovers the preimage explicitly as the
real image plus the lift of its real nonlinear remainder. -/
theorem retained_real_preimage (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    (a₃ δ₂ C₅ : ℝ) (D : Forms → Rows[ΩD]) : RetainedRealPreimageAt hG ΩD U X J a₃ δ₂ C₅ D := by
  intro hAt hH hC A A' hA hA' hT
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  let H := retainedLinearisingHpi hG ΩD V J
  let T := fun A : Forms => A - H (D A)
  let C := retainedConstraintRemainder ΩD V
  change T A' = A at hT
  have hBall : (∀ i x, A' i x ∈ G.lieC) ∧ landauValueNorm (fun _ => 1) (-1) A' ≤ a₃ := hA'
  have hD : D A' = C (T A') := (hAt.1 A' hBall.1 hBall.2).2.2.1
  have hDA : D A' = C A := hD.trans (congrArg C hT)
  have hCreal := hC A ⟨A',hA',hT⟩ hA
  have hQ := (hAt.2.2.1 A' hBall.1 hBall.2).1
  change retainedLinearisingConstraint ΩD V (T A') = retainedLinearisingAverage ΩD V A' at hQ
  have hX := hQ.symm.trans (congrArg (retainedLinearisingConstraint ΩD V) hT)
  have hEq : A' - H (C A) = A := by
    change A' - H (D A') = A at hT
    rwa [hDA] at hT
  exact retained_real_preimage_of_remainder hG ΩD V J A A' hA hH hCreal hEq hX

end

end CoreLean.WalkLocal
