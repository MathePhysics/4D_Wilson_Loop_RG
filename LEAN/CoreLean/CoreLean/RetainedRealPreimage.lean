import CoreLean.RetainedRealPreimageStatement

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

/-- The fixed-point equation recovers the preimage explicitly as the
real image plus the lift of its real nonlinear remainder. -/
theorem retained_real_preimage (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    (a₃ δ₂ C₅ : ℝ) (D : Forms → Rows[ΩD]) : RetainedRealPreimageAt hG ΩD U X J a₃ δ₂ C₅ D := by
  intro hAt hH hC A A' hA hA' hT
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  let H := retainedLinearisingHpi hG ΩD V J
  let T := fun A : Forms => A - H (D A)
  let C := retainedConstraintRemainder ΩD V
  let Rd := RsD S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V 1
    (S.ef ⁻¹' ΩD) ∘ₗ Ds1L (aC S) V
  change T A' = A at hT
  have hBall : (∀ i x, A' i x ∈ G.lieC) ∧ landauValueNorm (fun _ => 1) (-1) A' ≤ a₃ := hA'
  have hD : D A' = C (T A') := (hAt.1 A' hBall.1 hBall.2).2.2.1
  have hDA : D A' = C A := hD.trans (congrArg C hT)
  have hInv : A' = A + H (C A) := by
    have h := hT
    change A' - H (D A') = A at h
    rw [hDA] at h
    exact eq_add_of_sub_eq h
  have hCreal := hC A ⟨A',hA',hT⟩ hA
  refine ⟨?_, ?_, ?_⟩
  · intro i x
    rw [hInv]
    exact hG.add_mem _ (hA i x) _ (hH (C A) hCreal i x)
  · have hQ := (hAt.2.2.1 A' hBall.1 hBall.2).1
    change retainedLinearisingConstraint ΩD V (T A') = retainedLinearisingAverage ΩD V A' at hQ
    exact hQ.symm.trans (congrArg (retainedLinearisingConstraint ΩD V) hT)
  · intro hRd hRdH
    change Rd A = 0 at hRd
    change Rd ∘ₗ H = 0 at hRdH
    change Rd A' = 0
    have hz : Rd (H (C A)) = 0 := by
      have he := congrArg (fun F : Rows[ΩD] →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) => F (C A)) hRdH
      exact he
    rw [hInv, map_add, hRd, hz, add_zero]

end

end CoreLean.WalkLocal
