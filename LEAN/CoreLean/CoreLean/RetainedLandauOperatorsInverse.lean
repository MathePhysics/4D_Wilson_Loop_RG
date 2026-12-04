import CoreLean.PairDirichletG1

/-! The Neumann series in the operator order used in the Landau theorem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete CompressedInverse SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
-- Only reassociate each Neumann term. The weighted inverse theorem supplies convergence.
/-- A weighted correction contraction gives the actual supported
inverse, its right-ordered Neumann series and its weighted difference bound. -/
theorem retained_landau_inverse_and_series {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    (hUnits : RetainedPropagatorInvertible hG ΩD V) (C : Module.End ℂ Forms) (base : Bp S)
    {ρ B q : ℝ} (hρ : 0 ≤ ρ) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let G₀ := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let F := cinv P (T - C)
    let size := dirichletWeightedFieldNorm V ρ base
    (∀ A : Forms, P A = A → size (G₀ (C A)) ≤ q * size A) →
    (∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) → size (G₀ A) ≤ B * M) →
    IsUnit (ckern P (T - C)) ∧
    (∀ A : Forms, HasSum (fun n : ℕ => (G₀ * (C * G₀)^n) A) (F A)) ∧
    ∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
      size (F A) ≤ 2 * B * M ∧ size (F A - G₀ A) ≤ (2 * q * B) * M := by
  intro D P T G₀ F size hContract hGreen
  obtain ⟨hFine, hSum, hBound⟩ := retained_dirichlet_perturbed_vector_weighted hG hUnits C
    base hρ hq hq' hContract hGreen
  have hOrder (n : ℕ) : (G₀ * C)^n * G₀ = G₀ * (C * G₀)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (G₀ * C), pow_succ' (C * G₀), mul_assoc (G₀ * C), ih]
      simp only [mul_assoc]
  refine ⟨hFine, fun A => ?_, hBound⟩
  have hEq (n : ℕ) : ((G₀ * C)^n) (G₀ A) = (G₀ * (C * G₀)^n) A :=
    LinearMap.congr_fun (hOrder n) A
  have h : HasSum (fun n : ℕ => ((G₀ * C)^n) (G₀ A)) (F A) := hSum A
  simpa only [hEq] using h

end

end CoreLean.WalkLocal
