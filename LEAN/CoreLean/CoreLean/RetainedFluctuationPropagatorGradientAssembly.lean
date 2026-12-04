import CoreLean.RetainedFluctuationPropagatorGradient

/-! Assemble the direct and corrected terms of the fine gradient bound. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
  ConcretePairing PairConcrete VecUnits Transports CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => a0 S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" p "]" => (a₀ * aB S p)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)

/-- The physical cutoff norm is subadditive. -/
theorem retainedFluctuation_cutoffNorm_add_le (V : Config N (SequenceAverages.N0 S)) (y : Bp S) (β : ℝ)
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (f g : Form0 N (SequenceAverages.N0 S)) :
    scalarCutoffNorm V y β ζ (f + g) ≤ scalarCutoffNorm V y β ζ f + scalarCutoffNorm V y β ζ g := by
  unfold scalarCutoffNorm
  rw [map_add]
  have h₁ := holderNorm_add_le' (U := V) (L := S.L) (k := S.toDomSeq.sc y.1) (β := β)
    (hmulL ζ f) (hmulL ζ g)
  have h₂ := norm_add_le (hmulL ζ f) (hmulL ζ g)
  change holderNorm S.L (S.toDomSeq.sc y.1) V β
      (fun (_ : Unit) => hmulL ζ f + hmulL ζ g) + ‖hmulL ζ f + hmulL ζ g‖ ≤
    (holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => hmulL ζ f) + ‖hmulL ζ f‖) +
    (holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => hmulL ζ g) + ‖hmulL ζ g‖)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Multiplying a source by a constant scales its physical cutoff norm. -/
theorem retainedFluctuation_cutoffNorm_smul_le (V : Config N (SequenceAverages.N0 S)) (y : Bp S)
    (β : ℝ) (ζ : Site (SequenceAverages.N0 S) → ℝ) (c : ℂ)
    (f : Form0 N (SequenceAverages.N0 S)) :
    scalarCutoffNorm V y β ζ (c • f) ≤ ‖c‖ * scalarCutoffNorm V y β ζ f := by
  unfold scalarCutoffNorm
  rw [map_smul]
  have h := holderNorm_const_smul_le V (S.toDomSeq.sc y.1) β c (hmulL ζ f)
  change holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => c • hmulL ζ f) +
      ‖c • hmulL ζ f‖ ≤
    ‖c‖ * (holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => hmulL ζ f) + ‖hmulL ζ f‖)
  rw [norm_smul, mul_add]
  exact add_le_add h le_rfl

set_option maxRecDepth 4096 in
/-- The physical resolvent formula for the Green operator with both corrections. -/
theorem retainedFluctuation_G1_resolvent {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (f : Forms) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := dirichletG1 hG ΩD V J
    let G₀ := Green[hG,V,ΩD]
    F f = G₀ f + G₀ (dirichletDeltaPi S hG d (F f)) + G₀ (dirichletDelta2pi hG ΩD V J (F f)) := by
  intro d F G₀
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let T := DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S)
  let D := dirichletDeltaPi S hG d + dirichletDelta2pi hG ΩD V J
  have hP := piF1_idem hG (S.ef ⁻¹' ΩD)
  have hY : P (F f) = F f := P_cinv (T := dirichletG1Operator hG ΩD V J) hP f
  have hEq : P ((T - D) (F f)) = P f := P_T_cinv hP hFine f
  have h := compressed_solution_eq_add P T D hP hUnits.2.2 hY hEq
  change F f = G₀ f + G₀ (D (F f)) at h
  rw [LinearMap.add_apply, map_add] at h
  exact h.trans (add_assoc _ _ _).symm

set_option maxRecDepth 4096 in
/-- The backward-gradient estimate used by the fluctuation gauge term,
with the two correction responses separated according to the resolvent. -/
theorem retainedFluctuation_G1_cutoff_of_corrections {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (base : Bp S) (f : Forms) {ρ β M B₀ B₁ B₂ : ℝ} :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let F := dirichletG1 hG ΩD V J
    let G₀ := Green[hG,V,ΩD]
    let size := dirichletWeightedFieldNorm V ρ base
    let cutoff (y : Bp S) (i : Fin 4) (v : Forms) :=
      weight[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff false (aC S) V i v i)
    (∀ y i, cutoff y i (G₀ f) ≤ spacing[y] ^ (-2 : ℝ) * B₀) →
    (∀ A, P A = A → ∀ y i, cutoff y i (G₀ (dirichletDeltaPi S hG d A)) ≤
      spacing[y] ^ (-2 : ℝ) * (B₁ * size A)) →
    (∀ A, P A = A → ∀ y i, cutoff y i (G₀ (dirichletDelta2pi hG ΩD V J A)) ≤
      spacing[y] ^ (-2 : ℝ) * (B₂ * size A)) →
    0 ≤ B₁ + B₂ → size (F f) ≤ M →
    ∀ y i, cutoff y i (F f) ≤ spacing[y] ^ (-2 : ℝ) * (B₀ + (B₁ + B₂) * M) := by
  intro d P F G₀ size cutoff h₀ h₁ h₂ hB hM y i
  let u := G₀ (dirichletDeltaPi S hG d (F f))
  let v := G₀ (dirichletDelta2pi hG ΩD V J (F f))
  have hY : P (F f) = F f := P_cinv (T := dirichletG1Operator hG ΩD V J)
    (piF1_idem hG (S.ef ⁻¹' ΩD)) f
  have hAdd (A B : Forms) : cutoff y i (A + B) ≤ cutoff y i A + cutoff y i B := by
    dsimp only [cutoff]
    rw [map_add, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (retainedFluctuation_cutoffNorm_add_le V y β _ _ _) (Real.exp_pos _).le
  have ha := (mul_pos (a0_pos S) (aB_pos S y)).le
  calc
    _ = cutoff y i (G₀ f + u + v) :=
      congrArg (cutoff y i) (retainedFluctuation_G1_resolvent hG ΩD V J hUnits hFine f)
    _ ≤ cutoff y i (G₀ f) + cutoff y i u + cutoff y i v :=
      (hAdd _ _).trans (add_le_add (hAdd _ _) le_rfl)
    _ ≤ spacing[y] ^ (-2 : ℝ) * B₀ + spacing[y] ^ (-2 : ℝ) * (B₁ * size (F f)) +
        spacing[y] ^ (-2 : ℝ) * (B₂ * size (F f)) :=
      add_le_add (add_le_add (h₀ y i) (h₁ _ hY y i)) (h₂ _ hY y i)
    _ = spacing[y] ^ (-2 : ℝ) * (B₀ + (B₁ + B₂) * size (F f)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hB)) (Real.rpow_nonneg ha _)

end

end CoreLean.WalkLocal
