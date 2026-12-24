module

public import CoreLean.RetainedCriticalSecondEquation
public import CoreLean.RetainedRealPreimage
public import CoreLean.RetainedDivergenceFixedFieldNorm

@[expose] public section

/-! The exact real preimage and uniqueness part of the critical converse. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  PairConcrete RetainedVariational BlockFormDirichlet CompressedInverse SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "P[" hG "]" => piF1 hG (S.ef ⁻¹' Ω)
local notation "𝑣[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "𝑛[" U ", " A "]" => landauFieldNorm U (fun _ => 1) A
local notation "⟪" A ", " B "⟫" => pairForm1 (aC S) A B
set_option quotPrecheck false in
local notation "Δₐ[" hG ", " U "]" =>
  DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω) (aC_ne S)

/-- The actual linearising transform of either of the critical solutions. -/
def retainedCriticalTransform {hG : G.LieInput} {U : Config N (SequenceAverages.N0 S)}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (A : Forms) : Forms :=
  A - retainedLinearisingHpi hG Ω U (current (aC S) hG U) (d.D A)

omit [NeZero N] in
theorem retained_critical_moved_zero (U : Cfg) :
    AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms)) = U := by
  have hTrunc : truncD S (S.ef ⁻¹' Ω) (0 : Forms) = 0 := by
    funext i x
    unfold truncD
    split <;> rfl
  rw [hTrunc, RelativeAverage.moveC_zero]

/-- A real field satisfying the Landau constraint has the actual real
preimage, with the precise relative average and field norm. -/
theorem retained_critical_real_preimage (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lie)
    (hGauge : retainedFunctionalGauge hG Ω U A = 0)
    (hSize : 𝑣[A] ≤ retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B / 4)
    (hH : ∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x,
      retainedLinearisingHpi hG Ω U (current (aC S) hG U) ν i x ∈ G.lie)
    (hC : ∀ c, retainedConstraintRemainder Ω U A c ∈ G.lie)
    (hKH : retainedFunctionalGauge hG Ω U ∘ₗ retainedLinearisingHpi hG Ω U (current (aC S) hG U) = 0) :
    ∃ A' : Forms, (∀ i x, A' i x ∈ G.lie) ∧ retainedCriticalTransform d A' = A ∧
      retainedFunctionalGauge hG Ω U A' = 0 ∧
      retainedLinearisingAverage Ω U A' = retainedLinearisingConstraint Ω U A ∧
      𝑣[A'] ≤ 2 * 𝑣[A] ∧ 𝑛[U, A'] ≤ 2 * 𝑛[U, A] := by
  let J := current (aC S) hG U
  let r := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
  let C₅ := (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * S.L / d.c₄)
  have hMove := retained_critical_moved_zero U
  have hLin : RetainedLinearisingAt hG Ω U 0 J r d.θ C₅ d.D := d.base_linearising
  have hPre := hLin.2.2.2.2.1
  dsimp only at hPre
  rw [hMove] at hPre
  obtain ⟨A', hA'Lie, hA'r, hTA', hV, hNorm⟩ := hPre A (fun i x => G.lie_subset_lieC (hA i x)) hSize
  have hT : retainedCriticalTransform d A' = A := hTA'
  have hEquation := hLin.1
  dsimp only at hEquation
  rw [hMove] at hEquation
  have hDA := (hEquation A' hA'Lie hA'r).2.2.1
  change d.D A' = retainedConstraintRemainder Ω U (retainedCriticalTransform d A') at hDA
  have hEq : A' - retainedLinearisingHpi hG Ω U J (retainedConstraintRemainder Ω U A) = A := by
    rw [hT] at hDA
    rw [← hDA]
    exact hT
  have hConstraint := hLin.2.2.1
  dsimp only at hConstraint
  rw [hMove] at hConstraint
  have hX := (hConstraint A' hA'Lie hA'r).1
  change retainedLinearisingConstraint Ω U (retainedCriticalTransform d A') =
    retainedLinearisingAverage Ω U A' at hX
  rw [hT] at hX
  have h' := retained_real_preimage_of_remainder hG Ω U J A A' hA hH hC hEq hX.symm
  exact ⟨A', h'.1, hT, h'.2.2 hGauge hKH, h'.2.1, hV, hNorm⟩



private theorem retained_critical_reconstruction_of_fixed (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (b : Rows) (W : Forms) :
    let J := current (aC S) hG U
    let B := retainedCriticalLiftZero hG U b
    let Bₗ := retainedLieProjection hG B
    let Wₗ := retainedLieProjection hG W
    P[hG] B = B → P[hG] W = W → 𝑛[U, B] ≤ a₄ → 𝑛[U, W] ≤ a₄ →
    retainedDivergenceFixedMapZero hG Ω U J d.D Bₗ Wₗ = W →
    retainedCriticalTransform d (W + B) = retainedCriticalSolution d b := by
  intro J B Bₗ Wₗ hPB hPW hBn hWn hMap
  have lie_val (X : Forms) (hX : P[hG] X = X) : (retainedLieProjection hG X).val = X := by
    have hl : X ∈ lieForms hG := by
      intro i x
      exact hX ▸ QLieC.piF1_mem hG (S.ef ⁻¹' Ω) X i x
    exact congrArg Subtype.val (retainedLieProjection_self hG ⟨X, hl⟩)
  let n := landauFieldNorm U (fun _ => 1)
  have hBval : Bₗ.val = B := lie_val B hPB
  have hWval : Wₗ.val = W := lie_val W hPW
  have hBnₗ : n Bₗ.val ≤ a₄ := (congrArg n hBval).trans_le hBn
  have hWnₗ : n Wₗ.val ≤ a₄ := (congrArg n hWval).trans_le hWn
  have hEqₗ : retainedDivergenceFixedMapZero hG Ω U J d.D Bₗ Wₗ = Wₗ.val := hMap.trans hWval.symm
  have hBall := (d.fixed Bₗ hBnₗ).1
  unfold RetainedDivergenceFixedOnBall at hBall
  dsimp only at hBall
  have hf : W = d.F₀ Bₗ := hWval.symm.trans (hBall.2.2.2.2.1 Wₗ hWnₗ hEqₗ)
  change retainedCriticalTransform d (W + B) = retainedCriticalTransform d (d.F₀ Bₗ + B)
  exact congrArg (fun X => retainedCriticalTransform d (X + B)) hf
/-- The physical critical converse, after the actual fixed-data curve
has supplied the first variation in the real kernel. -/
theorem retained_critical_converse_of_variation (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ a q : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hBH : 0 ≤ B_H) (hq : 0 ≤ q)
    (ha₃ : a ≤ retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B / 4)
    (ha₄ : (2 + 2 * q * B_H) * a ≤ a₄)
    (hH : ∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x,
      retainedLinearisingHpi hG Ω U (current (aC S) hG U) ν i x ∈ G.lie)
    (hC : ∀ B : Forms, (∀ i x, B i x ∈ G.lie) → 𝑣[B] ≤ a →
      ∀ c, retainedConstraintRemainder Ω U B c ∈ G.lie)
    (hKH : retainedFunctionalGauge hG Ω U ∘ₗ retainedLinearisingHpi hG Ω U (current (aC S) hG U) = 0)
    (hQreal : ∀ B : Forms, (∀ i x, B i x ∈ G.lie) → ∀ c, Q[U] B c ∈ G.lie)
    (hQ : ∀ B : Forms, P[hG] B = B → ∀ c : retainedLayerBonds S Ω, Q[U] B c.val ∈ G.lieC)
    (hQbound : ∀ B : Forms, (∀ i x, B i x ∈ G.lie) → 𝑣[B] ≤ 2 * a →
      retainedLinearisingLayerNorm Ω (fun _ => 1) (retainedLinearisingAverage Ω U B) ≤ q * 𝑣[B]) :
    let J := current (aC S) hG U
    let F := cinv P[hG] Δₐ[hG, U]
    let T := dirichletGcOperator hG Ω U J
    let N₀ := retainedPotentialGradient hG (fun X : Lie[hG] => retainedPotential hG Ω U J d.D X.val)
    IsUnit (ckern P[hG] Δₐ[hG, U]) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U F (ΩD := Ω))) →
    IsUnit (ckern P[hG] T) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (cinv P[hG] T) (ΩD := Ω))) →
    (∀ A' : Forms, (∀ i x, A' i x ∈ G.lie) → 𝑣[A'] ≤ 2 * a → 𝑛[U, A'] ≤ 2 * a →
      CriticalField S hG (AverageHolo.moveC U (aC S • retainedCriticalTransform d A')) →
      ∀ δ : Forms, (∀ i x, δ i x ∈ G.lie) → Q[U] δ = 0 →
        ⟪δ, J + (hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG Ω U J) A' +
          N₀ (retainedLieProjection hG A')⟫ = 0) →
    ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → retainedFunctionalGauge hG Ω U A = 0 →
      𝑛[U, A] ≤ a → CriticalField S hG (AverageHolo.moveC U (aC S • A)) →
      A = retainedCriticalSolution d (retainedLinearisingConstraint Ω U A) := by
  intro J F T N₀ hUF hLF hUT hLT hCrit A hA hAreg hAₙ hAcrit
  have hV : 𝑣[A] ≤ a := (le_max_left _ _).trans hAₙ
  obtain ⟨A', hA', hTA, hA'rg, hXA, hA'v, hA'ₙ⟩ :=
    retained_critical_real_preimage hG U d A hA hAreg (hV.trans ha₃) hH (hC A hA hV) hKH
  have hTwoa : 0 ≤ a := (landauFieldNorm_nonneg U _ (fun _ => zero_le_one) A).trans hAₙ
  have hA'v₂ : 𝑣[A'] ≤ 2 * a := hA'v.trans (mul_le_mul_of_nonneg_left hV (by norm_num))
  have hA'ₙ₂ : 𝑛[U, A'] ≤ 2 * a := hA'ₙ.trans (mul_le_mul_of_nonneg_left hAₙ (by norm_num))
  have hA'crit : CriticalField S hG (AverageHolo.moveC U (aC S • retainedCriticalTransform d A')) := by
    rwa [hTA]
  have hA'P : P[hG] A' = A' :=
    retained_critical_torus_piF1 hG A' (fun i x => G.lie_subset_lieC (hA' i x))
  obtain ⟨hPB, hPW, hMap⟩ := retained_critical_fixed_map_of_variation hG U d.D A' hA'P hA'rg
    hQreal hQ hUF hLF hUT hLT (hCrit A' hA' hA'v₂ hA'ₙ₂ hA'crit)
  let b := retainedLinearisingAverage Ω U A'
  let B := retainedCriticalLiftZero hG U b
  let W := A' - B
  have hb : ∀ c, b c ∈ G.lieC := hQ A' hA'P
  have hbNorm : retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ 2 * q * a := by
    apply (hQbound A' hA' hA'v₂).trans
    exact (mul_le_mul_of_nonneg_left hA'v₂ hq).trans_eq (by ring)
  have hB : 𝑛[U, B] ≤ 2 * q * B_H * a := by
    apply ((d.lift_bound b hb).1).trans
    exact (mul_le_mul_of_nonneg_left hbNorm hBH).trans_eq (by ring)
  have hBn : 𝑛[U, B] ≤ a₄ := by
    apply hB.trans
    exact (le_add_of_nonneg_left (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hTwoa)).trans
      ((by ring : 2 * a + 2 * q * B_H * a = (2 + 2 * q * B_H) * a) ▸ ha₄)
  have hWn : 𝑛[U, W] ≤ a₄ := by
    apply (landauFieldNorm_sub_le U _ (fun _ => zero_le_one) A' B).trans
    exact (add_le_add hA'ₙ₂ hB).trans (by rw [← add_mul]; exact ha₄)
  calc
    A = retainedCriticalTransform d A' := hTA.symm
    _ = retainedCriticalTransform d (W + B) := congrArg (retainedCriticalTransform d) (sub_add_cancel A' B).symm
    _ = retainedCriticalSolution d b := retained_critical_reconstruction_of_fixed hG U d b W hPB hPW hBn hWn hMap
    _ = _ := congrArg (retainedCriticalSolution d) hXA

end

end CoreLean.WalkLocal