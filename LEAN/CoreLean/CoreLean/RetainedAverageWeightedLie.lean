module

public import CoreLean.RetainedAverageWeightedInitial

@[expose] public section

/-! The layer estimates with a Green bound posed only on the
complexified Lie algebra. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SmallFieldBlocks SFBounds
  BlockFormDirichlet ConcretePairing SequenceOperators
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Layer" => LBond S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qstar[" U "]" => QseqStar S (fun _ => True) logM U
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The transpose restricted to the physical complexified Lie space. -/
def retainedAverageLieTranspose {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) : (Layer → Mat) →ₗ[ℂ] Forms :=
  piF1 hG (Set.univ : Set Fine) ∘ₗ Qstar[U]

/-- The projected transpose is the adjoint for the physical trace pairing
on Lie-valued fine forms. -/
theorem retainedAverageLieTranspose_spec {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (ν : Layer → Mat) (A : Forms)
    (hA : ∀ i x, A i x ∈ G.lieC) :
    pairForm1 (a0 S : ℂ) (retainedAverageLieTranspose S hG U ν) A =
      pairLB S N ν (Q[U] A) := by
  have hA' : piF1 hG Set.univ A = A := by
    funext i x
    have hx : x ∈ bondsOf (Set.univ : Set Fine) i := ⟨Set.mem_univ _, Set.mem_univ _⟩
    simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx]
    exact RelativeAverage.piProj_self hG (hA i x)
  rw [retainedAverageLieTranspose, LinearMap.comp_apply, CriticalSequence.piF1_symm, hA',
    QseqStar_spec]

/-- The ambient representative of a Green operator on Lie-valued sources. -/
def retainedAverageLieGreen {G : GaugeGroup N} (hG : G.LieInput) (F : Module.End ℂ Forms) :
    Module.End ℂ Forms :=
  F ∘ₗ piF1 hG (Set.univ : Set Fine)

/-- The weighted Green input only on the physical Lie-valued forms. -/
def RetainedAverageLieGreenBound (G : GaugeGroup N) (δ₀ : ℝ) (F : Module.End ℂ Forms) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ w : Bp S → ℝ, RetainedAverageWeight S δ₀ w →
    ∀ (A : Forms) (M : ℝ), 0 ≤ M → (∀ i x, A i x ∈ G.lieC) →
      (∀ i x, retainedAverageFineWeight S w (-3) x * ‖A i x‖ ≤ M) →
      ∀ i x, retainedAverageFineWeight S w (-1) x * ‖F A i x‖ ≤ B * M

/-- The physical transpose and Green estimates restricted to the Lie space. -/
structure RetainedAverageWeightedOnLie {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (δ₀ C_Q : ℝ) : Prop where
  transpose_bound : ∀ (w : Bp S → ℝ), RetainedAverageWeight S δ₀ w →
    ∀ σ : ℝ, |σ| ≤ 3 → ∀ (ν : Layer → Mat) (M : ℝ), 0 ≤ M →
      (∀ c, retainedAverageLayerWeight S w σ c * ‖ν c‖ ≤ M) →
      ∀ i x, retainedAverageFineWeight S w σ x *
        ‖retainedAverageLieTranspose S hG U ν i x‖ ≤
          16 * (N : ℝ) * C_Q * retainedAverageWeightLoss S δ₀ * M
  scaled_entry : ∀ (F : Module.End ℂ Forms) (B : ℝ), RetainedAverageLieGreenBound S G δ₀ F B →
    ∀ (c p : Layer) (Z : Mat),
      ‖scaledLayerAverageGreenEntry S U (retainedAverageLieGreen S hG F) c p Z‖ ≤
        retainedAverageEntryConstant (N := N) S δ₀ C_Q * B *
          Real.exp (-(δ₀ / 8 * dB S (layerInitialCenter c) (layerInitialCenter p))) * ‖Z‖
  conjugated_norm : ∀ (F : Module.End ℂ Forms) (B : ℝ), RetainedAverageLieGreenBound S G δ₀ F B →
    S.toContSeq.r1 (1 / 2) (δ₀ / 8) ≤ RM →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (θ : ℝ), 0 ≤ θ → θ ≤ δ₀ / 16 → ∀ y : Bp S,
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) θ (fun c : retainedLayerBonds S ΩD =>
        dB S (layerInitialCenter c.val) y)
        (retainedLayerGreenKernel hG (ΩD := ΩD) U (retainedAverageLieGreen S hG F)))
        (4 * Real.sqrt N * retainedAverageEntryConstant (N := N) S δ₀ C_Q *
          S.toContSeq.c1 (1 / 2) (δ₀ / 8) * B)

variable {S}

private theorem retainedAverage_lie_transpose_site {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) {C_Q : ℝ} (hLocal : RetainedAverageLocalBounds S U C_Q)
    (ν : Layer → Mat) (i : Fin 4) (x : Fine) :
    ‖retainedAverageLieTranspose S hG U ν i x‖ ≤
      (N : ℝ) * C_Q * ∑ c ∈ layerAveragesThrough S x i, ‖ν c‖ := by
  have hx : x ∈ bondsOf (Set.univ : Set Fine) i := ⟨Set.mem_univ _, Set.mem_univ _⟩
  let Y := Qstar[U] ν i x
  have hEq : retainedAverageLieTranspose S hG U ν i x = piProj hG Y := by
    change piF1 hG Set.univ (Qstar[U] ν) i x = _
    simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx, Y]
  rw [hEq]
  calc
    _ ≤ Real.sqrt N * hs (piProj hG Y) := opNorm_le_sqrt_mul_hs _
    _ ≤ Real.sqrt N * hs Y := mul_le_mul_of_nonneg_left (hs_proj_le hG _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt N * (Real.sqrt N * C_Q * ∑ c ∈ layerAveragesThrough S x i, ‖ν c‖) :=
      mul_le_mul_of_nonneg_left
        (qseqStar_site_hs_le_of_rows S U hLocal.nonneg hLocal.kernel_bound ν i x) (Real.sqrt_nonneg _)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

set_option maxHeartbeats 2100000 in
/-- The projected physical transpose and the Lie-only Green estimate
with exactly the same coefficients as for matrix fields. -/
theorem retained_average_weighted_on_lie_of_local {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) {δ₀ C_Q : ℝ} (hδ : 0 < δ₀)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hLocal : RetainedAverageLocalBounds S U C_Q) :
    RetainedAverageWeightedOnLie S hG U δ₀ C_Q := by
  have hWeighted {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ₀ w) {σ : ℝ} (hσ : |σ| ≤ 3) :=
    retainedAverage_weighted_bounds_of_transpose U hδ.le hRM hLocal
      (retainedAverageLieTranspose S hG U) (retainedAverage_lie_transpose_site hG U hLocal) hw hσ
  have hEntry (F : Module.End ℂ Forms) (B : ℝ) (hF : RetainedAverageLieGreenBound S G δ₀ F B)
      (c p : Layer) (Z : Mat) :
      ‖scaledLayerAverageGreenEntry S U (retainedAverageLieGreen S hG F) c p Z‖ ≤
        retainedAverageEntryConstant (N := N) S δ₀ C_Q * B *
          Real.exp (-(δ₀ / 8 * dB S (layerInitialCenter c) (layerInitialCenter p))) * ‖Z‖ := by
    apply retainedAverage_scaled_entry_of_layer_response U hδ.le (retainedAverageLieGreen S hG F)
      B _ c p Z
    intro w hw ν M hM hν p
    let E := retainedAverageWeightLoss S δ₀
    let T := 16 * (N : ℝ) * C_Q * E * M
    let f := retainedAverageLieTranspose S hG U ν
    have hT : 0 ≤ T := by dsimp only [T, E, retainedAverageWeightLoss]; positivity [hLocal.nonneg]
    have hf (i : Fin 4) (x : Fine) : f i x ∈ G.lieC :=
      QLieC.piF1_mem hG Set.univ (Qstar[U] ν) i x
    have hInput := (hWeighted hw (by norm_num : |(-3 : ℝ)| ≤ 3)).2 ν M hM hν
    have hV := hF.2 w hw f T hT hf hInput
    have hOutput := (hWeighted hw (by norm_num : |(-1 : ℝ)| ≤ 3)).1 (F f) (B * T)
      (mul_nonneg hF.1 hT) hV p
    exact hOutput.trans_eq (by dsimp only [retainedAverageEntryConstant, T, E]; ring)
  exact ⟨fun _ hw _ hσ => (hWeighted hw hσ).2, hEntry,
    fun F B hF hSum => retainedAverage_conjugated_norm_of_entries hG U hδ hRM hSum hLocal.nonneg
      (retainedAverageLieGreen S hG F) B hF.1 (hEntry F B hF)⟩

/-- The weighted average lemma under its initial local hypotheses,
including the Lie-only physical adjoint and Green estimates. -/
theorem retained_average_weighted_lie_of_initial {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ α₁ : LBond S → ℝ),
        (∀ c, 0 ≤ α₀ c ∧ 0 ≤ α₁ c ∧ α₀ c ≤ c₀ ∧ α₁ c ≤ c₀) →
        (∀ c, Nonempty (RetainedAverageInitialData S G U c (α₀ c) (α₁ c))) →
        ∀ δ₀ C_Q : ℝ, 0 < δ₀ → 2 ≤ C_Q →
          4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        RetainedAverageWeighted S hG U δ₀ C_Q ∧ RetainedAverageWeightedOnLie S hG U δ₀ C_Q := by
  obtain ⟨c₀, hc₀, hLocal⟩ := retainedAverage_local_of_initial G hGc h hh
  refine ⟨c₀, hc₀, fun S hSeq U α₀ α₁ hsmall hd _ C_Q hδ hCQ hRM => ?_⟩
  have h := hLocal S hSeq U α₀ α₁ hsmall hd C_Q hCQ
  exact ⟨retained_average_weighted_of_local hG U hδ hRM h,
    retained_average_weighted_on_lie_of_local hG U hδ hRM h⟩

end

end CoreLean.WalkLocal