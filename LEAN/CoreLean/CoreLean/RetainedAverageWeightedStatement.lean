module

public import CoreLean.RetainedKernelInverseTheorem

@[expose] public section

/-! Physical statement of the layer-average estimates in weighted norms. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump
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

/-- The arbitrary positive weight from the global bounds. -/
def RetainedAverageWeight (δ₀ : ℝ) (w : Bp S → ℝ) : Prop :=
  (∀ y, 0 < w y) ∧ ∀ y z, w y ≤ Real.exp (δ₀ / 8 * dB S y z) * w z

/-- The weighted factor on a fine positive bond of order σ. -/
def retainedAverageFineWeight (w : Bp S → ℝ) (σ : ℝ) (x : Fine) : ℝ :=
  w ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ * vectorBlockSpacing S x ^ (-σ)

/-- The weighted factor on a layer bond of order σ. -/
def retainedAverageLayerWeight (w : Bp S → ℝ) (σ : ℝ) (c : Layer) : ℝ :=
  w (layerInitialCenter c) * c.ac ^ (-σ)

/-- The weight loss and the scaled block-entry coefficient. -/
def retainedAverageWeightLoss (δ₀ : ℝ) : ℝ := (S.L : ℝ) ^ 3 * Real.exp (δ₀ * S.L)

def retainedAverageEntryConstant (δ₀ C_Q : ℝ) : ℝ :=
  32 * (N : ℝ) * C_Q * retainedAverageWeightLoss S δ₀ ^ 2

/-- The local analytic inputs on the physical layer row. The first
bound comes from relative-average order, and the second from the
average kernel bound. -/
structure RetainedAverageLocalBounds (U : Config N (SequenceAverages.N0 S)) (C_Q : ℝ) : Prop where
  nonneg : 0 ≤ C_Q
  sup_bound : ∀ (A : Forms) (c : Layer) (M : ℝ), 0 ≤ M →
    (∀ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖ ≤ M) → ‖Q[U] A c‖ ≤ 2 * M
  kernel_bound : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
    ‖Qat S U A q‖ ≤ C_Q * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
      ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖

/-- The Green response in the two physical weighted orders. The
pointwise form quantifies over all bounds for the input supremum. -/
def RetainedAverageGreenBound (δ₀ : ℝ) (F : Module.End ℂ Forms) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ w : Bp S → ℝ, RetainedAverageWeight S δ₀ w →
    ∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, retainedAverageFineWeight S w (-3) x * ‖A i x‖ ≤ M) →
      ∀ i x, retainedAverageFineWeight S w (-1) x * ‖F A i x‖ ≤ B * M

/-- The three weighted layer-average estimates, including the scaled
Hilbert-space Schur bound on every retained layer subset. The Schur
estimate uses the determining-site summation threshold. -/
structure RetainedAverageWeighted {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (δ₀ C_Q : ℝ) : Prop where
  support_comparison : ∀ (w : Bp S → ℝ), RetainedAverageWeight S δ₀ w →
    ∀ σ : ℝ, |σ| ≤ 3 → ∀ (c : Layer) (b : Fine × Fin 4), b ∈ layerAverageSupport S c →
      retainedAverageFineWeight S w σ b.1 ≤
        retainedAverageWeightLoss S δ₀ * retainedAverageLayerWeight S w σ c ∧
      retainedAverageLayerWeight S w σ c ≤
        retainedAverageWeightLoss S δ₀ * retainedAverageFineWeight S w σ b.1
  weighted_bounds : ∀ (w : Bp S → ℝ), RetainedAverageWeight S δ₀ w →
    ∀ σ : ℝ, |σ| ≤ 3 →
      (∀ (A : Forms) (M : ℝ), 0 ≤ M →
        (∀ i x, retainedAverageFineWeight S w σ x * ‖A i x‖ ≤ M) →
        ∀ c, retainedAverageLayerWeight S w σ c * ‖Q[U] A c‖ ≤
          2 * retainedAverageWeightLoss S δ₀ * M) ∧
      (∀ (ν : Layer → Mat) (M : ℝ), 0 ≤ M →
        (∀ c, retainedAverageLayerWeight S w σ c * ‖ν c‖ ≤ M) →
        ∀ i x, retainedAverageFineWeight S w σ x * ‖Qstar[U] ν i x‖ ≤
          16 * (N : ℝ) * C_Q * retainedAverageWeightLoss S δ₀ * M)
  scaled_entry : ∀ (F : Module.End ℂ Forms) (B : ℝ), RetainedAverageGreenBound S δ₀ F B →
    ∀ (c p : Layer) (Z : Mat), ‖scaledLayerAverageGreenEntry S U F c p Z‖ ≤
      retainedAverageEntryConstant (N := N) S δ₀ C_Q * B *
        Real.exp (-(δ₀ / 8 * dB S (layerInitialCenter c) (layerInitialCenter p))) * ‖Z‖
  conjugated_norm : ∀ (F : Module.End ℂ Forms) (B : ℝ), RetainedAverageGreenBound S δ₀ F B →
    S.toContSeq.r1 (1 / 2) (δ₀ / 8) ≤ RM →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (θ : ℝ), 0 ≤ θ → θ ≤ δ₀ / 16 → ∀ y : Bp S,
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) θ (fun c : retainedLayerBonds S ΩD =>
        dB S (layerInitialCenter c.val) y) (retainedLayerGreenKernel hG (ΩD := ΩD) U F))
        (4 * Real.sqrt N * retainedAverageEntryConstant (N := N) S δ₀ C_Q *
          S.toContSeq.c1 (1 / 2) (δ₀ / 8) * B)

end

end CoreLean.WalkLocal
