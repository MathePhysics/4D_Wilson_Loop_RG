import CoreLean.ParamFieldF

/-!
# The homogeneity of the norms of a triple

The local Hölder norm and the layer norm are homogeneous (`landauLocalHolderNorm_smul`,
`retainedTripleSetLayerNorm_smul`), and the response norm is positively homogeneous along real multiples
(`retainedTripleResponseNorm_real_smul`); with its subadditivity it is a sublinear functional, so that the mean value
inequality `sublinear_image_sub_le` applies to it.
-/

open scoped Classical Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete Transports Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- A supremum of the norms of a multiple is the multiple of the supremum. -/
private theorem sSup_norm_smul {α : Type*} (c : ℂ) (P : α → Prop) (a : α → ℝ) (g : α → ℝ)
    (hg : ∀ x, g x = ‖c‖ * a x) :
    sSup {t | ∃ x, P x ∧ t = g x} = ‖c‖ * sSup {t | ∃ x, P x ∧ t = a x} := by
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (norm_nonneg c)]
  congr 1
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨a x, ⟨x, hx, rfl⟩, by simp only [hg, smul_eq_mul]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp only [hg, smul_eq_mul]⟩

/-- **The local Hölder norm is homogeneous.** -/
theorem landauLocalHolderNorm_smul {ι : Type*} (V : Cfg) (w : Bp S → ℝ) (β σ : ℝ) (c : ℂ) (f : ι → Fine → Mat) :
    landauLocalHolderNorm V w β σ (c • f) = ‖c‖ * landauLocalHolderNorm V w β σ f := by
  unfold landauLocalHolderNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  congr 1
  funext y
  dsimp only
  have hv : sSup {t | ∃ i x, x ∈ {x : Fine | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧ t = ‖(c • f) i x‖} =
      ‖c‖ * sSup {t | ∃ i x, x ∈ {x : Fine | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧ t = ‖f i x‖} := by
    have h := sSup_norm_smul c (fun p : ι × Fine => p.2 ∈ {x : Fine | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1})
      (fun p => ‖f p.1 p.2‖) (fun p => ‖(c • f) p.1 p.2‖) (fun p => by simp only [Pi.smul_apply, norm_smul])
    convert h using 2 <;> first
      | (ext t; simp only [Set.mem_ofPred_eq, Prod.exists])
      | (congr 1; ext t; simp only [Set.mem_ofPred_eq, Prod.exists])
  have hm : sSup {t | ∃ i x x' path, x ∈ {x : Fine | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧
      x' ∈ {x : Fine | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) * ‖Ad (V.hol path) ((c • f) i x') - (c • f) i x‖} =
      ‖c‖ * sSup {t | ∃ i x x' path, x ∈ {x : Fine | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧
      x' ∈ {x : Fine | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) * ‖Ad (V.hol path) (f i x') - f i x‖} := by
    have h := sSup_norm_smul c
      (fun p : ι × Fine × Fine × List (Bond (SequenceAverages.N0 S)) =>
        p.2.1 ∈ {x : Fine | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧
        p.2.2.1 ∈ {x : Fine | Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1} ∧ p.2.1 ≠ p.2.2.1 ∧
        Blocks.d1 p.2.1 p.2.2.1 ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest p.2.1 p.2.2.1 p.2.2.2)
      (fun p => ((Blocks.d1 p.2.1 p.2.2.1 : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
        ‖Ad (V.hol p.2.2.2) (f p.1 p.2.2.1) - f p.1 p.2.1‖)
      (fun p => ((Blocks.d1 p.2.1 p.2.2.1 : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
        ‖Ad (V.hol p.2.2.2) ((c • f) p.1 p.2.2.1) - (c • f) p.1 p.2.1‖)
      (fun p => by simp only [Pi.smul_apply, Ad_smul, ← smul_sub, norm_smul]; ring)
    convert h using 2 <;> first
      | (ext t; simp only [Set.mem_ofPred_eq, Prod.exists, and_assoc])
      | (congr 1; ext t; simp only [Set.mem_ofPred_eq, Prod.exists, and_assoc])
  rw [hv, hm]
  ring

/-- **The layer norm is homogeneous.** -/
theorem retainedTripleSetLayerNorm_smul (Z : Set Torus) (w : Bp S → ℝ) (c : ℂ)
    (ν : retainedTripleSetRows Z → Mat) :
    retainedTripleSetLayerNorm Z w (c • ν) = ‖c‖ * retainedTripleSetLayerNorm Z w ν := by
  unfold retainedTripleSetLayerNorm
  have h := sSup_norm_smul c (fun _ : retainedTripleSetRows Z => True)
    (fun b => retainedAverageLayerWeight S w (-1) b.val * ‖ν b‖)
    (fun b => retainedAverageLayerWeight S w (-1) b.val * ‖(c • ν) b‖)
    (fun b => by simp only [Pi.smul_apply, norm_smul]; ring)
  convert h using 2 <;> first
    | (ext t; simp only [Set.mem_ofPred_eq, true_and])
    | (congr 1; ext t; simp only [Set.mem_ofPred_eq, true_and])

/-- The response norm of a multiple is at most the multiple. -/
theorem retainedTripleResponseNorm_smul_le (V : Cfg) (w : Bp S → ℝ) (β : ℝ) (c : ℂ) (A : Forms) :
    retainedTripleResponseNorm V w β (c • A) ≤ ‖c‖ * retainedTripleResponseNorm V w β A := by
  unfold retainedTripleResponseNorm retainedDivergenceOperatorGradientNorm
  have e : (fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 ((c • A) i.2)) =
      c • fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (A i.2) := by
    funext i
    exact CoreLean.WalkFamilies.Dfw_smul (aC S) V i.1 c (A i.2)
  rw [e, landauLocalHolderNorm_smul, mul_add]
  exact add_le_add (landauFieldNorm_smul_le V w c A) le_rfl

/-- **The response norm is positively homogeneous along real multiples.** -/
theorem retainedTripleResponseNorm_real_smul (V : Cfg) (w : Bp S → ℝ) (β : ℝ) {c : ℝ} (hc : 0 < c) (A : Forms) :
    retainedTripleResponseNorm V w β ((c : ℂ) • A) = c * retainedTripleResponseNorm V w β A := by
  have hn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h1 := retainedTripleResponseNorm_smul_le V w β (c : ℂ) A
  rw [hn] at h1
  have h2 := retainedTripleResponseNorm_smul_le V w β ((c : ℂ)⁻¹) ((c : ℂ) • A)
  rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_smul, norm_inv, hn] at h2
  have h3 : c * retainedTripleResponseNorm V w β A ≤ retainedTripleResponseNorm V w β ((c : ℂ) • A) := by
    have := mul_le_mul_of_nonneg_left h2 hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  exact le_antisymm h1 h3

/-- The response norm of `0` is `0`. -/
theorem retainedTripleResponseNorm_zero (V : Cfg) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β : ℝ) :
    retainedTripleResponseNorm V w β 0 = 0 := by
  have h1 := retainedTripleResponseNorm_smul_le V w β 0 (0 : Forms)
  rw [zero_smul, norm_zero, zero_mul] at h1
  have h2 := retainedTripleResponseNorm_add_le V w hw β 0 0
  rw [add_zero] at h2
  linarith only [h1, h2]

end CoreLean.WalkLocal
