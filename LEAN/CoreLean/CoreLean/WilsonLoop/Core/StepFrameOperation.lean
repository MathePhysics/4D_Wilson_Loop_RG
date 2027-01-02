module

public import CoreLean.WilsonLoop.Core.StepWorldFrame

@[expose] public section

/-!
# The Numbers of the Frame of a Step which an Operation Reads

The operation `𝐑` reads the radii of the pairs, the bounds of the roots and of the backgrounds in the layers, and the exponent of the pairs (Core, `def:evaluation-pairs`, `prop:history-regular`, `def:chain-pair`).

* `StepFrame.HasOperationRadii`: these conditions, for a factor `f`, a number `c` of the radii of the boundary fields and of the anchors, and the constants `ϖ`, `C_J`, `C_α`, and `K_reg` of the regularity.
* `ThresholdStage.frame_hasOperationRadii`: the frame of the step has them.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The numbers of a frame which an operation reads** (Core, `def:evaluation-pairs`, `prop:history-regular`, `def:chain-pair`): the radii of the pairs are those of the thresholds, divided by the factor `f`, with the number `ϖ` of the regularity; the plaquettes of the critical gauge fields and the
bounds of the backgrounds in the layers are small against the numbers of the regularity; and the exponent of the pairs is `1/2`. -/
structure StepFrame.HasOperationRadii (Φ : StepFrame C G) (f c ϖ CJ Cα Kreg : ℝ) : Prop where
  hasClass : Φ.HasClass
  pairNums : 1 ≤ C.k → Nonempty (StepPairNums Φ)
  radii_eq : Φ.ρ = Φ.s.radii C.k f c (1 / 2) (1 / 8) CJ Cα ϖ Kreg
  /-- The averages use the mean transports `m` (Core, `def:transports`). -/
  mean : Φ.c.historyTests.UsesMeanTransports
  exponent : Φ.Q₀.βd = 1 / 2
  anchor : ∀ i ≤ C.k, Φ.c.collection.ρ₂ i = c * (Φ.s.α₀ i / f)
  /-- The plaquettes of the critical gauge fields (Core, `def:evaluation-pairs`(i)). -/
  critical : ∀ l, Φ.αr l ≤ Φ.ρ.reg l
  /-- The backgrounds of the terms in the layers (Core, `prop:history-regular`(ii)). The factor `L²` is for the plaquettes which start in a layer and have a corner in the layer before it. -/
  layers : ∀ m ≤ C.k, ∀ l ≤ m, 64 * Kreg * (C.L : ℝ) ^ 2 * Φ.lay m l ≤ Φ.ρ.reg l
  /-- The data of the terms (Core, `prop:history-regular`(i)). -/
  data_eq : ∀ j, Φ.δd j = Φ.c.historyTests.newDataConstant (Φ.s.ε j)

namespace ThresholdStage

variable {κ : ℝ} {S : ActionStage G C.L κ C.eM} {D : ThresholdData} {κ₀ b : ℝ} (T : ThresholdStage S D κ₀ b)
  {op : ℕ → ROperationParams} {s₀ : ℝ} {nb : BaseNumbers} {s : StepNumbers}

/-- **The frame of the step has the numbers which an operation reads.** -/
theorem frame_hasOperationRadii (hF : T.Facts s) (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) (𝓕 : RelicClasses N C) (ℓr : ℝ) (hsize : 20 * C.M * C.L ^ C.k < C.size) :
    (T.frame s hα 𝓕 ℓr op s₀ nb).HasOperationRadii T.f T.cρ (T.cr / (32 * T.Kτ)) T.CJ T.Cα (32 * T.Kτ) := by
  have hKτ : 1 ≤ T.Kτ := T.Kτ_eq ▸ S.roots.2.1
  have hKreg : 0 < 32 * T.Kτ := by linarith only [hKτ]
  have hreg (l : ℕ) : (T.rad s).reg l = T.cr / (32 * T.Kτ) * (s.α₀ (min l C.k) / T.f) := rfl
  have hε (l : ℕ) : 0 < s.ε (min l C.k) := (hF.pos (min l C.k) (min_le_right l C.k)).2.2.1
  refine ⟨T.hasClass hF hα 𝓕 ℓr (T.frame s hα 𝓕 ℓr op s₀ nb).D₀ hsize, fun hk ↦ ⟨T.pairNums hF hα 𝓕 ℓr (T.frame s hα 𝓕 ℓr op s₀ nb).D₀ hk⟩, rfl, rfl, (pd_spec S).2.1.trans S.βd_eq, fun i hi ↦ ?_, fun l ↦ ?_, fun m hm l hl ↦ ?_, fun _ ↦ rfl⟩
  · show T.cρ * (s.α₀ (min i C.k) / T.f) = T.cρ * (s.α₀ i / T.f)
    rw [min_eq_left hi]
  · show T.Kα * s.ε (min l C.k) ≤ (T.rad s).reg l
    have h₁ : T.Kτ * (T.Kα * s.ε (min l C.k)) ≤ 1 / 16 * (T.rad s).reg l := T.critical_le hF l
    have h₂ : 0 ≤ T.Kα * s.ε (min l C.k) := (mul_pos T.Kα_pos (hε l)).le
    have h₃ : 1 * (T.Kα * s.ε (min l C.k)) ≤ T.Kτ * (T.Kα * s.ε (min l C.k)) := mul_le_mul_of_nonneg_right hKτ h₂
    have h₄ : 0 < (T.rad s).reg l := T.reg_pos hF l
    linarith only [h₁, h₃, h₄]
  · have hlk : min l C.k = l := min_eq_left (hl.trans hm)
    have h₁ : layerBound (S := S) s C.k m l * (C.spacing 0 / C.spacing l) ^ 2 ≤ T.Kα * s.ε (min l C.k) * (C.spacing 0 / C.spacing l) ^ 2 := T.layerBound_le hF hm le_rfl hl
    have h₂ : 0 < (C.spacing 0 / C.spacing l) ^ 2 := pow_pos (div_pos (C.spacing_pos 0) (C.spacing_pos l)) 2
    have h₃ : layerBound (S := S) s C.k m l ≤ T.Kα * s.ε (min l C.k) := le_of_mul_le_mul_right h₁ h₂
    have h₄ : 16 * (T.Kτ * T.Kα) * T.f * (32 * T.Kτ) * (128 * (C.L : ℝ) ^ 2) * s.ε (min l C.k) ≤ T.cr * T.Kε * s.ε (min l C.k) := mul_le_mul_of_nonneg_right T.Kε_layers (hε l).le
    have h₅ : T.cr * (T.Kε * s.ε (min l C.k)) ≤ T.cr * s.α₀ (min l C.k) := mul_le_mul_of_nonneg_left (hF.ε_le (min l C.k) (min_le_right l C.k)) T.cr_pos.le
    have h₆ : 0 ≤ 64 * (32 * T.Kτ) * (C.L : ℝ) ^ 2 := by positivity
    show 64 * (32 * T.Kτ) * (C.L : ℝ) ^ 2 * layerBound (S := S) s C.k m l ≤ (T.rad s).reg l
    refine (mul_le_mul_of_nonneg_left h₃ h₆).trans ?_
    rw [hreg, div_mul_div_comm, le_div_iff₀ (mul_pos hKreg T.f_pos)]
    linarith only [h₄, h₅]

end ThresholdStage

end CoreLean.WilsonLoop

end
