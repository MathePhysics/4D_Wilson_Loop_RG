module

public import CoreLean.LAIIFC4
public import CoreLean.LAIIFC15
public import CoreLean.LAIIFC16

@[expose] public section

/-! # `FieldBounds` on a neighbourhood of configurations and fields

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": for a family of configurations `C(F)` whose values
are continuous at `F₀`, there are `ρ > 0` and `K'` such that a field `H₁` with the bounds `eq:cube-field` at `η` read at
`C(F')` gives every field `H` with `K'‖H − H₁‖ < η` the bounds at `3η` read at `C(F)`, for all `F`, `F'` within `ρ` of
`F₀` (`fieldBounds_nbhd`): the conjugations by `C(F)` and `C(F')` and by their short transports are within `ε` of those of
`C(F₀)` (`config_ad_eventually`), bounded by `K₀ + 1` with `K₀` the bound at `F₀` (`exists_Ad_bound`); the configuration
is moved by `FieldBounds.of_near_config_loc` with the loss `cfgConstK(K₀ + 1)·2ε·η/a_j ⩽ η`, and the field by
`FieldBounds.of_near_K` with the loss `K'‖H − H₁‖ < η`.
* `fieldBounds_nbhd`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`FieldBounds` on a neighbourhood of configurations and fields** (see the module documentation). -/
theorem fieldBounds_nbhd {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S) {P : Type*} [PseudoMetricSpace P]
    (C : P → Config N (SequenceAverages.N0 S)) (F₀ : P) (hC : ∀ μ x, ContinuousAt (fun F => C F μ x) F₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∃ K' : ℝ, 0 ≤ K' ∧ ∀ F F' : P, dist F F₀ < ρ → dist F' F₀ < ρ →
      ∀ H₁ H : Form1 N (SequenceAverages.N0 S), FieldBounds S X j (C F') β η H₁ → K' * ‖H - H₁‖ < η →
        FieldBounds S X j (C F) β (3 * η) H := by
  obtain ⟨K₀, hK₀1, hK₀U, hK₀γ⟩ := exists_Ad_bound (C F₀) (S.L ^ j)
  set K := K₀ + 1 with hKdef
  have hK1 : 1 ≤ K := by linarith only [hK₀1]
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hc0 : 0 ≤ cfgConstK K S j β := cfgConstK_nonneg (by linarith only [hK1]) S j β
  -- `ε ≤ 1` with `2 cfgConstK ε ≤ a_j`
  set ε := min 1 (sp S.L S.k j / (2 * cfgConstK K S j β + 1)) with hεdef
  have hden : 0 < 2 * cfgConstK K S j β + 1 := by linarith only [hc0]
  have hε0 : 0 < ε := lt_min one_pos (div_pos hsp hden)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεc : cfgConstK K S j β * (2 * ε) ≤ sp S.L S.k j := by
    have h1 : ε ≤ sp S.L S.k j / (2 * cfgConstK K S j β + 1) := min_le_right _ _
    rw [le_div_iff₀ hden] at h1
    have h2 : 0 ≤ ε := hε0.le
    have h3 : cfgConstK K S j β * (2 * ε) ≤ ε * (2 * cfgConstK K S j β + 1) := by
      have : 0 ≤ ε * 1 := by linarith only [h2]
      have e : ε * (2 * cfgConstK K S j β + 1) = cfgConstK K S j β * (2 * ε) + ε * 1 := by ring
      rw [e]; linarith only [this]
    linarith only [h3, h1]
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (config_ad_eventually hC (S.L ^ j) hε0)
  refine ⟨ρ, hρ, fbConstK K S j β, fbConstK_nonneg (by linarith only [hK1]) S j β, ?_⟩
  intro F F' hF hF' H₁ H hH₁ hH
  obtain ⟨hFU, hFγ⟩ := hball hF
  obtain ⟨hF'U, hF'γ⟩ := hball hF'
  -- the bounds of the conjugations by `C(F)` and `C(F')`
  have hbU : ∀ G' : P, (∀ μ x (Z : Mat), ‖Ad (C G' μ x) Z - Ad (C F₀ μ x) Z‖ ≤ ε * ‖Z‖) →
      ∀ μ x (Z : Mat), ‖Ad (C G' μ x) Z‖ ≤ K * ‖Z‖ := fun G' hd μ x Z => by
    have h1 := hd μ x Z
    have h2 := hK₀U μ x Z
    have h3 := norm_le_insert' (Ad (C G' μ x) Z) (Ad (C F₀ μ x) Z)
    have h4 : ε * ‖Z‖ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right hε1 (norm_nonneg Z)
    have e : K * ‖Z‖ = K₀ * ‖Z‖ + 1 * ‖Z‖ := by rw [hKdef]; ring
    rw [e]; linarith only [h1, h2, h3, h4]
  have hbγ : ∀ G' : P, (∀ γ : List (Bond (SequenceAverages.N0 S)), γ.length ≤ S.L ^ j → ∀ Z : Mat,
      ‖Ad ((C G').hol γ) Z - Ad ((C F₀).hol γ) Z‖ ≤ ε * ‖Z‖) →
      ∀ γ : List (Bond (SequenceAverages.N0 S)), γ.length ≤ S.L ^ j → ∀ Z : Mat,
        ‖Ad ((C G').hol γ) Z‖ ≤ K * ‖Z‖ := fun G' hd γ hγ Z => by
    have h1 := hd γ hγ Z
    have h2 := hK₀γ γ hγ Z
    have h3 := norm_le_insert' (Ad ((C G').hol γ) Z) (Ad ((C F₀).hol γ) Z)
    have h4 : ε * ‖Z‖ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right hε1 (norm_nonneg Z)
    have e : K * ‖Z‖ = K₀ * ‖Z‖ + 1 * ‖Z‖ := by rw [hKdef]; ring
    rw [e]; linarith only [h1, h2, h3, h4]
  -- the conjugations by `C(F)` and `C(F')` differ by at most `2ε`
  have hdU : ∀ μ x (Z : Mat), ‖Ad (C F μ x) Z - Ad (C F' μ x) Z‖ ≤ (2 * ε) * ‖Z‖ := fun μ x Z => by
    have e : Ad (C F μ x) Z - Ad (C F' μ x) Z =
        (Ad (C F μ x) Z - Ad (C F₀ μ x) Z) - (Ad (C F' μ x) Z - Ad (C F₀ μ x) Z) := by abel
    rw [e]
    have h1 := hFU μ x Z
    have h2 := hF'U μ x Z
    have h3 := norm_sub_le (Ad (C F μ x) Z - Ad (C F₀ μ x) Z) (Ad (C F' μ x) Z - Ad (C F₀ μ x) Z)
    have e2 : (2 * ε) * ‖Z‖ = ε * ‖Z‖ + ε * ‖Z‖ := by ring
    rw [e2]; linarith only [h1, h2, h3]
  have hdγ : ∀ γ : List (Bond (SequenceAverages.N0 S)), γ.length ≤ S.L ^ j → ∀ Z : Mat,
      ‖Ad ((C F).hol γ) Z - Ad ((C F').hol γ) Z‖ ≤ (2 * ε) * ‖Z‖ := fun γ hγ Z => by
    have e : Ad ((C F).hol γ) Z - Ad ((C F').hol γ) Z =
        (Ad ((C F).hol γ) Z - Ad ((C F₀).hol γ) Z) - (Ad ((C F').hol γ) Z - Ad ((C F₀).hol γ) Z) := by abel
    rw [e]
    have h1 := hFγ γ hγ Z
    have h2 := hF'γ γ hγ Z
    have h3 := norm_sub_le (Ad ((C F).hol γ) Z - Ad ((C F₀).hol γ) Z) (Ad ((C F').hol γ) Z - Ad ((C F₀).hol γ) Z)
    have e2 : (2 * ε) * ‖Z‖ = ε * ‖Z‖ + ε * ‖Z‖ := by ring
    rw [e2]; linarith only [h1, h2, h3]
  -- move the configuration, then the field
  have h1 := FieldBounds.of_near_config_loc (U := C F') (U' := C F) hK1 (by linarith only [hε0]) hN (hbU F' hF'U)
    (hbγ F hFγ) hdU hdγ hβ hH₁
  have hloss : cfgConstK K S j β * (2 * ε * (η / sp S.L S.k j)) ≤ η := by
    have e : cfgConstK K S j β * (2 * ε * (η / sp S.L S.k j)) = cfgConstK K S j β * (2 * ε) * η / sp S.L S.k j := by
      ring
    rw [e, div_le_iff₀ hsp]
    have := mul_le_mul_of_nonneg_right hεc hη.le
    linarith only [this]
  have h1' := h1.mono_h (h' := 2 * η) (by linarith only [hloss])
  have h2 := FieldBounds.of_near_K (H' := H) hK1 (hbU F hFU) (hbγ F hFγ) hβ h1'
  refine h2.mono_h ?_
  linarith only [hH]

end RetainedSmallField
end CoreLean
