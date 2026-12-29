module

public import CoreLean.WilsonLoop.Core.WilsonPartNumbers
public import CoreLean.WilsonLoop.Proof.BoxPairNumbers

/-!
# The numbers of `lem:wilson-configurations`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:wilson-configurations`.
`Core/WilsonPartNumbers.lean` has the lemma for `γ` small at given numbers of `thm:minimiser`, of
`lem:support-moved-minimiser` and of the box.  Here these numbers are chosen together, so that the
lemma holds without a hypothesis on them: the only smallness left is that of `a_⋆`, of the fields
and of the last coupling, in this order.

The numbers `Kd` are shared by the chain, the box and the background fields.  So the lemma holds for
all `Kd` in the range of `lem:support-moved-minimiser`, and all numbers of the box.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_isWilsonMoveConstants`:
  **`lem:wilson-configurations`** in the regime of `thm:minimiser`.
* `eventually_exists_hasSupportMovedMinimiser_isWilsonMoveConstants`, in the same namespace: so
  there are numbers for which it holds.

## References

* Core, `lem:wilson-configurations`, `prop:box-pair`, `lem:support-moved-minimiser`,
  `thm:minimiser`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {L : ℕ} {r : ℝ}

/-- **The configurations of the Wilson part at two pairs** (Core, `lem:wilson-configurations`),
for `γ` small and in the regime of `thm:minimiser`.  There is a constant `B₀` such that for the
numbers `K` of `thm:minimiser` beyond thresholds, for all `Kd` with bounded `C_d` and
`B₀ ≤ B₆ ≤ B` and with a large enough `C'_d`, every large block size `M_c` and all numbers `b` of
the box, there are numbers `C₂₄` of `prop:box-pair` and `K_⋄, C_m ≥ 1`, `c₀ > 0` with which the
lemma holds (`MinimiserConstants.IsWilsonMoveConstants`).  They depend on `L`, `G` and these numbers
only, and not on `a_⋆`, `M`, the admissible system, the label or the fields. -/
theorem eventually_exists_isWilsonMoveConstants (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : 28 ≤ L) :
    ∃ B₀ : ℝ, ∀ᶠ K in orbitRegime L hr hG, ∀ Cd B : ℝ, ∃ c : ℝ,
      ∀ Kd : BackgroundFieldNumbers, Kd.Cd ≤ Cd → B₀ ≤ Kd.B₆ → Kd.B₆ ≤ B → c ≤ Kd.Cd' →
        HasSupportMovedMinimiser K hr hG Kd ∧
          ∀ᶠ eMc in atTop, ∀ b : K.BoxConstants hr hG eMc,
            ∃ c₁₀' c₁₄ C₂₄ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ b.c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧
              K.IsBoxPairConstants hr hG Kd eMc b.c₉ b.B₈ c₁₀' c₁₄ C₂₄ ∧
              ∃ Kc Cm c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cm ∧ 0 < c₀ ∧
                K.IsWilsonMoveConstants hr hG Kd eMc b.c₉ b.B₈ C₂₄ Kc Cm c₀ := by
  obtain ⟨B₀, h⟩ := eventually_exists_isBoxPairConstants hr hG hL
  refine ⟨B₀, ?_⟩
  filter_upwards [h, eventually_isMinimalOrbit] with K h hK Cd B
  refine (h Cd B).imp fun c hc Kd h₁ h₂ h₃ h₄ ↦ ?_
  obtain ⟨hS, hbox⟩ := hc Kd h₁ h₂ h₃ h₄
  obtain ⟨ϱ, H⟩ := hS.exists_isWilsonMoveConstants hK hL
  have hϱ : ∀ᶠ eMc : ℕ in atTop, ϱ ≤ (L : ℝ) ^ eMc :=
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < L))).eventually_ge_atTop ϱ
  refine ⟨hS, ?_⟩
  filter_upwards [K.eventually_le_blockSize (L * K.R₂ * K.M₁), hϱ] with eMc hMc hϱ b
  obtain ⟨c₁₀', c₁₄, C₂₄, hc₁₀, hle, hc₁₄, hC₂₄, hb⟩ := hbox eMc hMc b
  exact ⟨c₁₀', c₁₄, C₂₄, hc₁₀, hle, hc₁₄, hC₂₄, hb, H hMc hϱ b.isFreeDataConstants
    b.isBoxGeneralConstants hc₁₀ hc₁₄ hC₂₄ hb⟩

/-- **There are numbers for which `lem:wilson-configurations` holds** (Core): for the numbers `K` of
`thm:minimiser` beyond thresholds there are numbers `Kd` of `lem:support-moved-minimiser`, and for
every large block size `M_c` numbers of the box and `C₂₄`, `K_⋄`, `C_m`, `c₀` with which the lemma
holds for `γ` small.  Where `Kd` is shared with other results, use
`eventually_exists_isWilsonMoveConstants`. -/
theorem eventually_exists_hasSupportMovedMinimiser_isWilsonMoveConstants (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ Kd : BackgroundFieldNumbers,
      HasSupportMovedMinimiser K hr hG Kd ∧ ∀ᶠ eMc in atTop, ∃ (b : K.BoxConstants hr hG eMc)
        (C₂₄ Kc Cm c₀ : ℝ), 1 ≤ C₂₄ ∧ 1 ≤ Kc ∧ 1 ≤ Cm ∧ 0 < c₀ ∧
          K.IsWilsonMoveConstants hr hG Kd eMc b.c₉ b.B₈ C₂₄ Kc Cm c₀ := by
  obtain ⟨B₀, h⟩ := eventually_exists_isWilsonMoveConstants hr hG hL
  filter_upwards [h, eventually_nonempty_boxConstants hL] with K h hb
  obtain ⟨c, hc⟩ := h 1 (max B₀ 0)
  obtain ⟨Kd, h₁, h₂, -, h₃⟩ :=
    BackgroundFieldNumbers.exists_le_Cd' le_rfl (le_max_right B₀ 0) one_pos c
  obtain ⟨hS, hc⟩ := hc Kd h₁.le (h₂ ▸ le_max_left _ _) h₂.le h₃
  refine ⟨Kd, hS, ?_⟩
  filter_upwards [hc, hb] with eMc hc ⟨b⟩
  obtain ⟨_, _, C₂₄, -, -, -, hC₂₄, -, Kc, Cm, c₀, hKc, hCm, hc₀, H⟩ := hc b
  exact ⟨b, C₂₄, Kc, Cm, c₀, hC₂₄, hKc, hCm, hc₀, H⟩

end CoreLean.WilsonLoop.MinimiserConstants
